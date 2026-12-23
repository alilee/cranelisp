# Learning-sequence design

`training` owns the worked sequence and this design. The numbered programs
are the sequence of record; the [learner entry](README.md) records each
piece's teaching purpose and exit. [AGENTS.md](AGENTS.md) governs verification
and ownership; [lib/README.md](lib/README.md) governs shared recaps. Language
behavior belongs to [the specification](../spec/index.md).

## 1. Shape and prerequisites

- Teach expressions before data, data before abstraction, and abstraction
  before effects and concurrency. Numbers now signal reading order.
- Introduce the `pure` entry-point recipe in 01 without requiring the learner
  to understand effects. 29 then explains the opaque IO boundary completely.
- 04 explains annotations before 10's typed fields. 24 is a capstone about
  inference, not a prerequisite missing from the early sequence.
- 09–13 form a data arc: enums, products and sums, Option, pattern limits,
  and constructor disambiguation. 19 uses Option to report named test failures.
- 14–18 move from polymorphic definitions through closures and syntax data
  to higher-order operations and vectors. A quoted call is data; a closure
  executes later. Shorthand anonymous-function expansion remains unbuilt.
- 20–24 build trait dispatch, custom traits, constrained ADT impls,
  dependency-order generalisation and annotation-driven selection. 25–26
  make module access and method identity explicit. A default body's helpers
  belong to the trait's module; an impl cannot capture them.
- 27–28 teach transformation and then an application of it. Macro re-entry
  and REPL inspection remain optional exercises after their batch concepts.
- 29–32 keep the IO/input/failure progression together. 33–35 reuse IO in
  partial application and higher-kinded abstraction; 34 extends function
  dispatch only after partial application has been taught.
- 36–41 distinguish deferred tails, inferred parallel evaluation, trace's
  sequential observation, parallel mapping, explicit races and host suspension.
  These are different mechanisms; no correctness claim depends on timing.

## 2. Worked-program rules

- Each lesson introduces a capability the reader does not yet have, rests on
  earlier material and names a useful boundary. Do not append a delivery-order
  tail. Put new material beside its prerequisites and coordinate path changes
  with `test`.
- Definitions use primitives and special forms. An explicitly imported library
  recap is permitted only after its earning lesson. The prelude has no
  definitions. Library vocabulary is taught in the stdlib documentation.
- Use generated `Type.field` for a single product-field read. Matching remains
  appropriate for constructor selection or several fields; sum payload labels
  do not generate accessors.
- Keep worked computations' actual results visible. Drivers compare them to
  expected results and sum pass counts; negative outcomes also earn a pass.
  01 alone returns a checksum because comparison has not been introduced.
- IO checks compare yielded values inside continuations, never inspect the
  opaque action. 29's `add-results` composes descriptions while retaining
  their individual pass counts; its stdout order remains observable.
- Refusal exercises are commented, with the reason and the smallest relevant
  boundary. Runnable lessons contain only delivered behavior. Do not teach
  a compiler defect as a language restriction or work around it silently.
- The in-program checks support learning. Independent verification and
  `tests/examples.rs` remain `test`'s responsibility.

## 3. Standing assessment

**S130 Phase 6a, 2026-12-16; checkpoint `cacc2f7a` plus the working tree.**
Read all 41 numbered lessons, the directory modules, local library and learner
map against the [sprint rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions)
and [Phase 6 allocation](../tests/plan/s130-evidence-delta.md#124-allocation-for-phase-6).

- **Coverage:** the sequence teaches the delivered core well but lacks worked
  impl-fixed trait variables, complete module routing and opaque user types.
  `Result` is a library definition; 32's Option progression remains valid and
  now points to application-defined failure sums without importing stdlib.
- **Order:** expressions → data → abstraction → modules/macros → IO →
  concurrency remains coherent. The empty prelude and explicitly earned
  library recaps preserve prerequisites. No renumbering is needed for this delta.
- **Nuance:** 03 explains reserved binders; 22 explains why impl target variables
  remain abstract; 25 distinguishes declarations from aliases and explains
  `super/f`; 27 distinguishes defining-context references from caller syntax
  and describes stopping a `begin` at its first failed member. It also teaches
  where a generated name is legal, and that two templates in one macro do not
  share one. Opaque-type
  teaching must distinguish the specified public name from the carried compiler
  defect that currently refuses writing that name outside its module. No lesson
  should present that defect as the language's privacy rule. REPL exercises
  avoid numeric error spans: those still count bytes pending Wave 3f, although
  Q-0062 requires Unicode scalars.
- **Readability:** short early lessons invite prediction and mutation. Lessons
  24, 34 and especially 39 carry more compiler/process explanation than learners
  need. 39 overstates `fmap` as a parallel map for every Functor: independent
  applications in this Pair implementation permit parallel evaluation, but the
  Functor contract alone promises neither independence nor speedup. This is
  misleading teaching prose, not a compiler defect; repair it in Phase 6b.

Lesson 40 now defines `race` directly as `(select [left right])`. Its two
primitive inputs and the vector mechanism have already been taught; the
wrapper belongs in this lesson, not the implicit prelude or a new library
module. No path, input or documented exit changes.

**Phase 6b recommendation:** extend existing lessons rather than append a
release-order tail. Give 25 a runnable alias-led path and direct `super/f`
contrast plus route-order refusals; give 27 a two-module template/caller
contrast and replay its REPL exercises. Add a compact impl-fixed Lookup
example beside the conventional traits after 22, contrasting its association
with caller-chosen method variables and abstract impl targets. Coordinate any
new entry or exit change with `test` before editing. Give 25 a prose account
of `deftype-`, but defer a runnable external type-name annotation until G1 is
fixed. Simplify 34/39's explanation within this user-facing phase; leave the
other broader gaps below for separately scoped work. These are proposals,
not approval to advance from Phase 6a.

**Verification, 2026-12-16.** The requested examples nextest selection first
reproduced the two known lesson-40 failures (7/9 passed), then passed 9/9 after
the local `race` definition. A private-copy replay reached all 41 documented
exits in cold/warm cache × run/linked execution (164/164 cells, 82/82 links
built). Including the closed-input controls and 19's test mode, all 253
process exits matched, with no signal termination. Exact stdout matched for
29–32 and 41, including the closed-input transcripts; 19 reported four named
passes. Focused scratch exercises confirmed reserved-binder refusal,
abstract-target refusal, `/expand` qualification, caller-local noncapture,
alias-led paths and direct `super/f`, and `begin` retaining `kept` while
refusing `skipped`. Lesson 39 also returned 2 with inferred parallelism
disabled. No new compiler defect
was found. These observations do not establish parallel overlap or performance.

**Standing-document quality: B.** Navigation and current sprint claims are
usable, but the identified later-lesson prose and teaching gaps remain. The
whole sequence cannot yet be graded comprehensive; Phase 6b's proposals above
are the next bounded improvement.

**Verdict:** this is a coherent progression through the delivered core, with
boundaries taught alongside success. It is not comprehensive. The remaining
gaps below prevent claiming it is the best complete way to learn every
language surface. They are teaching gaps, not an assertion that behavior is
broken or authorization to build it.

| Remaining gap | Current boundary and proposed placement |
|---|---|
| Module import vocabulary | 25 teaches qualification, private access, re-export and `super`, and explains explicit aliases. Runnable aliases, alias-led paths, direct `super/f`, route order, glob/member/renamed imports, shadowing and conflict need a focused extension. |
| String convenience operations | Scalar indexing, slicing, split/join and parsing run; trim and case conversion remain for the string/input arc. |
| Docstring positions | The six supported positions need an inspection exercise near the declaring constructs. |
| Macro depth | 16 teaches quote; 27 teaches quasiquote, hygiene, nullary declarations and macro checkpoints; 28 uses rest splicing and SList. Nested quasiquote and a worked syntax-list traversal remain. |
| Explicit bounds | Inferred constraints and a constrained impl run. Caller-written trait constraints and broader operator-as-value use deserve a focused lesson after 24. |
| Detached strands | 40 teaches structured cancellation. Launch-and-continue, draining and the detached lifecycle need delivered-behavior/evidence inspection before teaching. |
| Impl-fixed trait variables | Delivered in S130. Add Lookup beside the conventional trait arc after 22; retain 35 as the distinct higher-kinded mechanism. Teach one association per implementing type, caller-chosen method variables and refusal of body-driven narrowing. |
| Shorthand closures | The reader recognises `#(...)`; expansion is not delivered. 16 states the boundary and uses the already taught explicit fn. |
| Platform authoring and ADT exchange | No Rust host-authoring arc exists. A future arc needs case-aware views, checked construction, schema discovery and the distinct abort/recovery boundaries, after the language-side IO/data prerequisites. |
| Later-lesson readability | 24/34/39 carry substantial compiler/process commentary. In Phase 6b, prioritize 34/39 and narrow 39's universal parallel-map claim to the independent calls actually shown. |
| Network poll shape | [FIXME 0463](../design/arch/fixmes/0463-examples-network-poll-shape-example.md) remains trigger-blocked; 41 teaches suspension with a self-driving timer. |

**0463 source check, 2026-12-16.** Opened its filing, 40, 41,
`tests/examples.rs`, `exemplar/platforms/web/src/lib.rs` and
`platforms/poll-pool/src/lib.rs`. No shared client-connect leaf or examples
client driver enables a self-driving network lesson. The harness also runs
linked programs and poll-pool has pipe fixtures, so the filing's older
wording needs a separate `training` reconciliation through `sprint`, coordinated
with `qa`/`test`. Its `refers_to` already names 40/41. That wording work remains
outside this examples-only phase.

## 4. Verification and handoff

Run every entry from an isolated copy under `--run` after editing it.
The [verification recipe](AGENTS.md#verification) describes the complete
cold/warm × run/link replay. Coordinate any rename, exit or input change with
`test` before that replay. Do not credit a single
`--run` replay as that four-cell matrix.

The learner table and each program record current exits. Compare them with
`tests/examples.rs` before replaying. Also check 29's eleven stdout lines,
30's empty console output, 31/32's scripted and closed-input transcripts,
41's empty stdout and 19's four named passing tests under `--test`.
Preserve per-process stdout, stderr and exit status in private scratch space;
report any mismatch to `sprint` for `qa` attribution. These are teaching-material
replays, not independent acceptance evidence, allocation measurements or
proof of parallel overlap. Allocation and ABI claims rely on the specification
and the accepted QA evidence; this replay observes program results, not
allocation or ABI safety.
