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

**S128 Phase 6a, 2026-12-12.** The whole sequence follows prerequisites
rather than delivery order. The reader and pattern-boundary lessons fill two
missing bridges. The module project teaches child access to a private parent
name, deliberate re-export and `mod-` containment. Constructors distinguish
registration from type-context selection and unresolved ambiguity. The
ordering lesson instantiates one constrained helper at Int and Float below
its caller; the S126 narrowing handoff is settled by QA's
[evidence delta §19.65](../tests/plan/s127-evidence-delta.md).

The main reading costs addressed are checksum drivers, repeated entry-point
boilerplate, duplicated trait declarations in later lessons, and a late
miscellaneous tail. The library's `operators` and `display` modules recap
material already earned. Existing macro ownership and trace inspection
exercises move with their lessons; none is dropped.

Lessons 29–32 consume blocking platforms; 41 consumes a poll-shape platform.
They teach language-side effects, not platform authoring or ADT exchange.
Their signatures cross strings and integers, not named ADTs; 32's Option
values stay inside the language. The [ABI 13 platform contract](../design/arch/platform-interface.md)
therefore needs no new worked lesson in this increment. The existing IO and
data prerequisites remain sufficient. All 41 lessons replay at their documented
exits in cold/warm cache × run/link; the platform lessons' stdout, 31/32's
closed-input behavior and 19's four program tests also match their claims.

**Verdict:** this is a coherent progression through the delivered core, with
boundaries taught alongside success. It is not comprehensive. The remaining
gaps below prevent claiming it is the best complete way to learn every
language surface. They are teaching gaps, not an assertion that behavior is
broken or authorization to build it.

| Remaining gap | Current boundary and proposed placement |
|---|---|
| Module import vocabulary | 25 teaches explicit names and qualification, private access, re-export and `super`. Glob, member, alias and renamed imports, shadowing and conflict still need a focused follow-on. |
| String convenience operations | Scalar indexing, slicing, split/join and parsing run; trim and case conversion remain for the string/input arc. |
| Docstring positions | The six supported positions need an inspection exercise near the declaring constructs. |
| Macro depth | 16 teaches quote; 27 teaches quasiquote, hygiene, nullary declarations and macro checkpoints; 28 uses rest splicing and SList. Nested quasiquote and a worked syntax-list traversal remain. |
| Explicit bounds | Inferred constraints and a constrained impl run. Caller-written trait constraints and broader operator-as-value use deserve a focused lesson after 24. |
| Detached strands | 40 teaches structured cancellation. Launch-and-continue, draining and the detached lifecycle need delivered-behavior/evidence inspection before teaching. |
| Impl-fixed trait variables | Specified but unbuilt; ACT-1134 carries implementation. Preserve the existing Functor lesson rather than teaching Lookup prematurely. |
| Shorthand closures | The reader recognises `#(...)`; expansion is not delivered. 16 states the boundary and uses the already taught explicit fn. |
| Network poll shape | [FIXME 0463](../design/arch/fixmes/0463-examples-network-poll-shape-example.md) remains trigger-blocked; 41 teaches suspension with a self-driving timer. |

**0463 source check, 2026-12-10.** Opened its filing, 40, 41,
`tests/examples.rs`, `exemplar/platforms/web/src/lib.rs` and
`platforms/poll-pool/src/lib.rs`. No shared client-connect leaf or examples
client driver enables a self-driving network lesson. The harness also runs
linked programs and poll-pool has pipe fixtures, so the filing's older
wording needs owner reconciliation through `sprint`. The rename from 32/34
to 40/41 also needs its source references updated outside this surface.

## 4. Verification and handoff

Run every entry from an isolated copy under `--run` after editing it.
The [verification recipe](AGENTS.md#verification) describes the complete
cold/warm × run/link replay. Coordinate any rename, exit or input change with
`test` before that replay. Do not credit a single
`--run` replay as that four-cell matrix.

The learner table and each program record current exits. Scripted input,
closed-input controls, IO stdout and program-test reports retain their
content through renumbering. 29's stdout remains eleven lines; its exit is
17 rather than the former checksum 250. 30 yields three pass counts rather
than checksum 99. New lessons 12 and 16 exit 4 and 5. The exact S127 mapping
and probe evidence travel in training's report to `sprint` for `test`;
coordination state does not live in this design.
