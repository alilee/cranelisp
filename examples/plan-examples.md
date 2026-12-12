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

**S129 Phase 6b, 2026-12-12.** The whole sequence follows prerequisites
rather than delivery order: expressions and functions precede data, traits and
modules precede macro applications, and IO precedes concurrency. The data arc
now distinguishes all-field-less enums from mixed types and explains when a
field-less value is a tag or a block, following [§12.1.4](../spec/12-runtime.md#1214-algebraic-data-types)
and [§C.6.2](../spec/appendix-c-nfr.md#c62-allocation-pressure).
Lesson 22 teaches equality through constructor identity and payloads, without
exposing a numeric encoding. The worked results check values, not allocation.

Stale prerequisite numbers and 19's quoted test names are repaired. Run
recipes use README's examples-directory setup, disable environment files,
empty inherited library lookup and locate the built platforms. Worked
computations remain separate from their pass-count drivers; the local library
recaps only material earned earlier in the sequence.

Lessons 29–32 consume blocking platforms; 41 consumes a poll-shape platform.
They teach language-side effects, not platform authoring or ADT exchange.
Their signatures cross strings and integers, not named ADTs; 32's Option
values stay inside the language. The current [platform contract](../design/arch/platform-interface.md)
therefore requires no schema or program-body rewrite in these lessons.
Case-aware host views, checked construction and schema-recovery boundaries
belong to a future platform-authoring arc. A schema miss that aborts and a
stale schema recoverable in the REPL must not be presented as language Option
failure.

**Replay, 2026-12-12.** All 41 lessons reached their documented exits in
cold/warm cache × run/linked execution: 164/164 cells, with all 82 matrix
links built. Exact platform stdout, 31/32's closed-input controls in both
modes, and 19's four named tests also matched; all 253 replay process exits
matched, with no signal termination. Ten retained shell recipe commands
also passed from a scratch copy using the stated examples-directory setup,
including 39's normal/serial pair. These are teaching-material replays, with
the limits stated in §4.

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
| Platform authoring and ADT exchange | No Rust host-authoring arc exists. A future arc needs case-aware views, checked construction, schema discovery and the distinct abort/recovery boundaries, after the language-side IO/data prerequisites. |
| Later-lesson readability | Especially 39 still carries substantial compiler/process commentary. A bounded prose pass should put the learner's worked results and relevant boundaries first. |
| Network poll shape | [FIXME 0463](../design/arch/fixmes/0463-examples-network-poll-shape-example.md) remains trigger-blocked; 41 teaches suspension with a self-driving timer. |

**0463 source check, 2026-12-12.** Opened its filing, 40, 41,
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
and [S129's accepted QA evidence §14](../tests/plan/s129-evidence-delta.md#14-wave-5-the-acceptance-run-on-the-final-tree).
