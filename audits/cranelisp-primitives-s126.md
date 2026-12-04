# cranelisp-primitives — S126 whole-context assessment

## 1. Verdict

**A lean second implementation would keep the static table, generated shims,
typed heap transfers and runtime-owned layouts. It would carry less duplicated
inventory evidence and would bind the shim's result type as directly as its
parameter types.** The S126 bodies inspected implement robust division and
Unicode scalar operations coherently. No new wrong language result or crash
was established by this audit. One advertised structural guarantee is weaker
than stated, and current design/debt records lag the delivered source.

| Attribute | Assessment | Basis |
|---|---|---|
| Design quality | Good, with one bounded assurance gap | Clear declaration, body and runtime responsibilities; result-token enforcement is incomplete. |
| Design realisation | Substantial | Typed results, the ADT builder and scalar String bodies are present; the design still labels them unbuilt. |
| Risk-weighted coverage | Substantial, with limits | Units address ownership and representation; solution cells exercise modes and typed failure. Result/body contradiction coverage is asymmetric. |
| Maintainability | Bounded recurring cost | Small implementation modules; repeated inventory expectations and stale delivery prose amplify changes. |
| Memory and contract freshness | Needs reconciliation | Crate memory reflects source better than the master design's delivery status and open action descriptions. |

**Requirement fulfilment:** supported for the sampled primitives paths by
source and the recorded S126 evidence. This is not certification of every
primitive, target or input. Appendix A.3 is reference documentation, not an
independent normative expansion of the language. Normative §3.1 and §12.7
govern scalar text and typed operation failures.

**Maintenance-economy grade: C**, independently of correctness. The runtime
boundary and core implementation are economical. Avoidable inventory mirrors,
overlapping checks and delivery prose create material, bounded recurring cost
across implementation, fixtures and documents. Ordinary evolution remains
mostly local; this does not justify D or F. Correct behavior and accepted
design decisions do not improve this separate grade.

## 2. Checkpoint, requirements and posture

| Field | Value |
|---|---|
| Context | `crates/cranelisp-primitives/` and `design/primitives/`; adjacent contracts and consumers read only to assess this boundary |
| Date/increment | 2026-12-03; Sprint 126, Phase 6a |
| Checkpoint | `main` at `cfb2eae1`, plus the uncommitted S126 working tree, including the new `adt.rs` and its tests |
| Owner/readers | `audit`; coordinator and user deciding disposition |
| Authority | [Audit contract](../.agents/skills/audit/SKILL.md), composed quality/document support, [method](../sprints/METHOD.md#delivery-principles), [collection](AGENTS.md) |
| Restrictions | No test suite, Cargo build, commit or forbidden Git operation; repository edits confined to this report |
| Disposition | All new recommendations pending coordinator/user disposition; existing authorizations identified below |

In ordinary domain language, the context provides named basic operations on
numbers, booleans, text and collections, plus the S-expression operations used
by macros. Those names must have the right types and useful descriptions.
Arithmetic must preserve its defined results, failed division must be an
ordinary optional value, text operations must use Unicode scalar positions,
and calling an operation must preserve the lifetime and immutability of its
arguments. The operations must work through the compiler's supported invocation
modes and as function values.

Requirements read were [§3.1](../spec/03-types.md#31-primitive-types),
[§12.7](../spec/12-runtime.md#127-error-model) and
[A.3](../spec/appendix-a-builtins.md#a3-primitive-functions-host-implemented),
including S126's division, substring and empty-separator decisions. The
[interior design](../design/primitives/primitives.md) describes their chosen
realisation; it does not enlarge their required purpose.

The delivery posture is a native release compiler with process-local heaps,
JIT and linked execution, and no service deployment or persisted user data
owned by this crate. The GOT must have stable linkable backing. Runtime
allocation, reference counting and layout ownership are existing dependencies,
not responsibilities to duplicate here. No runtime performance measurement was
made by audit. QA's [String cost measurement](../tests/plan/s126-evidence-delta.md#78-string-is-unicode-s126-q8-fixtures-and-the-risk-2-measurement)
found no material in-tree consumer cost; scalar indexing's linear cost does
not alone justify a new String representation or cache.

The smallest credible realisation retains one operation inventory producing
table entries and linker shims, ordinary typed Rust bodies, one small ADT
construction seam on runtime layout, and direct standard-library Unicode
operations. It needs distinct module ownership tests and a small set of mode
integration witnesses. It does not need another generic registry framework,
runtime detector, public observer API or duplicate test-only documentation
catalog. This is an economic counterfactual, not replacement design authority.

## 3. Aggregate weight and path assessment

The source inventory contains 13 production carriers totaling 2,374 raw lines
(including inline tests), and 15 test/UI carriers totaling 3,440 lines. The
master design adds 807 lines. The full projection snapshot adds 56 long rows,
16,026 bytes. These counts identify reading and change surfaces; they are not
quality thresholds or a measurement of executable production code.

| Structure | Provenance/value | Cost assessment |
|---|---|---|
| Declaration macro and three closed row variants | Necessary table, export and harvest agreement; excludes missing-shim row shapes | Earns its place. Result typing has F1's narrower guarantee. |
| Static atomic GOT and one lazy table | Required linkable symbol and shared callable addresses | Necessary enabling mechanism; no competing registry needed. |
| `Owned` body parameters/results and consume funnel | Response to observed ownership failures; constructive prevention of double discharge | Keep. Adoption and correct runtime type remain trusted seams. |
| `adt.rs` | One allocation/field-transfer path for actual marshal and Option consumers | Small cohesive seam, used immediately; no speculative foundation. |
| String reader and Vec-of-String runtime boundary | Runtime layout ownership and partial-construction safety | Keeps representation out of primitives; no generic erased Vec API needed. |
| Submodule behavior, balance and layout tests | Distinct semantic and lifetime risks | Substantive evidence; tests at these different seams are not interchangeable. |
| Snapshot, repeated table inventories and copied fixture metadata | Historical migration fidelity and test setup | Some current discrimination, but accumulated mirrors have low marginal value, F3. |
| Trusted-base/layout source scans | Observers for otherwise raw representation escape sites | Useful bounded checks, not Rust parsing or a proof against every spelling of raw arithmetic. |
| Master design, source rustdoc and local memory | Mechanisms, caller constraints and navigation | Useful distinct homes, with duplicated explanation and stale status, F2. |
| `serde` dependency with derive feature | No use found in this crate's Rust sources | Minor unsupported local weight; no independent finding or claim of measurable build savings. |

Important paths traced in source:

- **Division:** the declaration selects `Option Int` and an `Owned` result;
  `int.rs::div_i64` calls `checked_div`, and the shared `option_int` builds
  `Some` through `adt_node` or adopts canonical `None`. Neither zero division
  nor `Int.MIN / -1` executes a raising body. The raising `ring0` body and
  `checked-quot` declaration are absent. Unlike scalar arithmetic fallbacks,
  division has one implementation body.
- **Text:** String reads borrow through intrinsics. `str_len` counts `chars`;
  `advance_scalars` stops at decoded boundaries. `substring` never computes
  `from + n` or `-from`; its negative-start branch sums opposite-sign operands.
  `char-at` returns an empty string outside the scalar range. Empty-separator
  split yields scalars without artificial end pieces; replacement inserts
  between scalars. Nonempty UTF-8 needles cannot match inside an encoding.
- **String collections:** split moves fresh child owners to the runtime Vec
  builder. Join obtains scoped element borrows and consumes the original
  Vec-of-String after producing its result. No primitive-side Vec offset is
  needed.
- **Macro values:** marshal reads through `adt` accessors; copied fields mint
  references and the shared `sconcat` tail takes one retained reference.
  `AdtField::Owned` transfers it into storage. The unknown-tag arm ignores
  diagnostic-write failure and aborts without unwinding; the review's former
  `eprintln!` issue is corrected and has child-process tests.
- **Publication:** one inventory generates shims and metadata; table build
  installs concrete extern slots or slotless inline entries. Vec lowering is
  outside this crate; its robust result schemes and summaries are declared
  here, with composed evidence in the recorded S126 run.

## 4. Ranked findings and routing

Finding severities use the method's A–D impact scale. They are separate from
the A–F maintenance-economy grade. **No new A or B defect is established.**
The order below reflects assurance impact before maintenance burden.

### F1 — result tokens are not tied to body results as the contract claims

**Severity C; assurance defect, not an observed wrong language result.**
Design §2.4 says the macro uses shim tokens for entry/exit conversion and that
rustc ties them to the body. In `declaration_macro.rs`, parameter conversion
explicitly uses `$argty`. Result conversion calls `AbiHandle::into_abi` on the
body result without constraining it to `$retty` (likewise `$hretty` for harvest
rows). The result token supplies `abi_result_kind` only. The declaration unit
compares this token-derived metadata with the language scheme, so it cannot
observe a body returning the other supported ABI kind.

**Direct evidence:** a scratch Rust program included the actual repository
macro with minimal metadata and ABI stubs. A row declared
`shim(value: i64) -> i64`, while its body returned an `Owned` stub implementing
the other supported ABI kind. `rustc --edition=2024 --emit=metadata` succeeded
(exit 0). A matching scalar body also compiled (control); a body requiring an
`Owned` parameter against the scalar parameter token failed with E0308
(`expected Owned, found i64`). Thus the parameter check works and the result
check is absent. An initial attempt had an unrelated ambiguous `String::as_ref`
stub; giving the stub one `AsRef<str>` implementation removed that setup error
before interpreting these results. Scratch files were deleted.

The existing compile-fail fixture `typed_shim_body_mismatch.rs` exercises the
parameter direction only. Inspected production row/body pairs agree today;
the probe does not demonstrate a current heap fault. The present defect is an
overstated structural guarantee with a manual signature-comparison workaround,
which warrants C rather than borrowing A from a possible future safety fault.

**Route:** coordinator → `qa` intake for the assurance gap; `design` owns the
contract's truthful guarantee. Any implementation correction follows that
disposition through the owning role, with a permanent narrow reproduction.
**Cost:** small and local. **Disposition:** pending. Audit added no test or
source repair and does not create a new release gate.

### F2 — delivered source is still described as unbuilt or superseded

**Severity C; current record drift with source available as a workaround.**
Source-first checks found these disagreements:

| Carrier | Claim versus inspected source | Owner |
|---|---|---|
| Master design §8 | Lists six implementation steps as not yet in source. The robust declaration rows, ADT constructor, borrowed child views, String reader, nonraising unknown-tag arm, guards and scalar bodies are present. | `design` (primitives) |
| Master design invariant 15 | Still conditions panic-name removal on PN-1. The primitive bodies name no retired panic entry. | `design` (primitives) |
| ACT-1114 | Describes local marshal layout derivation as current. Marshal now uses `adt.rs`, whose accesses derive from `HeapAdt`; `adt_layout_is_taken_only_from_heap_adt` recursively inventories production carriers, including marshal. | `design`; coordinator tracks disposition |
| ACT-1054, “Current state” | Says division panics, `checked-quot` exists and the old arithmetic policy applies. Current §12.7 and declarations state the replacement contracts. Its earlier direction is valid history but the current-state paragraph is not current. | `spec` |

ACT-1114's requested construction convergence and a named local census are
present. This audit did not establish the detector's positive/negative arming
history, so it does not certify the action's entire assurance obligation as
closed merely from source. The source guard is a token census with known
spelling limits, not universal exclusion of every possible local offset.

**Route:** coordinator → the named owners to reconcile current state and
assurance evidence, then dispose existing actions without duplicate filings.
**Cost:** small factual repair. **Disposition:** pending; no action deleted.

### F3 — inventory evidence retains avoidable copies after registry convergence

**Severity C; bounded recurring maintenance burden.** The production macro
removed the predecessor's separately maintained export/harvest inventories.
Evidence still repeats the complete declaration projection, including every
docstring, in `pre_migration_projection.txt`, under a test named
`full_pre_migration_projection_fixture_is_unchanged`. S126 updates that
“unchanged” snapshot when semantics change. It now partly restates the live
inventory rather than serving only as fixed migration evidence.

The root tests separately check presence, a minimum count, callability,
origin, slots and harvest, overlapping the declaration tests' bidirectional
inventory and all-variant shape checks. Some root checks use the actual static
table and therefore earn independent value; the arbitrary minimum and repeated
inventory assertions provide less discrimination. Typecheck additionally
maintains a test-only primitive seed and a copied docstring catalog. Its
independent type fixtures support isolated inference testing; copying user
documentation into that fixture is not necessary for inference.

An ordinary description change consequently reaches the row, exact projection
and another crate's test documentation. The design records this amplification
in invariant 11. That acknowledgement does not make all copies economically
necessary. Typed body compatibility, ownership behavior, real static-slot
dispatch and supported execution modes are distinct risks; byte-for-byte
metadata mirrors do not substitute for them, as F1 illustrates.

**Route:** coordinator → `qa` for evidence allocation and `design` for the
local declaration shape; involve typecheck's owner only for its fixture.
**Cost:** small-to-medium bounded simplification. **Disposition:** pending
economic decision, not an instruction to delete tests now. A cheaper credible
shape keeps independent behavioral/type fixtures and actual table integration,
while reducing duplicated documentation expectations and checks subsumed by
stronger inventory observations. No new cross-crate registry or framework is
recommended.

## 5. Existing debt and predecessor calibration

The [S116 predecessor](https://github.com/alilee/cranelisp/blob/57253cf2/audits/cranelisp-primitives-s116.md)
was read from Git. Its registration concern is substantially corrected by the
one macro inventory. String/Vec layout access now crosses the runtime-owned
boundary. Crate rustdoc no longer claims one public item or volatile wrapper
counts. Its design-freshness concern recurs as F2. Its universal ownership
mutation recommendation is not revived: the current design explicitly limits
R-2 and records its activation trigger; declarations and emission need not
produce different RC for every analysis variant.

The ACT-0969 primitives observation was re-judged against `marshal.rs` and
`adt.rs`: the old offset-indexed free-function layout ownership no longer
exists in marshal. Raw reads/writes remain confined to a small runtime-layout
adapter with explicit safety contracts. A further generic typed ADT framework
is not justified by that historical suggestion.

| Open carrier | Source-first assessment | Disposition/handoff |
|---|---|---|
| ACT-1114 | Layout convergence and the local production census are present; arming provenance not certified here. | F2; owner reconciles evidence before closure. |
| ACT-1054 | Robust declarations, typed division, current §12.7 and solution evidence replace its old current-state account. Unchecked primitives remain future requirements. | F2; no unchecked implementation or warning work inferred. |
| ACT-1117 | A.2 and §3.2.5 still declare compiler-seeded Result. No primitive declaration returns it. | Existing user-directed library move, owned by `spec` then adjacent owners; no edit authorized by this audit. |
| ACT-1112 | Race is absent from this crate's operation inventory; the action concerns a compiler-seeded combinator and its library replacement. | Existing `arch` carry, not a missing primitives body. |
| ACT-1058 | Cargo manifest still depends only on types, intrinsics and serde; no backend edge exists. Absence of that edge is not structural exclusion of a future edge. | Existing deferred graph-check work to `arch`; no duplicate check proposed here. |
| ACT-0969 | The primitives historical observation has been considered above. | Coordinator may record this rotation's completion; audit does not edit the action. |

No other open action or legacy filing inspected established a new defect
attributable to this crate. The recorded §3.1 bare-type import failures belong
to typecheck. Runtime liveness and platform-ledger carries are not silently
re-attributed to primitives. This report does not dispose adjacent contexts'
debt or widen their scheduled work.

## 6. Evidence and completion

**Reused behavioral evidence:** QA's
[Phase 5 checkpoint](../tests/plan/s126-evidence-delta.md#286-addendum-the-phase-5-checkpoint-run-doctests-and-the-band-2026-12-03)
records 8,854 tests run, 8,779 passed, 75 failed and one skipped. It attributes
no carried defect to primitives/intrinsics. Those are QA's measurements of
the uncommitted checkpoint, not a run by audit or proof of every guarantee.

Test bodies inspected include the ADT layout/owned-field transfer units,
division's exceptional inputs and neighbors, parse ownership, scalar extremes
and split/replace identities, macro structural-embedding/lifetime tests, the
unknown-tag stderr-failure regression, and the declaration/UI/trusted-base
checks. Solution evidence includes `robust_primitive_results`,
`unicode_string_scalars`, `substring_no_abort` and the Appendix A primitive
tests. Module seams and mode-composition tests protect different failures;
F3 does not justify blanket coverage reduction.

**Direct audit evidence:** source and requirement traces, inventory counts,
historical assessment retrieval, reopened action claims and the scratch
macro compilation with controls. No Cranelisp workload, test suite or build
was executed. F1 is a measured counterexample to an advertised macro property;
it is not a reproduced production language defect. No new runtime overhead,
architecture matrix or detector-arming claim is made.

**Document validation:** the repository document checker completed with exit 0:
500 documents, zero findings and zero unsuppressed findings, including this
assessment's establishment and references.

**Owned output:** this assessment only. Recommendations remain unaccepted
until coordinator/user disposition. Next invoke `qa` for F1 intake and evidence
allocation, and route F2 to `design`/`spec`; put F3's economy decision to the
coordinator without starting implementation. All unresolved handoffs are named
above.
