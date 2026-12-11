# `cranelisp-types` whole-context assessment — Sprint 128

**Date:** 2026-12-12. **Owner:** `audit`. Point-in-time assessment for sprint and
the user; no current product or method authority.

## Verdict

**Requirement fulfilment: supported on the exercised paths, with an unresolved
tag-safety premise.** All 332 crate tests pass. Canonical declaration identity,
concrete-body transport, slot conservation and staged publication have substantial
executing evidence. The S128 constant assertion works at its arithmetic boundary,
but its supporting claim that every constructor consumes a GOT slot is false for
generic templates. A high-tag runtime failure is a source-supported lead, not an
executed reproduction in this audit (R1). The green crate suite does not settle it.

**Maintenance economy: D.** The shared data and lifecycle core is justified, but
an unused per-module linker parameter propagates through core paths in types,
typecheck, backend and the binary, their public signatures and their explanatory
documents. That is systemic avoidable weight rather than local verbosity.
Stale scaffold and ownership narratives add recurring reconciliation work. Safe
development remains practicable; this grade does not require replacement or
determine remediation timing.

The acid test: a second implementation would retain the shared vocabulary,
concrete boundary, canonical resolver and table-owned publication. It would not
carry a second linker-retention axis with no production payload, nor describe
working components as future scaffolding.

| Attribute | Grade | Assessment |
|---|---|---|
| Design quality | B | Cohesive dependency root and useful structural distinctions; the unused linker axis and false constructor-slot premise weaken the whole shape. |
| Design realisation | C | Lifecycle and concrete-view mechanisms are live; public prose still describes retired stages and guarantees not established by the implementation. |
| Simplicity and volume | D | The dormant linker axis spreads across four contexts and the API; source commentary adds substantial obsolete reading surface. |
| Duplication | C | Identity and layout derivations are substantially centralized; current and retired contract accounts coexist in source, memory and architecture. |
| Production-path coverage | C | Strong passing publication, restoration and resolution cases; the threshold argument omits the already-supported slotless constructor class. |
| Maintainability | C | Named funnels localize behavioral changes, but the large table implementation and redundant generic parameter amplify signature and review work. |
| Memory freshness | C | Entry guidance is useful, but its claim of no production consumer for `ctor_field_types_at` is stale. |

Attribute grades are audit judgments, not QA severity grades or release acceptance.

## Boundary, checkpoint and limits

- Checkpoint: `main` at `7f59af95`, plus the uncommitted S128 tree observed during
  assessment. The only diff inside the crate is the assertion and rustdoc in
  [types pipeline constants](../crates/cranelisp-types/src/pipeline.rs).
- Scope: [crate guidance](../crates/cranelisp-types/AGENTS.md), source, local and
  external-consumer tests, [public API baseline](../crates/cranelisp-types/public-api.txt),
  binding requirements, and architecture governing this context. There is no
  types-specific interior design directory. Adjacent source was read only to establish consumers,
  retention, constructor registration and emission at these boundaries.
- SHA-256 of sorted crate files, each hashed as repository-relative path, NUL,
  then bytes: `bc0a7dfae48b8a306ded3e42743af883e541c779bb965ec96d3cbcd6ac41a1ca`.
  Other roles may edit outside this context; this is not an atomic workspace snapshot.
- Only this assessment is authored. No remediation, action filing, baseline
  regeneration, source mutation, compiler probe, full suite or commit was performed.
  The prior S127 platform assessment is retained.
- The S118 assessment was recovered from Git at `07f46769^`, at its original
  path `audits/cranelisp-types-s118.md`. It supplies historical comparison, not <!-- doc-check: literal reason="Historical assessment recovered from the stated Git checkpoint; retired from the standing tree" -->
  evidence of current correctness. Current claims below were checked against source.
- Verification: the shared document checker completed with exit 0 and zero
  findings across 521 documents, including this assessment. All 33 Markdown
  link targets also resolved in a direct path check; the crate checksum was
  unchanged after the audit commands.

## Required capability and delivery posture

A program's names, declarations, types and expressions must keep their meaning
as the compiler processes them. Modules must respect qualification and visibility;
generic definitions must work at concrete uses; executable values must retain
valid identities across loading and redefinition; values exchanged with native
code must have agreed representations and lifetimes. Errors must preserve the
location and facts needed by the caller.

The governing requirements are [types](../spec/03-types.md), especially §§3.2,
3.5, 3.6.3 and 3.11; [definitions](../spec/05-definitions.md) §5.2;
[module resolution](../spec/08-modules.md) §§8.5–8.8;
[IO](../spec/10-io.md) §§10.1 and 10.10; and
[runtime semantics](../spec/12-runtime.md) §§12.1–12.3. The runtime layout
tables are explicitly descriptive; observable memory behavior remains binding.
[Appendix C](../spec/appendix-c-nfr.md) supplies implementation constraints.
These requirements do not require a per-module linker payload or the present
number of explanatory carriers.

This is a pre-release 0.1.0 compiler with interactive redefinition, cached object
files and linked executables. Native pointer failures can end a process; local
source and documentation changes are reversible. There is no independent service,
deployment pipeline, database or operator control plane inside this crate.

The smallest credible realization is shared syntax and semantic vocabulary,
qualified identities, a concrete executable view, one scoped resolution query,
one declaration/slot store with atomic publication, and a compact set of ABI
constants and records. Compiled owners must remain generic here because their
concrete implementations belong downstream. One per-callable owner can retain
either JIT or cached code; an additional generic retention axis needs a present
scenario to earn its cost. This is an economic counterfactual, not a replacement
design or approval to change an interface.

## Realization, weight and important paths

The crate depends on `serde` and `dashmap`, with `serde_json` for tests; it has no
workspace dependency. Those dependencies serve actual persistence and shared
module access. Production modules are private and re-exported through `lib.rs`;
test construction helpers are feature-gated off the production baseline.

The Rust surface is 26,357 lines including tests: a simple line census counts
9,433 nonblank, non-line-comment lines outside dedicated test files, 10,186 in
dedicated test files, 5,302 line-comment lines and 1,436 blank lines. Inline test
modules remain in the first category; these are reading-weight counts, not exact
production LOC or coverage. `module.rs` is 5,709 lines, its sibling suite 6,321,
and the baseline 1,381. Size alone is not a defect; the concrete amplification
and contradictions in R2–R3 establish the avoidable portion.

| Path | Trace and assessment |
|---|---|
| Names and exposures | `View` supplies staging over live; `ResolutionScope` resolves the candidate set, alias path and visibility, with prelude fallback fixed at construction. Typecheck selects among candidates. Canonical bindings are not copied into import entries. Present semantic responsibilities justify the query and view. |
| Checked body to executable | The checked settlement funnel receives the final scheme, AST, concrete view and callees together. Slot minting checks concreteness. `ConcreteType` and `MonoExpr` exclude unresolved types by representation; `VarRef` and `ApplyRef` distinguish positive resolution outcomes. These are constructive responses to observed failures, not optional runtime surveillance. |
| Staged publication and refusal | `plan_staged_publication` validates staging, ABI decisions and ownership, builds an alternative table and checks it before `apply_staged_publication` changes live state. The compiled variant additionally requires the exact concrete-body owner set and returns owners on refusal. Clone/plan cost buys atomic multi-declaration publication; a direct insert loop would not preserve that guarantee on late refusal. No performance claim is inferred from inspection. |
| Cache restoration | Serde skips GOT pointers and code owners; required semantic fields cannot silently default away. `into_concrete` preserves the GOT Arc while leaving restored code absent. `validate_lifecycle` rechecks restored claims and `validate_name_candidates` checks canonical terminals. Deserialization is not assumed to preserve constructor-time invariants. |
| GOT and native layouts | GOT loads/stores use acquire/release and bounded indices. `HeapHeader` derives offsets and pins them with const assertions; scheduling tests pin the descriptor and poll ABI. S128 adds a cheap constructive relation between capacity and tag threshold; R1 limits what follows from it. |
| Ownership and constructor fields | Summary accessors centralize conservative absence, while `ctor_field_types_at` substitutes declaration-position type parameters and refuses residual types. These are present cross-context facts. Current lowering's treatment of ownership summaries is narrower than some retained facade comments imply (R3). |

The [lifecycle contract](../design/arch/symbol-table-lifecycle.md),
[bounded context §7](../design/arch/bounded-contexts.md),
[concrete boundary](../design/arch/concrete-boundary-type.md) and
[total concreteness](../design/arch/total-concreteness.md) explain these mechanisms.
They are not themselves behavioral evidence. In particular, structural
concreteness does not establish that a producer chose the correct concrete type;
the safety register records that separate residual.

## Executed evidence and assurance limits

| Command | Direct observation |
|---|---|
| `cargo check -p cranelisp-types` | Exit 0, no warnings. |
| `cargo clippy -p cranelisp-types --all-targets` | Exit 0, five distinct warnings, repeated for lib and lib-test targets. |
| `cargo nextest run --no-fail-fast -p cranelisp-types` | Foreground completion: 332 passed, zero skipped, three binaries; nextest summary 1.764 s. Its globally configured setup built link/platform prerequisites and passed in 1.693 s. No full suite ran. |

Clippy reports `large_enum_variant` on `CallableArmSettlement`, `iter_kv_map`,
`too_many_arguments` on `install_inline`, `collapsible_if` and `type_complexity`
in `module.rs`. These are direct tooling observations, not five behavioral
defects or authority to box a public payload. None is in the S128 constants diff.
Route warning disposition to arch with the next authorized types work.

The passing suite exercises atomic refusal and owner return, retired slots,
tampered restored state, instance identity, candidate visibility and alias cycles,
strict/lenient view boundaries, constructor-field substitution and external
construction of non-exhaustive records. In particular,
`compiled_staged_publication_returns_all_owners_after_late_multi_row_refusal`,
`serde_and_clone_bypass_are_rejected_by_validation` and
`staged_publication_refuses_synthesized_member_with_changed_scheme_atomically`
exercise plausible wrong outcomes rather than only happy paths.

This audit did not plant faults. TT-1's 1,025-capacity compile failure is recorded
in the S128 dispatch/evidence record and credited as reported, not independently
reproduced. The crate tests do not establish all language behavior or the complete
spec-to-test mapping. [Safety register R5](../design/arch/safety-invariants.md)
already records the unproven in-process out-of-range GOT assertion; this audit
does not create a duplicate recommendation or commission another control for it.

The types baseline has no working-tree diff, consistent with the S128 constants
change adding no public item. The coordinator's recorded W4 generation reports
zero types drift; this audit inspected the baseline and source but did not
independently regenerate it or claim full baseline equivalence.

## Findings and proposed routing

Priorities order assessment attention, not implementation authorization. Cost
classes are small (one surface), medium (several related carriers) and large
(cross-context migration). All dispositions below remain unresolved.

### R1 — Slotless generic constructors falsify the tag-capacity premise

**Priority: high. Owner: qa intake and evidence attribution, then arch for the
shared invariant. Cost: small-to-medium investigation; correction scope unknown.
Status: observed contract contradiction and unreproduced runtime-failure lead.**

[The new rustdoc](../crates/cranelisp-types/src/pipeline.rs) says every tag is
below the threshold because every constructor takes a slot. In contrast,
[ADT synthesis](../crates/cranelisp-types/src/adt_build.rs) numbers all
constructors with `enumerate`, independently of slot allocation, and gives a
parametric constructor a non-concrete scheme.
[Typecheck registration](../crates/cranelisp-typecheck/src/adt.rs) installs that
scheme through `install_template`, not `install_concrete`. `Life::Template`
has no slot. This is supported behavior, not a proposed future change.

The [S128 evidence delta §9](../tests/plan/s128-evidence-delta.md) says a
constructor taking no slot would refute its capacity explanation. Its reported
probes cover non-parametric constructors; the generic branch is the named
falsifier already present in source. The
[architecture review §11.5](../sprints/s128-architecture-review.md) correctly
separates structural arithmetic from an asserted premise, but the premise has
now been contradicted. Passing the planted capacity assertion cannot establish
the tag property.

Inference requiring reproduction: a generic sum with more than 1,024 variants
may register without exhausting slots, then instantiate only a late nullary
constructor. [Backend construction](../crates/cranelisp-backend/src/compiler/apply.rs)
emits an empty-field constructor as its bare ordinal. At ordinal 1,024 that word
meets the block classification threshold. A bad match or pointer access is
conceivable on a valid program; this audit has not observed either and assigns
no defect severity.

Route through sprint to QA for the narrow generic case and a below-threshold
control, establishing whether registration, concrete use, matching or disposal
first fails. Request test's permanent controlled reproduction if confirmed.
Do not add a constructor limit by implication: the specification's ADT capability
does not supply that limit, and any such semantic decision belongs to the user.
The existing constant assertion remains a useful arithmetic fence; this finding
does not recommend deleting it.

### R2 — An unused linker-retention axis spreads across the compiler

**Priority: medium. Owner: arch through sprint. Cost: large if removed across
consumers; small to decide disposition. Status: maintenance-economy finding.**

[`LinkerStore` and `SymbolTable.linker`](../crates/cranelisp-types/src/module.rs)
explicitly reserve a second retention path for possible future use. All table
constructors initialize the field to `None`; the concrete
[session alias](../src/code.rs) sets `L = ()`. Actual cached code retains its
linker through [the code owner](../crates/cranelisp-backend/src/code.rs).
The source census found no production assignment of a payload to the table's
linker field. The unrelated `loaded.linker` in the worker is a load result,
not that field.

Despite carrying no production payload, `L: LinkerStore` must travel through
`SymbolTable`, `SymbolTables`, `View`, `ResolutionScope`, typecheck environments,
backend compiler contexts and their free helpers. A reproducible text census
under `src/` and `crates/`, excluding dedicated test/helper files and line
comments, finds 184 `LinkerStore`-bearing lines in 60 files: five types files,
24 typecheck files, 25 backend files and six binary files. Inline tests may
remain in this count. Twenty-four lines of the types baseline also name the
bound. These counts measure maintained surface, not runtime work.

The smaller credible shape keeps `C` and its actual code owners, without a
parallel generic linker root. No present retention scenario was found that
requires the latter. Avoiding a hypothetical future signature migration does
not justify permanently threading the unused parameter through current core
paths. That propagation is the main basis for economy D; current correctness,
prior approval and the cost of removing it do not improve the grade.

Ask arch to present the current-use case or a proposed subtraction and its exact
API/consumer impact for user disposition. No migration is approved here. If a
future load must retain a linker independently of every callable owner, that
observed requirement is the trigger to reconsider a second root; the owner
should choose its least costly representation then.

### R3 — Live contract accounts still teach retired implementation states

**Priority: medium. Owner: arch for types and architecture; neighbouring prose
to its owner only through sprint. Cost: medium, chiefly reconciliation and
subtraction. Status: directly observed documentary contradictions.**

- [ConcreteType](../crates/cranelisp-types/src/concrete.rs) and
  [MonoExpr](../crates/cranelisp-types/src/mono_expr.rs) still say they are dead
  scaffold pending future producer/consumer phases. `MonoDefnVariant` repeats
  that account. Current settlement, codegen projections and backend emission
  consume these values; the statement is false, not useful provenance.
- [Facade comments](../crates/cranelisp-types/src/lib.rs) retain a backend
  emission/R3 summary-diff consumer account, while
  [ownership vocabulary](../crates/cranelisp-types/src/ownership.rs) explicitly
  states that dev emission does not read the mode half and no comparison is
  offered. The lifecycle contract's actor table still tells backend to consume
  the value-layout answer; BC §7 and heap rustdoc state there is no such reader.
- [The crate memory](../crates/cranelisp-types/AGENTS.md) says
  `ctor_field_types_at` has no production consumer. Its direct use in
  [display](../src/display.rs) disproves that. The memory also calls
  `got_data_symbol_name` injective without the domain qualification its own
  implementation rustdoc carefully supplies for platform symbols.
- `lib.rs` calls the marker traits sealed; their definitions are public blanket
  bounds, not a private-supertrait seal. The implementation is straightforward;
  the vocabulary overstates the restriction.

S118's dead exports, phantom `DllStore` carrier and atomic-inner-map target are
gone or retracted; `PlatformSpec.name` now has a named narrowing trigger, and the
ordinary-module GOT mint is escaped. These are real improvements. However,
deletion narratives and scaffold stories remain spread through the canonical
rustdoc, so the historical cleanup did not establish a consistently current
surface.

Reconcile the facts in their canonical carriers and remove obsolete stage and
consumer stories. Retain precise caller, persistence and safety obligations.
Do not create a new document layer or a source-text fence for these corrections.
The maintenance burden is independently observed even if every runtime test stays
green.

The neighbouring `SymbolTableRead`/`SymbolTableMut` warning lead is confined to
typecheck's facade: the guards are `pub(crate)` in its `cluster.rs`, while its
`lib.rs` presents them as exposed. Types owns `View`, not those guards, and its
baseline does not export them. This audit did not rerun typecheck rustdoc. The
lead is relevant only as another stale consumer account of the shared view;
it supplies no reason to move or expose guards in types. Return that observation
to the coordinator for the existing typecheck documentation owner.

### R4 — `Type::unwrap_io` promises a narrower operation than it implements

**Priority: low. Owner: qa intake for the API discrepancy, arch for its contract.
Cost: small. Status: observed source/contract mismatch, no demonstrated program
failure.**

[`Type::unwrap_io`](../crates/cranelisp-types/src/types.rs) promises to return
`self` for a non-IO type, but its match extracts argument zero from every nonempty
`Type::ADT`, without checking its qualified name. For a user ADT such as
`user/Box<Int>`, the implemented branch returns `Int`. The
[local tests](../crates/cranelisp-types/src/types/tests.rs) exercise actual IO
and the no-argument fallback; the test labelled non-IO fallback supplies a bare
`primitives/IO`, so it does not discriminate the documented non-IO case.

The two production call sites found, in
[result ownership](../src/result_owner.rs) and
[session lifecycle](../src/session_v4/lifecycle.rs), first check `is_io`.
Those guards prevent this mismatch from establishing a current end-to-end bug.
The adjacent `ConcreteType::result_root` has an identity-off-IO test, but it is a
different public operation and does not repair this promise.

Have QA distinguish the public helper defect from its guarded uses, then route
the smallest truthful contract or implementation correction to arch. No new
runtime control, broad IO refactor or end-to-end failure claim is warranted by
this evidence. No reproduction was authored under this read-only dispatch.

## Disposition and next invocation

- R1 is an unreproduced safety lead requiring QA intake through sprint, with
  arch responsible for the shared premise after attribution. It is not a
  confirmed defect or an approved constructor limit.
- R2 and R3 await user disposition under the rolling-audit method. R2 is a
  proposed simplification decision, not authorization for a cross-context API
  migration. R3 includes the neighbouring warning lead returned to the coordinator.
- R4 awaits QA/arch contract disposition. The five clippy warnings are owned
  observations for arch, not silently accepted debt or prescribed API changes.
- No action was filed, no prior assessment was retired, and no finding changes
  the current phase or supplies a release judgment.

**Recommended next invocation:** sprint receives this assessment and routes R1
to QA for controlled reproduction and attribution. At the next Phase 1, sprint
presents each recommendation to the user for disposition and extraction into
the proper current carrier. The audit does not block S128 or authorize a phase
transition.
