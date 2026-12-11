# cranelisp-platform — S127 assessment

**Owner:** audit. **Date:** 2026-12-10. **Purpose:** evidence for the coordinator and the next sprint's scope disposition; no current product or design authority.

## Verdict

**Acid test: keep the boundary and most mechanisms; do not reproduce the ADT assumptions, synthetic author examples, or accumulated explanatory layers unchanged.** A second implementation would still need a shared C interface, typed Rust adapters, deferred repeatable effects, host allocation and release, schema-based field access and poll-leaf support. It would describe and verify the actual value representations and ownership obligations more precisely.

**Requirement fulfilment: partial, with important ADT paths unresolved.** The normal scalar/string and product-ADT paths have credible implementation and recorded executing evidence. HF-1 addresses defect 1018 through the host allocator without broadening into another RC interface. Source inspection identifies nullary-ADT and nested-ADT disposal discrepancies requiring QA intake; this audit has not executed reproductions and does not classify them as confirmed runtime defects. Compatibility rejection remains conditional on reaching the stamp check safely.

**Maintenance economy: C.** Material avoidable weight is bounded within the authoring/evidence/documentation surface. Ordinary implementation changes remain local, but facts recur across rustdoc, memory, master design, authoring design and historical test prose. Several copies and synthetic examples already disagree with production. Correct runtime mechanisms and the successful HF-1 correction do not offset that recurring cost. This is not a recommendation to replace the context.

| Attribute | Grade | Assessment |
|---|---|---|
| Design quality | B | Cohesive boundary, one dependency, no scheduling engine or compiler machinery inside it; ADT ownership and representation obligations need reconciliation. |
| Design realisation | C | HF-1 is realised directly. General ADT support is broader than the demonstrated representations; compatibility and structural-safety claims overstate enforcement. |
| Simplicity and volume | C | Executable mechanisms are modest; historical commentary, duplicated explanations and synthetic examples impose avoidable reading and update work. |
| Duplication | C | Layout knowledge is necessarily shared; repeated prose and old baseline/source checks add independently maintained claims without equivalent discrimination. |
| Production-path coverage | C | Strong recorded string-release and effect evidence; fabricated sum fixtures and manual cleanup miss important ADT paths. No fresh execution by this audit. |
| Maintainability | C | Six coherent source modules, but safe change requires reconciling representation and ownership across several carriers. |
| Memory freshness | C | Entry guidance describes ABI 12 and the free callback correctly, but retains stale source locations and historical instructions; current design still describes an evidence mask already lifted. |

Grades above are audit judgments, not QA defect severity or release acceptance.

## Boundary, checkpoint and limits

- Assessed [the platform crate](../crates/cranelisp-platform/AGENTS.md), its four [interior designs](../design/platform/AGENTS.md), and the requirements and boundary contracts they realise. Adjacent backend, allocator and loader source was read only to trace these crossings.
- Checkpoint: HEAD `66561a42f1097842b7fa31a5e050a6185d46968c` plus the working tree observed during this audit. Other roles were editing concurrently; this is not an atomic repository snapshot.
- The sorted files under the crate and its design directory, hashed as path, NUL, then file bytes, produced SHA-256 `b1930d9cbc6628afbf159b0e7161681b121f9c5a0273e90f84ebb064f86240aa` before this report was written. This identifies the inspected context independently of HEAD.
- Only this assessment is authored. No suites, compiler probes, builds, commits, remediation or action filings were performed. Test results below are attributed to existing records, not independently re-executed.
- Document verification: the shared document checker completed with exit 0 and no findings, including this assessment's establishment and references. All 23 Markdown link targets also resolved in a direct path check.

## Required capability and delivery posture

A program must be able to obtain IO operations from a native library, defer their work until execution, repeat a task value, exchange correctly represented values and release memory when it becomes unreachable. A native operation must return IO; function values cannot cross this boundary. Platforms must receive host allocation facilities. Operation failures belong in result values; the language does not require application recovery from a platform defect.

Authority: [IO semantics and platform obligations](../spec/10-io.md), especially §§10.8 and 10.10; [runtime memory and ABI obligations](../spec/12-runtime.md), especially §§12.3, 12.7 and 12.8; and the heap-argument transfer contract in [bounded contexts §5](../design/arch/bounded-contexts.md#5-platform-cratescranelisp-platform). Runtime representation tables describe the current backend, rather than a normative universal encoding; adapters nevertheless must agree with the backend they serve.

The project is building a release compiler, currently version 0.1.0, with in-tree native libraries built alongside it and an explicitly supported external DLL-author audience. The inspected material does not establish a deployed population of independently versioned DLLs or a distribution compatibility matrix. Local code/document changes are reversible; native memory corruption is not recoverable within a running process. This supports retaining the working boundary while reporting its limits rather than inventing a new protocol in the audit.

The smallest credible realization in this posture is one shared ABI definition, one manifest/GOT declaration, direct value adapters, one allocation/release installation, repeatable effect construction and a small schema reader and poll facade. A scheduler, capability registry, second loader, frontend dependency or general plugin framework would add no required value here. The present crate mostly has that economical shape.

## Realization, aggregate weight and traces

The crate depends only on the types crate. Its six modules separate wrappers/manifest conversion, declaration macros, schema parsing, ADT access, reactor ABI shapes and poll author ergonomics. No production module owns a worker, event loop, DLL handle or typechecker. The runtime schema parser avoids pulling compiler machinery into every DLL. The compile-time marker reader checks declaration membership over the same embedded bytes; its narrower bare-name grammar is explicit. These are enabling mechanisms with present consumers, not speculative infrastructure.

At inspection the Rust files contained approximately 1,745 production and 2,172 test nonblank, non-line-comment lines, plus 2,716 line-comment lines. This simple count assigns code after a test-module marker to tests and is not a coverage metric. The four design products add 1,450 lines, excluding memories and architecture. Counts are evidence of reading surface, not thresholds. The actionable cost is the disagreement among maintained copies and fixture paths below.

| Path | Trace and assessment |
|---|---|
| Load and dispatch | The declaration macro installs host callbacks, parses/installs a schema where present, populates GOT entries in manifest order and returns descriptors. The loader checks the returned stamp and lifts text into owned data. Order comes from one macro repetition; lifecycle remains with the host. The pre-check exchange is the known compatibility residual, R3. |
| String capture and release | A transferred argument enters `into_owned_consuming` without an increment; the effect owns that capture. Force borrows the stored thunk; teardown drops it once. `CLOwned` decrements; at 1→0, `CLHeap` calls the installed free with the base. Intrinsics forwards to its counted deallocator. No post-free block access appears in this branch. |
| Effect execution and fault | One stored thunk alias joins construction, borrowing and discharge; `Fn + Send + Sync` supports repetition and concurrent calls. The DLL-local catch transports force faults through `EffectOutcome`; host termination is outside this crate. Capture-drop containment is implemented separately and its actual cdylib-side execution remains asserted in the design. |
| ADT reading and ownership | Field names resolve through schema offsets and witnesses. Scalars and heap products fit the fixtures. Nullary representation and transitive release do not fit the generic wrapper story; see R1 and R2. |
| Poll leaves | `PollEnv` centralizes state offsets; `Reactor` forwards vtable calls; `PollState` holds phase logic. Admission/release policy remains host-owned. Poll defects can abort without the blocking effect's fault transport, which the poll design acknowledges. This is permitted by the language error model, not an automatic requirement for another guard. |

HF-1's new callback is a response to observed risk: releases bypassed host accounting. A required function-pointer field catches missing table entries at compilation; it does not prove that the right free is wired. The production builder and its identity/behavior tests cover that distinction. The callback slot, pre-init failure and ABI bump are proportionate enabling costs. The effect boxes remain Rust allocations with an explicitly asserted system-allocator pairing; HF-1 does not change that separate obligation.

The [S127 evidence record](../tests/plan/s127-evidence-delta.md) §19.37 reports a red-first module test, two detected plants, four print-balance cells moving red→green, and parity under run and link. Source agrees with that mechanism in [platform wrappers](../crates/cranelisp-platform/src/lib.rs), [seam tests](../crates/cranelisp-platform/src/tests.rs), and the [host builder](../crates/cranelisp-intrinsics/src/lib.rs) and [allocator](../crates/cranelisp-intrinsics/src/alloc.rs). The same record §19.63 subsequently reports the unmasked exemplar subject and control passing, with zero retained blocks. Thus the earlier five-cell masking limitation is no longer the latest recorded state. This audit credits those results as recorded behavioral evidence, with no independent execution claim.

## Findings and proposed routing

Assessment priority orders attention; disposition remains with the coordinator, owners and user. Cost classes are small (one surface), medium (several evidence/contract surfaces) and large (cross-boundary migration). Suspected defects below need QA attribution and permanent controlled reproductions before implementation routing.

### R1 — Nullary ADTs disagree with the platform wrapper and its fixtures

**Priority: high. Owner: qa intake; arch for any resulting boundary decision. Cost: medium, exact repair scope unknown. Status: unresolved suspected implementation defect plus directly observed evidence mismatch.**

The current backend emits a bare integer when constructor fields are empty: [constructor emission](../crates/cranelisp-backend/src/compiler/apply.rs), `emit_adt_construct`. [Runtime representation](../spec/12-runtime.md) §12.1.4 describes the same choice. In contrast, [ADT wrappers](../crates/cranelisp-platform/src/adt.rs) always dereference base+16 in `read_tag`; the `CLHeap` implementation inherits unconditional header access for increment and decrement. An ordinary nullary value therefore has no memory satisfying those operations. No conversion of nullary arguments into heap boxes is established by the inspected path.

The [sum tests](../crates/cranelisp-platform/tests/cl_adt_sums.rs) allocate heap objects for `None` and `Nil`, including the terminal of a recursive list. That confirms behavior for their synthetic objects, not the representation produced by Cranelisp. The same construction recurs in [worked examples](../crates/cranelisp-platform/tests/worked_examples.rs). `CLAdt::construct` also always asks for a heap allocation, even for an empty field list.

Route the mismatch to QA for a minimal real DLL crossing of a nullary value, with a data-constructor control, separating tag read from ownership operations and construction/return. A crash is inferred, not observed here; no severity grade or confirmed attribution is assigned. A valid ordinary sum argument is already within the advertised capability, so this is intake rather than a speculative extension. The falsifier of this concern is an executing crossing demonstrating a valid representation adaptation before these operations.

### R2 — Owning an ADT does not establish transitive disposal

**Priority: high. Owner: qa intake; arch/design after attribution. Cost: medium to large if the general ownership contract requires a new release representation. Status: unresolved suspected implementation defect.**

`CLAdt<T>` inherits `CLHeap::dec_rc`, whose last-reference path calls `free(base)` without visiting fields. The host's `platform_free` delegates to raw block deallocation. [HF-1's contract](../design/arch/platform-interface.md#66-host-callbacks-and-retired-surface) explicitly promises release of one block only and leaves referents unchanged. This is faithful implementation of HF-1; widening that callback silently would be incorrect.

However, the [capture protocol](../design/platform/platform-dlls.md#4-the-capture-rc-protocol) presents `CLOwned` as releasing a transferred heap parameter, and the facade accepts ADTs with heap fields. When that parameter owns the last reference to a nested string or ADT, no inspected step discharges the child's reference. The [nested-product fixture](../crates/cranelisp-platform/tests/cl_adt_products.rs) manually frees parent and child; the recursive sum fixture manually frees every node. They therefore do not discriminate this failure. The shipped shapes example has only integer fields, explaining why its successful balance does not settle this path.

QA should establish a last-owned parent/heap-child crossing and a scalar-field control, observing child lifetime independently of outer-block accounting. The expected leak follows from source, but no leak measurement was performed here. If additional platform-author obligations are intended, their authoritative home must explain how authors meet them; current generic capture guidance does not. HF-1's measured string correction remains valid either way.

### R3 — Compatibility claims exceed the version handshake

**Priority: high before independent binary distribution. Owner: arch, through the existing [ACT-0993](../sprints/actions/ACT-0993-platform-dll-version-alignment-protocol.md). Cost: small for truthful claims; large for a protocol migration. Status: previously deferred; no new implementation authorization.**

The action's central claim was checked against [the loader](../src/platform.rs), [the declaration macro](../crates/cranelisp-platform/src/declare.rs) and `HostContext::init`. The manifest call receives callbacks and returns a struct by value before the host checks the stamp. ABI 12 makes the callback part concrete: a v12 DLL reads/copies the third field during init even when passed an older two-field table. Rejection afterwards cannot make that earlier exchange safe. No incompatible-binary crash was executed.

The master design §4.3 and authoring design §1 still say mismatch is refused before the host calls anything. The latter's §7 correctly lists the opposite order. The stale-version fixture has the current manifest shape; its refusal does not establish rejection before incompatible callback or manifest exchange.

Reuse ACT-0993 rather than create another carrier. Its existing trigger and evidence requirements cover this finding. At disposition, distinguish narrowing the present guarantee from implementing a new bootstrap protocol. Nothing here authorizes the latter or blocks this sprint.

### R4 — Authoring guidance and retained controls amplify change and teach stale shapes

**Priority: medium. Owners: design for interior prose; dev for source guidance and crate fixtures; qa for evidence economy; arch for overstated structural claims. Cost: medium, mostly subtraction and reconciliation. Status: recommendation pending disposition.**

Concrete discrepancies establish recurring cost beyond line volume:

- The worked-example manifest returns scalar `CLInt` values and declares non-IO signatures, while its introduction calls the functions what real DLL authors write. These fixtures bypass the real loader's mandatory IO-return check and manually free inputs. Their educational claim is false even if the local lookup assertions pass.
- The master and authoring designs say excluding `CLIO` from `CLType` makes nested IO structurally unconstructable. `CLType` is public and convention-sealed, with a public `to_raw`; downstream local types can implement it. The exclusion constrains supplied wrappers, not all possible implementations. Prefer a truthful guarantee over automatically adding sealing or another check.
- Source rustdoc for `CLAdtType` describes a future ergonomic layer even though `adts:` exists. Descriptor rustdoc says an `Arc` can carry a `!Send + !Sync` descriptor across threads; `Arc` alone does not supply the missing auto traits.
- [The baseline test](../crates/cranelisp-platform/tests/baseline.rs) retains S71 scope and live-sprint citations, reads exact source text for version 12, and checks old export substrings without checking the new free row. It duplicates the executable constant pin and only partially overlaps the actual generated-baseline gate. The S127 diff had to update this historical source-text pin as well as the real version test. Preserve distinct discrimination, not an obsolete delivery checklist.
- The crate memory repeats allocator conventions from rustdoc and the master, with locations predating the current file size. Master §4.6 still says the exemplar cell is masked, although evidence §19.63 reports it green. [Bounded-context invariant 9](../design/arch/bounded-contexts.md#5-platform-cratescranelisp-platform) promises every platform fault a report, while the poll design explicitly documents an unattributed defect abort. The language permits the latter; a broader runtime guard is not implied.

Reconcile each fact into its canonical carrier and retain only the reader-specific explanation needed elsewhere. QA should assess the aggregate value of the historical baseline/source checks alongside actual API generation, ABI layout tests and real DLL crossings. No blanket test deletion or new evidence layer is prescribed. These contradictions and copied author patterns are why maintenance economy is C despite the compact implementation.

## Strengths, residuals and disposition

- Keep the single macro/GOT path, host callback builder, thunk representation alias, DLL-local force catch and host-owned reactor boundary. Their present responsibilities and consumers justify their cost.
- Compile-time marker checks and runtime layout hashes answer different questions; neither is a substitute for correct runtime value representations or child disposal.
- Existing capture-destructor containment and system-allocator pairing have stated falsifiers in the design. This audit found no new behavioral evidence against them and does not commission more controls. Reconsider actual DLL-side destructor behavior when a relevant platform failure is observed; QA can then choose the cheapest discriminating boundary observation. A different allocator activates the already named allocator-pairing question for arch.
- No new action was filed and no finding was silently accepted as debt. R1–R2 await QA intake via sprint; R3 retains ACT-0993's prior deferral; R4 awaits owner/user disposition under the rolling-audit method. The audit does not determine release readiness or remediation timing.

**Next invocation recommended:** sprint receives this assessment, presents R1–R2 as unreproduced leads for QA, and disposes the recommendations with the user at the next Phase 1. The current sprint is not blocked by this audit.
