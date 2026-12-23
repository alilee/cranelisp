# design/int/

Interior design for the **Binary / integration layer** — `src/` +
`crates/cranelisp-exe-bundle/`. Canonical bounded context:
`design/arch/bounded-contexts.md` §6. Maintained by `design` (int).

## Ownership — orchestration and host-client, not the runtime library

`/int` is the integration/application layer: it wires the other surfaces into a
deployable artefact and a working REPL. It owns:

- the three **internal cadences** (compilation, REPL, watcher) and their handoffs;
- the **scheduler + worker subsystem** and the compiler-internal concurrency
  (dependency service, signature/body pre-pass, mutual-import cycle handling) —
  the *compiler-internal* scheduling axis, **distinct** from the language-level
  effect-concurrency runtime;
- REPL session, slash-command dispatch, prompt/display, introspection (REPL-only, D1/D1b);
- module-loading orchestration, cache writer, save/regenerate, file watcher;
- macro execution + the Pass-1 expand loop; CLI parsing; the exe-bundle startup stub;
- platform-DLL **load orchestration** (`load_platform_dll`, `/platform-schema`) and the
  `ABI_VERSION` loader gate; observability ring buffers (`io_trace`/`scheduler_trace`/`got_trace`).

**`/int` is a host-CLIENT of the IO/RC runtime library, not its owner.** How IO is managed at
run time — the reactor, async trampoline, `consume_io_tree`, permit pools, RC/drop discipline,
lifetime-across-suspension — is a runtime-library implementation detail encapsulated in
**`cranelisp-intrinsics`** (`design/intrinsics/reactor.md`), which `cranelisp-backend` emits
calls into (`design/arch/bounded-contexts.md` §4b). `/int`'s only contact with that runtime is the **thin host-client seam**
(`design/intrinsics/reactor.md` §0): it runs every program through the single C-ABI driver
`cranelisp_run_program` for `--run`, the REPL, the test runner and the linked stub, and propagates the loader
ABI refusal (`io-integration.md`). Reactor construction and execution remain
inside intrinsics. It never reaches into reactor internals.
`bind-chain-analysis.md` — the *compile-time* IO-scheduling pass — is int's: it is a
pipeline transform, while execution of the nodes it emits is the runtime library's.

## Document index

This memory establishes two Binary/int-owned collections. Neither is a
historical-reference exemption: a live reference in either must resolve.

| Collection | Purpose |
|---|---|
| `int-current-designs` | The master, subsystem and active feature designs for pipeline orchestration, compiler-internal scheduling, REPL/session, persistence, macro execution, host integration and observability. |
| `int-reference-lineage` | Retained race-analysis, defect-wave and migration records that live source or tests still cite as a contract of record or a diagnosis anchor. They are evidence, not current design intent. |

When a subordinate doc, a lineage record and the current source disagree, the
**source and the master win**.

**Master.** `int.md` — the single source of design intent for the binary
surface; every other doc is subordinate.

**Current entry point.** `s122-closure.md` — the selected S122 Binary/int
closure and the continuous Phase-5 source reservation. Open Binary/int
obligations, including the index of the S124 designs and their order, are
listed in `int.md` §16.0, and the standing review rejects in `int.md` §12.1.

### Subsystem designs

| Doc | Subject |
|---|---|
| `concurrency-architecture.md` | The compiler-internal scheduling axis: where int is concurrent, why, and which doc carries each invariant; the compile-walk stack size, its threads, and the threads that run the reader, the expand loop and the AST build for the nesting limit (§2.11, defect 1067, row NL-1). |
| `persistent-workers.md` | The delivered worker-lifecycle contract — spawn, park/wake, enqueue-not-spawn, per-batch JIT, shutdown. Section numbers are pinned by live source. |
| `signature-body-prepass.md` | The S93 two-phase barrier — the durable race cure. |
| `session-transaction.md` | Live redefinition: the guarded-publication model, commit-gate slot classification (including trait-implementation redefinition, §2.5), slot versioning, the retention pool and persistence; and the whole-file rebuild of a reloaded module (§7.3). Section numbers are pinned by live source. |
| `session-persistence.md` | Save/regenerate. The cache artefact, cache-hit flow, restoration parity and `Code` carrier are `int.md` §§5 and 7. |
| `io-integration.md` | The host program driver and int's caller obligations to it (§1.3: the host threads that run compiled code), `main` validation, each definition's written origin that locates the batch gates' refusals (§1.4, row WO-1, built in S126 Wave 5 and reviewed), and platform-DLL load orchestration: search, the stamp read before the entry (§2.3, row VA-1), a platform table checked aside and published only with its retained library (§2.4, cell 22's defect), the layout-hash gate, releases owed at load and registered before execution (§2.7, row HR-1), and the linked start's platform steps through the bundle's init door and intrinsics' registration door (§2.8). Rows VA-1 and HR-1 were designed and built in S128. |
| `result-owner.md` | The one program-result owner across REPL, `--run`, cache-hit and linked startup: observe, then release exactly once through canonical type glue. |
| `macro-turn-ownership.md` | The macro-clause invocation protocol: the declared all-Owned clause ABI, single-owner argument transfer by ABI crossing, exactly-once result discharge through `consume_sexp`, and no trap recovery at the clause call (Rule 8). |
| `bind-chain-analysis.md` | The compile-time automatic-IO-scheduling pass (`spec/10-io.md` §10.12), including how it reads a platform function's scheduling class (`design/int/bind-chain-analysis.md` §4). |
| `step9-error-cascade.md` | Module failure: scheduler cascade, the user-visible error chain and REPL recovery. Spec-traced tests cite §4.1 and §4.2. |
| `observability.md` | The trace and event sinks. |
| `cranelisp-toml.md` | `Cranelisp.toml`, library and platform directory assembly, and the scaffold writer. |
| `environment.md` | The startup supply of environment variables from a project `.env` and a user file, and the runtime parameters baked into linked executables. Designed in S123; the supply is built (W3) and awaits review and the suite run. |
| `repl-lifecycle.md` | The file watcher and reload executor, the session lock and REPL exit, `/reset`, `/sh`, REPL cache use, `--link` wiring and project-root resolution. |
| `agent.md` | The embedded agent (dispatch, turn loop, harvest, write gates, rendering, log and trace), `/refs`, `/tests-for`, `/syntax` and the interim `/search` index. Section numbers are pinned by live source. |
| `terminal-styling.md` | The layered styling interior below the `styled::render` role-span seam, and the pretty-printer layout. |
| `concurrency/` | As-built structural, protocol and lifecycle diagrams for the scheduling axis. |

### Active feature designs

| Doc | Subject |
|---|---|
| `s125-binary-clean.md` | The S125 focus band, with as-built notes where it landed: opaque `IO`'s bootstrap side (a constructorless `IO` and a host-promised `pure`, row IO-T), `/type` as a check-only turn, display through D-1, persistence (with the S125-Q5 refusal to redefine a macro-generated definition), module-file resolution, per-expansion qualification, index completeness, a mount's owner loaded on reference (1079) and the band's filing dispositions. §6 is commit-planning read order (1090) and the owed trace recompile (1087) with its failure semantics, generation binding and the publication decomposition (§6.3), all built in S126 Wave 2, and the introspection update after a recompile (P5-5), built later in S126 Phase 5. Every section is built except ACT-1093 and named residuals; the document's status table records each. §8, the macro clause's trap outcome, lives in `macro-turn-ownership.md` Rule 8. |
| `s130-src-defects.md` | The S130 binary band (its status header says where each section's state is recorded): registration-gated writes and the rebuild's one-operation hold (ACT-1132, ACT-1127), one text per plan root (L-1), regeneration from the turn's own record (L-7), the removal of a declared child's short name and one module per alias-led import (row MP-1, ruling "D"), the module-capacity diagnostic's conversion and location over row MC-1, the bootstrap's part of moving `Result` and `race` to the library, a platform as a member of its importers' cache records (ACT-1139), the codegen subject presented through the binary's one conversion (row CE-1, FIXME 0915; designed, not built in S130, carried on the filing's trigger), row IV-1's binary part (a bound's binding in the displayed type, the trait's head in its line, the redefinition comparand and the reference walk), row TS-1's consequences (a retired slot lasts for its table, so a restart returns capacity), a REPL `begin`'s one stop, with the withdrawal of a checkpoint after it (ruling 8), and row RT-1's binary part (a re-established trait through the guard, its backing form, and the entry preload that carried a stale declaration across a restart), row R18-1's one bootstrap call to the strict view builder, and error positions in Unicode scalars, fixed where an error's text is in hand (§17, over row EL-2). Each rule's carrier is named in its overview. |
| `s117-conformance-recovery.md` | The prepared-turn transaction (prepare → whole-batch codegen → publish, one cadence for eval and worker), its presentation readers, the source-ordered macro checkpoint (§1.1.2/§2.1), and where each staging table is committed or discarded (§2.4, for row SH-1). |
| `index-worker-isolation.md` | The index-feed isolation contract (background half; the foreground export-closure gate is `int.md` §6.7). |
| `macro-diagnostic-reanchoring.md` | Synthetic-span diagnostics over macro output relocate to the origin form; paired with `design/frontend/binder-head-reject.md`. |
| `expansion-qualification-scope.md` | Qualification of one foreign macro's expansion: free references the macro wrote only, skipping binders, quoted data and the caller's passed-through text (§2.7, designed S125); row MH-1's scoped symbols: stamping as an expansion returns and the fixed-point pass, behind a census (§5, designed S130). |
| `multi-sig-introspection.md` | Multi-signature introspection: one line per arm, each with its own constraints (§2.4). |
| `s127-module-load-drive.md` | The single module-load drive used by `import`, `export`, qualified references and `mod`; declarations before the child and the refusal of an undeclared or parentless child (row SM-1) without a false cycle; the settle that finds a failed ancestor and the REPL's routes after it (a code turn refused as that input only, `/mod` locking, a save reported without locking); the retirement of a child whose declaration a save removes, with the switch of a retired current module to the entry, or to `user` (created empty if absent) for a retired dotted entry; the unload operation; the installer's lookup dependencies and which readers take their ancestors (row AC-1); the binary's two walks bounded by the nesting limit (row NL-1); the definition/export gate's placement (condition 48) and the corpus counts. Built S127; one part is open: §2.5 step 1's single read of a saved root. |
| `sum-type-words.md` | How every binary reader and producer of a sum-type word decides from the type's case: the REPL display, the macro marshaller, the test runner's `Option` read and the bootstrap's agreement with the types constants. Also the `to_owned` site list, the result owner's refused classification (row SR-4a), loading a platform whose schema does not parse (row SR-3c), and regenerating an in-repo schema at the REPL. Built in S129. |
| `test-runner.md` | `--test` and the crate-private runner it shares with `/run-tests` and `/run-all-tests`: selection, the one eligibility scan, prepare/execute/report, test-result release and the batch refusal of `discover-tests`. Implemented and verified, except the S123 test child that restarts after a test ends the process (§6.5). The child is built and checked against source; since S126 row PN-1 it classifies an ending by exit status or signal and the final stderr line, with no panic outcome, and awaits review and the suite run. The location of the batch `discover-tests` refusal (§7.3) is built and awaits review and the suite run; its restored leg is built on row WO-1 in S126 Wave 5 and reviewed. Calling each test through the program driver (§6.2) is built in S126. |

### Reference lineage

| Doc | Why retained |
|---|---|
| `heisenbug-race-closure.md` | The S61 per-interleaving treadmill. Precedent for race-class investigation and the rationale for live instruments; `index-worker-isolation.md` and `signature-body-prepass.md` cite it. Section numbers are pinned by live source. |
| `s102-defect-wave.md` | The S102 Block-A defect-wave cluster designs. Cited section-precisely by live source and tests. |

Landed-migration and superseded-slice records were deleted during the S122
consolidation; Git retains them, and their substance lives in `int.md`.

## Cross-references

- `design/arch/bounded-contexts.md` §6 — canonical int bounded context (cadences, handoffs, constraints).
- `design/intrinsics/reactor.md` — the IO/RC runtime library `/int` is a host-client of (§0 = the seam).
- `design/intrinsics/AGENTS.md` — the runtime-library ownership statement (the callee side).
- `design/arch/effect-concurrency.md` — the arch-owned language-level concurrency model (distinct from int's compiler-internal scheduler).
