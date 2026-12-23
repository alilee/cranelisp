# Int — Master Design (Binary surface — `src/` + `crates/cranelisp-exe-bundle/`)

Owner: `/design`. Single source of design intent for the integration layer (`src/` + `crates/cranelisp-exe-bundle/`). Authored Sprint 63; refreshed Sprint 64 against the pinned Decision 40 / 41 / 42 + Principle 14 / 15 configuration.

**Sprint 122 — selected Binary/int closure.** `design/int/s122-closure.md` is the current
entry point for the approved reload/session, macro/quote, result-root, `/mem`,
diagnostic-recovery and eval-client review. It records the source-reconciled
mechanics, one continuous Phase-5 reservation and the explicit stop on an
ungrounded public codegen-failure trigger.

**Int holds no private copy of a neighbour's fact.** The symbol lifecycle,
alias-key mint, result-root rule, RC release, instantiation trigger and
sum-type case are owned upstream (`design/arch/symbol-table-lifecycle.md`,
`design/arch/module-alias-scoped-lookup.md`, `ConcreteType::result_root`, the
intrinsics consume funnels, `instantiate_demands`, `sum_repr`); int consumes them and
decides nothing they own. Every binary reader and producer of a sum-type word
asks the type's case, or reads the word as a block because its type is never a
tag; [sum-type words](sum-type-words.md) lists each site. `design/int/int.md` §12.1 states the standing review rejects that keep it
so, and `design/int/int.md` §16.0 the obligations still open against it.

**S121 correction, approved 2026-09-04.** Its publication-receipt rule retires
unbuilt with the redefinition outcomes it carried
([S117 recovery §1.1.3](s117-conformance-recovery.md#113-post-publication-outcomes-retired)).
Public exposure is guarded only at `NameCandidate` routes—the obsolete
binding-shaped no-op closure gate deletes. Synthetic tables are constructed
off-map through fallible lifecycle operations, so the public constructor is
`pub fn CompilerSession::new(settings: SessionSettings, project_root: PathBuf,
entry_module_name: &str) -> Result<CompilerSession, CranelispError>`; bootstrap
failure is diagnosed rather than asserted.

**Sprint 117 conformance and recovery.**
`s117-conformance-recovery.md` is the active subordinate design for the
Binary/int portion of Tracks A and B. One entered cluster now remains a
prepared turn through ordinary Passes-2/3 staging, exact codegen batch
derivation, and JIT completion; only successful codegen reaches the live commit
and dependent-redefinition gates. Source-ordered macros are the S121 exception:
each complete macro publishes as its own checkpoint before expansion continues.
The same design pins
uniform macro-expanded declaration ordering, exact failing-unit attribution,
the shared inverse impl relation for `/info <Type>`, fully-qualified
constraint rendering, and ordered multi-definition presentation for `def`
faces DF-1/DF-2. Its macro-clause refinement uses an exact one-module staging
and lets dependency modules publish independently; no cross-module shadow
world or rollback remains. Pre-codegen clause descriptors are distinct from executable clauses, whose
non-null entry pointer is inseparable from a required `Code` owner and ABI
witness. `def` remains a stdlib macro and DF-3 is not included.

**Program-result ownership.** `result-owner.md` is the contract (R15). A clean
result stays owned as `(i64, Type)` through its last observation and is then
released exactly once through backend's module-qualified per-concrete drop
glue, keyed on the producer's codegen type and classified by backend's own
`HeapCategory::classify`. Fresh JIT reads the `{artifact, owner}` pair the
ordinary prepared publication writes to `SharedState.fresh_jit_drop_glues`;
cache-hit resolves the same canonical symbol through the entry's `Linker`;
linked startup relocates and calls it after exit-code conversion. The owner
attaches at the execution seams, never inside the prepared transaction, and
holds the code owner through the call. No JIT-only, IO-only, display-owned,
shallow or type-erased releaser is part of int.

This document elaborates *within* the bounded context fixed by
`design/arch/bounded-contexts.md` §6. The current public crate source and its
generated API checks are the concrete facade evidence. Where this document
drifts from the bounded-context statement or an approved public contract, route
the boundary conflict to `/arch` and update this doc accordingly.

> **Why int is the largest surface.** int integrates everything. It owns three internal cadences (compilation, REPL, watcher), four observability sinks (scheduler trace, IO trace, GOT trace, introspection store), the only `Code` carrier instantiation site, the gap-orchestration crossing point, the slash-command surface, the cache writer, the file watcher, the line editor, the CLI, the `--link` driver, the prelude loader, and the error formatter. By design, int has the most subordinate docs and the largest LOC count.

> **Audit reconciliation.** No integration audit point is open: the S121 and S87 points are disposed in [S125 binary clean §7](s125-binary-clean.md#7-filings). References below to older assessments are historical rationale recoverable from Git; they do not establish current implementation status.

---

## 1. Bounded-context recap

Per `design/arch/bounded-contexts.md` §6 — `int` is the *integration layer* spanning two crate paths (`src/` and `crates/cranelisp-exe-bundle/`), treated as ONE surface for triad purposes. It hosts three internal cadences (compilation, REPL, watcher) with distinct execution shapes, coordinates the typed handoffs between them, owns all dev tooling (slash commands, tracing, observability, introspection), and is the only crate that knows the concrete carrier of compiled code.

**Owns**:
- `SharedState` construction and lifecycle (per Decision 38)
- `CompilerSession` — high-level facade `::main` constructs and drives
- Pipeline orchestration: `register_module` (with Phase 0), `process_form` (gap-retry loop), `eval`, `trampoline`
- `CompileScheduler` — single coordination authority (work dispatch + per-symbol/module wait/release)
- Worker pool — priority + nice loops, persistent (Decision 27)
- Object cache orchestration — sidecar `.meta.json` + `.o`, version-checked, cache-hit-via-`register_module`-recursive (Decision 37)
- File watcher — `notify`-based, polled at REPL prompt boundary
- REPL session: line editor, slash-command dispatch, prompt formatting, banner, eval cursor, `current_repl_module`, `regenerate_backing_file`
- Per-symbol introspection store on `SharedState.introspection` (mode-conditional Decision 38) — populated by parse + codegen, consumed by `/source`/`/sexp`/`/clif`/`/disasm`/`/time`
- Error presentation — one rendering of a `CranelispError` in every mode (§9; Decisions 39 + 42)
- REPL display / pretty-printing (Sess::format_eval_result, Sess::pretty_print) — including the relocated `display.rs` (post-FIXME 0108)
- Platform DLL session retention (`SharedState.kept_dlls`) and the `(platform "name")` load orchestration
- Diagnostic ring buffers — scheduler trace, IO trace (post-Decision 40), GOT trace (post-FIXME 0099). All env-var activated, all parallel `src/*_trace/` modules
- `--link` orchestration: validates `main`, emits `_main` alias `.o` (Decision 36), invokes system linker
- Exe-bundle: the alias-`.o` template + the static archive consumed by `--link`
- CLI parsing (`Action`, `ProjectTarget`, `SessionSettings`, `CliError`)

**Does not own**:
- Source parsing (frontend)
- Macro-head recognition (`cranelisp_types::resolve_macro_head`) and reader-quote folding (frontend). int owns the Pass-1 expand walk and macro execution ([§6.8](#68-pass-1-macro-recognition-and-execution))
- Type inference (typecheck)
- Code emission (backend) — backend fills GOT slots and returns artefacts; int attaches the `Code` owner (§7.2)
- Runtime helpers — RC, allocator, string ops, IO trampoline (runtime)
- Platform ABI contract (platform)
- Boundary types (`cranelisp-types`, owned by `/arch`)

**Crosses the boundary**:
- **Inward**: the approved public surfaces of the compiler and runtime crates,
  as consumed by the current Binary/int source and checked APIs.
- **Outward**: nothing for other workspace crates — `int` is the application root. Exe-bundle exposes a startup stub used only by the system linker.
- **Window types**: cadence-scoped; not exposed to other crates.

**Architectural constraints (load-bearing)**:
- Mutual-import deadlock (Decision 30) — two modules that import each other deadlock the form-by-form scheduler. Workaround: `discover-tests`. **S93: structurally resolved by the signature/body pre-pass (`design/int/signature-body-prepass.md`) — the same fix that closes the H6/H7 import race (FIXME 0425 item 1). Mutual imports are a compile-time cycle-error (ratified user ruling, S93 Phase-3 review): the module-atomic src/-only barrier converts the deadlock into a deterministic `CycleError` at the import site. The "compile mutual imports" reading is REJECTED, not deferred — no cross-crate typecheck change is admitted; FIXME 0448 is closed. Authoritative record: BC §6 + `concurrency-dependency-service.mmd` Note.**
- **Compiler-internal H6/H7 import/typecheck race** (`'X' not found in module 'Y'`, ~5–10% under contention) — the convention-spread publish/readiness/block/resume protocol ([historical concurrency analysis](https://github.com/alilee/cranelisp/blob/48d6e713a396e0e6ba3f4c0b19174144ad3676a6/design/int/concurrency-architecture.md), sections 3.5–3.6, FIXME 0425 item 1). **S93 gate: closed structurally by the signature/body pre-pass (`design/int/signature-body-prepass.md`), replacing the tactical `eval_in_flight`/`eval_owned` flag family (heisenbug lineage) with a two-phase barrier — Principle 8/18.**
- One `CompilerSession` per process (pipeline-v4 §1).
- Per-batch JIT lifetime (Decision 31; §5.2) — never a long-lived per-worker JIT.

---

## 2. Public surface

The current root-library source and generated public-API checks are the concrete
public-surface evidence. `design/arch/bounded-contexts.md` §6 owns the boundary;
this document elaborates its internal architecture.

Three structural notes about the surface worth naming:

1. **`CompilerSession` is the high-level facade.** A single object that `::main` constructs and drives. Construction is fallible and returns `Result<CompilerSession, CranelispError>` because bootstrap uses the same fallible lifecycle machine as every other birth route. It wraps an `Arc<SharedState>` (the worker-shareable subset) plus initiator-thread-only state (watcher channel, REPL eval cursor, worker pool handles, accumulated warnings). Every CLI mode (`--run`, `--link`, REPL) constructs the same `CompilerSession`; the only difference is which methods are invoked after `register_module`. Per Principle 11 (single pipeline; mode parameters) — there is exactly one `process_form`, parameterised by mode. The mode discriminator is `SharedState.run_mode` (`session_v4/types.rs`), which replaced the former `shared.introspection.is_some()` proxy.
2. **No re-exports of `cranelisp-types` items beyond the checked Binary/int
   public surface.** Per Principle 15 (facade types live with their behavior),
   int imports from each implementation crate directly. Any convenience
   re-export is retained only when it remains present in the current checked
   public surface; the root library has a small consumer audience.
3. **`Code` is re-exported, not defined, here.** `Code` lives in `cranelisp-backend`; `src/code.rs` re-exports it and instantiates the session table (§5.1). Backend fills GOT slots inside `compile_to_module`; int attaches the `Code` owner afterwards (§7.2). `cranelisp-types` never depends on backend (Principle 3).
4. **The test harness has two public entries** (S123 packet row P12, approved by the user; [test runner §6.5](test-runner.md#65-the-test-child)). `session_v4::supervise_tests(child_args, modules)` is the supervisor and returns `Result<TestRunReport, CranelispError>`; `TestRunReport`'s accessors are its text, its warnings and its exit code. `CompilerSession::run_tests(records, modules, resume_after)` is the test child's engine: it writes one record per test to `records`, returns `Result<(), CranelispError>`, and does not build the report. The supervisor builds the report from the child's records. Selection, the eligibility scan and the run-and-report core that it shares with `/run-tests` and `/run-all-tests` stay crate-private ([test runner](test-runner.md)).

---

## 3. Current-state summary (structural map)

The map is by subsystem and module home. Per-file line counts are deliberately
not pinned; `wc -l` over `src/` is the current measure.

The two structural facts that dominate the tree today:

1. **The former `session_v4.rs` god-file is decomposed.** `session_v4.rs` is now a small
   facade; its substance lives under `src/session_v4/` (`lifecycle.rs` — the largest,
   `CompilerSession` construction/register/link/trampoline/watcher; `shared_state.rs`;
   `index_worker.rs` — the `/search` background indexer, `index-worker-isolation.md`;
   `nice_worker.rs`; `test_runner.rs`; `types.rs`; plus per-concern `*_tests.rs` submodules).
   REPL eval split to `src/eval.rs`; the REPL command/display surface split to `src/repl/`.
2. **The REPL command/display surface is the five-file `src/repl/` directory**
   (`mod`/`search`/`format`/`format_type`/`commands`); §3.3 states its structure.

### 3.1 Subsystem map (module homes)

| Subsystem | Module home(s) |
|---|---|
| CLI + mode dispatch | `main.rs` (the single Run/Link/REPL dispatcher, Principle 11) |
| Module registry / visibility | `lib.rs` (5 binary-facing `pub mod` for `main.rs` imports + `cluster`/`worker_pool`/`cache`; everything else `pub(crate)`) |
| Session lifecycle + shared state | `session_v4.rs` (facade) + `session_v4/{lifecycle,shared_state,nice_worker,types}.rs`; `session_setup.rs` (construction helpers independent of `CompilerSession`) |
| Test discovery and running | `session_v4/test_runner.rs` (the `discover-tests` extern and its runner state) + `test_runner/{discovery,selection,run}.rs` (the one eligibility scan, test-module selection and the run-and-report core shared by `--test`, `/run-tests` and `/run-all-tests`) ([test runner](test-runner.md)) |
| Scheduling + workers | `scheduler.rs` (+ `scheduler/tests.rs`) — the single coordination authority; `worker.rs` (+ `worker/tests.rs`) priority/nice loops + codegen/cache subsystem; `worker_pool.rs`; `thread_util.rs` |
| Gap-orchestration form chain | `process_form.rs` + `process_form/{form_dispatch,dependency,macro_clause,macro_resolution,platform,cache_restore,tests}.rs` — the sole crate-crossing where a `ResolutionGap` becomes a scheduler call (Principle 1/7) |
| Cluster processing | `cluster.rs` (`process_cluster` → `ClusterOutcome::{Done, Gap}`; `ProcessedCluster` carries warnings, resolved imports, introspection records and the boxed `PreparedCommit`, which lives in `worker.rs`. No redefinition outcome rides it ([session transaction §5.1](session-transaction.md#51-why-no-redefinition-can-break-a-caller)). |
| REPL eval | `eval.rs` (form-chain eval, bare-symbol introspection, dep registration); `repl_input.rs` (the `ReplInput` TTY/non-TTY abstraction) |
| REPL command/display surface | `src/repl/` — five files; §3.3 states the structure and `src/AGENTS.md` §"Session/REPL module map" lists the members |
| Live redefinition | `redefine.rs` — the guarded-redefinition gate, blocking-dependent scan, instance-rematerialization policy, `RedefKind` slot classification and the retention pool (`session-transaction.md`); it still carries the superseded dependent-recompilation machinery recorded in `design/int/int.md` §16.0 |
| Import/export + prelude fallback | `imports.rs` (+ `imports/tests.rs`) — the int-side installer; the `prelude_fallback` mechanism (`src/AGENTS.md` §"Prelude as a resolution FALLBACK") |
| Bootstrap seeds | `bootstrap.rs` — `mount_synthetic_modules` (special forms, intrinsic types, `macros`/`Option`/`IO`/`Trace` seeds) |
| Macro execution | `expander.rs` (the `JitMacroExpander` invocation core + expand loop); `marshal.rs` (sexp marshaling) |
| Display / pretty-print | `display.rs` (`display::envelope` + value render); `pretty.rs` (`pretty_print`/`pretty_print_plain`); `styled.rs` (the `Role`/`StyledDoc` vocabulary + `styled::render`, the sole style-table site); `style.rs` (raw style helpers); `syntax.rs` |
| Save / regenerate | `save.rs` — `regenerate_backing_file` (Decision 39; source-text-first regen, `src/AGENTS.md` §"Regeneration source") |
| Cache orchestration | `cache.rs` (the `ObjectCache` facade over session cache state: the validity query, loaded-source records, deferred entries); `cache/dependency_record.rs` (the dependency record, its one edge set, the one builder, deferral and the current-hash source, §7.6); `callee_edges.rs` (the one callee enumeration, shared with `redefine.rs`, §7.6.1); `session_v4/nice_worker.rs` (the `.meta`/`.o` and manifest writer); `session_v4/index_worker.rs` (index `.meta` writes); `process_form/cache_restore.rs` (restore). `cache_writer.rs` has no caller and deletes in S124 (§16.0) |
| `--link` + exe-bundle | `exe.rs` (`validate_main`, alias-`.o`, linker invoke); `link/{mod,gnu,apple}.rs`; `crates/cranelisp-exe-bundle/` |
| Platform DLL orchestration | `platform.rs` (+ `platform/tests.rs`) — `load_platform_dll`, `/platform-schema`, `ABI_VERSION` gate; `marshal.rs` (host↔DLL) |
| Auto-IO scheduling (compile-time) | `bind_chain_analysis.rs` (+ `bind_chain_analysis/{tests,identity_tests}.rs`) — §10.12 `bind!`-chain → `ParBind` / `LaunchContinue` transform (`bind-chain-analysis.md`) |
| Observability sinks | `observability.rs` (+ `observability/tests.rs`) scheduler/worker event log; `io_trace.rs`; `got_trace.rs`; `sched_dump.rs` — all env-var-gated ring buffers. |
| Embedded agent | `src/agent/` (fully `#[cfg(feature = "agent")]`; `agent.md`) |
| `Code` carrier + aliases | `code.rs` — `SessionSymbolTable`/`SessionModuleEntry` aliases; `Code` is re-exported from `cranelisp-backend` (Decision 41) |
| Pipeline helpers | `pipeline.rs` (`resolve_module_file`, shared worker/eval helpers) |
| File watcher | `watch.rs` |

Sprint 117 refines the REPL-eval row through
`s117-conformance-recovery.md`: `eval.rs` owns the prepared-turn terminal
decision; `worker.rs` retains the single staging/commit and codegen-enrollment
authorities; `repl/{commands,format,format_type}.rs` render canonical binding
identities. W3c uses one eval-owned `TurnDefinitions` receipt to retain every
emitted definition in order across macro checkpoints and dependency retries.
Ordinary definitions become displayable only after HM/codegen publication;
macros become displayable at their own successful checkpoints.
`EvalResult::Definitions` carries the complete published list, and the
formatter reads each binding's ordinary `ModuleEntry` classification. There is
no selected subject, macro-result type projection, parallel presentation map,
post-publication table scan, runtime execution, or cache field.

S121 replaces the candidate-table plan with source-ordered macro checkpoints.
Each direct or expansion-produced `defmacro` becomes visible only after its
parent, all active clauses and complete expansion-time dependency/generated-
realization closure have typechecked and codegen has succeeded. It then
publishes immediately through the ordinary one-module prepared transaction and
remains live if a later form fails. In a REPL turn, a failure of an earlier
form that is found after the walk withdraws it
([S130 band §11.3](s130-src-defects.md#113-withdrawing-a-checkpoint)). Ordinary forms on both sides accumulate
into one HM binding cluster and retain all-or-nothing publication.

A `ResolutionGap` retains only the uncommitted source/emitted continuation and
already-expanded ordinary prefix. It retries an uncommitted macro or resumes
after a committed one, so a generated macro is neither re-expanded nor treated
as a duplicate. `PreparedMacroTurn`, `TurnCheckWorld`, `TurnDelta`, candidate
invocation, reserved unpublished slots and cross-module rollback do not survive.
Macro readers snapshot parent metadata plus the selected clause pointer and
owner under one module guard; invocation holds the cloned owner after the guard
is released. A clause-set shrink derives exact surplus keys from the prior
parent metadata and retires only validated private same-parent `MacroClause`
rows through absent-key `ChangeAbi` decisions in that same checkpoint. Old
owners are retained before guard release and old slots remain frozen and
tombstoned; later growth mints fresh slots. Cache restore enforces a bijection
between parent metadata and active clause rows. See
`s117-conformance-recovery.md` §1.1.2/§2.1.

### 3.2 Gap-orchestration module cohesion

`process_form.rs` is the cluster spine (§6.2); its submodules divide by concern. Keep
`process_form/dependency.rs` whole even though it is the largest: the structural handlers
(`import`/`export`/`mod`), the single dependency seam (`drive_module_dep`, `block_dep`) and
the per-dependency prologue (`register_dep`) are one protocol. Splitting register, block
and drive across files makes the gap protocol harder to verify.

### 3.3 REPL command/display surface (`src/repl/`)

`src/AGENTS.md` §"Session/REPL module map" lists each file's members. The design rules:

- **`src/repl/mod.rs` is the bottom layer.** It holds slash dispatch, prompt/banner/editor,
  input classification and the shared toolbox: the resolution glue
  (`lookup_with_prelude_fallback*`, `resolve_symbol_arg`,
  `get_introspection`) and the referer-scan family (`body_references`, `sexp_references`,
  `source_tokens_reference`). Each family has exactly one home; a sibling copy is a
  divergent mirror (Principle 7).
- **Values and definitions render separately.** `src/repl/format.rs` renders values, eval
  echoes, symbol descriptions, source/s-expressions, name layout and the shared span
  primitives. `src/repl/format_type.rs` renders a named definition (type, trait, builtin type,
  special form, macro, overloaded function) and its related sections.
  `format_def_entry_doc` dispatches from the first to the second.
- **`src/repl/commands.rs` is the whole `handle_*` battery.** It stays one file: argument
  resolution and the eval helpers straddle any query-versus-action split, and readers find a
  command by its handler name.
- **`src/repl/search.rs` is the `/search` UI**, the interactive half of
  `src/session_v4/index_worker.rs` (`index-worker-isolation.md`).
- **Cohesion, not a line count, decides a split.** `mod repl` is private to the binary, so
  it has no public-API baseline; cross-file free functions are at most `pub(crate)`.

**Introspection lists every in-scope candidate, through one query.** A spelling in the
current scope may name several distinct canonical declarations (`spec/08-modules.md`
§8.6.4). `repl/spec/04-self-documentation.md` §4.1.11 requires bare lookup to print every
one — each by its own per-class rule (§4.1), under its canonical fully-qualified name, with
no ambiguity error or warning and no comparison of candidate types — and
`repl/spec/03-slash-commands.md` §3.8 requires `/sig` to print the same lines. Selection,
and the ambiguity rejection that goes with it, belongs to an input that *uses* the
spelling and stays on `spec/08-modules.md` §8.6.5 unchanged. The listing is a complete-set
enumeration, Principle 24's named carve-out, not a scan.

- **One candidate query, in the `src/repl/mod.rs` toolbox.** It builds the committed
  `ResolutionScope` the way `src/expander.rs::recognize_macro_head` does — shared
  construction, never a copy (Principle 7) — and returns
  `cranelisp_types::ResolutionScope::resolve_candidates` for bare and qualified names
  alike. It displaces the tier-first walk in `lookup_with_prelude_fallback_resolved_opt`,
  the qualified leg of `resolve_entry_arg`, and the raw table probe in
  `src/eval.rs::check_bare_symbol_introspection`. The root `""` special-form tier survives
  only as a **miss-only tail** — special forms are not module-scope candidates.
  `QualifiedModuleUnknown` and `PrivateInaccessible` keep today's behaviour, leaving the
  FQ-autoload retry and the mode-uniform §8.7.3 error untouched.
- **Silence at introspection is structural.** `resolve_candidates` is the whole-set
  primitive; only `resolve`/`resolve_macro_head` mint `ResolveError::Ambiguous`, so a
  surface that asks for the set cannot raise it. Terminal deduplication — one declaration
  reached by two paths prints one line — is the primitive's too, not int's.
- **Render from the canonical key; never re-resolve.** Each candidate displays from its
  `Resolved::canonical` by direct probe (`crates/cranelisp-types/AGENTS.md` §"Resolution
  primitive traps"). `src/repl/format.rs::format_definition_symbol_doc` re-deriving a
  displayed name from its bare spelling is the divergent mirror that made display show a
  tier winner (Principles 7, *Single source of truth*, and 24, *Resolve once*); removing
  that second resolver is also what lets a qualified re-exported spelling
  (`prelude/add-i64`) reach its defining terminal at the prompt as `/sig` already does —
  same path, no separate mechanism.
- **A lookup is not a defining turn.** The multi-candidate result carries several
  canonical `FQSymbol`s and answers `ty() = None` / `is_defining() = false` by
  construction. `EvalResult::Definitions` is a defining turn and is not reusable here.
- **Order is a function of the set, not of return order.** §3.8 binds `/sig` to bare lookup
  byte-for-byte, and the resolver returns current-module candidates before prelude ones,
  which is arrival-like. Sort by canonical `FQSymbol`.
- **`/info` and `/doc` report per candidate**, each keyed by its own canonical FQ —
  including `/info`'s definition-source and code-size reads, which are keyed by spelling
  today. `/doc`'s module-preamble fallback runs only on an empty set.
- **Set size decides a value-path member.** When a spelling has several candidates, a
  result-only-polymorphic nullary constructor among them is listed by its canonical
  §4.1.2 constructor line exactly as its concrete sibling is — the §1.5.1 value display
  is the sole-candidate disposition only — while a zero-argument macro among them still
  hands the turn to expansion (`repl/spec/04-self-documentation.md` §4.1.6).

Every crossing item is already published (`crates/cranelisp-types/public-api.txt`
`ResolutionScope::new`, `resolve_candidates`, `Resolved`); the change is binary-local and
carries no public-API delta.

**The dormant second describe path goes with it.** `CompilerSession::describe_symbol`
builds a symbol-description record off the tier-first helper and has no production caller.
It is a second description provenance, dormant only because nothing reaches it — and a
function whose name states the responsibility is what the next reader picks up, so it is
deleted together with the cross-reference collector chain and the description record that
exist only to feed it. What it reads over is retained and keeps its live callers: the
`; defn:`/`; impl:`/`; match:` sections are built independently in
`src/repl/format_type.rs`, and the symbol-category classifier and the brief listing record
serve `/list`, `/exports` and `list_user_definitions`.

**Residual: five readers keep the tier-first helper, and two of them display.**
`lookup_with_prelude_fallback` returns the current module's unique candidate *before* the
prelude hop and refuses only on a collision **within one table**, so for a spelling whose
candidates span tiers it answers the tier winner, and it answers `None` only for a
same-tier collision. Three readers ask membership and carry no identity: `/search`'s
`is_already_in_scope`, `symbol_is_bound` behind `/refs` and `/tests-for`, and the agent's
`symbol_is_mentionable`. Two render from its answer: `/search`'s `exact_in_scope_hit`
synthesizes the exact-in-scope row, naming one home, and `format_display_only_value_doc`
— the §1.5.1 nullary-constructor value display — reads the two-tier variant to choose the
type home it prints. The single-provenance rule above therefore holds of the §4.1.11
listing, `/sig`, `/info` and `/doc`, which render only from canonical keys; it does not
hold of those two. The residual's observable consequence is confined to a spelling whose
candidates span tiers: `/search` marks it already in scope and names the tier winner's
home rather than offering an import, and `/refs`, `/tests-for` and harvest read it as
bound rather than a typo. The triggered extension retires the three membership readers
onto a non-empty candidate set and the two display readers onto that set's canonical keys.
Discovery is unaffected either way; the importable index, its scan and the row set never
consult this query. The trigger is a wave that owns `/search` behaviour.

---

## 4. SharedState architecture (Decision 38)

The central structural decision. `SharedState` is the formal worker-shareable subset of the session — defined in `facades/int.md` §"SharedState" and reproduced here for design-intent visibility:

```text
SharedState (interior-mutable; workers hold Arc<SharedState>):
  symbol_tables : DashMap<ModuleFullPath, SymbolTable<Code, ()>>
  scheduler     : Arc<CompileScheduler>
  cache         : Arc<ObjectCache>
  kept_dlls     : DashMap<PathBuf, Arc<DllHandle>>
  introspection : Option<DashMap<FQSymbol, Introspection>>          // mode-conditional
  settings, project_root, lib_dirs, platform_dirs                   // read-only after construction

CompilerSession (initiator-thread-only):
  shared              : Arc<SharedState>
  watcher             : Option<WatcherChannel>
  current_repl_module : ModuleFullPath
  repl_input_active   : Arc<AtomicBool>           // shared with watcher event handler via Arc clone
  worker_pool         : WorkerPool                // joins on Drop
  warnings            : Vec<Warning>              // initiator-collected
```

### 4.1 Per-symbol mutability discipline

After Phase 0 (`register_module`), no code path holds a whole-module `&mut SymbolTable`. Per-symbol writes go through `SymbolTable::insert_or_update(&self, sym, entry)` and `SymbolTable::write_code(&self, sym, code)`, which acquire the inner DashMap's per-entry write lock briefly.

**The two `&mut SymbolTable` operations**:
1. **Structural records**: not written at registration (§6.1). Pass 0 writes them under the module's guard; a whole-file rebuild starts them empty ([§6.10](#610-the-import-generation)).
2. **REPL append**: `append_defn_order(&mut self, sym)` per eval that introduces a new defn. Brief initiator-thread `&mut` hold (microseconds).

Everything else — `insert_or_update`, `write_code`, `install_import_bindings`, `get`, `get_type`, `defined_symbols`, `public_symbols`, `all_symbols`, `allocate_got_slot`, `defn_order` (read) — is `&self`, no RefMut needed.

**Operational consequence**:
- Cross-module read contention disappears. Worker reading m1 via `shared.symbol_tables.get(&m1)` no longer blocks behind another worker's per-form RefMut on m1.
- Per-symbol gap mechanism becomes mechanically sound — `Gap(SymbolTypechecked)` / `wait_for_typecheck_symbol` / `notify_symbol_typechecked` round-trip works without livelock.
- Decision 30's "single worker per module during typecheck" reframes from a *lock-safety requirement* into a *scheduler ordering choice* — the lock layer no longer requires it; the scheduler keeps it as form-sequencing discipline.

### 4.2 No merge step

Workers do not "merge back" into the session. They mutate `shared.*` through interior mutability under per-cell locks, and other workers see the mutation as soon as the lock releases. Warnings are the one exception: `Warning` values route back to the initiator via the work-completion notification, where they are appended to `Sess.warnings`. Initiator-collected, never cross-thread for storage.

Per Decision 41, even the `Code` write happens worker-side: backend's `compile_to_module` calls `SymbolTable::write_code(&self, sym, Code::Jit { jit, ptr })` directly on the worker's `&shared.symbol_tables[scope]`. There is no longer a session-side post-loop that ferries a backend-returned tuple back into the symbol table — the int-side machinery at `worker.rs:2860–3018` collapses into the per-symbol call-site loop:

```rust
for sym in defined_symbols(&shared.symbol_tables[scope]) {
    let jit = Jit::new_with_symbols(&extra)?;
    compile_to_module(scope, &[sym], &shared.symbol_tables, shared.introspection.as_ref(), jit.jit_module())?;
}
```

### 4.3 Introspection placement (Decision 38, mode-conditional)

`shared.introspection: Option<DashMap<FQSymbol, Introspection>>`. The outer `Option`:
- `Some(map)` iff `RunMode::Repl`.
- `None` in production batch (`--run`, `--link`).

**The mode discriminator is the explicit `RunMode` carrier on `SharedState`.** `RunMode::populates_introspection()` decides the `Option` once, at session construction (`src/session_v4/lifecycle.rs`), and that is the store's only constructor; `CRANELISP_CODEGEN_TRACE` does not enable the store ([D1 §4](../arch/d1-introspection-repl-only.md)). The population and capture sites then ask whether the store is present (`shared.introspection.is_some()`, or the writer's `Option` argument). That answer is equivalent to the `RunMode` test because the one constructor reads `run_mode`; a second constructor would break the equivalence. Production batch pays zero per-symbol metadata cost.

**`Introspection` shape** (`src/session_v4/types.rs`):
- `source: Option<String>` — per-defn source snippet (Decision 39); replaces module-global source store.
- `sexp: Option<Sexp>` — post-expansion s-expression.
- **`pieces`, the compiled pieces** (`code_facts::Pieces`, a map ordered by target) — one `cranelisp_backend::FunctionArtifacts` per `CallableTarget` the owner compiled to, held exactly as `compile_to_module` returned it ([row PF-1](../arch/interfaces.md#per-function-compile-artifacts-row-pf-1)): that function's CLIF, its own code size and its JIT address. An ordinary function has one piece, keyed by its binding; an overloaded declaration has one per arm; a macro has one per clause. The map's order is the one order every reader composes them in. The field is written only by the one writer (§4.3.1) and read only through the one read (§4.3.2); no record carries a whole compile's CLIF or a summed size.
- The authored-form fields (position, origin, macros used, entry keys) that persistence reads ([session persistence §2.4](session-persistence.md#24-authored-form-records)).

The binary stores the backend's type unchanged rather than unwrapping it: the
artifact carries the address-and-size pairing `produce_disasm` checks, and
only the backend can construct one, so every artifact in the store came from a
real finalised function
([compile-to-module §8](../backend/compile-to-module.md#8-returned-artefacts)).

> **No `disasm` field.** Native disassembly is NOT stored — it is
> **re-derived on demand** (Decision 41). It is the most expensive metadata
> (a full capstone pass over the machine code) and only a human typing
> `/disasm` needs it. `/disasm` passes the owner's recorded artifact to
> `cranelisp_backend::produce_disasm(fq, &artifact, symbol_tables)`, which
> reads the code only while `fq`'s live GOT slot holds that artifact's address
> and otherwise refuses
> ([compile-to-module §11.1](../backend/compile-to-module.md#111-the-slot-check)).
> Cheap, often-read metadata is captured at codegen; disassembly is derived
> at read time.

**Population sites** (each runs only when the store is present):
- Publication installs the authored-form records that form processing staged for the generation's ordinary definitions, only after that generation publishes; the macro checkpoint writer records macros ([session persistence §2.4.1](session-persistence.md#241-who-writes-a-record)).
- Backing-file rehydration fills absent authored-form records for entries installed from the object cache, on first read ([session persistence §2.4.2](session-persistence.md#242-backing-file-rehydration)).
- The compiled pieces: the one code-facts writer (§4.3.1), called by publication and by the drain's trace recompile. Disassembly is not among them.

**Read sites**: the slash-command accessors on `CompilerSession` (`symbol_source`, `symbol_sexp`, `symbol_clif`); `/info`, `/clif` and `/disasm` through the one owner-code read (§4.3.2); `Sess::regenerate_backing_file` for source emission.

Cited principles: P1 (Decoupling), P6 (Complexity has a budget — production carries no overhead), P7 (Single source of truth — one place per-symbol metadata lives), P11 (Single pipeline — one mode discriminator at the integration layer).

#### 4.3.1 The one code-facts writer

[REPL §3.1](../../repl/spec/03-slash-commands.md#31-command-inventory) and
§3.6 require `/clif`, `/disasm` and `/info` to describe the code a name
currently runs. Two paths install freshly compiled code in a session:
publication (`src/worker.rs`, step 3 of
`publish_prepared_generation_with`) and the drain's trace recompile
(`src/trace_recompile.rs::recompile`). A cache hit installs linker code and
compiles nothing (§4.3.2). One crate-private writer,
`code_facts::record_installed_code` (`src/code_facts.rs`), records the
pieces for both JIT paths, and no other site writes them. Built in S126
Phase 5, uncommitted.

- **Input.** The store (`None` in batch modes, when the writer returns at
  once), the body movements the install committed, and the compile's
  per-target artifacts. A movement (`BodyMovement`) names the target it
  displaced, if any, and the target it installed, if any.
- **Rule.** First remove the piece of every target any movement displaced
  or installed, then insert each installed target's artifact under its
  owner. All removals finish before any insertion, because a target
  identity is reused across generations, so one movement may install what
  another displaces. An installed target with no artifact is left with no
  piece, which the reader refuses rather than shows.
- **Publication** (`worker::record_publication`, step 4 of
  `publish_prepared_generation_with`) passes the movement each per-body
  `PublishedSlotWords` carries, mapped in step 3 from its
  `PublicationRecord`'s prior and published target. Every compiled
  target is some movement's published target, because
  `publish_compiled_staged` refuses an owner map that differs from the staged
  body set. A movement that displaces a body and installs none removes that
  body's piece and adds nothing.
- **The drain** (`trace_recompile::recompile`, after `install` and
  retention) passes one in-place movement per installed target, displacing
  and installing the same target. Owed targets refused at install, and those
  after them, keep their old code and therefore their old pieces
  ([binary clean §6.2](s125-binary-clean.md#62-1087-the-owed-trace-recompile)).
- **Record identity.** A piece is filed under its target's owner, the
  `FQSymbol` the target names, not a symbol re-keyed under the batch module.
  Every batch target lives in the batch module's table (`CoveredBatch::derive`
  reads each origin there), so the two agree today; keying by the owner keeps
  the record correct without that coincidence
  ([Principle 24](../arch/principles/24-resolve-once.md)).
- **Capture.** Both paths ask the backend for CLIF exactly when the session
  populates introspection. The discriminator as built is the store's
  presence, `shared.introspection.is_some()`, which is equivalent to the
  `RunMode` test (§4.3). The drain's `compile_from_view` returns the
  compile's per-target artifacts to the writer. Batch modes record nothing
  and pay nothing.
- **When.** After the module's write guard is released, from settled state
  ([Principle 26](../arch/principles/26-record-from-settled-state.md)).
  A refused publication, a failed compile, a `Pending` drain and a stale
  generation install nothing and record nothing.
- **Test-only path.** `worker::inline_jit_codegen_for_names` has no
  production caller. Its step 7 calls the writer, with one in-place movement
  per installed target, and keeps no write of its own.

#### 4.3.2 Reading an owner's code

One read, `code_facts::read_owner_code` (`src/code_facts.rs`, built in S126
Phase 5, uncommitted), serves all three commands and the session's
`symbol_clif` accessor. The handler resolves the written name once
(`introspection_key`); the read takes the owner's live bodies from its
module's table, drops the table guard, and pairs each body with its
recorded piece. A piece is **current** when its JIT address equals the word
its target's live GOT slot holds. The read answers one of four ways
(`OwnerCode`):

| Answer | When | `/clif` | `/info` size line | `/disasm` |
|---|---|---|---|---|
| Current | Every live body has a current piece | Each piece's CLIF, in target order: one `function` per body | `N bytes`, the sum of the owner's own pieces' sizes | With exactly one body, `produce_disasm` given that piece. With several, a refusal naming the count and pointing to `/clif` |
| Restored | A live body's code owner is `Code::Linker` | Refusal naming the object cache as the cause | `? bytes (restored from the object cache)` | The same refusal as `/clif` |
| No code | The owner has no live concrete body, such as a template, a type or a primitive | The no-CLIF refusal | No size line | The no-disassembly refusal |
| Not recorded | Any other case: a body without a piece, or with one that is not current | The no-CLIF refusal | `? bytes` | The no-disassembly refusal |

The refusal wording is `dev`'s; each line lets the user tell the answers
apart where the table distinguishes them. A template, which has no compiled
body of its own, therefore shows no size line, the same as a macro, a type
or a trait, for which `/info` asks for no size at all.

- **Owner to pieces.** The record is keyed by the owner, while a piece is
  keyed by its target. The owner's live bodies decide which pieces count, so
  a piece left by an earlier generation is never shown. `/clif` of an
  overloaded name shows every arm, and of a macro every clause, because the
  name runs all of them; each arm's CLIF is its own text, with nothing from
  another member of the compile. The size of an overloaded name is its arms'
  total, which the caller computes from its own pieces, as
  [compile-to-module §8](../backend/compile-to-module.md#8-returned-artefacts)
  intends.
- **`/disasm` of several bodies.** `produce_disasm` resolves only the owner's
  own callable slot, so it refuses an arm or a clause
  ([compile-to-module §11.1](../backend/compile-to-module.md#111-the-slot-check)).
  The binary refuses before calling it rather than choosing one body to show.
  Potential extension: disassembling each arm needs a backend entry keyed by
  `CallableTarget`, an `arch` row. Trigger: a ruling that `/disasm` of an
  overloaded name shows its arms.
- **Code restored from the object cache.** A cache hit maps an object and
  publishes the linker's addresses; no compile runs, so no artifact exists
  and no CLIF was ever rendered. The binary records nothing for it, and the
  read classifies it from the live table, which is the one home of which code
  is installed (§5.4 allows consulting `Code` for presence). The three
  commands therefore refuse, naming the cause, instead of showing a compile
  the name does not run. `/mod M` recompiles a cache-installed module from
  source ([session persistence §2.4.5](session-persistence.md#245-editing-a-cache-installed-module)),
  and that publication records its pieces, so every command answers for M
  afterwards.
  - *Rejected: recompile on demand for introspection.* It would show a
    compile that is not installed, contrary to REPL §3.1, and would run
    codegen outside both install paths.
  - *Potential extension:* sizes and addresses for restored functions read
    from the cached object's symbols. That is a backend change through
    `arch`. Trigger: a ruling that `/info` or `/disasm` must answer for
    restored code without `/mod`. CLIF would still be absent.
- **Why the read checks currency.** The writer keeps the record current on
  both install paths, but that is a property of two call sites. The read
  check makes a stale piece, from any install path that forgets the writer, a
  refusal rather than wrong output; for `/disasm` the backend's own slot
  check already makes it one. It costs one slot load per body, and only on a
  command. Detection proof: module row 4 (§4.3.3).
- **Residual, asserted with a falsifier.** Between an install and its
  record, the record is stale. Every reader of the store and every drain runs
  on the evaluation thread, so no reader observes the window
  ([binary clean §6.2](s125-binary-clean.md#62-1087-the-owed-trace-recompile)).
  If one did, the currency check would refuse rather than show the displaced
  compile. *Falsifier:* a reader of the store off the evaluation thread.
- **Address reuse** ([compile-to-module §11.2](../backend/compile-to-module.md#112-why-the-read-is-sound)).
  A stale piece could pass the address comparison only if its code were freed
  and the same target's new code placed at the same address. The session
  retention pool keeps every displaced owner mapped for the session's life,
  which the drain's generation token already relies on, so no address is
  reused while the record can name it. *Falsifier:* a displacement through
  one of the two paths that do not pool
  ([session transaction §6.1](session-transaction.md#61-the-pool)).

#### 4.3.3 Evidence

`dev`(`src/`) wrote these module rows red first, with the change that
consumes row PF-1, and reports them green. Rows 1 to 3 are in
`src/worker/tests.rs`; row 4 is in `src/code_facts/tests.rs`, beside the
owner-code read. The binary cannot construct a `FunctionArtifacts`, so
each row compares artifacts from real compiles and uses the live slot word
as its discriminator.

| Row | Setup, action and observation | Red before the change |
|---|---|---|
| `a_publication_records_each_target_its_own_artifact` (row 1) | A REPL-mode session publishes one module holding `aa` (`add-i64`) and `bb` (`mul-i64`) in one batch. Each owner's record holds exactly one piece, keyed by its binding; its CLIF holds exactly one `function` header, naming that owner; its address equals its slot word; the two sizes differ, and each equals the size the same body records when published alone. | The aggregate: both records hold both functions and the sum |
| `a_republication_moves_an_owners_pieces` (row 2) | One batch publishes a two-arm overload `f`, a concrete `t` and a concrete `k`. A republication restates `f`'s two arms in place, republishes `t` as a template (`(defn t [x] x)`) and omits `k`. Each of `f`'s arms then holds exactly one piece, with a new address, and current. `t`'s record holds no piece: its concrete body was displaced and nothing installed. Negative leg: `k` keeps its piece unchanged and current. The REPL refuses any change to an overload's arm list (two arms to one is not in `ChangeAbi`, three to two not in `PreserveAbi`; the commit gate's
[slot policy](session-transaction.md#71-the-commit-gate-is-the-single-slot-policy-authority)), so displace-without-install is covered by the template, not by dropping an arm. | A displaced body's piece is never removed |
| `a_drain_records_the_code_it_installed` (row 3) | Replaces the sentinel form of the [binary clean §6.2](s125-binary-clean.md#62-1087-the-owed-trace-recompile) row. A REPL-mode session publishes `TWO_TRACE_TARGETS` from a flagged batch; each target's piece is kept. `REFUSE_RECOMPILED_OWNER` refuses the second target, and the drain fails. The first target's piece now differs from the kept one, is current, and has exactly one `function` header. The second's equals the kept piece and is still current against its restored word. With the hook cleared, a second drain makes the second target's piece new and current too. | The drain records nothing: the first piece is no longer current |
| `a_stale_piece_is_refused_by_every_command` (row 4) | Publish `aa`; keep its piece. Republish `aa` through a path that does not call the writer (a test-local install), so the record still holds the old piece. `/clif`, `/info`'s size and `/disasm` each give the not-recorded answer. Negative leg: after the writer records the new install, all three answer, and `/disasm`'s output has one `ret`. A restored leg: an owner whose live body is a `Code::Linker` owner gives the restored answer for all three. | The handlers show the stale record |

Row 4 is the currency check's detection proof. `dev` ran it with the
comparison removed, saw the stale leg fail because the old CLIF was shown,
and restored the comparison.

**Acceptance.** Condition 45
([S126 evidence delta §27.10](../../tests/plan/s126-evidence-delta.md#2710-addendum-introspection-of-a-multi-function-compile-and-qualified-disasm-2026-12-03)):
`tests/repl_introspection.rs::s126_intro_per_fn_neg_no_batch_aggregate`
turns green, and its control
`s126_intro_per_fn_single_function_control` stays green. Condition 43
(C-CLIF-CURRENT) is fixed through the drain's call to the one writer (row
3). `dev` reports both conditions green in the full suite; `review` of the
change-set is pending. Condition 44 (`/disasm` stopping at inline data) is
backend's and unaffected.

---

## 5. Code enum + lifecycle (Decisions 31, 35, 41)

### 5.1 Placement and instantiation

- `cranelisp-types` keeps `SymbolTable<C: CodeStore, L: LinkerStore>` generic
  over empty marker traits, so the shared crate never names Cranelift
  (Principle 3).
- `Code` lives in `cranelisp-backend` beside `Jit` and `cache::Linker`, the
  types its variants own. `src/code.rs` re-exports it and pins the session
  instantiation `SessionSymbolTable = SymbolTable<Code, ()>`; int is the only
  context that names a concrete `C`.
- `L = ()`: every cache-hit entry already retains its `Linker` through
  `Code::Linker`, so no per-table linker store exists.

### 5.2 Variants

- **`Code::Jit(Arc<Jit>)`** — fresh-build code. One `Jit` serves one compile
  batch ([persistent-workers §4.5](persistent-workers.md#45-per-batch-jit-not-per-worker-decision-31));
  int wraps it in an `Arc` after `compile_to_module` returns and attaches one
  clone to every entry the batch compiled.
- **`Code::Linker(Arc<Linker>)`** — cache-hit code mapped from one `.o`; every
  entry restored from that object shares the clone.

`Code` carries lifetime only. Callable addresses live in the module's GOT,
which is their single source of truth.

One enum keeps mixed lineage ordinary: a module restored from cache and then
extended at the REPL holds both variants, and no table-level "cache mode"
exists. Do not split the carrier into a second per-entry field, a `dyn`
store or a per-backing session; each reintroduces two retention disciplines
for one fact.

### 5.3 Lifetime and reclaim

- `Jit`'s `Drop` calls `JITModule::free_memory()` once, so pages unmap only
  when the last `Arc<Jit>` clone drops. `Code::Linker` behaves the same for a
  mapped object.
- The table entries are the retention roots. There is no session-side JIT or
  linker pool; `kept_dlls` remains because platform DLLs are session-scoped
  and hold their own GOT slab.
- A displaced body is not freed at replacement. Every retaining publication
  path moves the displaced owner into the session retention pool, because a
  detached strand or heap closure may still execute it
  (`session-transaction.md` §6). The two non-pooling paths that section names
  are its falsifier.
- The eval wrapper `__expr` is an ordinary entry of its turn's batch. Its owner
  keeps the pages mapped through execution and through the result's release
  (`result-owner.md`); its replacement follows the same displacement rule.
- A persistent per-worker JIT (withdrawn Decision 28) must not return: it
  coalesces every batch a worker ran and defeats reclaim.
- No current test observes per-JIT reclaim.

### 5.4 Access discipline

- Read a callable address from the GOT slot, never from `Code`.
- Consult `Code` only for compiled-code presence (introspection and codegen
  target selection) or to pair a retention root with an address that must
  outlive a call, as the result owner does (§7.4).
- `Code: Send + Sync` is `unsafe`-implemented in backend: after finalisation
  the carrier is only cloned and dropped.

---

## 6. Pipeline orchestration

### 6.1 `register_module` Phase 0 (Decision 38)

Registration parses the source and queues the module with its forms on the work packet
(`scheduler.register_module`). It writes no structural record. The cluster's Pass 0 records
`import`, `export`, `mod` and `platform` forms and discovers dependencies through
`drive_module_dep` (§6.2); [§6.10](#610-the-import-generation) governs the import record.

**Queue-priority rule (`delays_other`)** — `scheduler.register_module(module, delays_other)` routes the module into the prioritised `TypecheckFirst` queue when `true` and `TypecheckNext` when `false`. The flag answers one question: *is some other module's progress waiting on this one?*

- **Every dep-registration site passes `true`** — the `process_form/dependency.rs` handlers and drive seam (both cluster wrappers, §6.2) and the cache-restore transitive-import registration. A dep is registered precisely because something is blocked on it, and even where the immediate registrant has already finished (cache-restore's fire-and-forget recursion), any other module importing that dep will block on it.
- **`false` is for entry-module registration by the thread that is itself the whole-world waiter** — `register_module_with_source`, `reload_module`'s watcher-seed fallback, and `recover_startup_failure`'s re-drive. Nothing else is queued behind them.

A `false` at a dep site is a silent divergence: the dep lands in the unprioritised queue behind unrelated work while a blocked caller waits. (S59/S60 lineage; the rule is the one durable residue of the dual-path persistence collapse.)

#### 6.1.1 A missing entry source file

Status: **implemented 2026-09-30** (K1, ACT-1004, since closed by `qa`)
in `register_entry_module`; review found no blocking or required finding, and
QA judged the evidence adequate
([K1 adequacy](../../tests/plan/s122-evidence-delta.md#k1--bounded-adequacy-2026-09-30)).
Private to `src/`: no public item, signature, carrier, schema or ABI change.

**Rule** ([CLI §0.5.5](../../repl/spec/00-cli-invocation.md#055-error-handling-r4-s52)
rule 2). Entry registration resolves the entry's source file (project root,
then lib directories), so it is the one place that knows the file is absent.
When the resolver finds no file:

- **REPL:** register an empty module, as today. This is the empty-start
  workflow, and startup recovery, the watcher and regeneration are unchanged.
- **Every other run mode** (`--run`, `--link`, `--test`): refuse before
  anything is registered, with a located module error naming the resolver's
  own project-root candidate, `{project_root}/{entry}.cl` for an undotted
  entry. This is the refusal `--test` reported before K1, moved rather than
  copied, so `--test`'s text and outcome do not change.
  - For a dotted entry the candidate maps dots to directories (`core.str`
    names `{project_root}/core/str.cl`), the module-to-file mapping that
    [CLI §0.5.6](../../repl/spec/00-cli-invocation.md#056-dotted-module-paths-tested)
    rules for every invocation mode. The candidate is
    `pipeline::project_root_candidate`, so the refusal names the file the
    resolver probed. The binary reaches the same helper through the
    `cranelisp::project_root_candidate` re-export (S123 W4, packet P16) for
    the error formatter's fallback file and the CLI's third-case file check
    ([REPL lifecycle §6](repl-lifecycle.md#6-project-root-resolution)).

**Why this reaches every batch outcome.** The batch arms of `main.rs`'s `run`
already propagate the registration result (`startup?`) before any wait,
`trampoline`, `run_tests` or `link_by_name`. The existing error path prints it
to stderr and exits 1. So no module compiles, `main` is never validated, no
report is written and no executable is produced. `main.rs` does not change.

**Why at registration and not at each batch caller.**

- One decision point serves all three batch modes, with the mode as a
  parameter where the fact is decided (Principle 11). The session's run mode
  is the existing REPL-versus-batch signal, and REPL-versus-batch is the
  distinction §0.5.5 draws.
- It reads the resolver's own answer (Principle 07). A caller-side check must
  re-derive absence, either from the recorded file path (as `run_tests` does
  now) or by probing the file again. A project-root probe would also refuse an
  entry that the resolver finds in a lib directory.
- A batch session has no use for an empty entry registered without a source
  file. Removing that state removes the `no 'main' function` misdiagnosis at
  its origin, rather than intercepting it in each mode. `run_tests` carries no
  check of its own (Principle 06), and batch callers must not add one
  ([test runner §11](test-runner.md#11-rejected-alternatives-and-potential-extensions)).

**Unchanged.**

- An entry file that exists but is empty compiles as an empty module in every
  mode. §0.5.5 is about absence, not emptiness.
- `/run-tests` and `/run-all-tests` never passed through the check.
- `register_module` stays public with the same signature. In a batch session
  it now returns an error for a missing entry, as §0.5.5 requires. The
  `run_tests` rustdoc drops the missing-entry case from its error list. Both
  are inside the root crate, which has no generated API baseline, so there is
  no baseline effect and no inter-crate gate.

An entry file that exists but cannot be read is governed by §0.5.5 rule 4,
designed below
([ACT-1019](../../tests/plan/s122-evidence-delta.md#act-1019--unreadable-entry-file-closed),
closed).

**Unreadable entry (ACT-1019).** Implemented 2026-10-01 under
[CLI §0.5.5](../../repl/spec/00-cli-invocation.md#055-error-handling-r4-s52)
rule 4.

- **Rule.** Entry registration reads a resolved entry file once. A read
  failure, including invalid UTF-8 and a permission error, is a located
  module error naming the file, in every mode. It is never an empty source.
  - **Batch** (`--run`, `--link`, `--test`): the error propagates from
    `startup?`, is printed to stderr and exits 1, as a missing entry does.
  - **REPL:** the entry fails before registration, so startup recovery makes
    it stand failed with that error
    ([REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock), Startup,
    step 1). The session is locked, the startup report names the file, and
    the chokepoint keeps it as saved. A save that the watcher can read and
    compile releases it.
- **Why at registration.** It is the same seam and the same reason as the
  missing-entry rule above: one decision point, reading the resolver's own
  file. A whole-file rebuild and a dependency load fail on a read error.
  The watcher's change test also swallowed one, treating any read error as
  a deleted file, so a save that made a loaded file unreadable went
  unreported and the next definition overwrote it (review R3). Its rule is
  [REPL lifecycle §1.2](repl-lifecycle.md#12-poll-and-reload), Content
  hash.
- **Module evidence** (`lifecycle::entry_registration_tests`): a non-UTF-8
  entry under `RunMode::Run` and under `RunMode::Repl` returns a located
  error naming the file, and the scheduler has no registration for it;
  control: a readable entry registers. In `persistence_tests`, startup
  recovery over a non-UTF-8 entry leaves it standing failed, and its bytes
  are unchanged after a refused definition. The first readable compiling
  save releases it (review R1; the watcher row of
  [REPL lifecycle §1.3.2](repl-lifecycle.md#132-module-evidence-dev)).

**Module evidence** (`lifecycle::entry_registration_tests`):

- `run_mode_refuses_a_missing_entry_before_registration`: the error names
  `{root}/user.cl` and carries that file in its location, and the scheduler
  has no registration for the entry, so the refusal came before registration.
- `link_mode_refuses_a_missing_entry_before_registration`: the same under
  `RunMode::Link`. This twin catches a mode test written as "is `Run`" instead
  of "is not REPL".
- `repl_mode_registers_a_missing_entry_as_empty`: the empty-start control.
- `run_mode_registers_an_existing_empty_entry`: absence, not emptiness,
  decides.
- `run_mode_registers_an_entry_found_only_in_a_lib_directory`: catches a
  project-root probe standing in for the resolver.
- The test-runner session test
  `run_tests_reports_an_existing_entry_without_tests_as_an_empty_run` keeps
  the existing-entry leg: `No tests found`, exit 0. Its former missing leg is
  the first row above.

**End to end** (`tests/cli_missing_entry.rs`).
`run_missing_entry_file_is_named_on_stderr` and
`link_missing_entry_file_is_named_on_stderr` assert exit 1 with the missing
file named on stderr; both were RED before K1. The controls are
`test_mode_missing_entry_file_is_named_on_stderr`,
`repl_missing_entry_starts_an_empty_module` and
`tests/test_runner.rs::test_mode_neg_missing_entry_file_errors_without_report`.

No cell asserts the absence of `no 'main'` text, or of an executable under
`--link`. QA judged both held by construction and allocated no cell
([K1 adequacy](../../tests/plan/s122-evidence-delta.md#k1--bounded-adequacy-2026-09-30)):

- the refusal precedes registration (the first two module rows);
- `startup?` precedes `trampoline` and `link_by_name`;
- an ignored error would print nothing, which fails the positive cells.

**Grade:** measured, by the module rows and the two end-to-end cells.

#### 6.1.2 The entry is settled before the eval thread owns it

Status: **designed 2026-11-15 (S123 W1); revised the same day to a
structural form after `qa`'s grade ruling (M-2,
[S123 evidence delta](../../tests/plan/s123-evidence-delta.md)); built by
`dev`(src) in S123 W1 and checked against source by `design` (int) on
2026-11-15, with independent review and the suite run still to come.** The residual that `dev` found beside the
refused-requeue intake was routed here by `qa`. Private to `src/`: no public item, carrier, schema
or ABI change.

**Rule.** Every path that hands the entry to the eval thread waits until the
entry stands in a terminal pool. These paths are a successful registration, startup
recovery's wait on a registered entry, and the empty restart. A terminal
pool is `TypecheckDone`, `Complete` or `Failed`. This is what
Invariant SW (`src/AGENTS.md`; [§6.5](#65-entry-module-and-the-implicit-prelude))
assumes: no pool worker is mid-pass on the entry, and nothing can claim it.

**Why it does not hold today.** A worker publishes in-memory completion and
`TypecheckDone` as two scheduler calls, each under its own acquisition of the
scheduler lock (`src/worker.rs`, `notify_processed_ready`). Between them the
module has in-memory completion and is still `TypecheckWorking`. So
`register_module_with_source`'s whole-world in-memory wait
(`src/session_v4/lifecycle.rs`) can return while a non-empty entry is
mid-pass, and so can startup recovery's wait for the entry's in-memory
outcome. Only `rebuild_empty` also waits for the pass to settle. In
that window a requeue of the entry is refused and silently lost,
which is the refused-requeue symptom and the S82 reload race. `qa` pinned the
scheduler cause in
`scheduler::tests::inmem_wait_returns_before_the_terminal_pool_so_a_requeue_waits_for_settling`.
The fix makes that state impossible to build, so the fix removed the test
(see the evidence condition below). Its replacement is
`source_pass_ready_leaves_a_terminal_pool_so_a_requeue_is_accepted`. No
product harm has been observed.

**Shape: one scheduler transition publishes both facts.** The gap is removed
in the scheduler, where it is made, rather than fenced at each session site
that might observe it (Principle 18, enforce invariants structurally).

1. A new scheduler method, `notify_source_pass_ready(module, names)`,
   replaces the pair in `worker::notify_processed_ready`. Under one
   acquisition of the lock it releases the pass's JIT reservations, sets
   in-memory completion, moves the pool to `TypecheckDone` and sweeps the
   typecheck waiters, in the order the pair runs them today. After releasing
   the lock it wakes `completion` and both worker condition variables once.
2. `notify_inmem_codegen_complete` loses its `no_remaining` argument. It
   releases one reservation and never sets in-memory completion. Two
   production paths remain:
   - the macro checkpoint (`src/process_form/macro_clause.rs`), which
     passed `false` before the change;
   - `worker::notify_processed_codegen`, which the eval thread reaches
     through `compile_and_publish_processed`. It does so from the REPL turn
     in `src/eval.rs` and the redefinition turn in `src/redefine.rs`.
     Before the change it set in-memory completion on the turn's last name,
     or on a `__empty_module` sentinel for an empty turn. Neither happens
     now, and the sentinel is gone.

   The eval-thread turns lose nothing. The rule above hands the eval thread
   only a settled module, so the flag is already set. The eval thread's own
   waits are on dependencies, which a worker pass completes
   (`register_dep_for_eval`). Nothing waits for an eval turn to set it.
   These turns were also a second way to break the invariant: a turn that
   overlapped a requeue could set the requeued module's flag while the
   module was mid-pass.
3. `ModuleState::inmem_done` loses `pub`. Only the scheduler and its child
   test module read it.

The result is an invariant: **in-memory completion implies a terminal
pool.** After the change, three places set the field, and each leaves the
module in `TypecheckDone`:

- the fused transition, which sets `TypecheckDone` in the same critical
  section;
- a completed cached-object load (`notify_inmem_codegen_batch_complete`),
  whose module was registered in `TypecheckDone`;
- the `new_cached_no_object` constructor, which builds the module in
  `TypecheckDone`.

A requeue rebuilds the module's state with in-memory completion false. From
`TypecheckDone` a module moves only to `Complete` or `Failed`. Every wait
that returns on in-memory completion therefore returns on a terminal pool:
the whole-world waits, the per-module wait and the non-blocking check.

**The hand-off sites do not change.** Registration's whole-world wait still
decides the outcome and stays the batch modes' failure report. Recovery's
wait for the entry's outcome now returns on a settled pool, so
`entry_compiled` is decided on one
([REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock), Startup). The
empty restart keeps its two waits; the second is now satisfied on arrival.
The reload paths keep `wait_module_typecheck_settled`, which also waits out
`TypecheckBlocked`. Every run mode reaches the same scheduler transition, so
`--run`, `--link`, `--test` and the REPL do not diverge (Principle 11, single
pipeline).

**Why this is safe.** The fused transition runs the pair's existing steps
with no point between them at which another thread can take the lock.
Today's code already runs that way whenever no thread takes the lock between
the two calls, so the change adds no behaviour. It removes only the
interleavings in which the gap is visible. Dependents still see in-memory
completion before `TypecheckDone`, the order `notify_processed_ready` exists
to keep.

**Cost.** In the scheduler: one method, mostly moved from the two it fuses,
plus the argument removal and the field's visibility. In the worker: the
helper makes one call instead of N+1. Test fixtures in the scheduler, worker
and session test modules that call `notify_inmem_codegen_complete(…, true)`
to simulate a finished pass move to the fused call. `qa`'s pinning test stops
compiling, because the state it builds can no longer be constructed; the
scheduler row below replaces it. At run time a pass takes one lock
acquisition and one wake instead of N+1.

**Rejected.**

- *A settle step at each hand-off site.* The first form of this section
  defined one scheduler wait, the module's own outcome followed by
  `wait_module_typecheck_settled`, and called it at the three sites. It is
  correct at those sites, but the bare in-memory wait stays reachable from
  every other session caller: the batch drivers in `main.rs`, the test
  fixtures and any future hand-off. That form is measured at three sites
  and only asserted elsewhere (`qa`, M-2).
- *Settling inside registration on both outcomes.* On a batch failure it
  waits for an entry the exit no longer needs. A wait for a queued entry
  behind a failed dependency also risks a stall on a path that today exits
  at once.

**Evidence condition for `dev`.** Write the tests first. The fix and its tests
land in one change-set.

- **Scheduler unit row (replaces `qa`'s pinning test).** Without workers,
  register a module, claim it into `TypecheckWorking`, and call the fused
  transition. The whole-world wait returns `Ok`, the pool is
  `TypecheckDone`, and a requeue is accepted. Negative legs: a claimed module
  without the transition fails the non-blocking in-memory check and refuses
  a requeue (`wait_inmem_complete_does_not_pass_on_claimed_but_unfinished_module`
  covers the first half); `notify_inmem_codegen_complete` on a
  `TypecheckWorking` module leaves it incomplete.
- **Unconstructability observation.** With the change in place, the old
  pinning test does not compile: no scheduler call sets in-memory completion
  on a `TypecheckWorking` module. `dev` records that compile failure as the
  detection evidence, then deletes the test in the same change-set.
- **Session seam row (`lifecycle::entry_registration_tests`).** After
  `register_module` returns `Ok` for a non-empty entry, the entry's pool is
  terminal and an immediate `requeue_for_typecheck` of the entry is
  accepted. This is a reachability check that registration passes through
  the transition; it is not the guarantee.
- **Recovery row (`persistence_tests`).** Start with a failing dependency and an entry
  that compiles. After `recover_startup_failure`, the entry is terminal and
  standing as compiled.
- No e2e cell. The window is not observable end to end, and the existing
  reload and REPL suites are the regression net.

**Grade:** **structural** at every session hand-off, present and future.
Session code cannot observe in-memory completion on a non-terminal pool: no
scheduler call publishes one without the other, and module state is
reachable only under the scheduler's private lock. This meets `qa`'s
condition, because no session code can reach a bare in-memory wait: every
in-memory wait is now a settled wait. **Residual, inside the scheduler:** a
future scheduler edit that sets in-memory completion outside the three
writers above. It is asserted with a falsifier: an `inmem_done = true` or
`inmem_done: true` in `src/scheduler.rs` other than those three, or a
requeue of the entry refused after a wait on in-memory completion returned
`Ok`. `review` checks the writer census on any change-set that touches the
field.

### 6.2 Cluster orchestration

A **cluster** is the unit of typecheck atomicity: one non-`(begin)` REPL input, one
`(begin …)`, or one module file. `process_form::process_cluster_once` is the single core for
every cluster: Pass-0 structural peel, Pass-1 expansion, build, and staged `check_forms`.
`s117-conformance-recovery.md` governs its prepared-turn publication and source-ordered macro
checkpoints. The core returns done, a dependency gap, or an error. Two thin wrappers own the
wait; neither duplicates the core (Principle 11):

- **Pool worker** (`cluster::process_cluster`). On a gap the module moves to
  `TypecheckBlocked` and the worker returns to the pool. When the dependency completes, the
  scheduler requeues the module's work packet. No worker thread waits on a dependency.
- **REPL eval thread** (`eval.rs`). On a gap it records only a cycle-check edge, waits for
  that dependency (`register_dep_for_eval`), then retries. The entry module never enters
  `TypecheckBlocked`, so no pool worker can claim it (Invariant SW,
  `signature-body-prepass.md`).

`process_form/dependency.rs::drive_module_dep` is the one dependency seam for both wrappers.
It resolves the module file with the `import` rules, registers the dependency with
`delays_other = true` (§6.1) and records the edge; it never blocks. `block_for_typecheck`
and the eval cycle edge check acyclicity before recording a wait, so a mutual import is a
cycle error at the import site, not a deadlock. A cycle between modules that are already
loaded involves no wait; the publication check refuses it ([§6.11](#611-module-cycles-at-publication)).

**Concurrency invariant — share only monotonic terminal facts.** In-progress cluster state
never leaves the frame that orchestrates it:

- staging is stack-local; a gap or failure drops it and live is unchanged;
- the cluster's continuation rides the work packet (`PriorityWork::Typecheck`), kept on
  the scheduler's own `ModuleState` for requeue. It holds the forms still to process and
  the macro-head lookup dependencies recognised while expanding its already-expanded
  prefix ([lookup dependencies](#762-lookup-dependencies)); no shared map parks forms or
  suspended state;
- a retry re-derives from the packet's uncommitted continuation against committed live
  state; nothing half-checked is saved.

The only cross-thread signal is a module reaching a terminal readiness state: publish-once,
carrying no in-progress data. Keeping in-progress state off shared maps removed the cause
of the S60–S62 import/resume races (`heisenbug-race-closure.md`). Do not reintroduce a
cross-thread map of in-progress state, or a role flag that suppresses a second
orchestrator; make the second orchestrator unconstructable instead. The cost is
re-expanding the uncommitted continuation on retry, which is deterministic over committed
tables.

**Codegen batch.** `worker::derive_codegen_batch` enrols the authored definitions of the
turn and every body-bearing concrete target still lacking code — synthesised constructors,
accessors and monomorphic instances — so a constructor used as a value has a populated GOT
slot.

**Macro-turn heap ownership** — the marshal/invoke boundary inside Pass-1 expansion (`src/expander.rs::invoke_clause` + `src/marshal.rs`) follows `design/int/macro-turn-ownership.md`. The clause ABI is pinned all-Owned at clause preparation; the marshaller produces **single-owner** argument trees and **transfers** them by crossing the C ABI (nothing is protected, retained or released by int); the expansion result is an **owned** word int observes via `runtime_to_sexp` and then discharges exactly once through `cranelisp_intrinsics::consume_sexp`. A clause that faults or traps does not return: the process ends, and int installs no signal handler and recovers nothing (Rule 8). No marshal handle outlives its invocation frame, which keeps the protocol orthogonal to both the immediate macro publication checkpoint and its source-continuation retry.

### 6.3 Gap production

Frontend and typecheck stay pure (Principle 3): they return `ResolutionGap` values and never
call the scheduler. `process_cluster_once` is the sole place a gap becomes a scheduler
action (Principle 7). An FQ reference to an unloaded module — function, type or macro head —
auto-loads through the same `drive_module_dep` seam (`src/AGENTS.md` §"FQ auto-loading").
The gap does not distinguish a macro from a function: the retry forces only the
dependency's typecheck and codegen, and nothing is speculatively JIT-compiled.

- **Grade: asserted, with a named falsifier.** The claim rests on source order.
  In `worker::prepare_cluster_commit_with_demands`, both gap returns come before
  publication planning. Codegen runs only for a cluster that reaches `Done`,
  and a failure publishes nothing. A macro checkpoint's clause codegen is a
  publication, not a speculative compile.
- **Falsifier.** A GOT trace (`JitWrite`, [observability](observability.md))
  shows a JIT write for a gapped cluster's definition before its successful
  retry.
- **Residual.** A violation would duplicate work, not publish state. No
  end-to-end cell is allocated.

**Termination** — each gap advances dependency state monotonically, so each retry sees
strictly more committed state. The loop ends on success, a non-gap error, or a cycle error.
The scheduler grants a retry only on a module that is ready or at the end of a wait on one
that is loading. It refuses a wait on a module neither registered nor loaded
([the S130 band §20](s130-src-defects.md#20-a-load-request-without-progress-is-refused)).

#### 6.3.1 Locating a gap at its reference site

Status: **implemented 2026-09-25**, with the review R1 match-rule correction.
This is int's half of S122 fresh
FQ type-only loading. Typecheck's half produces the `Type` gap
([typecheck §7.3.1](../typecheck/typecheck.md)).

- **Obligation.** When a gap cannot be satisfied by loading, int reports the
  error at the reference that raised it (spec §8.5.4 edge 3). Two cases apply:
  the module's file is missing, or a terminal module lacks the member.
- **Why int searches.** `ResolutionGap` is public and span-free, so int
  recovers the site from the cluster's built program.
- **One lookup.** Both gap-arm decisions take their location from one
  reference-site lookup (Principle 7): the missing-member error and the
  dependency drive.
  - The typed gap supplies the dependency identity. The lookup only places the
    diagnostic and never chooses what to load (Principle 24).
- **Match rule.** A reference matches when both hold:
  - its name is the gap's member;
  - its qualifier is the gap's module, either as written or after
    `cranelisp_types::substitute_module_alias` from the cluster's module.
- **What the walk offers.** Every type reference the program wrote, in value
  and type position, including one inside a bound's arguments (row IV-1,
  designed S130; [S130 band §9.5](s130-src-defects.md#95-the-reference-walk)).
  A trait reference raises no gap and is not offered.
- **The gap's module** (ACT-1082; designed 2026-11-18; not built; waits on
  `arch` and the user's gate for an inter-crate contract change). Every gap
  names the module that resolution probed,
  after alias substitution (spec §8.6.6). The gap arm, the drive and the
  "no member" diagnostic take that module as given, and int substitutes
  nothing.
  - *The fault.* For a member missing from a present module, typecheck's
    gap names the qualifier as written (`resolve_qualified`). When that
    qualifier is an alias, the gap arm drives a module named after the
    alias. Observed by `design` on the debug build at `9580856a`: with
    `zz.cl` defining `zf`, an entry holding `(import [(zz z) [zf]])` and
    calling `(z/nope)` reports `module 'z' referenced by 'z/...' not found`
    under `--run`; spelled `zz/nope` it reports `module 'zz' has no member
    'nope'`. When the aliased module is still in flight, the same arm
    refuses a legal program: `s124_declared_child_alias_graph_repl_orders_agree`
    is RED on it.
  - *Why the producer, not int.* The written alias past the resolution seam
    is the defect marker of
    [Principle 24](../arch/principles/24-resolve-once.md) (resolution
    products travel typed). Int cannot substitute safely either: the gap
    does not say which form it carries, and substituting an
    already-substituted module is wrong when an alias is named like a
    module prefix (aliases `a → b.c` and `b → q` turn the absent `b.c` into
    `q.c`). `dev`'s int-side control, which substituted at the gap seam,
    turned the nine `s124_declared_child*` cells green; it is rejected on
    those grounds.
  - *The inter-crate delta* (for `arch` and the user's gate). Semantic only:
    `ResolutionGap::SymbolTypechecked(FQSymbol)`, raised by
    `cranelisp-typecheck` for a member absent from a present module, carries
    in `module` the alias-substituted module that resolution probed, as the
    absent-module gap already does. No type, variant, field or signature
    changes if typecheck takes the module from the substitution its resolve
    applied; `public-api.txt` is then +0/−0. If `arch` instead has the
    `cranelisp-types` resolver report the probed module on its `*NotFound`
    errors, that is a field addition and a baseline delta. No schema or ABI
    effect: a gap is never persisted. Consumers: the gap arm and the
    reference-site lookup in `src/process_form.rs`. Macro heads raise no
    gap: `ResolutionGap` has no macro variant since `279cc37f` (ACT-1084),
    and a head resolves through `ResolutionScope::resolve_macro_head`.
  - *Int's change once approved* (`src/process_form.rs`, tests beside the
    lookup rows): the match rule keeps only the substituted form, and row 5
    becomes a value gap on `zz/f` located at `z/f`. Turn green: the alias
    cell above and the terminal repro. Stay green: rows 1–4 and FT-4.
- **Why both forms (until the gap's module is resolved).** The gap's module
  has two provenances, and the gap does not say which one applies:
  - an absent module (every `Type` gap and the absent-module value gap) names
    the alias-substituted module (spec §8.6.6);
  - a member missing from a present module (value gaps only) names the
    qualifier as written.
  - Matching one form alone loses a reference that is located today. Before
    the `Type` producer, an alias-spelled type reference to a missing module
    was a located type error, and a spelling match leaves it unlocated. The
    spelling search that preceded this lookup located `z/f` when `z` is an
    alias of a loaded module that lacks `f`, and a substituted-only match
    loses that.
  - A qualifier whose written form names one module and whose substituted
    form names another needs an alias named like a module. Where that happens
    and the cluster writes both spellings, the location may fall on the other
    reference to the same member. Only the location is affected.
- **Positions.** The lookup searches every reference position for every gap
  kind, in program order. It has no per-kind branch; any match is a reference
  to the same qualified name.
  - Variable references in expressions, including defn and impl method bodies.
  - Type positions that typecheck resolves:
    - defn and lambda parameter annotations;
    - inline annotations;
    - `deftype` fields;
    - trait method signatures, including their still-unclassified tail;
    - an impl's target type.
  - Trait references are excluded: bounds, an impl's trait and constraints.
    They raise no gap.
- **Span.** A type expression carries no span, so a type match reports the
  innermost spanned node containing it. That node is the field, defn variant,
  lambda, annotation, method signature or impl. A symbol in a signature tail
  reports its own span.
  - That node is at or inside the form that typecheck located before the gap
    existed.
  - The rejection keeps a real location. It takes the load-failure text that
    value references already produce.
- **Fallback.** `Span::SYNTHETIC` remains the fallback when nothing matches,
  for example when only a macro synthesised the reference.
- **Unchanged:**
  - public API, carriers, schema and the `ResolutionGap` variants;
  - the expand-time module-prefix lookup for an FQ macro head.

**Rejected:**

- *Carry the span in the gap.* This would locate every gap exactly, but it
  changes the public `ResolutionGap` surface. That change is user-gated and
  outside this correction.
- *A separate type-only lookup.* It would duplicate the match rule.

**Grade: asserted, with a named falsifier.** FT-4
([evidence delta](../../tests/plan/s122-evidence-delta.md#fresh-fq-type-only-loading--evidence-delta-2026-09-25))
renders `at 0..0` for `(defn h [:zz/T t] :Int 7)` when there is no `zz.cl`.
Row 5 below falsifies the match rule's written-qualifier leg.
The lookup re-derives what the producer recorded (Principle 24), so a new
producer arm whose module takes a third form is caught only by a failing row.
Nothing structurally forces a newly added type position into the lookup; the
unit rows pin each carrier.

**The verdict's read order** is §6.3.2. The window this section once carried as
an unexecuted residual, a module that becomes ready between typecheck's miss
and int's check, was observed in S126 and is designed there.

**Unit rows,** in
`src/process_form/tests.rs` beside
`find_named_var_span_in_toplevel_recurses_defn_body`:

1. A defn parameter annotation `:zz/T` locates at its defn variant for a
   `Type(zz/T)` gap. This is FT-4's seam.
2. A `deftype` field `:zz/T` locates at the field.
3. With the alias `z → zz` registered for the referring module, `:z/T`
   locates for `Type(zz/T)`, and a value reference `z/f` locates for a value
   gap on `zz/f`.
4. Negative:
   - without that alias, `:z/T` does not match `Type(zz/T)`;
   - `:zz/U` does not match `Type(zz/T)`.
5. With the alias `z → zz` registered for the referring module, a value
   reference `z/f` in `(z/f 1)` locates at its var span for the value gap on
   `z/f`. This is the member-absent gap, whose module is the written qualifier.

Every row and the existing variable-search rows are GREEN; FT-4 is GREEN on every leg.

#### 6.3.2 The gap verdict reads readiness before the tables

Status: **designed 2026-12-02** (S126 intake,
[QA §17.2](../../tests/plan/s126-evidence-delta.md#172-intake-module-pb-has-no-member-bf-once));
built in S126 (`fe06faba`). `ReadinessObservation` is constructed only by
`CompileScheduler::readiness_observation`, and `gap_verdict` decides all three
gap sites (checked 2026-12-12).

- **Rule.** A gap is refused because its module lacks the member only when
  that module was ready for declaration (§6.11) before the attempt that raised
  the gap read any table, and is still ready. A module that became ready since
  then takes the load arm, which retries the attempt.
- **The fault, placed by reading.** In `finalize_cluster`, typecheck reads the
  target's live table and yields a gap when the member is absent. Only then
  does `fq_module_is_loaded` read readiness. The publisher writes the live
  table before it marks the module published
  ([s125 §6.1](s125-binary-clean.md#61-read-publication-before-the-tables-1090)).
  So a module that publishes between the two reads answers *ready* although
  typecheck saw it unpublished, and a legal reference is refused with
  `module 'p.b' has no member 'bf'`. The session continues because the
  refusal is an ordinary turn error.
  - Typecheck saw either an empty table or no table. A fresh module's table
    exists, empty, from its claim to its publication. A restore can install
    and publish inside the window too.
  - This is 1090's read-order class with the reader reversed. Pass-0 import
    reads in the safe order: readiness first, through *satisfied*
    (§7.1), then `install_imports` reads the table.
  - Three sites decide a gap this way: `finalize_cluster`'s gap arm,
    `macro_checkpoint_gap_target`, and `/type`'s `gap_error`
    (`src/process_form/type_query.rs`). The platform pre-resolve and
    `drive_module_dep` read readiness before they use a table, so they are
    unaffected.
- **Why *satisfied means published* does not close it.** That rule decides
  `try_cache_hit_load`'s answer on the load routes. This refusal is decided
  before any load route is consulted. It already uses the same readiness
  predicate. The predicate is right, but the code reads it too late. The claim
  does not narrow the window: a fresh module's empty table is by design
  (*The walk waits for a claimed table*, §7.1).
- **Shape.**
  - At the start of each attempt, before the attempt reads any table, the
    attempt takes one readiness observation under the scheduler lock. These
    starts are the entry of `process_cluster_once` and of `/type`'s check. The
    observation answers `fq_module_is_loaded`'s scheduler composition for any
    module at that instant: a registered module must be ready for declaration;
    an untracked module must have the scheduler's loaded record, which a
    terminal typecheck, a platform's load and the session's construction (for
    the seeded modules) each make. Only the scheduler constructs it, as with
    1090's snapshot.
  - One verdict reads a gap's module against the observation and the live
    state. It answers *absent* when the module was ready at the observation and
    is loaded now. Otherwise it answers *load*. The three gap sites take the
    verdict, and the verdict requires the observation, so a gap site cannot
    decide without one (Principle 18; Principle 07, one predicate).
  - At the gap arm and the macro checkpoint, *load* means the existing drive.
    For a module that is now ready, `drive_module_dep`'s loaded arm returns at
    once. The eval thread retries itself, and a pool referrer is blocked and
    unblocked, so it is requeued. No caller branch is added.
  - `/type` loads nothing. For a module that was not ready at the observation,
    it reports its not-loaded error, which is true of what the check read. It
    does not retry.
  - Termination (§6.3) holds. A retry follows only a module's change from
    unready at the observation to ready at the verdict. The retry's
    observation sees the module ready, so a member that is genuinely absent is
    refused on that attempt. Only a reset or reload can make the module unready
    again, so those events bound any further retries.
- **Rejected.**
  - *Re-probe the member after the readiness read.* This regrows an int copy
    of typecheck's resolution, which the 0609 shim removal retired.
  - *Retry once whenever the module is ready.* A second attempt cannot know
    that it is the second without the same observation.
  - *A session-wide publication counter.* It costs one read, but every
    unrelated publication repeats a whole cluster's typecheck, and start-up
    publishes many modules.
  - *Cost.* The observation costs one scheduler lock and a copy of the
    registered set for each attempt, which is small beside a cluster's
    typecheck. Revisit it only if a profile shows it is material.
- **Evidence, for `dev`(`src/`), red first.** A `#[cfg(test)]` hook,
  *gap decided*, runs on its own thread after an attempt's typecheck returns a
  gap and before the verdict. Rows sit with `process_cluster_once`'s module
  rows. Fixture: a module `d` registered fresh, whose table exists and which
  has not published, with `d.cl` defining `f`. Rows G1 to G4 hold the window by
  hook, never by sleep:
  1. *Published since the observation.* For `(d/f)` on the eval path, the
     hook publishes `d` in the publisher's order: `d`'s table holds `f`, then
     `d`'s generation is marked published. The test then asserts three things:
     the attempt returns a gap on `d`, not an error; `d` is not failed; and the
     retry evaluates `(d/f)`. As built, the attempt fails with
     `module 'd' has no member 'f'`, so the row is red.
  2. *Genuine absence.* `d` has published without `g` before the attempt.
     `(d/g)` is refused with "has no member 'g'" on the first attempt. The
     row has a second leg: the hook publishes `d` without `g`. The first
     attempt then gaps, and its retry refuses. This rejects an implementation
     that always retries, which would never end.
  3. *Pool referrer.* Row G1 with a pool module as the referrer. The referrer
     is requeued, not failed, and reaches `Done`. As built, the referrer fails,
     so the row is red.
  4. *`/type`.* The hook publishes `d` during `/type`'s check of `(d/f)`. The
     answer is the not-loaded error, not "has no member". As built, the answer
     is "has no member", so the row is red.

  The verdict's signature, not a row, covers the macro checkpoint. Review
  rejects any gap site that calls `fq_module_is_loaded` directly.
- **What `qa` re-reads.** Rows G1 to G4 red, then green. Closure follows
  §17.2's own measurement: five untraced rounds of the pair stress, 42,000
  restarts, with no refusal of any text. §17.2's second refutation clause,
  "`p.b` restored and not compiled", does not refute this mechanism, because
  a restore can install and publish inside the window. Only its first clause
  refutes it: `p.b` published before the turn's typecheck began.
- **Assurance.** *Structural* once built: no gap is decided without an
  observation. *Measured* by rows G1 to G4. *Asserted, with a falsifier*, as
  for 1090: the publisher writes the live table before it marks publication.
  A reading that shows the reverse order falsifies it.
- **A type gap is decided as a value gap is** (designed 2026-12-16, S130,
  for typecheck's revised [§7.3.1](../typecheck/typecheck.md), which records
  `ResolutionGap::Type(module/name)` for a qualified type reference whose
  present module lacks the member, as it already did for an absent module;
  `arch` gates that change of meaning). **The binary needs no production
  change.** Read in source 2026-12-16:
  - `gap_target_module` and `gap_member` (`src/process_form/dependency.rs`)
    answer the `Type` arm as they answer `SymbolTypechecked`, so all three
    gap sites take the type gap's module and member.
  - `finalize_cluster`'s gap arm and `/type`'s `gap_error`
    (`src/process_form/type_query.rs`) refuse an `Absent` verdict through
    the one author, `module_has_no_member_error`, with §8.5.4 edge 4's
    "module X has no member Y", whatever the gap's kind. A `Load` verdict
    drives the module and parks or retries, so a module still loading is
    waited for and the attempt re-run; a module absent from the session
    loads first.
  - The reference-site locator already searches type positions:
    `WrittenRef::Type` matches a `TypeRef` by its written qualifier, and a
    type reference, which carries no span, reports its innermost spanned
    carrier (a parameter, a field, a method), as §6.3.1 states.
  - `macro_checkpoint_gap_target` refuses an `Absent` gap of either kind as
    "unresolved cross-module reference", not with edge 4's wording. That is
    today's behaviour for a value gap too, and outside this change; it is
    recorded, not altered.
  - `primitives` has the scheduler's loaded record from the session's
    construction, so it reads as ready before any attempt, and a type gap on
    it is `Absent` at once, in either mode and either load order.

  **Rows (`dev`, `src/process_form/tests.rs`), which pin the binary's half:**
  1. A cluster whose parameter annotation names `primitives/Result`, with
     the gap typecheck now raises, is refused with
     `module 'primitives' has no member 'Result'`, located at the
     parameter.
  2. A type gap on a module present but not yet ready parks and, once the
     module publishes with the member, the retry compiles; published
     without it, the retry is refused with edge 4's message.
  3. `/type` of an expression whose annotation names a present module's
     missing type answers edge 4's message.

  Detection proof: with the `Type` arm removed from `gap_target_module`,
  row 1 no longer names the member. **End to end:**
  `spec_08_modules::empty_prelude_has_no_result_type` turns green under
  `--run` and at the REPL once typecheck's change lands, with no binary
  change; its `Option` control stays green.

### 6.4 `notify_*` cadence

Per Decision 30 reframed by Decision 38 — scheduler notifications are *ordering* primitives (parallel macro-dep compilation, phased completion), not lock-safety primitives. Workers call:

- `notify_typecheck_done(module)` after the last form in a module finishes.
- `register_module_cached(module)` for a cache hit (Decision 37): the module is typecheck-done at once, and its `LoadObject` becomes claimable only when the restore releases it (§7.1).
- `notify_inmem_codegen_complete(fq)` after JIT finalize writes the GOT slot.
- `notify_inmem_codegen_batch_complete(module)` after `LoadObject` populates all GOT slots from cache.
- `notify_object_codegen_complete(module)` after nice-worker `.o` write completes.

The scheduler maps these to readiness states; waiters unblock when the corresponding state is reached. Dependency registration has one home, `drive_module_dep`, reached from the one cluster core by both wrappers (§6.2).

### 6.5 Entry module and the implicit prelude

- **The entry module is ordinary** (Principle 19). `"user"` is only the default CLI name; no
  orchestration path keys on a module name.
- **Its role is session data.** `CompilerSession.entry_module` names it. The REPL cursor
  starts there and a bare `/mod` returns there (`repl/spec/03-slash-commands.md` §3.9).
- **One orchestrator per module**: the REPL eval thread for the entry module, the pool for
  every other module ([cluster orchestration](#62-cluster-orchestration); Invariant SW).
- **The implicit prelude is resolved, never copied.**
  [The prelude convergence ruling](../arch/prelude-import-convergence.md) owns the
  [model](../arch/prelude-import-convergence.md#1-the-settled-model-spec-grounded-not-open)
  and the
  [per-module bit](../arch/prelude-import-convergence.md#34-fate-of-the-prelude_fallback-bit).
  int's obligations:
  - `SharedState.prelude_fallback` holds the bit session-side and never caches it. Absence
    means OFF; the prelude module and any module that names the prelude in an import stay OFF.
  - The prelude is loaded like any dependency. Its names are never installed into a module's
    table, and they carry the same §8.6.4 conflict and §8.6.5 ambiguity rules as an explicit
    import (spec §8.8.1).
  - A module whose bit is ON depends on the prelude in every graph int checks or orders by,
    and a null import of the prelude is no edge ([§6.12](#612-the-implicit-prelude-dependency)).
  - A prelude restored from cache establishes the same fallback as a fresh load
    ([restoration parity](#75-restoration-parity)).
    `tests/cache.rs::cache_repl_minimal_plain_fn_prelude_restored_on_session_2`
    guards the REPL second-session shape.
  - Only public prelude bindings are reachable as bare names.
  - `/imports` lists prelude-provided names in a separate `Prelude (implicit)` group when
    the bit is ON.
  - `SymbolTable.imports` records only user-authored `(import …)` forms. The implicit
    prelude import is never recorded there, because source regeneration writes what the
    user wrote. Its resolved effect is the fallback bit, not name candidates.
    `writer_does_not_record_implicit_prelude_in_imports` pins this. A whole-file rebuild
    starts the record empty and resets the bit ([§6.10](#610-the-import-generation)).

### 6.6 Pass-1 quote shield

Pass-1 expansion runs before the frontend fold desugars quotation, so without a
shield a macro-call-shaped list inside quoted data — `(defn f [] '(m x))` — would be
expanded and silently change a runtime value. `expand_scoped` therefore handles the
reader-quote family before binding-form or macro-head recognition:

- **Quote:** `(quote X)` is returned verbatim, with no descent.
- **Quasiquote:** the template is walked at depth 0 and held verbatim except the body
  of a live `unquote`/`unquote-splicing`, which is an ordinary expression position and
  re-enters `expand_scoped`. A nested `quasiquote` raises the depth; an
  `unquote`/`unquote-splicing` under it lowers the depth and stays shielded.
- **Quote under a quasiquote is not a boundary.** Inside a quasiquote template a
  `(quote …)` is an ordinary list, so `` `(quote ~x) `` still expands `~x`. This
  matches the fold.
- **Recognition is structural and shared.** Every walk classifies the family through
  `cranelisp_types::quote_head`, the fold's own test, and consults neither lexical
  shadows nor the macro resolver. The qualify walk carries the same shield
  (`expansion-qualification-scope.md` §2.4). A second classifier or a different depth
  rule would let shield and fold disagree, double-desugaring or expanding a subtree.
- The shield raises no quotation diagnostic; the fold owns them, including
  unquote-splicing at the top level of a template. The macro expansion-depth limit
  still applies inside a live unquote.
- **An annotated form inside a template is walked, both halves** (decided
  2026-12-16, S130, on `dev`'s lead after the `/expand` fixes; a defect, fixed in
  S130). Language §9.4.2 lets an unquote stand in either half of an annotated form
  (`` `(f : ~t x) ``, `` `(:Int ~v) ``), and the frontend's fold lowers both halves
  (`crates/cranelisp-frontend/src/quasiquote.rs`, `SexpAnnotated`). The shield
  (`shield_qq` in `src/expander.rs`) holds every node it does not name verbatim,
  `Sexp::Annotated` included, so a live unquote under an annotation is never
  re-entered: a macro call in its body is not expanded, and the fold then lowers a
  call of a macro name, which a valid program does not survive (§9.3.3's fixed
  point, §9.4.4). The rule is the fold's: under a quasiquote, an annotated form is
  descended at the same depth, annotation half then subject, exactly as a list or a
  bracket is.
  - **One rule for every walk.** §5.4's pass and the `/expand` printer
    ([expansion qualification §5.4, §5.11](expansion-qualification-scope.md#54-the-fixed-point-pass))
    already descend an annotated form inside a quasiquote; the shield joins them, so
    the expander, the pass, the printer and the fold agree on which nodes under a
    quasiquote are live. A walk that holds an annotated form verbatim is the
    disagreement this section forbids.
  - **Rows** (`src/expander.rs` tests): with `(defmacro m [] '5)`, a template
    `` `(:Int ~(m)) `` expands `(m)` in the subject's unquote; `` `(f : ~(t) x) ``
    with `t` a macro expands it in the annotation half; under a nested quasiquote,
    `` `(:Int `~(m)) `` leaves `(m)` unexpanded, the depth rule. End to end, `test`:
    a macro whose body is such a template defines and runs. Detection proof: with
    the annotated arm removed from `shield_qq`, the first two rows keep `(m)` and
    `(t)` unexpanded.

The interaction rows, including nested-depth agreement, are in
`tests/spec_09_macros.rs`.

### 6.7 Public candidate exposure — the export-closure gate

A module never accepts a public cross-module name candidate outside its declared export
closure `D(M)` (safety register R7).

- **One gate.** `imports::check_exposed_candidate_closure` admits a candidate that is
  private, whose canonical source is the destination module, whose local name is in
  `D(M)`, or whose `D(M)` is not yet recorded. It rejects any other public
  cross-module candidate. The rejection is a diagnosed internal-invariant error in every
  build, naming the module, name and source edge; it never aborts the session.
- **Why the destination's declared exports.** A provider-existence test cannot see the
  historical phantom: `primitives/bit-and` is a genuine public primitive, so a phantom
  `bit-and → primitives/bit-and` in `prelude` names a real provider. What makes it
  invalid is that `prelude` never declared `bit-and` (Principle 26).
- **`D(M)`** is recorded from `M`'s own `(export …)` specs into
  `SharedState.declared_exports`. It is session-side, unserialized and separate from
  `symbol_tables`, so reading it never re-enters a shard held by a write guard. Every
  route reads `D(M)` before taking the destination's write guard.
- **Routes.** Import installation, export installation, prepared publication and staged
  publication validate the complete candidate batch before mutating the table or
  publishing a GOT change. One rejected candidate rejects the batch.
- **Bindings are not closure-checked.** A module's own definitions are exported by
  `spec/08-modules.md` §8.4; cross-module exposure exists only as a name candidate.
- **Session-initialization seams are named legal skips**: synthetic-module bootstrap, the
  `PRIMITIVES_TABLE` mount and platform-DLL registration. They run before any worker
  exists or install only canonical own definitions. Bootstrap's skip is proven:
  `bootstrap_public_candidate_exposures_are_self_aliases_or_private` sweeps every seeded
  candidate through the gate under an empty `D(M)` and plants a forbidden candidate that
  must reject. Bootstrap's four `macros` edges to `primitives` are private, not public
  re-exports.
- **Candidate coexistence is not this gate's concern.** Importing distinct canonical
  sources is permitted; typecheck selects among candidates at the use site.

Evidence limit: the writer that produced the S109–S114 phantom was never identified,
and the phantom has not been re-induced since the gate landed. The gate converts any
recurrence into a located diagnostic; `tests/index_race_foreground_0604.rs` is a
no-regression sweep, not attribution. A firing is a `dev`(src) defect routed through
`qa` for attribution. The unit cells are listed on the R7 row of
`design/arch/safety-invariants.md`.

### 6.8 Pass-1 macro recognition and execution

[Macro expansion ownership](../arch/macro-expansion-ownership.md) splits
recognition from execution; the
[availability model](../arch/macro-availability-model.md) decides when a macro
exists. Within those, int's expand walk (`expander::expand_sexp_recursive`,
driven by `process_form/macro_resolution.rs::try_expand_sexp`) keeps these rules:

- **Two recognisers, one query.** The cluster walk uses
  `SymbolTableMacroResolver`; `/expand` uses `ReadOnlyMacroResolver`. Both
  recognise only through `ResolutionScope::resolve_macro_head` over committed
  tables and the session's prelude-fallback bit. Neither walks import chains,
  aliases or visibility itself.
- **One executor, keyed by the canonical home.** `JitMacroExpander` reads a
  clause's code from the GOT slot of the macro's home module. No per-caller macro
  map exists. Such a map would duplicate that fact and could key it by the
  calling module, not the home.
- **Recognition never compiles from source.** A macro's clauses compile when its
  checkpoint publishes (`s117-conformance-recovery.md` §2.1). The cluster
  recogniser has one side effect. Before a clause runs, the recogniser asks
  the scheduler for the cached-object load of every module the clause can
  reach: the home module and its reference edges, transitively. It runs
  each load it is granted, and waits while a load is held or claimed
  elsewhere. It refuses the expansion when a reached load has failed
  ([§7.1, *Load before clause execution*](#71-cache-hit-flow-inside-register_module);
  `SymbolTableMacroResolver::settle_clause_reach` in
  `process_form/macro_resolution.rs`). `/expand` has no side effect. If a
  recognised clause is still not in memory, execution fails with an
  aborted-expansion diagnostic. It is never skipped silently.
- **Borrow scope.** The recogniser borrows only the committed tables and the
  resolution scope. It drops before the expanded form is built and checked, and
  never holds check state or staging.
- **Unloaded qualified head.** A `mod/macro` head whose module is not loaded
  aborts the walk as blocked. The cluster core turns that into a dependency gap
  through `drive_module_dep` (§6.3) and commits no partial expansion of the
  form. The form is expanded again after the wait. That repeat is
  unobservable, and the rule and its premises are stated once in
  [S127 load drive §2.7, *Re-running expression calls*](s127-module-load-drive.md#27-one-walk-of-a-form-and-its-calls-output).
  Spliced top-level output is never re-run. A
  `:`-prefixed symbol is a type annotation, never a macro head or load candidate.
- **Top-level output is walked, not expanded whole.** A call at a top-level
  position expands one call at a time. Its output's forms then join the
  form walk of [S127 load drive §2.7](s127-module-load-drive.md#27-one-walk-of-a-form-and-its-calls-output),
  which is the same in every mode. Calls in expression positions expand
  recursively.
- **Hygiene.** Recognition records each foreign defining module. Post-expansion
  qualification then uses them (`expansion-qualification-scope.md`).
- **Lookup-dependency producer.** When the cluster recogniser recognises a
  qualified head as a macro, it adds the head's module after alias substitution
  to the attempt's lookup dependencies. That is the module whose table answered,
  and the recogniser already computes it for the unloaded-head check. A bare head,
  an unrecognised head, a blocked head and `/expand` record nothing
  ([lookup dependencies](#762-lookup-dependencies)).

### 6.9 Bare module names in `import` and `export`

Status: the declared-children resolver (IR-1) is built and reviewed
(2026-09-27). Row MP-1 under the user's ruling "D" (2026-12-14) is
**designed 2026-12-14 (S130 Phase 3), not built**. Under D the binary's part
is a set of removals. It is private to `src/`:
[arch's row MP-1](../arch/interfaces.md#module-path-ambiguity-row-mp-1) has
no public line, and row MP-1a removes the types function that `/exports`
stops using. The heading is kept because other owners' documents cite its
anchor.

**Rule** ([spec §8.11.2.1](../../spec/08-modules.md#81121-module-path-ambiguity);
[Appendix D S130-Q11](../../spec/appendix-d-open-questions.md#s130-q11-dotted-import-under-a-declared-child)).
`(mod q)` in `M` establishes the child `M.q` and installs no short name.
Every module path written in an import, an export, a qualified reference or
a module-name command starts at the top level, subject to an alias the
writer declares explicitly, or to `super`. A top-level `q` never makes the
declaration illegal, and nothing refuses it.

**In overview.**

- *The child's short name exists in three places in the binary, all
  removed* (§6.9.1): the alias map's child entry, the spec resolver's child
  row, and `/mod`'s use of that resolver. `/exports` leaves the types
  function that reads a child first.
- *The alias walk keeps its shape for every path but `super`.* Without
  the child's entry, a full path `M.q.r` still resolves, because the walk
  joins the segments. `arch`'s rows MP-1b to MP-1d carry `super`:
  - a spec's module is a `ModuleReference`, either `Parent` (written
    `super`) or `Path`;
  - the frontend builds it through `ModuleReference::read`;
  - the alias walk reads `super` in a qualifier, and answers no module
    (`None`) for `super` in a top-level module.
  The binary's part is its readers of the two arms (§6.9.7, *The fix*),
  regeneration (§6.9.1), and the walk's nine callers, which handle `None`
  (§6.9.2).
- *The import that does not finish* (§6.9.7). Cell C6's trigger goes with
  the child's entry. The same failure through an explicit import alias
  remains. An alias may lead an import's path (language §8.11.2.1), so the
  fix substitutes the module's own alias once in the spec resolver, and
  every reader and the drive take one module.
- *No refusal and no record fact.* ACT-0995's check is not built.
  `CACHE_SCHEMA_VERSION` +1 discards caches compiled under the short name
  ([§7.6.7](#767-child-classification-members-row-mp-1)).

Withdrawn, none of it in source: the declaration check of the clarified
"Q51 C" and its routes, record fact, fileless arm, and library renames;
before that, the classifier, the contest, the fallible walk, and the mount
question.

#### 6.9.1 What is removed

Verified against `src/` 2026-12-14; **built in S130 Wave 3b**. The first
column names each site as it stood before the removal; the deleted ones
are no longer in source.

| Site, before Wave 3b | Before | Under D, as built |
|---|---|---|
| `register_submodule_alias` in `src/process_form/dependency.rs`, called from `handle_mod` | Wrote `module_alias_key(M, q)` → `M.q` (Private) at Pass 0 | Deleted with its call. `handle_mod` keeps its inline-body write, its parent rewrite (batch) and its deferred load of the child |
| `src/imports.rs::install_declared_aliases`, its submodule loop | Wrote the same entry on restore | The loop is deleted. The import-alias and mount writers stay |
| `DeclaredChildren` in `src/imports.rs`, renamed `SpecResolver` by `dev` | Read a bare declared name as `M.q` | The child row is gone. The declared names stay for one reader, the mount-alias refusal (`ModuleRoutes`): a mount named like a declared child would put two modules at `M.q`. The resolver's one remaining row is the alias row of §6.9.7, `src/imports.rs::SpecResolver` |
| `resolve_mod_target` in `src/repl/commands.rs` (`/mod`) | Ran the resolver over the current module's declarations | Deleted. `/mod` reads its name through the prompt's alias walk (§6.9.2, §8.5.2), `src/repl/commands.rs::module_argument` |
| `resolve_module_by_name` in `src/session_v4/lifecycle.rs` (`/exports`) | Called `cranelisp_types::resolve_module_by_name_chain`, which tried the current module's child first | Deleted. `/exports` reads its name as `/mod` does. Row MP-1a removes the types function |
| `src/session_v4/lifecycle.rs::reset_module_session_state` | Removed a displaced table's import aliases, mounts and declared child names from the alias map | The child names left the list, because no entry is written under them. Had they stayed, the removal would delete an import alias or mount that shares a child's name |

**Every other construction** of the resolver, eleven sites by `arch`'s
count (the cluster, the two walks, the index, restore, the record's edges and
selection), loses the child row. Each now builds the resolver from the
module's import and export specs as well, for the alias row (§6.9.7). Every
site already holds them. `/mod`'s construction is deleted with
`resolve_mod_target`.

**What stays.** `ResolvedSpec` stays, as the one way an installer receives a
spec's module. A child that its parent only declares is no
edge of the reload graph, and is to leave the parent's cache record
([S130 band §29](s130-src-defects.md#the-preload-goes), *A dotted entry's
parent*). Row SM-1's
refusal of an undeclared child, and the drive's establishment of a dotted
path's ancestors, are unchanged.

**The prelude test by spelling** (`gets_prelude_fallback`, and the save
filter of the implicit prelude import in `src/save.rs::generate_imports`)
reads `Path` only (row MP-1c), so a `Parent` is never the prelude by
spelling. The test reads the spelling, not the module the spelling reaches:
an import spelled `prelude` suppresses the implicit import. Under D no
declared child answers that spelling, so the earlier residual closes. A
module's own import alias named `prelude` is the one case where the spelling
reaches another module, through the alias row (§6.9.7). The import still
suppresses the implicit import, which conforms to
[§8.8.1](../../spec/08-modules.md#881-implicit-import) as written, because
§8.8.1 keys the fallback on the source spelling (unit row 8). `spec` is
settling §8.8.1's sentence on a submodule named `prelude` against D; the test
by spelling does not depend on that sentence.

**Regeneration writes `super` for `Parent`** (row MP-1c).
`src/save.rs::render_pair` writes the spec's module for an import and an
export. Today a save of `a.b` rewrites `(import [super [f]])` as
`(import [a [f]])`. Under an alias `a` that the module declares, the
rewritten spelling would name the alias's target when the file is next read
(`arch` probed the rewrite at the checkpoint). It writes `super` for
`Parent(_)`, and the path for `Path(p)`.

#### 6.9.2 Module names at the prompt

`/mod`, `/exports` and `/doc <module>` read the typed name from the top
level, subject to the current module's explicit aliases (REPL §3.5, §3.9,
§17.5.1). They read it through the alias walk that a qualified argument at
the prompt already takes (`resolve_symbol_arg`, over
`substitute_module_alias`), and load an unloaded module (§8.5.2). With
`(import [(user.q p) []])` in `user`, `/mod p` switches to `user.q`. `/doc q`
not finding a declared child `user.q` is the rule.

- **The contradicting test.** `tests/repl_lifecycle.rs::mod_import_alias_neg_not_a_module_name`
  refuses an import alias as a `/mod` target, against REPL §3.9. It goes to
  `qa` and `test`.
- **`super` at the prompt** needs no step of the commands' own. The alias
  walk reads it (row MP-1d), so `/mod super` in `a.b` switches to `a`. In a
  top-level module the walk answers no module, and the command reports
  REPL §3.9's unknown-module error naming `super` and loads nothing. A
  top-level file `super.cl` is not consulted: language §8.3.8 makes
  `super` in a top-level module an error even beside one
  ([row MP-1d](../arch/interfaces.md#super-in-a-qualified-reference-row-mp-1d)).

**The walk's `None` at the binary's nine callers** (row MP-1d). The walk
answers `None` only for `super` written in a top-level module, and `None`
carries no path, so no caller can look up, load or record a module named
`super`. Every caller but one passes the referring module it holds; the
drive's `through_mounts` passes the top level (below). Re-read 2026-12-15
after Wave 3b: `through_mounts` replaced the drive's two walks, and
`module_argument` joined as the prompt commands' one walk, so the callers
are still nine.
Read in source 2026-12-14:

| Caller | Today | On `None` |
|---|---|---|
| `GapReference::is_written_as` (`src/process_form.rs`) | matches a gap's module against the written qualifier or its substitution | matches the written qualifier only. Typecheck raises no gap for `super` here, so nothing matches |
| `SymbolTableMacroResolver`'s qualified-head load (`src/process_form/macro_resolution.rs`), the load-on-reference boundary for a macro head | substitutes the head's qualifier, then waits on or blocks for an absent module | refused at expansion by `resolve_macro_head`. Under row MH-1 the walk runs from the head symbol's scope, the defining module for a template head ([expansion qualification §5.3](expansion-qualification-scope.md#53-heads-during-re-expansion)); the other scans of this table read a symbol's scope the same way. `recognize` takes no qualifier, no load and no wait, records no lookup dependency, and goes straight to `resolve_macro_head`, which answers `Err(NoParentModule)` |
| `through_mounts` (`src/process_form/dependency.rs`), called by `drive_through_mount` before and after an owner loads | reads a path that has no file through **other modules' public export mounts only**, walking from the top level (`""`), so no module's own or private alias applies; the drive loads what it answers | refuses as not found, loading nothing. Unreachable: every asker passes a path the referring module's aliases already read, and none is `super` |
| `qualified_references` (same file), the begin-split discovery | each qualifier's substitution becomes a module to drive | the reference is dropped: no drive, no wait |
| `qualified_modules` (same file), a failed attempt's dependencies | each qualifier's substitution becomes a dependency | no dependency |
| the static closure's walk of a file (same file) | each qualifier's substitution, or its owner, becomes an edge, else it pends | no edge, and the qualifier does not pend |
| the static closure's `resolve_pending` (same file) | a pending qualifier re-substituted through later aliases | not reachable, since such a qualifier never pends; it is dropped if met |
| `resolve_symbol_arg` (`src/repl/mod.rs`) | a `/`-qualified argument's qualifier, substituted | the argument names no module: the introspection command reports REPL §3.9's unknown-module error naming `super` |
| `module_argument` (`src/repl/commands.rs`), for `/mod`, `/exports` and `/doc <module>` | the typed module name, read from the current module (§8.5.2) | REPL §3.9's unknown-module error naming `super`, loading nothing |

In source the refusal is therefore `NoParentModule` alone, raised once:
by `resolve_macro_head` at expansion for a macro head, and by typecheck for
every other reference. The binary words no refusal of its own, and the
drive's `None` arm is a guard, not a second refusal.

**The macro head's refusal is located** (read in source 2026-12-14).
`recognize_macro_head` (`src/expander.rs`) projects `resolve_macro_head`'s
`Err` through `From<ResolveError> for CranelispError`
(`crates/cranelisp-types/src/resolve.rs`), which builds a `TypeError` from
`ResolveError::message()` and a location from `ResolveError::span()`. Both
are exhaustive matches with no wildcard arm inside types, so the new variant
does not compile until each answers it, and the projection then carries its
message and span with no binary change. `SymbolTableMacroResolver::recognize`
propagates the error with `?`, as it does `QualifiedModuleUnknown` today.
`resolve_macro_head`'s own match is exhaustive too, so `arch` must place the
variant among its hard failures. The prompt's three module-name commands read their argument
through the same walk (§8.5.2, step 1) and take the prompt's arm.

Subsections 6.9.3 to 6.9.6 belonged to the withdrawn readings. §6.9.7 and
§6.9.8 keep their numbers because other documents cite them.

#### 6.9.7 The C6 hang: two keys for one import

**Cell C6 under D.** With only the child's files on disk, `(import [q.r [h]])`
inside `a` names a top-level `q.r` that does not exist. With no child entry,
the drive's mount route finds no substitution and no owning file, and refuses
at once, as the control without `(mod q)` does today
([S130 review §3.10](../../sprints/s130-architecture-review.md#310-row-mp-1-module-path-ambiguity)).
The cell's expectation becomes that refusal.

**The same failure through an import alias.** `arch` probed it on the
checkpoint's debug build. Inside `a`, which declares `(mod q)` with
`a.q.r` on disk, take `(import [(a.q p) []])`, then `(import [p.r [h]])`. The
second import gives no output in 25 seconds. Read in source 2026-12-14:

1. The resolver answers `p.r`, the spelling, at every reader:
   `declared_dependencies` for the static closure and signature barrier, the
   reload edges, the record's edges and the failed attempt's set.
2. `drive_load(p.r)` finds no table and no file and takes
   `drive_through_mount`. There, as read on 2026-12-14,
   `substitute_module_alias` read `a`'s own import alias `p` and answered
   `a.q.r`, which the drive loaded.
   `handle_import` installs from `reached_as(a.q.r)`.
3. So one import has two modules: `p.r` at every reader keyed by the
   resolver, and `a.q.r` at the drive and the installer. This is C6's shape
   exactly, with the child's entry replaced by an explicit alias. The full
   spelling `(import [a.q.r [h]])` gives the two the same key, and the probe
   finishes it, answering 11.

**Attribution: `src/`, the spec resolver's answer for an alias-led path.**
The attribution rests on the shared shape and on the full-spelling control.
Which reader keeps the attempt waiting was not observed at its seam. Two
readings stay open. Mounts give a path two keys the same way and finish, so
the two keys alone may not be the cause. The alias's target also lies in
the asker's own subtree, which the mount route's owner filter excludes and
the substitution does not.

- **Discriminating control** (for `qa`, before the fix): the same pair of
  imports with the alias targeting a module outside `a`'s subtree,
  `(import [(b p) []])` with a top-level `b.r`. If it finishes, the subtree
  is the factor, and the fix below is still necessary but must be re-checked
  against it. If it hangs, the alias substitution in the drive is the
  factor.
- **Refuted by:** the hang persisting once the resolver answers `a.q.r`.

**The fix: one module per spec, decided before any reader.** Language
§8.11.2.1 applies a declared alias to every written import path, so inside
`a`, `(import [p.r [h]])` after `(import [(a.q p) []])` addresses `a.q.r`
(`spec`, confirmed by `sprint`, 2026-12-14). The spec resolver gains one
row:

- **Two arms** (row MP-1c). `Parent(p)` is `p`, and no alias applies to it.
  This holds even when the module declares an alias named like `p`'s leading
  segment, because language §8.3.8 makes `super` the parent.
- **The alias row, for `Path` only.** A path whose leading segment is one of
  the module's own routes substitutes that segment once with the route's
  target: `p.r` → `a.q.r`. The routes are the import aliases and mounts the module declares,
  the set `ModuleRoutes` already holds per module (`src/imports.rs`). The
  alias walk reads the same entries keyed by the same module, so a written
  spec and a qualified reference of one path agree
  ([Principle 24](../arch/principles/24-resolve-once.md)).
- **Where the routes come from.** The table's recorded specs, together with
  the cluster's own import and export forms, gathered where the prologue
  already gathers the cluster's declarations. So an alias declared later in
  the cluster reads the same as one declared earlier, and the static closure
  and Pass 0 agree. A walked file and the index use the file's own specs;
  settled readers use the table's.
- **A route's target** is resolved by the same two arms. A `Path` target
  reads through the routes ordered before it: **the module's import aliases
  in their order, then its export mounts in theirs** (ruled 2026-12-15,
  below). So `(import [(p.r s) []])` after the alias `p` targets `a.q.r`. A `Parent`
  target, as in `(import [(super s) []])`, is the parent and reads through
  no route. A route never resolves through itself or a later route, so no
  chain loops.
- **The route order is the language's: imports, then mounts.** The user
  ruled Q-0061 "A" (2026-12-15), and
  [language §8.11.2.1](../../spec/08-modules.md#81121-module-path-ambiguity)
  now requires it: import-alias targets in their written order, then
  export-mount targets in theirs, whatever the interleaving in source, each
  reading only the routes before it. `dev` had built that order in Wave 3b
  (`src/imports.rs::SpecResolver::of`), and this design accepted it the same
  day for three reasons, read in source, which remain its rationale:
  - *Regeneration reorders the text.* `src/save.rs` writes a module's
    structural sections in REPL §15.4 rule 4's order, exports before
    imports. Under source order, a saved session whose mount target is led
    by an import alias would read that target differently after a save
    than before it. A fixed order by kind survives every save.
  - *The tables already hold this order.* A table stores imports and
    exports in two lists, and a fresh cluster, a restored table and the
    index all build from them, so they agree with nothing extra stored.
  - *Source order is not recoverable across REPL turns.* Each spec keeps
    its span, but a turn's spans count from that turn's text, so spans of
    two turns do not order the specs; source order would need a per-module
    declaration sequence persisted in the table, a cache-shape change for
    this case alone.

  The consequence, as §8.11.2.1's example states it: an import alias's
  target is never led by a mount. With `(export [(x m) []])` written before
  `(import [(m.k a) []])`, `a` names top-level `m.k`, not `x.k`; a mount's
  target may be led by an import alias written after it. A spec that
  declares no route still reads through every route, mounts included.
- **Every reader and the drive take `a.q.r`.** The drive finds its file and
  never reaches the mount route for this spec.
- **The drive reads no alias of the asker** (built in Wave 3b, on
  `review`'s finding). Every asker hands the drive a path the referring
  module's aliases have already read: a spec by `SpecResolver`, a
  reference by typecheck's walk. Reading it through them again gave one
  spec two modules: a self-led alias recursed without bound, and chained
  aliases loaded one module while the edge named another. `dev`'s
  `through_mounts` walks a path that has no file through other modules'
  public export mounts alone, from the top level, so the resolver's answer
  is the one identity of the spec.
- **A mount whose target extends its own path** (`p` mounting `s` →
  `p.s.a`) made the drive's mount walk grow a path at every hop and never
  finish. It is refused in the walk, by language §8.6.6's chain-follow
  depth limit counted across hops
  ([S130 band §4.2](s130-src-defects.md#42-a-mount-whose-target-extends-its-own-path)).
- **An export** led by an alias takes the same row.
- **A qualified reference** `p.r/h` is unchanged: the typecheck walk already
  substitutes the alias before a gap names a module.
- **Build.** `dev` arms the alias-led import red, with the discriminating
  control first. The fix flips it.

#### 6.9.8 Assurance, residuals and evidence

**Assurance.**

- *Structural:* the short name has no writer, so no reader can find it. A
  spec's module is decided once, by the resolver, so the drive and the
  readers keyed by it cannot disagree for an alias-led path. A reader of a
  spec's module does not compile until it handles `Parent` (row MP-1c).
  A caller of the alias walk does not compile until it handles `None`, and
  `None` holds no path, so no caller can load a file named `super`
  (row MP-1d).
- *Measured:* `qa`'s cells for condition 96 as restated (C6, C9, C15, C17,
  the full-path and explicit-alias controls, and `super` in a top-level
  module beside a `super.cl`) and the unit rows below.
- *Asserted, with a named falsifier:* no binary site writes a module-alias
  entry from a `mod` declaration. *Falsifier:* a search of `src/` for an
  alias-map insert keyed by a `ModDecl`'s name.

**Residuals.**

- *A qualified path in a foreign macro's template* — **closed 2026-12-14**
  by the user's ruling "Q57. B" (language §9.8): a template's names,
  `super/f` and alias-led paths included, bind in the module that defines
  the macro. `arch`'s row MH-1 decides the boundary and
  [expansion qualification §5](expansion-qualification-scope.md#5-row-mh-1-a-templates-references-bind-where-the-macro-is-defined)
  designs the binary's part: the symbol carries `Module(x.y)`, and
  typecheck reads `super/f` there with row MP-1d's walk. The falsifier
  this residual named is a `qa` cell: a macro in `x.y` whose template
  writes `(super/f)`, expanded in `u.v`, calls `x/f`.
- *An inline child loaded before its file* (an import before its inline
  `mod`): unchanged, and unobserved. QA routes it.

**Unit rows (`dev`).**

1. `src/imports/tests.rs`, the resolver: a bare declared name and a dotted
   path under it are unchanged, and both name top-level modules. Invert the
   IR-1 rows that expect the child.
2. `src/imports/tests.rs`, `install_declared_aliases`: a restored table with
   declared children writes no entry under a child's name, and its import
   aliases and mounts are written.
3. `src/process_form/dependency.rs` tests, `handle_mod`: no alias-map entry
   after a `mod`. Both an inline and a file-backed child still load.
4. `src/session_v4/lifecycle.rs` tests, `reset_module_session_state`: an
   import alias that shares a declared child's name is removed once, and a
   child's name is not removed when no alias carries it.
5. The commands' rows are §8.5.2's.
6. `src/imports/tests.rs`, the alias row:
   - `p.r` under the import alias `p` → `a.q`, and under a mount alias,
     resolves to `a.q.r`;
   - an alias declared later in the cluster gives the same answer;
   - a route's target resolves through an earlier route only, in the
     order imports then mounts: an import alias whose target is led by a
     mount written before it names the top-level path, and a mount whose
     target is led by an import alias written after it reads through the
     alias;
   - `Parent(a)` under a declared alias `a` → `x` names `a`, not `x`, both
     as a spec and as a route's target;
   - a path led by no route is unchanged.

   `src/process_form/dependency.rs` tests: an import of `p.r` asks the drive
   for `a.q.r`, and the static closure's edge is `a.q.r`. Arm it red with the
   discriminating control first.
7. `src/save.rs` tests:
   - regeneration of `a.b` holding `(import [super [f]])` writes `super`,
     and `(export [super [f]])` does the same;
   - `(import [a [f]])` written in `a.b` writes `a`;
   - the implicit prelude import is filtered for `Path(prelude)` only.
8. `src/imports/tests.rs`, `gets_prelude_fallback`: `Path(prelude)` turns
   the fallback off, and a `Parent` whose path is `prelude` does not. A
   `Path(prelude)` in a module with an import alias named `prelude` turns
   it off too: the test reads the spelling, not the alias's target.
9. The walk's `None` (§6.9.2), in a top-level module beside a top-level
   `super.cl`:
   - `src/process_form/dependency.rs` tests: `qualified_references`,
     `qualified_modules` and the static closure give no module, edge or
     pending entry for `super/f`, and `super.cl` is not loaded;
   - `src/process_form/dependency.rs` tests: `drive_through_mount` on
     `super` refuses and loads nothing; `through_mounts` ignores the
     asker's own import alias and private mount, so a self-led alias and a
     chain of aliases each drive the module the resolver answered;
   - `src/process_form.rs` tests: `is_written_as` does not match a gap
     against `super/f` through the walk;
   - `src/repl` tests: `resolve_symbol_arg` of `super/f` names no module;
   - `src/process_form/macro_resolution.rs` tests: a head `super/m` records
     no lookup dependency, does not wait or block, and fails with the
     located `NoParentModule` message at the head's span.
   Negative leg: in `a.b` each names `a`.

**Returns.**

- `arch`: row MP-1 is +0, and row MP-1a stands.
- `arch`: the macro-template lead, closed by "Q57. B" and row MH-1
  (*Residuals*).
- `arch`, closed 2026-12-14: a macro head `(super/m …)` in a top-level
  module is refused at expansion. `resolve_macro_head` answers
  `Err(NoParentModule)` with its other hard failures
  ([row MP-1d](../arch/interfaces.md#super-in-a-qualified-reference-row-mp-1d)),
  and the binary reaches it with no load (§6.9.2).
- `spec`: answered by "Q57. B" (*Residuals*).
- `spec`: the route order, closed by the user's ruling Q-0061 "A" and
  language §8.11.2.1 (§6.9.7, *The route order*).
- `qa`:
  - the discriminating control of §6.9.7;
  - C6 restated as a refusal;
  - `tests/repl_lifecycle.rs::mod_import_alias_neg_not_a_module_name`,
    which contradicts REPL §3.9 (§6.9.2).

**Not changed:** the private-submodule rule; the watcher. Row MP-1d
changes `substitute_module_alias` to answer `Option<ModuleFullPath>`, so
each of its nine binary callers decides `None` (§6.9.2). The specs change
with row MP-1c, and regeneration with them (§6.9.1).

**Rejected:**

- *Keeping the child's entry and refusing its use.* That is a second
  mechanism to express an absence (arch, S130 review §3.10).
- *Substituting the alias in the drive only.* That is today's shape, and the
  one that gives an import two keys.
- *Refusing an alias-led path.* Language §8.11.2.1 permits it.

### 6.10 The import generation

REPL §14.2 steps 2–3 require a successful reload to clear the module's
previous state and recompile it from the saved source; §15.1 requires the
regenerated file to reproduce that state. An `import` the saved source omits
therefore leaves scope, `/imports` and the regenerated file
([ACT-1012](../../tests/plan/s122-evidence-delta.md#act-1012--omitted-import-kept-closed)).

One `(import …)` form has three int-written carriers in the importing module:

| Carrier | Readers |
|---|---|
| `SymbolTable.imports`, the authored-form record | regeneration (`save.rs`), the cache dependency record, reload selection and order, restore-time session env, test-module selection |
| Private name candidates whose source is another module | bare resolution in typecheck and introspection, `/imports` (`explicit_import_sources`) |
| Import-alias keys `<module>.<alias>` in `SharedState.module_aliases` | qualified resolution through an alias |

**Rule.** A whole-file rebuild replaces all three with the saved source's
generation
([session transaction §7.3.1](session-transaction.md#731-the-whole-file-rebuild)):

- the fresh table starts with an empty record and no candidates, and Pass 0
  installs and records each import form as on a first registration;
- the rebuild prologue removes the displaced generation's import-alias and
  submodule-alias keys through `module_alias_key`, the key mint the installer
  uses, so the two cannot disagree;
- the prologue also resets the prelude-fallback bit, so the `Replace`
  prologue's fresh recompute is exact: a newly added explicit prelude import
  leaves the bit off.

An increment keeps today's rule: Pass 0 appends a form after it resolves
(FIXME 0548). A REPL-typed import therefore persists, and a later rebuild
keeps it exactly when the saved file still declares it. The `export`, `mod`
and `platform` records are rebuilt the same way.

**Consequences.**

- A body that still names an omitted import fails as an unresolved name, and
  the module stands failed, which locks the session.
- A failed rebuild's record holds only the forms Pass 0 resolved. Its cascade
  edges come from its established reference instead
  ([session transaction §7.3.2](session-transaction.md#732-the-established-reference)),
  so a save of the module whose import made it fail still reaches it. FL-3
  (`watch_cascade_failed_importer_locked_until_import_is_fixed`) is the
  end-to-end guard.
- Nothing that persists or evaluates reads a failed module's partial
  generation: regeneration returns early and code turns are refused while
  the session is locked, and a failed module never reaches `TypecheckDone`,
  so no cache entry is written for it.

**Evidence.** The Prologue, Prelude bit, Increments and Unresolved omission
rows of [session transaction §7.3.4](session-transaction.md#734-module-tests-dev);
end to end, C2 and its C3 control, RM-5's regeneration leg and FL-3.

**Outside this section.** A failed REPL-turn import can leave its alias key
installed without a record. This is an unverified lead.

### 6.11 Module cycles at publication

Status:

- the publication check (ACT-1013), its macro-checkpoint site and the prelude
  edge are built;
- the Pass-0 fail-fast (ACT-1014's helper end) is built; QA closed ACT-1014
  ([helper-end adequacy](../../tests/plan/s122-evidence-delta.md#act-1014-helper-end--final-adequacy-2026-09-30));
- the failed-dependency refusal (ACT-1016 Face 1) is built at `f95f0a3a` for
  a whole-file rebuild; a fresh load is not covered (*Failed dependency*
  below);
- the declaration readiness gate (ACT-1016 Face 2) is built at `870aacd8`;
- route independence through a declared child (ACT-1081): rules 1 and 2 are
  built at `b8b6df58` and corrected at `9580856a`; rule 1 for a
  cache-restored parent is built at `a205a29f`, and its failure paths at
  `9ea2b291` and `a812faaa` (*A restored parent* below);
  the error clause waits on the user's ruling.

Private to `src/`; no public API, carrier, schema or ABI change.

**Rule.** A module dependency cycle is a compile-time error naming its path
(spec §8.10.2; §8.5.4 edge 6 for a qualified reference). The published
module graph stays acyclic: a cluster whose new generation would close a
cycle is refused before it publishes.

**Why a check at publication.** The two existing checks see only loading:

- the scheduler's wait graph sees a module wait for a dependency that is not
  yet terminal (§6.2);
- the static import-closure gate reads the `import` declarations of files
  (§6.9).

A qualified reference to a module already loaded resolves without a wait. A
save or a REPL turn that closes a cycle between loaded modules was therefore
accepted. Probed on 2026-09-29 at `e4062202`: the reload face of ACT-1013,
and an increment face, `/mod a` then `(defn h [] (b/g))` while `b` calls
`a/f`, which is accepted and written to `a.cl`. An `import` that closes a
cycle on reload is already rejected by the gate.

**Where.** The commit-planning step of the ordinary prepared publication
(`worker::plan_staging_commit_inner`), which a prepared cluster
(`prepare_cluster_commit_with_demands`) and a macro checkpoint
(`macro_clause::compile_macro_checkpoint`) both reach before codegen and
publication. Eval turns, pool clusters, whole-file rebuilds and macro
checkpoints therefore share one site in every mode (Principle 11; review
reject 11 already forbids a macro-specific publication writer). A refusal is
an ordinary prepare error: a REPL turn is rejected with the session unchanged,
a pool cluster fails its module, and a rebuild fails and locks it.

- **Why the checkpoint.** A macro clause publishes at its checkpoint, before
  any cluster of its attempt prepares. A check only at cluster prepare let a
  REPL `defmacro` turn, which has no later cluster, publish a clause that
  closes a cycle and write it to the file (ACT-1013, macro face).
- **Inputs at both callers.** The staged table, whose macro clauses carry
  their callee edges; the owed lookup dependencies (a cluster's owed facts; a
  checkpoint's clause-body and macro-head dependencies), seen by the check
  whether they are passed or recorded on the staging first; the later members
  of the attempt's whole-source provenance, threaded to the checkpoint from
  the expansion pass that holds it; and the checked program, for the refusal's
  location.

**The check** for module `M`:

- **New edges.** The edges of the staged table and the cluster's owed lookup
  dependencies, together with `M`'s live-table edges. The live table holds
  the Pass-0 imports and exports of this attempt, macro clauses published at
  its checkpoints, and, for an increment, the earlier generations still live.
- **Settled graph.** Every other module's live-table edges. Selection,
  ordering and this check read one edge predicate, from one crate-private
  home: imports that load and exports, through declared children; the
  prelude when the module's fallback bit is on
  ([§6.12](#612-the-implicit-prelude-dependency)); and recorded edges
  ([REPL lifecycle §1.2](repl-lifecycle.md#12-poll-and-reload)). Established
  references and failure dependencies are not read: they describe past or
  failed generations and serve selection only.
- **Unsettled members.** A whole-file rebuild's provenance carries, beside
  its established reference, the modules its plan pass rebuilds after `M`.
  The walk skips them, because their live tables still hold the pre-plan
  generation. An increment and a fresh load carry none.
- **Failed dependency** (ACT-1016 Face 1). For a whole-file rebuild, a
  new-edge target that stands `Failed` refuses the cluster before the walk.
  Two kinds of target are exempt: an unsettled member, and the prelude
  reached only through the fallback bit.
  - *As built (`f95f0a3a`).* The check runs for `WholeSource` provenance,
    which only a rebuild carries; a first registration at a fresh load is
    `Increment` provenance and is not checked. At a fresh load a dependency
    wait fails fast on a failed module, so the gap is a module whose
    qualified reference resolves, with no wait, against a name a failed
    module's table still holds (a Pass-0 re-export). Such a module compiles
    at a restart and is refused by a session rebuild. *Falsifier:* `qa`
    reproduces that disagreement. *Trigger and remedy:* the same check runs
    for a first registration, which needs the provenance to tell a first
    registration from a REPL turn.
  - The error is that module's own error, as the scheduler's fail-fast sites
    return it (spec §8.5.4 item 5). It records the module as `M`'s failure
    dependency.
  - Resolution does not catch this. A qualified name resolves against the
    failed module's table, which keeps its failed attempt's Pass-0
    declarations. Without the refusal, a member that a follow-on rebuilt after
    a refused cycle member compiled against that member's failed table,
    although a restart fails it. QA measured this with `a` and `b` on a
    qualified cycle (2026-09-30).
  - An unsettled member's standing is pre-plan, so it is skipped here as in
    the walk. Otherwise a module saved together with the repair of its failed
    dependency would be refused before that repair runs.
  - The prelude edge is exempt because a module does not wait on the prelude
    at a fresh load (§6.12). A restart therefore compiles a module with the
    bit on beside a failed prelude when it names no prelude name, and the
    session must end the same way (ACT-1014).
  - An increment is exempt. Its live table holds earlier generations, whose
    edges were checked when they published. An increment runs only while
    the session is unlocked, and admission refuses it when its module
    reaches a module held `Failed`
    ([REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock), *Turn
    admission*; S127), so those edges reach no failed module.
- **Refusal.** A path from a new-edge target back to `M` refuses the cluster
  with `circular dependency detected: M -> X -> … -> M`, rendered by
  `scheduler::CycleError::render`, the format every cycle diagnostic shares.
  It is located at the cluster's first reference to `X` when one is found,
  otherwise at the cluster head. It records `X` as `M`'s failure dependency
  ([REPL lifecycle §1.2.1](repl-lifecycle.md#121-failure-dependencies)).

**Pass-0 fail-fast on a failed module** (ACT-1014's helper end).

- **Rule.** Pass 0's `import` or `export` of a module that has a table and
  stands `Failed` fails the attempt with that module's error, and records the
  module as a failure dependency. It does not resolve names against the
  failed table. This is the scheduler's existing fail-fast, which a qualified
  reference to a name missing from that module already reaches.
- **Why.** Today both Pass-0 handlers install from any present table. A
  follow-on that rebuilds the prelude against `x`'s refused generation
  therefore reports `(export [x [one]])` as `'one' not found in module 'x'`.
  That is the save's only prelude notice, so the cycle is never named
  (spec §8.10.2; QA's attribution in ACT-1014). The fail-fast carries `x`'s
  own refusal, `x -> prelude -> x`.
- **Scope.** It applies in every mode and to an increment, because the
  declarations are the attempt's own forms.
  - For an `import`, and for a declaration of a name the failed table lacks,
    the outcome does not change; the message and its location do (see
    *Diagnostic*). Such an attempt already failed, at the
    signature barrier or on the unresolved name.
  - An `export` of a name the failed table still holds is newly refused. The
    barrier's members exclude export targets, and spec §8.10.3 compiles a
    dependent only after its dependency is fully processed.
  - Like the qualified fail-fast, it does not consult unsettled members. The
    error may therefore come from a later member's earlier attempt.
- **Not covered by this rule:** an `import` or `export` of a module that is
  still in flight at a fresh load (ACT-1016 Face 2). That module is not
  `Failed`; the declaration readiness gate below answers it.

**Declaration readiness** (ACT-1016 Face 2; built at `870aacd8`).

*The fault.* Neither Pass-0 handler waits on a module in flight. The export
handler installs from any present table. The import handler's own fast path
requires a terminal typecheck, but a non-terminal module with a table falls
through to `try_cache_hit_load`, whose guard answers "satisfied" for any
present table, and the import installs from it. A module in flight holds a
seeded table without its definitions, so on Face 2's fixture `a`'s
`(export [b [g]])` reports `'g' not found in module 'b'` while `b` waits on
`a`. Requiring a terminal typecheck in both handlers is not the fix: a parent
whose generation has published is still non-terminal while it drives its
declared children, so every child's `(import [super …])` then waits on a
parent that waits on it, and a legal program is refused as a cycle
(`superp.test -> superp -> superp.test`; measured by `dev` on `f95f0a3a`).

*What the spec makes legal* (spec §8.3.8, §8.4.0, §8.5.4, §8.10):

| Program | Spec reading | Outcome |
|---|---|---|
| A child imports or exports names of its parent (`super`, or the parent's full path), and the parent reaches the child only by declaring it | §8.3.8: a one-directional child → parent import is supported; `super` only names the parent. §8.4.0: an export is the same operation as an import | accepted in every mode |
| As above, and the parent also reaches the child through an import, an export or a qualified reference (`p.child/x`) | §8.3.8's mutual configuration; a qualified reference is an edge at parity with an import (§8.5.4 item 6). §8.10.2 requires the error | a circular-dependency error naming the path |
| Two modules that are not parent and child, each reaching the other through an import, an export or a qualified reference | §8.10.1 puts `export` in the graph; §8.10.2 and §8.5.4 item 6 require the path, never an unresolved name | a circular-dependency error naming the path |

QA's ACT-1016 record reads the middle row the same way.

*The predicate.* A Pass-0 `import` or `export` of module `D` installs from
`D`'s table exactly when `D` is **ready for declaration**: its typecheck is
terminal, or its current generation has **published**. Otherwise, when `D`
has a table, the declaration waits on `D` through the ordinary dependency
edge (`block_dep`), whose acyclicity check names any cycle; when `D` has no
table it loads as today. `refuse_failed_table` still runs first.

- **The published fact.** The scheduler records, per module, that its current
  generation has published. It is set at the one site where a whole cluster's
  outcome is `Done` and published, in `finish_pass2`, before
  `drive_submodules` drives any declared child; both the worker and the eval
  entry pass through it (Principle 11). A macro checkpoint does not set it:
  a checkpoint publishes clauses, not the generation. Every new whole-source
  attempt of the module starts with the fact off: a registration, a rebuild's
  reset and a failure reset.
- **One home.** The predicate is a scheduler query read under the same lock
  as the terminal-pool test. Both Pass-0 handlers read it, and so does the
  tracked branch of the qualified-reference gate (`fq_module_is_loaded`),
  whose own documentation says it mirrors the import gate (Principle 7). The
  signature barrier reads it for a member that shares a cycle with the
  waiter (*Route independence* below); every other terminal-typecheck reader
  keeps the terminal predicate.
- **Publication wakes the declaration waiters.** When the fact is set, the
  scheduler releases every module waiting on `D` through a whole-module
  dependency edge, as the terminal sweep does. The eval thread's wait at a
  turn's dependency gap ends on it too. A released waiter retries from the
  top, idempotently, and its declaration now installs. Without this, a reader
  that arrived before `D` published would keep its edge to `D` while `D`
  waits on its children, and whether a cycle is reported would depend on
  arrival order.
- **`/mod` is not a declaration read.** `/mod`'s load of `D` waits until
  `D`'s in-memory code is complete, not until it publishes
  ([§8.5.1](#851-mod-target), step 4). The switch makes `D` the module the
  session's turns publish into. At publication a pool worker still drives
  `D`'s attempt through its declared children to its terminal typecheck, so
  a turn in `D` then would be a second writer of a module the pool is
  driving, which Invariant SW
  ([signature-body prepass](signature-body-prepass.md#invariant-sw--single-writer-single-orchestrator-per-module))
  forbids. A declaration or a qualified
  reference only reads `D`'s table, which publication has completed.
- **Why a published table is a complete read** (spec §8.5.4 item 7). After
  publication the only work left in `D`'s attempt is driving its declared
  children. Every name `D` declares, defines or re-exports is in its live
  table, which is what a terminal read sees of `D`. A child's later
  publication writes only that child's own records into `D`'s table, such as
  an implementation of `D`'s trait, and a reader reads those at typecheck
  as it reads any module's.
- **`try_cache_hit_load`'s guard is unchanged.** Neither Pass-0 handler nor
  the qualified-reference drive reaches it with a table: both wait on a
  module in flight first. A parent's drive of a declared child in flight
  waits on the child (*Route independence*, rule 1). The prelude injection
  keeps the guard's answer, because it never waits (§6.12).
- **Not changed.** The signature barrier's members still exclude export
  targets (§6.12, *Not taken*). The wait is the body-free dependency wait an
  import already takes. Declared children are no edge in any graph that
  decides a cycle (§6.9) until the ruling below; the barrier reads them only
  for reach (*Route independence*).

*Effect.* An export to a module in flight becomes a wait edge. At a fresh
load the scheduler therefore reports `a -> b -> a` before either module
installs from the other, which makes the §6.12 premise ("every other
dependency edge is a wait at a fresh load") true for exports. The reload leg
is answered by the publication check. For the parent and child cycle, `p`'s
qualified reference drives `p.child` before `p` publishes, so the child's
declaration of `super` waits on an unpublished `p` that waits on it, and the
scheduler reports `p -> p.child -> p`.

*Undecided by the spec* (with the user). Parent `P` declares `(mod c)`; `c`
imports `z`; `z`, which is not `P`'s child, imports `P`; `P` reaches neither
`c` nor `z` except through the declaration. Spec §8.10.1 lists `mod` in the
dependency graph, which makes `P → c → z → P` a cycle; read the same way, the
direct `super` import of row 1 would be a cycle, which §8.3.8 accepts. The
spec does not say whether §8.3.8's acceptance covers only a child's direct
dependency on its parent, or means a `mod` declaration never closes a cycle
back to the declaring parent. This design does not answer that question.
Whatever the answer, the outcome must not depend on the route (ACT-1081,
since closed by `qa`).

**Route independence** (ACT-1081; designed 2026-11-18; rules 1 and 2 built
at `b8b6df58`, corrected at `9580856a`; the restored-parent leg of rule 1 is
built at `a205a29f`, `9ea2b291` and `a812faaa`). Private to `src/`; no
public API, carrier, schema or ABI change.

*The fault.* This section expected the program above to be accepted on
every route; the source does not deliver that. `qa` measured it on
`2d3a5b3e`:

- under `--run` it is refused as a cycle when the entry imports `P` or `z`,
  and runs when the entry imports `P.c`;
- in the REPL, `(z/zf)` reports the cycle, and `(P.c/cf)` in the next turn
  evaluates;
- a save that closes the graph is accepted, and a restart agrees.

The mechanism, read from source at `66bc7b8a`:

- The static gate and the publication check read no declared-child edge, so
  they accept the program.
- A parent's drive of a declared child it registers waits on the child
  (`drive_submodule` through `block_dep`). That edge is in the wait graph and
  not in the shared predicate.
- The signature barrier waits for each closure member's terminal typecheck
  (`gate_body_on_signature_barrier`). A parent is not terminal until its
  declared children are, so `z`'s barrier on `P` waits behind `P`'s wait on
  `c`, which waits on `z`: `z -> P -> P.c -> z`. The barrier exempts the
  root's ancestors by the shape of their names. That covers row 1 and not a
  third module.
- A parent's drive of a child already in flight does not wait. When the entry
  imports `P.c`, `P` therefore goes terminal before `c`, `z`'s barrier opens,
  and no wait cycle forms.
- A REPL turn that follows a failure takes the route its own expression
  names, so a module reported failed can evaluate in a later turn.

*The rule.* Whether a module graph is accepted depends on its files, never
on the route or the arrival order that loads them. One **completion graph**
`C` carries every edge the shared predicate yields (imports that load,
exports, qualified references, recorded edges and the prelude edge) and,
besides those, an edge from each parent to each declared child.

1. **A parent's completion includes every declared child,** whether its
   drive registers the child or finds it already in flight. A drive of an
   in-flight child waits on it too. Otherwise a reader of the parent's
   completion would see a child's records on some routes and not others.
2. **The signature barrier reads one of two readinesses, per member.** A
   member that lies on a cycle of `C` with the waiting root is read at its
   publication (*Declaration readiness*). Any other member is read at its
   completion, which is today's terminal predicate. Both are fixed by the
   files. This replaces the barrier's name-shape ancestor exclusion, which
   is deleted ([Principle 19](../arch/principles/19-no-module-privileged-by-name.md)):
   a child that depends on its parent lies on the cycle formed by the parent's
   declaration and the child's own edge back, so it reads the parent at
   publication as before. The root itself stays excluded.
3. **Which cycles of `C` are errors is decided in one place.** The static gate
   runs at the top of every cluster, rooted at the compiling module, and a
   module on a cycle reaches it. Any route that loads a module of an error
   cycle therefore compiles one and refuses there. The publication check
   refuses a save that closes an error cycle, and the gate refuses the same
   files at a restart.

Together these give one outcome on every route. An error cycle is refused
before any of its waits. An accepted cycle forms no wait cycle, because
around every cycle of `C` each dependent reads its dependency at publication,
and a module publishes before it drives its children. The REPL retry face
goes with them, because a retried turn derives the same outcome from the
same files.

*The ruling point* (the outcome clause; waits on the user). One fact changes
with the user's ruling: the error
clause of the cycle predicate in the one edge home
(`src/process_form/dependency.rs`, beside `DeclaredEdges`), which the static
gate and the publication check both read. Rules 1 and 2 are the same under
either ruling.

- **If a `mod` declaration can close a cycle:** every cycle of `C` is an
  error except §8.3.8's direct pair, the declared-child edge to `c`
  followed by `c`'s own dependency on its declaring parent (row 1). ACT-1081
  is refused on every route. The path is named from the module the route
  compiles first, so it is `P -> P.c -> z -> P` or a rotation of it. A
  grandchild that imports its grandparent is refused too, because it is not
  the direct pair.
- **If a `mod` declaration never closes a cycle:** a cycle of `C` is an
  error only when it holds no declared-child edge, which is today's answer.
  ACT-1081 runs on every route. By rule 2, `z` typechecks before `c`
  publishes on every route. `z` therefore never sees a record that `c` adds
  to `P`, such as an implementation of `P`'s trait. A use of one is refused
  as a missing implementation on every route, although spec §7.11.1 makes
  an implementation visible wherever its trait and type are reachable. The
  user's question therefore carries this consequence. Under the other
  ruling, §7.11.1 holds unchanged, because no accepted cycle passes through
  a declaration.

Until the ruling, the error clause keeps today's answer, so the
ruling-independent rules 1 and 2 make every route accept ACT-1081.

*Cost.* Reach through declared children makes the gate's walk parse each
visited module's declared children, once per cluster under the existing
memo. The full suite's wall time is the measurement.

*Falsifiers.*

- REPRO-1081's routes disagree, in a batch mode or in a REPL order.
- `CRANELISP_SCHEDULER_TRACE` shows a barrier wait on a member that shares a
  cycle of `C` with the waiter, or a parent that turns terminal before an
  in-flight declared child.
- A module that reaches a parent and does not lie on a cycle with its
  children sees a child's implementation on one route and not on another.

*What `dev` builds* (`src/process_form/dependency.rs`, `src/scheduler.rs`),
with module rows:

- the drive of an in-flight declared child waits on it, and the parent turns
  terminal only after the child;
- `z`'s barrier on `P`, in the ACT-1081 shape, opens at `P`'s publication;
  `y`, which imports `P` and does not lie on a cycle with `c`, stays blocked
  until `c` completes; row 1's child opens at its parent's publication with
  the ancestor exclusion deleted;
- the gate's walk reaches a declared child, and under today's error clause a
  cycle through a declaration is no error while a cycle without one is.

*End-to-end cells.* Turn green: REPRO-1081, which asserts agreement and not
the outcome. Stay green: row 1's and row 2's cells and the §6.12 prelude
cells, as listed under *End-to-end cells* above. For `qa` to allocate:
`y`'s case, with a child's implementation of its parent's trait used from
`y` on every route; and, once ruled, the outcome clause and the save and
restart legs of REPRO-1081.

*As built (`b8b6df58`, `9580856a`; `src/process_form/dependency.rs`,
`src/scheduler.rs`).*

- **The completion graph's qualifiers.** Each walked file's written
  qualifiers are substituted through the aliases the walked files declare,
  not the session carrier, and a qualifier through another module's mount
  resolves at the fixpoint ([§6.12](#612-the-implicit-prelude-dependency),
  *Aliases come from the walked file*). The prelude-reach walk and the
  completion graph share one walk-local qualifier set, so the two cannot
  substitute differently. A walked module whose live table exists also
  contributes the edges that table records. Without these, the graph
  depended on load order: a qualified reference that closes the cycle was
  missing until the writer's Pass 0 had run.
- **A qualified reference waits on a module in flight.** When the module a
  gap names has a table and is not ready for declaration, the drive refuses
  a failed table and otherwise waits on it, as a Pass-0 declaration does.
  Before this, the drive fell through to `try_cache_hit_load`, whose guard
  answered "satisfied" for any table, and the referrer was requeued forever.
  The livelock needs no alias: with `P/c.cl` holding `(defn cf [] (z/zf))`,
  a REPL turn `(z/zf)` timed out and now evaluates. No end-to-end cell
  covers that leg alone; the unit row is
  `qualified_drive_of_an_in_flight_module_waits_on_it`.
- **A declared child already `Failed` refuses its parent** with the child's
  failure, before the wait as during it, on the pool and the eval path, and
  records the child as the refusing dependency. The parent's outcome
  therefore does not depend on when the child failed. In a whole-file
  rebuild this changes one outcome: a parent whose declared child still
  stands `Failed` is refused, and its outcome is settled by the deferral
  rules ([REPL lifecycle §1.2](repl-lifecycle.md#12-poll-and-reload),
  *Refused by a later member*; §1.3.1). It resumes when the child rebuilds
  in the same pass and waits when the child's failure stands. Before this,
  the parent succeeded while its child failed, which a restart does not do.
- **Module rows:** `completion_graph_marks_the_members_on_a_cycle_through_a_declaration`,
  `completion_graph_reads_qualified_references_through_walked_aliases_and_recorded_edges`,
  `barrier_opens_at_publication_only_for_a_member_on_a_cycle`,
  `drive_of_an_in_flight_declared_child_waits_for_its_completion`,
  `eval_drive_of_an_in_flight_declared_child_returns_after_its_completion`,
  `qualified_drive_of_an_in_flight_module_waits_on_it` and
  `a_declared_child_failed_before_the_drive_fails_the_parent_as_one_failed_after`
  (`src/process_form/dependency.rs`);
  `barrier_reads_a_cycle_member_at_publication_and_another_at_completion`
  and `eval_barrier_on_a_completion_member_waits_past_its_publication`
  (`src/scheduler/tests.rs`).
- **Still RED:** `tests/spec_08_modules.rs::s124_declared_child_alias_graph_repl_orders_agree`,
  on the alias gap at the dependency drive
  ([§6.3.1](#631-locating-a-gap-at-its-reference-site), *The gap's module*),
  which is a separate fault.

*A restored parent* (designed 2026-11-18; built at `a205a29f`, except the
failure paths below). Rule 1 holds for a
parent restored from cache too (§7.5).

- **The fault.** A restored parent registers at `TypecheckDone` before its
  declared children are enrolled, and the enrolment discards a child that
  misses. A reader of the parent's completion then runs before the child
  publishes. Two faces:
  - a child that misses while the parent's key matches. The parent's key
    for the child now carries the child's restore verdict
    ([§7.6.5](#765-a-regenerated-modules-key-r-meta-span), *A member that
    will not restore*). An absent `.o`, a refused sidecar and a missing
    `.meta` therefore make the parent miss with the child. The routes that
    remain are §7.6.5's *Residual*: the trait-home preparation, the platform
    re-resolution, and a source edit between the two queries. Rule 1 of
    §7.6.3 opens no deterministic route for a child of this shape (§7.6.3,
    *Tables that have not published*);
  - the interval inside one restore between the parent's registration and
    the enrolment of a child that hits. Every warm restore of a parent with
    declared children reaches it.
- **Observed** (`design`, 2026-11-18, the debug build at `9580856a`). `P.cl`
  declares `(deftrait Tr (tr [self] Int))` and `(mod c)`; `P/c.cl` imports
  `super`'s `Tr` and implements it for `Int` with result 7; the entry imports
  `P [tr]` and returns `(Pure (tr 1))`. Cold, and warm with an edited entry,
  it exits 7. With only `c.o` removed and the entry edited, `P` restores, `c`
  builds fresh, and the entry fails in 3 of 3 runs with `resolved_target
  'P.c/Tr.tr$primitives/Int' … fetched no symbol-table entry`. With `c.o`
  and `c.meta.json` both removed, `P` misses and the entry exits 7 in 5 of 5.
- **The rule.** A restored parent's restore ends at publication. The parent
  turns terminal by the same wait on its declared children that a fresh
  parent takes: on each child the walk registers, and on each child it finds
  in flight. A child that hits is restored before the walk returns. A
  restored module with no declared children waits for its walk in the same
  way (*A restored module that declares no children*, below).
  - The scheduler records the restored parent as published and waiting on
    those children. The release of that wait completes the parent; it does
    not requeue it, because a restored parent has no source left to process.
  - A child that fails, or stands `Failed`, refuses the parent with the
    child's failure and records it as the refusing dependency, as on the
    fresh path.
  - Readers keep their readiness. A declaration, a qualified reference and
    a barrier member on a cycle with the waiter read the parent at
    publication. Any other completion reader waits for the children. The
    parent's in-memory completion is set only once it is terminal (§6.1.2).
- **Why this, not a miss.** Making the parent miss when a child misses
  closes only the first face. The miss would be decided either after the
  parent is installed and registered, which needs an unwind (the
  provisional-record-plus-repair shape that
  [Principle 26](../arch/principles/26-record-from-settled-state.md)
  rejects), or before, by a probe that copies the child's restore gates
  ([Principle 7](../arch/principles/07-single-source-of-truth.md)). It
  leaves the second face open. The wait is the fresh path's own lifecycle
  point, which §7.5 requires
  ([Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md)).
- **Failure paths (designed 2026-11-18; built at `9ea2b291` and
  `a812faaa`).** The parent's outcome
  is decided by its walk and its declared children. Its object load can only
  add a failure. The ordering of these events does not change the outcome.
  - *A failed walk fails the parent.* When the restore walk returns an
    error, such as a failed dependency registration, the restore fails the
    parent with that error before it ends. It never completes the parent,
    whatever its enrolled children have reached. A fresh module whose Pass-0
    dependency registration fails fails the same way (Principle 11). The
    load hold still releases on that path (§7.1), and a failed module's
    load is unavailable.
  - *An object load never completes a waiting parent.* A load that ends
    loaded while the parent waits records only that the object is in
    memory. The parent's in-memory completion is set when the wait releases
    (as built).
  - *A child's failure after the load still refuses the parent.* The parent
    fails with the child's failure, and its in-memory completion is never
    set.
  - *A load that ends after the parent failed changes nothing.* A loaded
    completion leaves a failed parent failed. It sets no in-memory completion
    and wakes no completion reader as if the parent were ready. A failure
    completion of such a load adds no second failure. This guards a failed
    module only; it is not ACT-0994's rule for a module re-registered while
    claimed (§7.1, *A claim ends inside its registration*), which stays
    deferred.
  - *A load that fails while the parent waits fails the parent* with the
    load error. A child that completes later does not complete it.
- **As built (`a205a29f`; `src/scheduler.rs`,
  `src/process_form/cache_restore.rs`, `src/session_v4/index_worker.rs`).**
  - The scheduler registers every restored module as published and not
    terminal, with or without declared children (`a812faaa`). It holds the
    declared children it awaits, possibly none, on the module's state, and
    only a restored module holds them. The release of
    the wait reads them, and so do the end of the restore, the guard that
    keeps an object load from setting in-memory completion, and the
    failure transition. The design has no other reader.
  - The restore ends the parent's restore after its walk returns. A failed
    walk fails it with the walk's cause. Otherwise it completes there if no
    child is still in flight, and waits on the first one that is.
  - **Settled restorations.** A parent's wait often ends inside another
    module's transition, such as its child's publication or failure. No
    worker pass then runs the index's publication or failure hook for the
    parent, so without a carrier the `/search` burn-down would wait for it
    forever.
    - The scheduler appends the parent to a queue of settled restorations
      when its wait ends, whether it completes or fails.
    - `index_worker::on_restorations_settled` drains the queue. It runs the
      publication hook for a terminal parent and the failure hook for a
      failed one, and skips any other state.
    - The publication and failure hooks drain the queue first, and the
      restore drains it after it ends the parent's restore. So a parent
      settles at the edge of the transition that settled it.
    - The queue is drained in every mode, including the batch modes where
      the hooks are inert. It holds at most one entry per restored parent
      between drains.
    - A late drain reads the parent's state when it runs, not when it
      settled. A re-registered parent is therefore fed as it now stands.
  - Module rows: `restored_parent_whose_child_misses_completes_only_after_the_child`,
    `restored_parent_whose_children_hit_is_terminal_only_after_the_walk`,
    `a_failed_missed_child_refuses_the_restored_parent`
    and `restored_parent_object_loaded_while_waiting_completes_in_memory_with_the_parent`
    (`src/scheduler/tests.rs`);
    `a_restored_parent_completed_by_its_child_leaves_the_burndown` and
    `a_restored_parent_refused_by_its_child_leaves_the_burndown`
    (`src/session_v4/index_worker.rs`).
- **Failure paths as built (`9ea2b291`; `src/process_form/cache_restore.rs`,
  `src/scheduler.rs`).** The end of the restore takes the walk's result and
  fails a restored parent that declares children with the walk's cause. A
  failed module's cached load reads as failed whatever its progress, and a
  load that completes after the refusal sets no in-memory completion. Module
  rows (`src/scheduler/tests.rs`):
  `a_failed_restore_walk_fails_the_restored_parent_past_an_earlier_child_in_flight`,
  `restored_parent_loaded_then_child_failed_stays_refused` and
  `restored_parent_child_failed_then_load_completed_stays_refused`.
  - *Owed by `dev`(`src/`), read at `79a8c94c`.* Two module rows. Until
    they land, both legs are *asserted with the falsifier below*:
    - a failed walk driven through the restore in
      `src/process_form/cache_restore.rs`. The call that passes the walk's
      result to `end_restore` has no row in that file, so the scheduler
      rows above would stay green if the restore dropped the walk's error;
      the row must turn RED when the call passes a success for a failed
      walk;
    - a claimed load that fails while the parent waits fails the parent
      with the load error, and a child that completes later does not
      complete it; its twin, whose load completes, completes the parent
      with the child (`src/scheduler/tests.rs`).
    - Neither leg has an end-to-end cell: a valid parent entry keys its
      whole dependency closure, so a source change that fails the child
      also makes the parent miss (§7.6, *The record is the transitive
      closure*).
- **A restored module that declares no children (`a812faaa`).** It waits
  for its walk like a parent does, so a failed walk fails it, as a fresh
  module's failed dependency registration does. A reader on a cycle with it
  still reads it at publication. Module row
  `a_failed_walk_fails_a_restored_module_without_declared_children`
  (`src/scheduler/tests.rs`); it replaces the row that pinned such a module
  terminal at registration.
- **End-to-end cells.** The observation above runs in `--run`, `--link`
  and the REPL as `tests/cache.rs::s124_restored_parent_child_object_removed_run`
  and its `_link` and `_repl` twins,
  with its two controls (cold; both of the child's files removed). Under
  §7.6.5's rule the removed child object makes `P` miss, so these cells no
  longer reach face 1. They witness §7.6.5's missing-object face for a
  declared child, and the module rows above are the race's guard
  ([S126 evidence §26.8](../../tests/plan/s126-evidence-delta.md#268-addendum-the-restore-verdict-read-in-one-full-run-2026-12-02)).
  Stay green: the REPRO-1081 cells, the partial-cache legs, and
  `tests/test_runner.rs::run_neg_refuses_discover_tests_reference_restored_from_cache`.
- **Falsifier.** `CRANELISP_SCHEDULER_TRACE` shows a restored parent turning
  terminal before a declared child, a completion reader of a restored parent
  that runs before the child publishes, or a restored parent that is
  terminal after its walk, its object load or a declared child failed.

*Falsifiers.*

- A leg of Face 2 that reports a name not found in `a` or `b`, or completes
  without naming the cycle.
- A row-1 program refused as a cycle, or a row-2 program that compiles or
  reports an unresolved name.
- Two runs of one program whose outcomes differ in whether a cycle is
  reported.

*As built (`870aacd8`).* The published fact, its resets and the predicate
are in `src/scheduler.rs`. Both Pass-0 handlers and the qualified-reference
gate's tracked branch read the predicate (`src/process_form/dependency.rs`).
The release at publication runs on both paths. The eval thread's wait takes
the readiness it needs (`src/eval.rs`): a turn's dependency gap waits for
declaration readiness, and `/mod` waits for in-memory completion.

*Module evidence (landed with `870aacd8`).*

- `pass0_declaration_of_an_in_flight_module_waits_on_it` and
  `pass0_declaration_of_a_published_module_installs_its_names`
  (`src/process_form/dependency.rs`). For `import` and `export`, an
  unpublished, non-terminal module with a table makes the declaration wait
  and install nothing. A published, non-terminal module installs its names
  and records no edge.
- In `src/scheduler/tests.rs`:
  - `published_generation_is_ready_for_declaration_until_a_new_attempt`
    covers the fact and its reset;
  - `publication_requeues_whole_module_waiters_before_terminal` and
    `block_on_a_published_module_requeues_not_strands` cover the release;
  - `eval_dependency_wait_ends_at_publication` covers the eval wait.
- `startup_child_export_of_its_parent_reads_the_published_parent`
  (`src/session_v4/persistence_tests.rs`) covers row 1 at a fresh load.

*End-to-end cells.*

- Turn GREEN: `tests/spec_08_modules.rs::export_closed_cycle_run_reports_cycle_neg`,
  `export_closed_cycle_startup_reports_cycle_neg` and
  `s124_modules_super_cycle_neg_run`, `_link` and `_repl`.
- Stay GREEN: in `tests/spec_08_modules.rs`, `super_import_resolves_parent_fn`,
  `super_import_resolves_parent_type_constructor`,
  `mod_test_child_super_imported_parent_trait_resolves_as_constraint`,
  `s124_modules_super_run`, `_link` and `_repl`,
  `export_dependency_without_cycle_control`, `module_cycle_detection_neg`
  and the `fq_ref_cycle_*` cells; in `tests/repl_persist.rs`,
  `persist_bug_user_cl_preserves_original_str_not_expanded_str_concat` and
  `persist_bug_macro_usage_in_defn_survives_session_restart`; and the
  §6.12 prelude cells.
- For `qa` to allocate:
  - the undecided program in `--run` and the REPL, and a session save that
    closes it: allocated as REPRO-1081, which asserts that the routes agree
    (*Route independence*);
  - an `(export [p [x]])` from a child, spelled by its parent's full path,
    beside `super`;
  - a repeat-run cell for the arrival-order falsifier;
  - `/mod p` where `p` declares children that import `super`. A definition
    turn in `p` right after the switch publishes, and the children's names
    resolve.

**Face 1 status.** The failed-dependency refusal above (*The check*, *Failed
dependency*) is built at `f95f0a3a` for a whole-file rebuild, with
`worker::tests::failed_dependency_refusal::*` (the positive row RED with the
refusal disabled). Its fresh-load gap is stated under *Failed dependency*.
- **As implemented.** Both Pass-0 handlers in `src/process_form/dependency.rs`
  call one table check before they install or wait. `handle_import` calls it
  after the private-submodule check, and `handle_export` calls it before it
  installs. The check runs before the eval/pool branch, so both paths reach
  it. The scheduler's I3 body now lives in one locked helper, which
  `block_for_typecheck` and Pass 0 share. There is still one error builder
  and one site that records a failure dependency. A failed module with no
  table takes the load path instead: its wait fails fast with the same error
  or, on the eval path, retries after the purge (review N2).
- **Diagnostic.** The Pass-0 fail-fast, the qualified fail-fast and `block_for_typecheck`
  share one builder, `refuse_failed_dependency_locked` in
  `src/scheduler.rs`. The failed-module wait report
  (`module_failed_error`) uses the same wrapped text, so the rules below
  apply to all four.
  - **Location: the failed module's own location, its file included.** It
    points at the fault the user must fix. The reference site is used only
    when the failed module has no stored error. As delivered at `aed0fcb1`,
    `--run`, `--link` and the reload notice name the failed file
    (`helper.cl:1:…`, `[errors: helper.cl]`). Guard:
    `tests/spec_08_modules.rs::failed_import_location_belongs_to_named_file_neg`.
  - **Prefix: one located category prefix** (REPL §5.5, which the user's
    S123 Phase 2 → 3 ruling applies here). The wrapping error owns the one
    location. Its text is `module '<m>' failed:` followed by the failed
    module's own error without any span: a module error contributes its bare
    message, as today. Any other located error contributes its category word
    and bare message, for example `type error: type mismatch …`. A platform
    error contributes its own text, which has no span. The category stays
    because it tells the user what kind of fault to look for. The span goes
    because the wrapper already locates it. Every wrap therefore adds no
    second located prefix, whatever its nesting depth.
  - **Not designed: an accessor in `cranelisp-types`.** `src/` derives the
    category word from the public error variant. A new
    `cranelisp-types` accessor would be an inter-crate API change, which
    routes through `arch` and the user gate.
  - **Open (prefix only).** Today the non-module branch of `wrapped_message`
    in `src/scheduler.rs` renders the inner error in full, so every seam
    prints `module error in …/helper.cl: at 11..38: module 'helper' failed:
    type error at 11..38: …`. RED:
    `tests/spec_08_modules.rs::failed_import_has_one_located_prefix_neg`
    (K-3). `dev` adds a unit row at the shared builder. It asserts one located
    prefix for a stored type error and for a stored module error, and the
    failed module's file as the location.

**Exactness.** When `M` is checked, every module outside the pass and every
member rebuilt earlier in it holds its final generation. A cycle created in a
pass is therefore refused at its last-rebuilt member, and no stale pre-plan
edge refuses `M`. On a fresh load the scheduler reports a genuine cycle as a
wait cycle before either member publishes, so `--run` and `--link`
diagnostics do not change. An implicit-prelude cycle is the exception: a
module does not wait on an in-flight prelude, so the scheduler sees no wait
cycle. The static gate, this check or the failure exit's cycle precedence
reports it ([§6.12](#612-the-implicit-prelude-dependency)). An `export` of
a module still in flight at a fresh load waits on it through the declaration
readiness gate, so its cycle is a wait cycle too.

**Cost.** The walk visits the targets' dependency closure once per check and
computes each visited module's edges once. It runs for every prepared
cluster. The full suite's wall time is the measurement.

**Grade: asserted with a named falsifier.** Every generation and increment
passes the prepare step. Falsifiers:

- after a completed turn or plan, the live tables of modules whose latest
  attempt compiled contain a cycle. A failed attempt's table keeps its Pass-0
  declarations and publishes no generation;
- a whole-file rebuild publishes while a module it has an edge to stands
  `Failed`. An unsettled member and the prelude reached through the bit are
  the exceptions;
- a Pass-0 `import` or `export` of a module standing `Failed` reports an
  unresolved name.

**Potential extension: an increment's own edges.** A REPL turn whose staged
edges or owed lookups reach a module standing `Failed` publishes when every
name it uses survives in that module's table. Spec §8.5.4 item 5 asks for a
chained failure. This is inferred from the whole-source mechanism, not
observed. Trigger: `qa` reproduces it. The same refusal would then read only
the turn's staged edges and owed lookups, never its earlier generations.

**Module evidence (`dev`).**

- An increment in `a` whose staged callee reaches `b`, while `b`'s live table
  reaches `a`, is refused naming `a -> b -> a`; `a`'s table is unchanged. The
  same turn is accepted when `b` does not reach `a`.
- A rebuild of `M` whose new edge reaches `X`, with `X` among the members
  rebuilt later and `X`'s live table reaching `M`, is accepted. With `X` not
  excluded, it is refused.
- A macro checkpoint in `a` whose clause calls `b/g`, while `b`'s live table
  reaches `a`, is refused naming `a -> b -> a`, and `a`'s table holds no
  macro. The same checkpoint is accepted when `b` does not reach `a`, and
  during a rebuild of `a` with `b` among the later members.
- Pass-0 fail-fast, in `src/process_form/dependency.rs`
  `bare_module_name_tests`:
  - `pass0_declaration_of_a_failed_module_fails_with_its_error`. An `export`
    or `import` of `w`, of a name `w`'s table holds or lacks, while `w` stands
    `Failed` with a present table, fails with `w`'s error rather than a
    `not found in module 'w'`. It records `w` as a failure dependency and
    installs no candidate. All four legs were RED on `d056842f…` and are GREEN
    on `f0d1006f…`.
  - `pass0_declaration_of_a_compiled_module_installs_its_names` is the
    negative. With `w` compiled, both install as before and record nothing.
    It is GREEN before and after.
  - With the fail-fast planted absent, the positive row is RED on all four
    legs and the negative stays GREEN (`dev`'s report).
- Failed dependency, built at `f95f0a3a` as
  `worker::tests::failed_dependency_refusal::*`:
  - A rebuild of `M` whose staged callee is in `w`, while `w` stands `Failed`
    and `w`'s table still holds the called name, is refused with `w`'s error,
    and `w` becomes `M`'s failure dependency.
  - The same rebuild is accepted with `w` compiled, and with `w` among the
    later members.
  - An increment in `M` calling the same name is accepted, which is the
    increment exemption.
  - A rebuild of `x` with the bit on and no prelude name is accepted while
    the prelude stands `Failed`, which is the prelude exemption.
- The prelude rows are in [§6.12](#612-the-implicit-prelude-dependency); the
  plan rows are in
  [REPL lifecycle §1.2](repl-lifecycle.md#12-poll-and-reload).

End to end:
`tests/repl_persist.rs::watch_save_closing_qualified_module_cycle_reports_circular_dependency`
and its acyclic control,
`tests/repl_persist.rs::repl_definition_closing_qualified_module_cycle_refused_and_not_written`,
and the macro face,
`tests/repl_persist.rs::repl_defmacro_clause_closing_qualified_module_cycle_refused_and_not_written`
with `repl_defmacro_clause_calling_acyclic_qualified_dependency_accepted_control`;
the `--run` cycle cells stay green. ACT-1016 allocates the evidence for the
failed-dependency refusal and for Face 2.

### 6.12 The implicit prelude dependency

Status: **designed 2026-09-30** (ACT-1014); fresh-load reach through
`export` or a qualified reference **revised 2026-09-30** after QA's
[adjudication](../../tests/plan/s122-evidence-delta.md#design-residuals--adjudication-2026-09-30).
Implemented in the S122 working tree and reconciled with it on 2026-09-30.
The walk's file-derived aliases (below) were delivered at source `d056842f…`
on 2026-09-30. The helper end of ACT-1014 needed §6.11's Pass-0 fail-fast
(the outcome below). It is implemented at source `f0d1006f…`, uncommitted,
and the helper-end row is GREEN there. The finding-scoped review of the
fail-fast and the alias change found no blocking or required finding. QA
judged ACT-1014 adequate and closed it on 2026-09-30
([helper-end adequacy](../../tests/plan/s122-evidence-delta.md#act-1014-helper-end--final-adequacy-2026-09-30)).
Private to `src/`; no public API, carrier, schema or ABI change.

**Rule.** The implicit import is a dependency on `prelude`, like the
`(import [prelude [*]])` it stands for (spec §8.8.1, §8.10.1; the user's
2026-09-30 ruling). A module whose fallback bit is on
([§6.5](#65-entry-module-and-the-implicit-prelude)) has the edge
`M → prelude` in every graph int checks or orders by. How the prelude reaches
`M` makes no exception: a module with the bit on that the prelude depends on
closes a cycle, which is refused (spec §8.10.2). A null import suppresses the
bit and is itself no edge (spec §8.3.7), so `(import [prelude []])` is the
remedy the spec names.

**Where the edge enters.** One fact, four readers:

| Graph | Owner | What it refuses |
|---|---|---|
| Static import-closure gate ([§6.9](#69-bare-module-names-in-import-and-export)) | `static_import_closure` and its file walk | A cycle through an `import`, at the first cluster whose walk sees it: a fresh load in every mode, a REPL turn, a whole-file rebuild |
| Reload graph ([REPL lifecycle §1.2](repl-lifecycle.md#12-poll-and-reload)) | selection, order and the order check | Nothing itself; a prelude save selects every module with the bit on and orders it after the prelude |
| Publication check ([§6.11](#611-module-cycles-at-publication)) | the commit-planning step | A generation that closes the cycle through a re-export or a qualified reference |
| Cycle precedence at the failure exit (below) | the attempt failure exit of [REPL lifecycle §1.2.1](repl-lifecycle.md#121-failure-dependencies) | Nothing new; a failed whole-source attempt on such a cycle reports the cycle instead of its own error |

- **Static gate.** The walk adds the edge beside a module's loading imports.
  For the root it follows the fallback bit this attempt sets; the `Replace`
  arm sets the bit before the gate runs. For each walked file it applies the
  spec §8.8.1 predicate to that file, the one the bit and the injection use.
  The target is the prelude file the injection discovers. With no prelude
  file there is no edge (spec §8.8.3), and the prelude has no edge to itself
  (spec §5.9).
- **The barrier does not wait on the edge.** The signature barrier's members
  stay the closure over written imports. A parent waits for its declared
  children before it is terminal (the FIXME 0342 deferral in
  `process_cluster_once`), and a declared child of a module the prelude
  re-exports keeps the implicit import: the stdlib's `(mod- test)` children
  do, and declared children are not dependency edges (§6.9;
  [REPL lifecycle §1.2](repl-lifecycle.md#12-poll-and-reload)). The prelude's
  readiness stays with its injection (§6.5). *Corrected 2026-12-17:* this
  bullet said that a wait on the prelude would deadlock `prelude → parent →
  child → prelude`. It does not: a publication does not wait for declared
  children, and none of 768 starts hung.
- **Designed, not built: the injection waits.** A module that receives the
  prelude waits for it, or is refused as the first offender of a cycle
  ([S130 §38](s130-src-defects.md#38-a-module-waits-for-the-prelude-it-receives-pr1)).
  When built it replaces, below: the *Cycle exception* of a failed prelude,
  *Reach the static gate does not see*, cycle precedence at the failure exit,
  *Why only the prelude edge*, and the two outcomes by `export` or `x/…`. Until
  then they describe the source.
- **Reload and publication predicate.** The edge is present exactly when the
  module's bit is on. Each reader supplies the bit of the generation it
  reads: `SharedState.prelude_fallback` for a live or staged table, and the
  bit that its records imply for an established reference. The predicate's
  bit parameter therefore carries a real value at every caller, and the
  reach computation (`add_prelude_fallback_edges`) is deleted.
- **A null import is no edge.** The reload predicate counts only imports that
  load, as the static gate already does. A qualified or aliased use through a
  null import is still recorded, as a callee or lookup edge. Measured
  2026-09-30 on the delivered binary (`b3015064…`), with `x.cl` holding
  `(import [prelude []])` and the prelude importing `x`: `/mod x` then
  `(defn k [] 2)` is refused as `x -> prelude -> x`, and a save of either
  file fails, ordering the prelude before `x` (probes N2–N4). The same misreading reaches a
  fresh load in every mode: a prelude that imports a null-importing helper
  and publishes a definition is refused as `prelude -> mymod -> prelude` by
  the publication check at its own cluster, while an import-only prelude
  publishes nothing and passes (face C, `test`'s probe of 2026-09-30). The publication check reads
  the reload predicate, so this correction removes face C with no further
  site. The cache-validity edge set keeps null imports
  ([§7.6](#76-dependency-record-and-validity)); over-invalidation there is
  harmless.

**Refusal by a failed prelude** (review of 2026-10-01; REPL §14.5, spec
§8.8.1). An implicit import must refuse against a failed prelude as an
explicit `(import [prelude [*]])` does through the Pass-0 fail-fast.
`inject_prelude_if_needed` loads the prelude when it has no table, and the
dependency wait then refuses a module whose prelude fails. When the prelude
already has a table, a failed rebuild's fresh, empty one included, it loads
nothing and refused nothing, so a dependent compiled against that table and
failed on its own names.

- **Rule.** When the prelude stands `Failed` in the scheduler, the injection
  refuses a module whose fallback bit is on through `refuse_failed_dependency`,
  recording the prelude as its failure and refusing dependency. The module
  then waits ([REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock)).
  This holds at a whole-file rebuild and at a fresh load, so a restart and
  the session end the same way.
- **Cycle exception.** A module that the failed prelude reaches is on a cycle
  with it, not a dependent of it. The injection does not refuse it, and the
  reload executor's waiting check does not hold it
  ([REPL lifecycle §1.2](repl-lifecycle.md#12-poll-and-reload), Waiting).
  It proceeds as at a fresh load: it compiles when it names no prelude name,
  and otherwise cycle precedence at the failure exit names the cycle. The
  reach is the one this section's failure-exit walk computes; no second walk
  is added.
- **Barrier unchanged.** The refusal reads the prelude's settled state; it is
  not a barrier wait, so the deadlock the barrier bullet describes cannot
  arise.

**Reach the static gate does not see.** The static walk follows loading
imports only, because its closure is also the barrier's members. At a fresh
load, a module `x` with the bit on that the prelude reaches only through
`export` or a qualified reference, directly or through other modules,
therefore compiles against the in-flight prelude. Either:

- `x` compiles. Then the publication check refuses the first member of the
  cycle that publishes after the other members' edges are live, the
  prelude's cluster at the latest (§6.11 exactness), naming the cycle; or
- `x` fails in its own source, typically on a prelude name the in-flight
  prelude does not yet hold. Spec §8.5.4 item 6 requires the cycle here, not
  the unresolved name.

The second case is closed by **cycle precedence at the failure exit**. The
exit that records a failed whole-source attempt's dependencies
([REPL lifecycle §1.2.1](repl-lifecycle.md#121-failure-dependencies)) also
asks, for a module `A` with the bit on, whether the prelude reaches `A`:

- **The walk.** It starts at the prelude and uses the static gate's file walk:
  resolve, read and parse each file, with an unreadable or unparseable file a
  leaf. From each file it follows the edges §1.2.1 extracts from an attempt's
  forms:
  - `import` targets that load and `export` targets, resolved through the
    file's declared children;
  - the module of each qualified symbol written outside reader-quoted data,
    substituted through the aliases that file declares: its import aliases,
    resolved through its declared children, and its `mod` short names.

  Prelude edges are not followed; the walk starts there.
- **Aliases come from the walked file.** A walked module's Pass 0 writes the
  same aliases to the session carrier, but it may not have run when the
  failing module's exit fires. The walk therefore collects each parsed file's
  aliases into a walk-local set, with the keys and targets Pass 0 derives,
  and substitutes through the one `cranelisp_types::substitute_module_alias`.
- **A qualifier through another module's mount resolves at the fixpoint.**
  Spec §8.4.4 export mounts are public aliases (S124), so a file's qualifier
  can read an alias that another file declares. Spec §8.5.4 item 6 requires
  such a qualified cycle to be reported. The walk must therefore not depend
  on the order in which it visits files:
  - A walked file's qualifier that does not substitute to a module file stays
    *pending*. The walk does not drop it as a leaf.
  - The walk also follows an edge from the writing file to the qualifier's
    owner. The owner is the longest proper prefix that resolves to a module
    file (`p` for `p.s`). Spec §8.4.4 steps 2–3 resolve the mount there, so
    the qualifier depends on the owner.
  - When a visit adds aliases, the walk substitutes every pending qualifier
    again through the enlarged set. A qualifier that now names a module is
    followed as an edge from the file that wrote it.
  - The walk stops when the queue is empty and no pending qualifier
    resolves. The alias set only grows and the qualifiers are finite, so the
    walk terminates. Its result is the least fixpoint, which does not depend
    on queue order.

  - A substitution can reveal another owner: with `p` mounting `q` as `s`
    and `q` mounting `x` as `t`, `p.s.t/y` substitutes to `q.t/y`, whose
    owner is `q`. The walk follows that owner as an edge from the writing
    file, as it follows the first, and keeps the rewritten qualifier
    pending.

  A name-less mount stays no edge (§6.13): the cycle runs through the
  qualifier, not through the export. *As built at `2dec7450`:* the pending
  set, the re-substitution and the first owner edge. The revealed owner is
  not followed: a substitution that does not name a module file never
  enqueues its new owner, so a chain of mounts misses the cycle (`review` of
  `2dec7450`; ACT-1079, *The cycle walk*). It is not observable while
  ACT-1079's resolver refusal stands, and it is corrected with that
  resolver, with its module row (§6.13, *A qualified reference through a
  mount*).
- **The report.** When the walk reaches `A`, the attempt fails with
  `circular dependency detected: A -> prelude -> … -> A`, rendered by
  `scheduler::CycleError::render`, at the location of the error it replaces.
  Otherwise the original error stands.
- **Why only the prelude edge.** The premise is that every other dependency
  edge is a wait at a fresh load, so the scheduler reports its cycle before
  one member compiles against the other (§6.11). The prelude edge is the one
  no module waits on (the barrier bullet above). The premise holds for an
  `export` because §6.11's declaration readiness gate makes it a wait edge
  (ACT-1016 Face 2, built at `870aacd8`).
- **It changes a diagnostic, never an outcome.** The attempt has already
  failed, so an edge the walk over-approximates can mislabel a failure but
  cannot reject a program. The reader-quote shield, `cranelisp_types::quote_head`
  (the one classifier, as the expander uses it), keeps a qualified symbol in
  quoted data, such as a macro template, from counting. Principle 24's ban
  on identity scans does not apply: the walk derives no compile-necessary
  identity.
- **Declared children stay out of the walk**, as out of every cycle graph. A
  declared child of a prelude dependency that fails on a prelude name keeps
  its own error; that shape was ACT-1015's intake (an unconfirmed lead,
  since closed by `qa`), not a cycle.
- **Deterministic and mode-uniform.** The walk reads files and the failed
  module's identity, not scheduler or session state, so the report does not
  depend on interleaving. `--run`, `--link`, REPL startup and a restart share
  the fresh load and report one path.
- **Whole-source attempts only**, as the record. An increment that closes the
  cycle is refused by the publication check before it can fail otherwise.
- **Not taken:** following export targets and qualified references in the
  static gate. That would change the barrier's members or need a second
  closure. It would also make every module with the bit on parse the
  prelude's re-export closure on every load: thirteen stdlib modules today,
  which needs a session memo. The failure exit pays only when an attempt
  fails.

**Outcome for ACT-1014's shape.**

- **Reach through an import.** A save that adds `(import [x [one]])` to the
  prelude, while `x` has the bit on:
  - the prelude's rebuild is refused at the static gate, naming
    `prelude -> x -> prelude`;
  - `x` and every other module with the bit on fail and lock on their
    rebuilds;
  - a restart on the saved files reports the same path at the entry's first
    cluster.

  Both refuse `(x/get (P 4))`.
- **Reach through `(export [x …])` or a prelude function calling `x/…`.** In
  the session:
  - the plan's pre-plan edges order the prelude before `x`;
  - the prelude's rebuild publishes, because `x` is a later member whose
    edges are not yet settled (§6.11);
  - `x`'s rebuild is refused by the publication check, naming
    `x -> prelude -> x`;
  - the order check's follow-on rebuilds the prelude with its dependents. The
    prelude fails through §6.11's Pass-0 fail-fast on the failed `x`, which
    carries `x`'s refusal naming the cycle. A qualified reach already fails
    this way;
  - `x` is rebuilt again. If it names a prelude name, it fails on that name,
    and cycle precedence reports `x -> prelude -> x`. Otherwise it compiles,
    because a module does not wait on the prelude.

  The save ends with the prelude failed and the cycle named, and with `x` as
  a restart leaves it.
- **A save of `x` that drops its null import (the helper end),** while the
  prelude reaches `x` by `export` or `x/…`:
  - the pre-plan edges order `x` first. `x` publishes, because the prelude is
    a later member, and the prelude is refused, naming
    `prelude -> x -> prelude`;
  - the follow-on for `x` orders the component `[prelude, x]`. The prelude
    publishes, and `x` is refused, naming `x -> prelude -> x`;
  - the follow-on for the prelude fails it through the Pass-0 fail-fast, with
    `x`'s refusal. `x` then compiles.

  The save ends with the prelude failed and locked, the cycle named, and `x`
  compiled. The save that restores the null import rebuilds `x` without the
  edge and then the prelude, and both are accepted.
- **Restart parity.** A restart is a REPL start on the saved files, the
  entry's backing file included, and it ends each module as the session
  does. The session's `import` of `x` was a turn, which regeneration wrote
  into the entry's file, so the restart loads `x` through the entry at
  startup, inside the whole-world wait, and the failed load's record
  classifies what fails. The prelude is refused and names the cycle. `x`
  compiles unless it names a prelude name, because at a fresh load it
  publishes before the prelude's edges are live (§6.11, Exactness). QA's
  restart probe confirms `x/one` compiles (ACT-1014).
  - **Not a code turn after startup.** A restart modelled as startup
    followed by an importing turn is not a restart since S127-Q3: a refused
    turn unloads every module it registered, `x` included, so it ends with
    both modules refused where the session keeps `x` compiled
    ([load drive §2.3](s127-module-load-drive.md#the-code-turn-refused-as-that-input-only)).
    The helper end's restart leg starts on an entry file that holds the
    import. Falsifier: that startup refusing `x` too, which returns the
    parity to `design`(int).
- **With `x` null-importing the prelude** and naming no prelude name, the
  session and the restart accept every form of reach.

**Superseded.** The 2026-09-29 reach rule, which kept a fallback edge only
for a module outside the prelude's reach on the strength of spec §8.8.2's
order, is retracted by the ruling. Fixtures whose prelude imports a module
with the bit on are cyclic under the ruling; `qa` holds the census.

**Cost.**

- **The static gate.** A module with the bit on now walks the prelude's file
  and its import closure once per cluster fingerprint. The stdlib prelude
  imports nothing, so that is one parse.
- **Cycle precedence.** A successful attempt pays nothing. A failed
  whole-source attempt with the bit on pays at most one read and parse of
  each file the prelude reaches. A fresh load already parses those files once
  to load them.
- **Measurement.** The full suite's wall time; a material rise refutes the
  claim. `dev`'s single run at the implemented source reported 113.8 s under
  nextest, against the standing figure of about 170 s, so the claim stands.

**Grade: asserted with a named falsifier**, as §6.11. Falsifiers:

- after a completed load, turn or plan, the prelude's live table reaches a
  module whose bit is on, both modules' latest attempts having compiled. A
  failed attempt's table keeps its Pass-0 declarations, so a failed prelude
  that still exports `x` does not refute the claim;
- a failed fresh load whose files put a module with the bit on on a cycle
  through the prelude reports another error for that module.

**Module evidence (`dev`).** Arm each row RED on the pre-fix source where its
seam exists.

- The predicate: a module with the bit on has the prelude edge whether or not
  the prelude reaches it; a module holding `(import [prelude []])` has none;
  `(import [prelude [x]])` is an edge; a null alias import is none.
- The static gate, over a temporary project whose prelude imports `x` with
  the bit on: the roots `prelude`, `x` and a third module with the bit on each
  report the cycle, starting where the walk enters it: `x -> prelude -> x`
  from `x`, `prelude -> x -> prelude` from the others. With `x`
  null-importing the prelude, none does. The barrier's members for a root with the bit on and no imports
  exclude the prelude.
- The publication check:
  - a prelude generation re-exporting `x` with the bit on is refused;
  - with `x` null-importing, it is accepted, and so is an increment in `x`
    (probe N2);
  - a prelude generation that imports a null-importing module and publishes
    a definition is accepted (face C).
- Cycle precedence, over a temporary project in which `x`, with the bit on,
  fails on a bare prelude type:
  - with the prelude reaching `x` through `export`, and through a function
    calling `x/…`, the failure reports `x -> prelude -> x`, not the name;
  - with the prelude exporting `a` and `a` importing `x`, it reports
    `x -> prelude -> a -> x`;
  - with the prelude exporting `a`, `a` null-importing the prelude and
    reaching `x` only as `y/one` through `(import [(x y) []])`, and no alias
    in the session carrier, it reports `x -> prelude -> a -> x`;
  - with `x` null-importing the prelude and failing on another missing name,
    that name's error stands.
  - Over-reach negatives, each keeping `x`'s own error:
    - the prelude names `x/one` only inside a quoted macro template;
    - `x` is a declared child of a module the prelude exports.
  - Mount reach (built at `2dec7450`). The prelude imports `p [z]` and
    calls `p.s/y`, and `p.cl` declares `(export [(x s) []])`. The walk
    reports `x -> prelude -> x`. A second leg has a prelude that writes
    `p.s/y` without importing `p`, and reports the same cycle through the
    owner edge. As controls, with `p`'s mount targeting another module `w`,
    or with the mount absent, `x`'s own error stands.
  - Chained mount (with ACT-1079's correction; RED on `f95f0a3a`). The
    prelude writes `p.s.t/y`, `p` mounts `q` as `s` and `q` mounts `x` as
    `t`. The walk reports the `x` and prelude cycle whichever file it visits
    first.
- The plan: a save of a null-importing `x` orders `x` before the prelude and
  both succeed (probe N3); a save of the prelude succeeds (probe N4).
- The helper end:
  `src/session_v4/persistence_tests.rs::helper_save_dropping_its_prelude_opt_out_is_refused_as_a_cycle`.
  It is re-realised to ACT-1014's repaired condition. It covers `export` and
  `x/one` reach in both directions: the helper end, and the twin leg in
  PD-4's direction.
  - Its `export` variant was RED on `d056842f…` in both directions, for the
    unresolved name. All four legs are GREEN on `f0d1006f…`. Each closing save
    names `x -> prelude -> x` and ends with `x` compiled and the prelude
    refused, which matches an in-process `no_cache` restart. Its restart leg
    is re-fixtured in S127 to start on an entry file that holds the import
    (*Restart parity* above).
  - The kept-bit plant turns it RED, and so does the fail-fast planted
    absent.
  - ACT-1014 assigns the staged-edge plant to the seam row
    `worker::tests::publication_cycle_follows_the_staged_module_s_own_prelude_edge`.

End to end:

- `tests/repl_persist.rs::prelude_save_importing_prelude_dependent_module_agrees_with_restart`;
- the ruled cells PD-1 to PD-3, PD-4 (export reach), PD-5 (qualified reach)
  and the control PD-4c
  ([QA allocation](../../tests/plan/s122-evidence-delta.md#design-residuals--adjudication-2026-09-30));
- face C's fresh-load witness, the repaired
  `tests/repl_watch.rs::watch_errors_block_evaluation_no_last_known_good`.
  Whether it also gets a cell in every mode is `qa`'s decision.

### 6.13 Import and export entries and export mounts (S124)

**Status: landed at `42e6d929` (rows D3, D10); the two regeneration
corrections (*Regeneration*) at `74aa7a52`.** A qualified reference through a
mount whose owner is not loaded is designed below and joins S125's
focus band (defect 1079;
[S125 §5.4](s125-binary-clean.md#54-a-reference-through-a-mount-loads-its-owner-1079)
confirms the mechanism in source). The carrier is packet
row D3 ([import and export entries](../arch/interfaces.md#import-and-export-entries)):
a names list is `None`, `Glob` or `Specific` of `ImportEntry` values, each a
`Name { source, local }` or a `MemberGlob(parent)`, and `ExportSpec` gains its
mount `alias`. The frontend is the only producer and derives `local`
([frontend modules §2.2](../frontend/modules.md#22-the-bound-name-is-derived-here-once)).
This section is the binary's side. It lands as the consumer step of D3's
callee-first migration, with D3's cache-schema bump, and corrects ACT-0997,
ACT-1055 and ACT-1056 together.

**Installation (`src/imports.rs`).**

- **Per entry.** A specific list installs each entry in source order. A `Name`
  entry reaches the candidates of `source` in the source module, with the
  existing existence, visibility and subtree checks, and binds each under
  `local`. A `MemberGlob` entry projects the parent's public members as today
  and binds each under its bare member name. The exposures of one list are the
  union of its entries' exposures; duplicates deduplicate in
  `expose_candidate` and distinct sources coexist (§8.6.4).
- **No written spelling is read.** The installer never binds `source`, and
  never derives a bare name from it. Binding a dotted entry under its dotted
  spelling (ACT-1055) therefore has no code path.
- **Import and export share it.** The same per-entry collection serves both;
  they differ only in visibility and in the export's declared-export record,
  which records each entry's `local` (§6.7).
- **Locations.** The carrier holds no per-entry span, so an installer error
  (not found, not public) is located at the spec. The frontend's own entry
  errors are located at the element.

**Name-less specs are one rule for both forms.** `(import [m []])` loads
nothing and registers only its alias (spec §8.3.6, §8.3.7). `(export [m []])`
and `(export [(m a) []])` follow the same rule (§8.4.0): the export handler
registers the mount, if any, and loads nothing. A bare `(export [m []])` is
therefore a definite no-op: it re-exports nothing, registers no mount, loads
nothing and is not refused (spec §8.4.4, as ruled under S124-Q4). Every predicate that asks
whether a spec loads (the handlers, the reload edges and test selection) reads
one helper over either spec, so imports and exports cannot answer
differently. A qualified reference through a mount auto-loads its
target (spec §8.5.4), as one through an import alias does. The dependency
record still keys every export target, as it keys every import (§7.6).

**A qualified reference through a mount loads the mount's owner** (ACT-1079;
designed S124 W8, not scheduled: the user has not pulled ACT-1079 into S124).

- **Rule.** Spec §8.5.4 makes a qualified name self-sufficient, and §8.6.6
  resolves a mount at the longest dot-separated prefix that is a known module,
  then restarts on the rewritten path. A reference therefore loads each owner
  its resolution needs, in turn, and never fails because an owner was not
  loaded. For `p.s.t/y`, with `p` mounting `q` as `s` and `q` mounting `x` as
  `t`: `p` loads, `p.s.t` becomes `q.t`, `q` loads, `q.t` becomes `x`, and
  `x` loads.
- **Where.** The qualified-reference gap protocol (§6.3), at
  `drive_module_dep`, which both gap paths reach. When a gap's module path
  resolves to no module file, the driver loads the owner instead: the
  longest proper prefix that resolves to a module file, by the same rule the
  §6.12 walk uses. The cluster retries from the top, as after any gap, and
  resolution substitutes through the now-loaded owner's mounts. A path with
  no file-backed prefix keeps today's located "not found" refusal (spec
  §8.5.4 item 3). Each owner load is an ordinary dependency edge, so a cycle
  through an owner is reported like any other.
- **Termination.** Each retry loads a module not loaded before, and modules
  are finite. A rewritten path that names no file and whose owner is already
  loaded with no mount for the next segment is the refusal. The §8.6.6
  depth limit bounds the substitution itself.
- **No inter-crate change is assumed.** The gap already names the rewritten
  path (`q.t` in ACT-1079's subject B). If typecheck turns out to report such
  a path as a hard error instead of a gap, that is a return to `arch`, not a
  binary work-around.
- **The cycle walk.** The §6.12 walk's revealed-owner edge lands with this
  correction, because only then is it observable.
- **Evidence.** ACT-1079's REPRO-1079-a to -c and its two `dev` module rows:
  a path whose file-backed prefix declares the mount resolves with that
  prefix unloaded, and through two mounts; the walk visits a revealed owner.

**Export mounts — the writer** ([alias contract](../arch/module-alias-scoped-lookup.md)
§5.1; `arch` names the binary as its owner).

- **One function, two routes.** One crate-private function checks a
  module's mount and answers the entry to write: a `Public` alias entry under
  `cranelisp_types::module_alias_key(<exporting module>, <alias>)`, targeting
  the module the spec resolves to through §6.9's resolver. The fresh
  route calls it from the export installer, once every module of the form is
  loaded, and writes the mounts with the names, after every check (S130,
  [band §24](s130-src-defects.md#24-a-refused-import-of-several-modules-keeps-its-first-half-im2)).
  The restore route calls it from the declared-alias installer, which now reads the
  restored table's `exports` beside its `imports` and `submodules`. A
  whole-file rebuild's session-state reset removes the module's mount keys
  with its import-alias and submodule keys.
- **Declaration errors are raised here.** This check is the declaration
  seam §5.1 names. It refuses, located at the spec:
  - a mount alias equal to a child the module declares (`mod` or `mod-`),
    read from the declared children, so the order of the `mod` and `export`
    forms does not matter;
  - a mount alias already held by a mount of the same module to a different
    target, in this form, an earlier form or an earlier REPL turn.

  A repeated mount to the same target is idempotent. Each refusal is a
  §8.6.4-family error and fails the attempt like any other Pass-0 error.
- **One key mint.** The import-alias writer's private `alias_key` helper
  deletes in this change-set, so both alias writers key through the
  types-owned mint (§12.1 reject 4, §16.0).
- **The index path writes no mount.** Its isolated tables never write live
  session state ([index-worker isolation](index-worker-isolation.md)).
- **Lookup is unchanged.** No probe, precedence or visibility rule is added.

**Other consumers.**

- *Regeneration (`src/save.rs`).* The rule is that a regenerated names list
  binds exactly what its specs bound (REPL §15.4 rule 1). Import and export
  share the entry renderer.
  - **Entries.** A `Name` entry renders as its `source` when `local` equals
    `cranelisp_types::bare_member_name(source)`, and as `(source local)`
    otherwise, so `Shade.Blue` and `Some` keep their written form and a
    rename keeps its rename. A `MemberGlob` renders as `Parent.*`.
  - **A lone `*` entry renders as `(* *)`.** `[*]` is the glob only when `*`
    is the list's sole element (spec §8.3.2), so a `Specific` list whose one
    entry would render as `*` renders it in rename form. In a list of two or
    more entries `*` renders bare; spec §8.3.2 reads it there as the operator.
    The earlier design omitted this distinction. Under it,
    `(import [m [(* *)]])` regenerates as the glob `(import [m [*]])`, and
    the same error widens an export.
  - **Merging specs for one module and alias.** A glob and a specific list
    stay separate. Each module and alias gets at most one glob group and at
    most one list group. The specific entries concatenate into the list
    group, with equal entries removed. A name-less spec contributes nothing
    to the group that already exists for that module and alias. When no
    group exists it forms a list group, which renders as `[]`. Each group
    renders as its own pair, in the order it first appeared. Two pairs for
    one module are valid (spec §8.3.9, §8.3.10), and their effects union
    (§8.3.11). The earlier design let `Glob` absorb the list, which drops
    every rename: `(import [m [*] m [(f g)]])` regenerated as
    `(import [m [*]])`, so `g` was unbound after a restart. A glob cannot
    absorb a list and keep its effect. A rename binds a local name that the
    glob does not bind, and the entries cannot share the glob's list,
    because there `*` would read as the operator.
  - An export with a mount renders `(m alias)` as its specifier. Export
    specs are rendered one pair per spec and are not merged.
- *Restore (`process_form/cache_restore.rs`).* The re-export dependencies it
  derives from `exports` carry the entries unchanged, and the mounts install
  through the writer above.
- *`/imports` (`session_v4/lifecycle.rs`).* Each binding's synthesised spec
  holds one `Name` entry whose `source` is the binding's source symbol and
  whose `local` is the bound name.
- *Test selection.* A specific list is an edge exactly when it has an entry;
  the list-level member glob it matched is gone.
- *Dependency record and reload edges.* Unchanged apart from the name-less
  rule above.

**An import alias and a mount sharing a spelling** (spec
[§8.4.4](../../spec/08-modules.md#844-module-mounting-on-export), "Import
alias and export mount sharing a spelling", and §8.6.4; user ruling S124-Q4,
candidate B, 2026-11-17). An import alias and an export mount of one module
are stored under the same key, `module_alias_key(<module>, <alias>)`, and the
lookup holds at most one entry per key
([alias contract](../arch/module-alias-scoped-lookup.md) §2.1–§2.2). The two
writers enforce the mixed pair together:

- **Different targets refuse.** Each writer reads the other family's
  declarations from the module's records (`imports` and `exports`), so the
  refusal does not depend on form order, the REPL turn or the route. Targets
  are compared as the modules §6.9's resolver yields, never as spellings. The
  refusal is a §8.6.4-family error located at the second declaration, and it
  fails the attempt like the mount refusals above.
- **Equal targets form one public route.** The key holds one entry, and its
  visibility is a function of the declarations, not of write order: it is
  `Public` exactly when the module mounts the spelling. The mount writer
  writes `Public` over an equal-target import alias; the import-alias writer
  never lowers a `Public` entry. The restore route therefore yields the same
  entry as the fresh route whichever family its installer reads first, and a
  whole-file rebuild reinstalls whatever the saved source declares.
- **Regeneration keeps both forms.** The import and the export are separate
  records in `imports` and `exports`, and each re-emits in its own section
  (§1.3 of [session persistence](session-persistence.md#13-section-order)),
  so the pair round-trips as written.
- **Prerequisite.** The import-alias writer's own duplicate-alias refusal
  (`qa` lead R-A2; spec §8.6.4, two import aliases binding one alias) lands
  in the same change-set, because the mixed-pair branch reads the import
  family as a set of single routes.

The mount writer does not land without the mixed-pair branch: without it, the
later writer replaces the earlier entry under the shared key, and the alias is
silently rerouted. Two private routes and one public route under one spelling
were not chosen (candidate C) and have no shape here.

**Impl identity under a renamed import (ACT-0997; packet row D10, approved 2026-11-17).**
Today, regeneration labels an impl from its settled trait and type names, but
the live turn and rehydration label it from the head as written. Under a
renamed import the two labels differ, so every later regeneration of the
module would be refused. The fix is that every route reads the identity from
one record.

- **Determinant.** The writer's `WrittenTraitImpl` is the determinant. It
  holds the settled pair and, under D10, the head's `authored_label`. It is
  the one carrier present on every path, including a cache-restored table
  that nothing typechecked. A route first gets the form's label from
  `TraitImpl::authored_label()`. It then makes one keyed read of the module's
  records by that label, and takes the identity from the matching record's
  settled pair. No route resolves a head name again
  ([Principle 24](../arch/principles/24-resolve-once.md)), and none reads
  `CheckResult`. The label is the head as written, each reference with its
  written qualifier, taken before the higher-kinded rewrite; it is compared
  for equality only and is never an identity or display source
  ([approved changes, D10](../arch/interfaces.md#approved-changes-not-yet-in-source-s124)).
  The binary's own derivation (`definition_result_symbol`'s `impl` arm with
  `impl_echo_type_name`) drops both qualifiers and is deleted, not moved.
- **Routes.**

  | Route | Form | Record | Paths served |
  |---|---|---|---|
  | Live turn: the staged introspection record, the turn receipt and the definition result | the turn's built `impl` | the staging table's record, which typecheck upserts on success | REPL turn, fresh file load, whole-file rebuild on reload |
  | Rehydration (`save.rs::rehydrate_introspection_from_source`) | the backing file's `impl` forms, built as today | the table's persisted records, which carry the label | cache restore, fresh declaration load |
  | Regeneration (`save.rs::generate_definitions`) | — | the module's records, enumerated | every path |
  | Definition echo and impl lookup (`src/repl/format.rs`) | — | the record named by the result's identity | every path |

  The rebuild prologue and the redefinition gate already key records by
  `trait_impl_key` over the settled pair, and they do not change.
- **A form matches exactly one record, or none.** This is `arch`'s rule for
  D10 ([approved changes](../arch/interfaces.md#approved-changes-not-yet-in-source-s124)):
  the label is not part of a record's key and nothing makes it unique within
  a writer, so a form matches only when exactly one of the writer's records
  carries its label. None or several is no match, reported, and never a pick.
  The keyed read therefore returns one of three answers (one record, none,
  several), and each route maps the last two to the same outcome:
  - *Rehydration* leaves the form unkeyed, skips it, and §2.4.3 reports what
    is then unrendered.
  - *The live turn* raises its located invariant error at publication, like
    the turn receipt's existing one.

  No fixed file scope should produce several: §8.6.5 rejects a second impl
  under one head as ambiguous, and §8.6.4 forbids re-pointing an alias. That
  argument is asserted, not measured; its falsifier is either report firing.
  No uniqueness check is added at `upsert_written_trait_impl` (rejected in
  the row: a restored sidecar bypasses upsert, so the read needs the rule
  anyway).
- **Live-turn timing.** The record exists only once the cluster has checked.
  The build stage therefore keeps the form's label for each staged impl
  record. Publication derives the key from the staging table's record, which
  is the defer shape of
  [Principle 26](../arch/principles/26-record-from-settled-state.md), under
  the exactly-one rule above.
- **The identity is the settled pair, held injectively.** The bare
  `Trait.Type` rendering drops each name's module. It is therefore already
  shared by `(impl Show Box)` for a local `Box` and `(impl Show lib/Box)`
  written in the same module, and a rename makes that case ordinary:
  `(import [lib [(Box B)]])` beside a local `Box`. The introspection key, the
  receipt and the result therefore hold the settled pair through an injective
  rendering, and the types crate already mints one (`trait_impl_key`).
- **Human-facing output.** The `impl <trait> for <type>` echo and the §2.4.3
  refusal render each half, qualified by its own module (REPL §1.1
  canonical-home qualification), from the record's settled names. They do not
  parse the key. The echo's current re-resolution of each bare half in the
  asking scope is removed for impls. Under a rename it misnames the type, or
  finds a different same-named one.
- **Regeneration enumerates the records alone.** Rows 1 and 2 of
  [session persistence §12.3](session-persistence.md#123-enumeration) add no
  identity that row 3 lacks. A shell written in the module has its record
  there, and an impl has an introspection record only once it has published,
  which writes its record. Both rows are therefore removed, with row 2's
  form-head discriminator
  ([Principle 7](../arch/principles/07-single-source-of-truth.md)). A
  record-less impl found while building is a defect to report, not a reason
  to keep them.

**Evidence (for `qa`).** The committed REDs of ACT-0997, ACT-1055 and
ACT-1056, the mount-collision negatives §8.4.4 owes, the S124-Q4 mixed-pair
cells (equal targets compose, different targets refuse) in both declaration
orders, and ACT-0997's impl-identity cells. The impl-identity cells are a
renamed type import and a renamed trait import, each persisted with a later
definition and then cold-restarted. Each cell also shows the definition echo
naming the canonical type. `dev` unit rows:

- impl identity: a local `Box` and an imported `Box` renamed to `B` are two
  impls in one module, and both regenerate;
- a qualified head and a bare head of the same spelling are kept distinct;
- an impl whose form has no matching record is not rehydrated;
- two records carrying one label are no match on both routes: rehydration
  leaves the form unkeyed and reports it, the live turn raises its located
  invariant error, and neither record is picked. The records are planted
  directly in the table, because no fixed source produces them; the
  one-record control keys the form.

Further unit rows: a
mixed list installs every entry; a dotted entry binds its member and not its
dotted spelling; a rename binds `local` only; a mount installs on both routes
and is removed by a rebuild; each collision refuses regardless of form order;
an import alias and a mount to one target leave one `Public` entry in both
orders and on both routes, and to different targets refuse in both orders; a
second import alias for one spelling refuses (R-A2); a name-less export loads
nothing and a bare `(export [m []])` is accepted with no mount; regeneration
round-trips each entry shape and the equal-target pair.

**The two regeneration corrections** (built at `74aa7a52`). The merge and
the renderer in `src/save.rs` follow the *Regeneration* rules above. The unit
rows are at `generate_imports` and `generate_exports`. Rows marked RED fail on
`42e6d929`; the controls pass there and after:

- RED: `m [*]` merged with `m [(f g)]` renders both pairs in the order they
  first appeared, for both input orders. RED: `m [*]` with `m [f]` renders
  both pairs. Control: two equal lists render one pair;
- RED: a lone `Name("*", "*")` renders `[(* *)]`, for an import and for an
  export. Control: `[+ *]` renders unchanged;
- control: a name-less spec merged with a glob, and merged with a list, adds
  no pair.

The e2e cells for `qa` to allocate are REPL persistence cells, run cold
after a restart on the regenerated file:

- **Rename survives a glob.** `m.cl` defines `f`. The turn
  `(import [m [*] m [(f g)]])` is followed by `(defn h [] (g))`. After the
  restart, `h` evaluates. As a control, the same cell with the two pairs in
  separate `import` forms.
- **Selective `*` stays selective.** `m.cl` defines `*` and `other`, and the
  importer null-imports the prelude so that bare `*` is `m`'s. After
  `(import [m [(* *)]])` and the restart, `*` resolves and bare `other` is an
  undefined-name error. The export leg puts `(export [m [(* *)]])` in the
  backing module, and an importer of it does not see `other` after the
  restart.

---

## 7. Cache + linker orchestration (Decisions 34, 37)

The cache artefact is a module's own symbol table: `.meta.json` is the serialized
`SymbolTable<(), ()>` stamped with the schema version, beside the module's `.o`.
The nice worker writes both from `symbol_tables` alone; no parallel store of
programs or structures feeds it. `design/backend/module-caching.md` owns the
format and its versioning; int stamps and consumes it.

### 7.1 Cache-hit flow inside `register_module`

Per Decision 37 the cache-hit decision lives inside the recursive dependency flow,
not in a parallel orchestrator. `process_form/cache_restore.rs::try_cache_hit_load`
is its one entry point. Every dependency handler (import, export, `mod`, implicit
prelude) calls it before falling through to a fresh build, and it recurses into the
restored module's own imports, so cached and fresh modules mix in any combination.

```text
register dependency M:
  if M has a table and is published:  satisfied
  if M is registered (claimed elsewhere, or tabled and unpublished):  in flight
  if try_cache_hit_load(M):           # valid record (§7.6), .meta.json (+ .o unless generic-only)
    claim M                           # lost: in flight
    re-resolve M's platform declarations   # failed: miss, the claim passes to the fresh load
    install M's decoded table into a vacant entry
    publish M as typechecked-from-cache; the claim becomes M's restore,
      which owns M's held object load and M's end
    walk M's reference edges (§7.6.1), the prelude if M receives it,
      and the modules its lookup dependencies name (§7.6.2):
      each is installed, restored, registered fresh, or claimed elsewhere
      and waited on until its table exists
    enrol M's written trait impls and declared children
    end M's restore with the walk's result, then release M's object load
                                      # unwinding ends it as failed, then releases
  else:
    claim M and register it for a fresh typecheck

LoadObject(M) — run only by the holder of M's claim; claimable once M's load
is released, unclaimed and M has not failed:
  map M.o through cache::load_cached_object -> per-target addresses
  store each address in its GOT slot
  attach Code::Linker(shared Arc<Linker>) to each restored entry
  complete the claim: loaded, or failed with the load error

Step that runs compiled code (REPL expression turn, /run-tests, /run-all-tests;
--test's run_tests):
  wait until no cached object load is held, claimable or claimed
  if a cached object load has failed: report it and run nothing
  if shutting down with a load outstanding: report it incomplete and run nothing
  run
```

- **Tables before link; slot contents at run time.** Loading `M.o` binds each
  `__cranelisp_got_X` data symbol its code references to `X`'s GOT base, so
  `X`'s table must already be installed. The slot contents `X`'s own load or
  JIT fills may arrive later, because calls read another module's GOT at run
  time. Typecheck, fresh or restored, fixes each module's slot layout.
- **Table before readiness.** The decoded table installs before the scheduler
  registration, because that registration releases waiters that read it.
- **Restore before load.** The restorer holds `M`'s object load from `M`'s
  registration until `M`'s restore returns.
  - Every table that `M.o` references through a walked edge exists when the
    hold releases. The walk restores a cache-hit dependency and creates a
    fresh one's table synchronously, and waits for the table of one claimed
    elsewhere (*One claim per load*, *The walk waits for a claimed table*).
  - The hold is scoped to the restore: every exit path releases it. A walk
    that cannot obtain a referenced table fails `M` before the hold releases,
    so `M`'s load is never claimed against a missing table.
  - The walk borrows the restore, so the hold cannot be released before the
    walk returns. Binding it to an unused name would make that ordering depend
    on the binding's spelling.
  - Typecheck readiness keeps its position. Registration still releases
    signature waiters at once, and every reader sees the same scheduler state as
    before; only the load is deferred.
  - The walk never processes a cluster or waits on another module's
    typecheck. Its one wait is for a claimed dependency's table, which ends
    with a claimant section that itself never waits, so a hold always ends
    when its restorer's walk returns.
  - RR-1 face (i) was the unheld form: a worker claimed `a.o` between `a`'s
    registration and the walk's installation of its callee `c`
    (`tests/plan/s122-evidence-delta.md`
    [closing judgment](../../tests/plan/s122-evidence-delta.md#defects-and-questions-for-the-user)).
- **One load entry.** The scheduler grants a cached-object load only as a
  claim value that it alone can construct, and it grants none while the load
  is held. The object loader accepts only that value, so a load without a
  claim does not compile. The priority ladder's load item carries the claim;
  the macro recogniser obtains one by asking the scheduler (§6.8).
  - A claim request answers *claimed*, *loaded*, *pending* (held, or claimed
    elsewhere) or *unavailable* (not a cached-object state, failed, or
    shutting down). A caller that needs the object waits while the answer is
    *pending*, then asks again. After a hold releases it may take the claim
    itself; after another claimant's load ends it finds the object loaded, or
    the module failed. It never loads a second copy.
  - The wait is bounded: a hold ends with its restorer's walk, a claim with
    its load, and neither waits on another module's progress.
  - A claim ends exactly once. The loader completes it as loaded or failed.
    Dropping it uncompleted, including by unwinding out of a panicking load,
    fails the module with a load-abandoned error and wakes every waiter. No
    claimant, on any thread, can therefore strand a claim and hang a later
    wait. The scheduler failure is reported by the claim alone; the ladder's
    panic guard only keeps its worker alive. A failure completion acts only
    while the module is still claimed, so a claim that outlives a
    re-registration cannot fail the new registration. A loaded completion
    is not so guarded (*Claim and re-registration*, below).
  - The claim, the ladder's scan and the execution wait (below) read one
    classification of a module's cached-load state. A module that is not in a
    cached-object state, such as a fresh registration, is never *pending*.
    Whether a load is claimable depends only on this state, not on whether
    the module's object file is current.
  - A second concurrent load would also publish its own code owners over the
    first load's, dropping one mapping while GOT slots may still address it.
- **Load before execution.** A cache-restored module is typecheck-ready
  before it is in memory: registration publishes its signatures, and its code
  arrives only when its load ends. A fresh module is never in that state,
  because its in-memory notification precedes its typecheck-done transition.
  A REPL turn can therefore compile against a restored module whose load is
  outstanding, and its code then calls an unfilled GOT slot. That was RR-1
  face (ii)
  ([QA attribution](../../tests/plan/s122-evidence-delta.md#rr-1-face-ii--attribution-and-readiness-correction-evidence-2026-09-27)).
  - Before the REPL runs compiled code, it waits until no cached-object load
    is held, claimable or claimed and, since row DQ-2, until no load at all
    is in flight (*No load in flight*, below). At shutdown it returns an
    outstanding load as incomplete, never as readiness. The steps that run code are an expression
    turn's execution, the `/run-tests` and `/run-all-tests` commands, and
    `--test`'s `run_tests` ([test runner §6.1](test-runner.md#61-prepare)). For
    the test runner, the wait precedes test discovery; an eligible test whose
    code is still absent is reported as a failure, never skipped.
  - Running code requires a readiness value that only this wait returns, so
    a REPL execution step that skips the wait does not compile.
  - The wait is global over cached loads, not scoped to what the turn can
    reach. It needs no enumeration of a turn's runtime reach, whose
    completeness (§7.6.1) is only asserted, and it covers every cache-hit
    entry (table below). A turn may wait for an unrelated outstanding load;
    that wait is bounded as above.
  - A failed cached load refuses the step: the REPL reports that module's
    load failure and runs nothing (*No swallowed failures*). Because the REPL
    does not know whether the step reaches the failed module, the refusal
    repeats on every code-running step while the failure stands. It stands
    until the module is re-registered, as when its source changes, until a
    failed-module reset forgets it (*Forgotten failed load*, below), or until
    the session restarts. Definition, import and introspection turns are
    unaffected.
  - The wait holds no symbol-table guard and no REPL check-state lock, because
    the loads it waits for take them.
  - `--run` already waits for every module before executing, which is
    stronger: it also refuses on any failed module. The linked stub links statically and needs no wait. REPL and
    `--run` thus share one condition: no code runs before every cached load
    it could reach has ended (Principle 11).
  - Coverage by cache-hit entry. Every entry calls `try_cache_hit_load`, which
    registers the module, held, before it returns. A restore on the eval
    thread returns within the turn, before the turn's execution step. A
    restore on a pool worker returns inside the typecheck of the fresh
    dependency that reached it, which ends before the turn's typecheck can
    use that dependency's signatures.

    | Entry | Eval thread | Pool worker (fresh dependency) |
    |---|---|---|
    | `import` (`dependency::handle_import`) | covered | covered |
    | Qualified-reference autoload (`dependency::drive_module_dep`) | covered | covered |
    | `export` target (`dependency::handle_export`) | covered | covered |
    | `mod` and declared children (`dependency::drive_submodules`) | covered | covered |
    | Implicit prelude (`dependency::inject_prelude_if_needed`) | covered | covered |
    | Walk-nested restore (`cache_restore::register_cached_dependency`) | covered | covered |
    | Trait-home restore (`cache_restore::prepare_cached_trait_homes`) | covered | covered |

  - **Not covered (open residuals).** The former *fresh
    work still in flight* residual, a fresh module a restore walk registered
    after a cache miss, is closed by row DQ-2: the wait now covers every
    module in a typecheck pool.
    - *Forgotten failed load.* Every failed-module reset (after a failed
      dependency wait, a failed code turn, or a failed load's
      record at startup or for `/mod`) also resets a failed cached load, but it leaves the
      module's table installed, because the module was once terminal. A later
      step then no longer refuses, and a call into that module can reach an
      unfilled slot. This predates RR-1. Falsifier: force a cached load
      failure, trigger a failing dependency wait, such as an import of a fresh
      module that imports the failed one, then call into the failed module.
    - *Macro clause execution* is outside this wait, because a clause runs
      inside a typecheck. It was observed as R-MACRO-WARM and moved out of
      this list: it is covered below (*Load before clause execution*).
    - *Claim and re-registration* moved out of this list: it is designed
      below (*A claim ends inside its registration*).
- **No load in flight (row DQ-2; built S126 Phase 5 Wave 3; `qa` accepted,
  [S126 evidence delta §23](../../tests/plan/s126-evidence-delta.md#23-row-dq-2-adequacy-and-r24-property-4-2026-12-02)).**
  The execution wait covers every load that can still run compiled code, not
  only cached loads
  ([interfaces, row DQ-1](../arch/interfaces.md#the-driver-returns-quiescent-row-dq-1),
  *Row DQ-2*).
  - *Why.* A turn that names an unloaded module waits for it only to
    declaration readiness, so, with a cached-only wait, it could execute
    while a priority worker compiled the module's declared children and ran
    their macro clauses
    ([io integration §3](io-integration.md#3-open-gaps)). A load an earlier
    turn left compiling overlapped the same way. That broke the program
    driver's second caller obligation, that no other host thread runs
    compiled code during a call
    ([io integration §1.3](io-integration.md#13-no-other-host-thread-runs-compiled-code-during-a-call)).
    `--run` and REPL startup run code only after every load has settled; the
    REPL now matches them
    ([Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md)).
  - *In flight.* A registered module is in flight while it sits in a
    typecheck pool, queued, worked or blocked: `TypecheckFirst`,
    `TypecheckNext`, `TypecheckWorking` or `TypecheckBlocked`. That covers a published parent
    driving its declared children, a restored parent awaiting its children,
    a blocked module and a queued one. A module in `TypecheckDone`,
    `Complete` or `Failed` runs no more clauses for its generation: a fresh
    module notifies in-memory completion before it turns terminal, and a
    failure ends its attempt. The pool is the one classification; it needs no
    second flag
    ([Principle 07](../arch/principles/07-single-source-of-truth.md)). The
    classifier, `ModulePool::is_in_flight`, matches every pool explicitly, so
    a pool added later must be classified before the scheduler compiles.
  - *The wait* (`CompileScheduler::wait_execution_ready`). Under the
    scheduler lock it reads every module. A failed cached load anywhere
    refuses the step, checked before anything in flight is waited for.
    Otherwise the wait returns readiness when no cached load is outstanding
    and no module is in flight, and parks on `completion` while either
    remains. At shutdown an in-flight module returns as incomplete, as an
    outstanding cached load does.
  - *Which turns are refused did not change.* The wait refuses for one
    reason, a failed cached load, read by the classification above. A fresh
    module that fails before or during the wait is settled, not a refusal;
    whatever reported it before row DQ-2 reports it unchanged. Waiting longer
    can make the wait observe a cached load that fails during it. With the
    cached-only wait a turn could pass that load's failure in a race, and the
    next code-running step would then be refused. The rule and its report
    are unchanged; only the race went. A turn refused in the widened wait is
    one the cached-only rule refused in some interleaving, so the change
    needed no ruling from `spec`.
  - *The wait cannot deadlock.* Three facts carry it.
    - The REPL module is never in flight. The eval thread drives it without
      moving it out of its terminal pool (Invariant SW,
      [signature-body prepass](signature-body-prepass.md#invariant-sw--single-writer-single-orchestrator-per-module)),
      so the wait never waits on the module the turn publishes into. A load
      that waits on the REPL module through a whole-module edge is requeued
      at once, because a terminal module is ready for declaration
      (`block_for_typecheck`). A load that needs a name the turn has not
      published gets an unresolved name, not a wait.
    - No module in flight is driven by the eval thread
      (`register_dep_for_eval`). A queued or working module is driven by the
      priority pool. A module in `TypecheckBlocked`, a restored parent
      awaiting its children included, holds no worker: the sweep that runs
      when the module it waits on turns terminal or fails releases it,
      requeueing it or advancing the restored parent. The eval thread holds
      no symbol-table guard or check-state lock at the wait. The
      pool and the sweep together therefore drain each load to a terminal
      pool or `Failed`: a wait edge
      ends at a terminal module (requeued), at a failed one (fails fast) or
      on a cycle (detected and failed). REPL startup's whole-world wait
      already relies on this.
    - Every transition out of an in-flight pool wakes `completion`: the
      typecheck-done sweep, a failure, a completion and a restored parent's
      advance notify it. A transition that did not would leave the wait
      parked; rows E1 to E4 below park the wait first, so they detect a lost
      wakeup.

    The wait is bounded by the longest compile in flight. A macro clause that
    never returns holds the turn, as it holds REPL startup and `--run`.
  - *Cost.* A turn that loads a module with declared children returns after
    those children load. `/time` and `/mem` include that wait, because their
    windows contain the turn's evaluation; the `/mem` window then closes on
    a settled state. A turn may also wait for a load an earlier turn left
    compiling.
  - *Not chosen.*
    - Waiting for every module in memory, as REPL startup does. Its failure
      report returns any `Failed` module, which would refuse every code turn
      while any module stands failed, and so would change which turns are
      refused.
    - Raising the turn's dependency wait to in-memory completion. It covers
      only the loads the turn itself names, not one an earlier turn left
      compiling or a restore walk registered, and it would need a second
      wait at each dependency site rather than one at the execution point.
    - Narrowing the driver's postcondition to the call's own tasks. `arch`
      declined it with the row.
  - *As built*, all in the root crate, which has no baseline; no item was
    added to or removed from any crate's public surface, and no schema or ABI
    changed. `src/scheduler.rs` holds the wait,
    `pub fn wait_execution_ready(&self) -> Result<ExecutionReadiness,
    SchedulerError>` (formerly `wait_cached_loads_settled`, cached loads
    only), and the crate-private classifier `ModulePool::is_in_flight`.
    `ExecutionReadiness` has a private field, and the wait's ready arm is its
    one constructor. The production callers are
    `src/eval.rs::codegen_and_execute` and
    `src/session_v4/test_runner/run.rs::run_tests`; the consumers of the
    value are `pipeline::execute_compiled_expr`, which takes it by value, and
    the test runner's `prepare`, which borrows it. The test callers in
    `src/scheduler/tests.rs` and in the test module of
    `src/process_form/cache_restore.rs` assert the widened meaning.
  - *Evidence* (allocated by `qa`, accepted in
    [S126 evidence delta §23](../../tests/plan/s126-evidence-delta.md#23-row-dq-2-adequacy-and-r24-property-4-2026-12-02)).
    The module rows are in `src/scheduler/tests.rs` and park the wait on its
    own thread, confirming the park by a test-only counter before the
    transition:
    - E1. A fresh module in a queued pool parks the wait, which returns once
      the module turns terminal. Red before row DQ-2: the wait returned at
      once.
    - E2. A parent whose generation has published, driving a declared child
      in flight, parks the wait until both are terminal. This is the
      refuted path's scheduler shape. Red before row DQ-2.
    - E3. A module blocked on another in-flight module parks the wait until
      both are terminal. Red before row DQ-2.
    - E4. A fresh module that fails while the wait is parked lets it return
      readiness, not a refusal. Its detection proof is a planted wait that
      refuses on any `Failed` module, which turns it red. The cached-load
      refusal rows stay green.
    - E5. A module in `TypecheckDone` whose in-memory completion is unset,
      with no cached load, does not park the wait. A planted whole-world
      in-memory wait turns it red. This is the deadlock leg: a terminal
      module, such as the REPL's, is never waited on.
    - E6. At shutdown, a module in flight returns incomplete. Red before row
      DQ-2.
    - S1, the session-tier row (`src/eval/execution_wait_tests.rs`): a turn
      that names an unloaded `p` declaring `(mod c)`, with `c`'s compile held
      open by a test hook, does not reach `execute_compiled_expr` until `c`
      is terminal. Red before row DQ-2.
    - End to end, `qa`'s cell
      `s126_declared_child_macro_mem_is_settled_before_code_turn_returns`
      (`tests/repl_load_quiescence.rs`), a REPL turn naming a module whose
      declared child's macro clause sparks, was red 10 of 10 before row DQ-2
      and is green on it. The REPL cells of §6.11's row 1, where a child
      imports `super`, stay green as the deadlock regression in a real
      session.
    - With these rows, safety register R24 property 4 is `unconstructable`
      at the execution point for the REPL and the test child
      ([safety invariants](../arch/safety-invariants.md), R24). That the wait
      suffices stays asserted, with
      [io integration §1.3](io-integration.md#13-no-other-host-thread-runs-compiled-code-during-a-call)'s
      falsifiers.
- **Load before clause execution (R-MACRO-WARM; designed 2026-12-03; built
  in S126 Phase 5, uncommitted; `review` pending).** A macro clause is
  compiled code that runs during a typecheck, so the execution wait cannot
  cover it. Before the cluster recogniser runs a clause, it claims or
  awaits the cached-object load of every module the clause can reach
  (§6.8). `SymbolTableMacroResolver::recognize` calls `settle_clause_reach`
  once it has recognised a macro, and `settle_cached_load` settles one
  module (`src/process_form/macro_resolution.rs`).
  - *Why.* A clause restored in `c` called `p/f` through a slot that still
    held 0, because the recogniser awaited only `c`'s load. Every warm launch
    crashed the compiler; cold and `--no-cache` runs exit correctly
    ([S126 evidence delta §27.8](../../tests/plan/s126-evidence-delta.md#278-addendum-the-returns-r-macro-warms-attribution-and-the-checkpoint-list-2026-12-03)).
    A fresh home has the same gap: a clause compiled at a fresh `c`'s
    checkpoint can call a restored `p` whose load has not run.
  - *The reach.* The reach starts at the macro's home module and adds the
    reference edges of each module it reaches, transitively
    ([§7.6.4](#764-reference-edges-and-the-covered-trace-set-row-b10)'s
    one enumerator, read from the live table; Principle 07). The restore
    walk relies on the same edges to install the tables an object links
    against. Each module is visited once, so a module cycle ends the walk.
    The edges of a fresh module are followed too, because fresh code can
    call restored code. The expanding module itself is never asked for a
    claim, because it is fresh.
  - *Order.* A module's load is settled before its edges are read. A module
    still held is inside its restore walk, which may not yet have
    registered its own edges.
  - *Each module's answer.*
    - *Loaded:* continue.
    - *Claimed:* load it on this thread and complete the claim before
      asking about the next module. The recogniser never holds two claims,
      and never waits while holding one.
    - *Pending:* wait, then ask again. This is the existing claim-or-await,
      unchanged.
    - *No cached load:* the module is fresh or installed by the session.
      There is no load to wait for, so continue.
    - *Refused:* the load failed, or the scheduler is shutting down. The
      expansion fails with the aborted-expansion diagnostic, naming the
      module and its load failure, and the clause does not run (*No
      swallowed failures*).

    The scheduler's answer, `CachedLoadAnswer` in `src/scheduler.rs`,
    carries *no cached load* (`NoCachedLoad`) and *refused* (`Refused`,
    with the scheduler's error naming the module) as separate variants;
    the split is interior. `claim_or_await_cached_load` does the waiting,
    so it never answers *pending* to the walk. The home module is the
    first module of the reach and follows the same rule; it replaced the
    recogniser's former gate on its home's clause code alone. A clause
    still missing after the walk fails as before.
  - *Fast path.* When the scheduler reports no cached load outstanding or
    failed (`has_unsettled_cached_load`), there is nothing to wait for and
    the walk is skipped. The check reads the same classification as the
    claim and the execution wait, not a second flag.
  - *Guards.* No symbol-table guard is held across a claim request, a wait
    or a load, because a load writes the tables. This is the borrow rule
    the home's load already keeps (§6.8, *Borrow scope*).
  - *Why it cannot deadlock.* Four facts carry it.
    - The recogniser holds nothing that a load or a restore waits for.
      A hold is scoped to a restore call, and a restore walk never expands
      a macro, so no hold is open on the expanding thread. A registration
      claim ends before its module's typecheck. A cached-load claim is held
      only while this thread runs its load, which waits on nothing. No
      table guard is held.
    - Every wait is for a hold or for another thread's claim. A hold ends
      when its restorer's walk returns. That walk never waits on a cached
      load, a typecheck or an expansion; its one wait is for a claimed
      table, and that claimant section never waits. A claim ends when its
      load returns. No wait therefore points at an expanding thread, and no
      wait cycle forms, however many modules the reach holds and whatever
      cycles the module graph contains.
    - The walk never waits for a module's typecheck or in-memory
      completion. A fresh module in the reach may itself be expanding a
      macro homed in the reach, which is the deadlock *Fresh dependency of
      a restored module* names.
    - Each wait is bounded as the existing claim's wait is, and the reach is
      finite and visited once.
  - *Not chosen.*
    - The home's load only: this is the defect.
    - The home's direct edges only: this misses `p/f` calling `q/g`.
    - The execution wait. Its in-flight set includes the worker's own
      module, and it waits on claimable loads without claiming them, so
      parked workers would starve the ladder.
    - Claiming or awaiting every outstanding cached load in the session.
      It is complete without the enumerator. But a refusal could not be
      scoped to the reach, so one failed load would refuse every expansion,
      including definition turns that never touch it. This is the
      extension to take if the enumerator's completeness is refuted.
    - Taking the reach from the GOT bases the backend linker bound for each
      object. This is exact for objects, but it needs a cross-crate item,
      and the enumerator already carries the fact.
  - *Residuals.*
    - *A fresh module in the reach whose code is not yet compiled.* The
      slot-layout key makes this rare, because a module whose dependency
      will build fresh misses (*Fresh dependency of a restored module*).
      It remains for a dependency already being built in the session, such
      as a reloaded one. Trigger: an aborted expansion, or a null-slot
      fault in a clause frame, after a reload of a module that a restored
      macro's clause calls.
    - *Forgotten failed load* (above) also reaches a clause.
  - *Evidence, in the module rows, written red first by `dev`(`src/`) and
    reported green with the fix.* They sit
    beside the `recognize` rows in `src/process_form/tests.rs` and drive
    the production walk, not a copy. A referenced load is held outstanding
    by having the test take its claim. The recogniser runs on its own
    thread, and the test confirms it parked with
    `await_claim_waits_parked` before completing that claim.
    1. `recognize_awaits_a_referenced_restored_load`: `c`'s macro reaches
       `p`, and `p` is registered from cache with its claim held by the
       test. `recognize` parks until the test completes the claim as loaded,
       and then returns the macro. Before the fix it returned without
       parking, so the park check failed within its bound and did not hang.
       This was the first red.
    2. `recognize_awaits_a_transitively_referenced_restored_load`: the
       reach is `c` to `p` to `q`, `p` is loaded, and `q`'s claim is held.
       `recognize` parks on `q`. Red before the fix.
    3. `recognize_refuses_a_clause_whose_reach_failed_to_load`: `p`'s
       cached load has failed. `recognize` returns the aborted-expansion
       error naming `p`. Before the fix it returned the macro.
    4. The negative leg, `recognize_does_not_wait_on_a_settled_or_fresh_reach`:
       every reached module is loaded or fresh. `recognize` returns without
       parking, and the parked count stays 0.

    Detection proofs, planted by `dev` and then reverted, each detected: a
    walk of the home only turns row 1 red; a walk of the direct edges only
    turns row 2 red; and a walk that treats *no cached load* as pending
    turns row 4 red within its bound.
  - *Evidence, end to end.* `tests/cache.rs::s126_macro_warm_cross_module_expansion`
    and its transitive twin,
    `s126_macro_warm_transitive_cross_module_expansion`, were red before the
    fix and `dev` reports both green with it. In the
    twin, `q.cl` defines `g`, `p.cl` imports `q` and defines `f` by calling
    `g`, `c`'s clause is `(SexpInt (p/f 1))`, and `app` is unchanged. The
    cold run and the `--no-cache` run exit 42. The warm run reports cache
    hits for `c`, `p` and `q` and exits 42. Before acceptance, the twin is
    run against the direct-edges plant, and it must be red there. If it is
    not, `q`'s load ended first and the twin does not measure transitivity.
    The R-MACRO-WARM cells cite this section.
  - *Assurance.*
    - *Structural:* only the scheduler grants claims, as for every load.
    - *Measured:* rows 1 to 4, with their plants, and the two end-to-end
      cells.
    - *Asserted, with a named falsifier:* the enumerator's completeness for
      code a clause can reach (§7.6.1). It is falsified by a null-PC fault
      in a clause frame (`expand_scoped` into `invoke_clause`) on a warm
      launch, with every module in the enumerated reach loaded. Shapes the
      cells do not cover are where to look first: a trait method's
      implementing module, a function value, and a monomorphic instance
      placed in a caller's object.
    - *Asserted, with a named falsifier:* a restore walk never expands, so
      no expanding thread holds a hold. It is falsified by a recogniser
      parked on a hold its own thread holds. That would show as a hung row,
      or as a module trace in which one thread both restores and expands.
- **A claim ends inside its registration (designed S124, ACT-0994; not in
  source and not scheduled: deferred past S124 by the user).** Import turns
  do not wait for cached loads, so today a watcher reload can re-register a
  restored module while a pool worker's claim is still loading it. The stale load then stores GOT slots and publishes code
  owners into the table the reload's prologue has just installed, and its
  loaded completion marks the fresh registration in memory, so an in-memory
  wait covering that module can return before its fresh code is compiled.
  Not observed; it predates RR-1. Two rules close it, one per face:
  - *A reload waits out the cached load.* A module is settled for a reload
    only when no worker is mid-pass on it and its cached load is not held,
    claimable or claimed, the classification the execution wait reads
    (*Load before execution*). Every reload prologue already begins with the
    one settle wait, so the condition is added there and nowhere else. After
    the wait the load has ended or never existed, and nothing makes it
    claimable again short of a new cached registration, which an existing
    module never receives. No stale load can therefore reach the fresh
    table. The wait is bounded as the claim's is, and holds no table guard
    or check-state lock, because the load takes them.
  - *A loaded completion acts only while the module is still claimed*, as a
    failure completion already does. A re-registration leaves the module
    with no cached load, so a completion arriving after one changes nothing:
    the fresh registration is not marked in memory and its reservations are
    untouched. This binds the completion to its registration without a
    registration counter, because a module re-enters *claimed* only from a
    cached registration of an unregistered module. It also covers any
    re-registration path that a future change adds without the settle wait.
  - *Rejected:* stamping each claim with a registration generation and
    discarding a stale completion. It closes the completion face only; the
    stale load's publication into the fresh table would remain.
  - *Evidence, with `dev`(`src/`), at the scheduler module tier* (the window
    is one worker's in-flight load, which a process test cannot hold open;
    [S124 evidence delta §4.2](../../tests/plan/s124-evidence-delta.md#42-act-0994--no-public-reproduction)).
    (1) Register a module from cache, release its hold, take its claim,
    re-register it, complete the claim as loaded: the fresh registration is
    not in memory and its typecheck work stays queued. RED today, which
    marks it in memory. (2) With a claim outstanding the settle wait does
    not return; it returns once the claim completes. Today it returns at
    once. Negative legs: a fresh registration and a module whose load has
    ended settle at once. Neither row shows that a real session reaches the
    window.
- **A pass completes only its own registration; a re-registration gets its
  own pass** (S127 wave 6; `qa` §19.52, grade C; FA-1's typecheck face).
  Verified against source on 2026-12-10. The fault is plain in source:
  - `requeue_for_typecheck` returns `false` without acting when the module
    is `TypecheckWorking` or `TypecheckBlocked` ("next poll will catch
    it"). Nothing does.
  - The rebuild (`lifecycle.rs`) then falls back to
    `register_module_continuation`, which returns at once for a registered
    module. The saved source's continuation is dropped.
  - The rebuild then waits for `wait_module_inmem_complete_blocking`, which
    the stale pass satisfies, and so it reports "[updated: …]" for a module
    that holds the old pass's result.
  - The pass carries only the module name (`PriorityWork::Typecheck`), and
    every report it makes is keyed by name: blocked, continuation, source
    pass ready, typecheck done, failed.

  The rule:
  1. **A registration has an identity.** `ModuleState` gains a
     `registration: u64`, drawn from a scheduler-wide counter at every
     registration and re-registration. `PriorityWork::Typecheck` carries
     it, and so does every report the pass makes, including the prepared
     generation it publishes. The §7.7 generation cannot serve: a pass's
     own live publications and hash recordings bump it, so it changes
     during the pass. The object claim belongs to another pass. The
     registration is a third identity, and it changes only at
     registration.
  2. **A report counts only for its registration.** The scheduler
     discards a report whose registration is not current: there is no
     pool transition, no waiter sweep and no in-memory mark.
  3. **Re-registration never skips.**
     - On a `TypecheckBlocked` module, the worker has freed the module, so
       it replaces the continuation, draws a new registration and
       requeues, as for a queued module.
     - On a `TypecheckWorking` module, it draws a new registration and
       stores the new continuation as pending. The stale pass's next
       report is then discarded under rule 2. That report dispatches the
       module afresh with the pending continuation at `TypecheckFirst`.
     - `requeue_for_typecheck` stops returning `false` for a registered
       module, so the rebuild's fallback to the idempotent `register`
       cannot drop the continuation.
  4. **The stale pass publishes nothing.** `publish_prepared_generation_with`
     checks the prepared generation's registration under the target's
     write guard. If it is not current, it ends unpublished, as a refused
     target does: SH-1's owner rolls back, and §7.7's bracket restores the
     state it found. The table stays as the rebuild's prologue left it,
     and the fresh pass publishes the whole saved source. The registration
     is not stamped on claims instead, the alternative rejected under *A
     claim ends inside its registration*. That rejection was for a stamp
     with no publication check, and rule 4 adds the check.

  **Why step 1 of the reduction matters** (a hypothesis, not confirmed).
  The refused save in step 1 leaves the dotted entry `text.str` with a
  scheduler entry that has failed and is held with its undeclared cause.
  The recovery save then admits it twice:
  - the rebuild's ancestor step loads `text`, whose `(mod str)` drive
    finds the child re-drivable and dispatches a worker pass;
  - the rebuild itself re-registers the child.

  Without step 1, the entry's startup registration stands and is owned by
  the eval thread. The parent's drive finds it registered and leaves it
  alone, so there is one admission and no race. **Falsifier:** in a
  failing run's scheduler trace (`RegisterModuleRegister`,
  `ReRegisterModule`, `ModuleStateTypechecking` for `text.str`), two
  admissions with step 1 and one without. If the trace shows otherwise, the
  rule still closes the fault, because it does not depend on how the
  second admission arises.

  **Seam for `dev`'s red-first scheduler test** (`src/scheduler/tests.rs`).
  No hook is needed, because the window is the scheduler's own state:
  1. register `M`;
  2. take its work, which carries registration `r1`;
  3. re-register `M` with continuation `C2`;
  4. report `M`'s source pass ready under `r1`.

  `M` must not be `TypecheckDone`, and the next take must yield
  `Typecheck { M, C2, r2 }`. Today the re-registration returns `false` and
  the completion marks `M` done, so the row is RED. A second row: a
  prepared generation stamped `r1` and published after the
  re-registration ends unpublished. Negative legs: a report under the
  current registration proceeds as today, and a re-registration of a
  queued module behaves as today.

  5. **A rebuild takes the registration first** (2026-12-10, after the
     cell51 loop observed the order once in 2,000 runs, at the
     `displace_table` assert). Today `rebuild_from_file` does these in
     order:
     1. `wait_module_typecheck_settled`;
     2. `establish_dotted_ancestors`, with no wait;
     3. `install_fresh_generation`, which opens and displaces;
     4. reads the saved source;
     5. re-registers.

     Step 2 loads `text`, whose `(mod str)` drive admits `text.str` on a
     worker while the eval thread rebuilds it. That is the double
     admission `qa`'s step-1 hypothesis named, now confirmed in the
     summaries. The worker's pass runs under a registration that is still
     current, so rule 4 admits its publication. It opens, mutates and
     closes `text.str` between the eval thread's open and displacement,
     which is §7.7's finding. It can also publish between the
     displacement and the re-registration, which is the second finding.

     The rule: the rebuild's first act after the settle wait, before its
     ancestors are established, is to take the module's registration. It
     re-registers the module with no continuation, holds it for the
     rebuild so that no pass can be dispatched, and draws a new
     registration `r`. The rebuild then establishes the ancestors, opens
     and displaces, reads the source, and installs the continuation under
     `r`, which releases the module to `TypecheckFirst`. A failure at any
     of those steps fails registration `r`.

     Taking the registration first closes both findings:
     - a drive that meets the held module finds it registered, which the
       idempotent `register_module_continuation` already treats as done.
       It starts no pass and records no source hash;
     - a pass dispatched before the hold now runs under a stale
       registration. Rule 4 refuses its publication under the write guard,
       before it mutates, whenever it lands, including between the
       displacement and the release. Rule 2 discards its reports.

     **The settle wait and the hold are one operation** (S130, ACT-1127).
     One scheduler operation takes the registration in its first critical
     section, which supersedes a running pass and purges queued packets
     (rule 6). It then waits for that pass's end report, any cached load
     outstanding and any open load claim. No claim can be won while it
     waits, because the module is registered from that first section. A
     claim won between two
     separate calls would run its prologue against the held module, and
     that prologue writes the preamble, typecheck product, file map and
     source hash outside the scheduler, where no registration check can
     order them. Waiting the claim out lands those writes before the
     rebuild's prologue displaces the table they reached; a claim asked
     for after the hold finds the module registered and loses. The wait
     is bounded because a claimant section never waits (*The walk waits
     for a claimed table*). A plan member that waits unattempted takes its
     hold the same way. Mechanism and evidence:
     [S130 band §1.3](s130-src-defects.md#13-the-rebuilds-settle-wait-and-hold-are-one-operation-act-1127).

     So a module has one writer at a time, the owner of its current
     registration (§7.7, *One writer per module*). The hold is a
     scheduler mark that dispatch skips. `dev` chooses the representation.
     A parent waiting on the held child waits as it waits on any
     unfinished child. The rebuild does not wait on its ancestors, so the
     wait cannot become a cycle.

     **When `release_rebuild` answers that `r` is no longer current**
     (ACT-1132 residual; verified against source 2026-12-10). Today
     `rebuild_from_file` ignores the answer, waits with
     `wait_module_inmem_complete_blocking`, and reports whatever that wait
     sees as this save's outcome. A `false` means that something has
     superseded the hold since the rebuild took it: a newer registration of
     the module, or the module leaving the scheduler. The rebuild no longer
     owns the module, so the caller must:
     - **not wait or report as the owner.** It returns the save as
       superseded, neither updated nor failed, and leaves the outcome to
       the current registration's owner, who reports its own;
     - **drop the table it installed, if the module is no longer
       registered.** No pass will fill the placeholder its prologue
       displaced in, so it removes it with §2.6's table step, under an
       `OpenGeneration`. If a newer registration owns the module, that
       owner's prologue replaces the table, and the rebuild touches
       nothing.

     The eval thread runs rebuilds one at a time. A worker's drive finds
     the held module registered, and a restore claims only an unregistered
     module. So no supersession is known to be reachable inside the hold,
     except the restore case `qa` is splitting against ACT-1132. A
     scheduler row forces one, re-registering or unregistering between the
     hold and the release, and requires the superseded answer, no wait,
     and no table left for an unregistered module.

     **The review's two interleavings** (re-check, 2026-12-10;
     `lifecycle.rs` `install_fresh_generation` and `displace_table`,
     `worker.rs` `publish_under_guard`) are both covered:
     - *A worker opens, publishes and closes between the rebuild's open and
       its displacement.* The rebuild took the registration before it
       opened, so a worker's pass in that window carries a stale
       registration. Its publication is refused under the write guard
       before it mutates, and it ends in `restore`, never `close`. A
       `restore` whose open met an already open generation closes
       nothing. One whose open preceded the rebuild's is no longer
       current, so the compare-and-set `restore` does nothing. The
       generation stays open through the displacement.
     - *The worker reaches its publication's `holds` assert before the
       stale-registration rejection.* The rebuild's open has made the
       worker's token stale, so today's `holds` fails there first. Under
       §7.7's *One writer per module*, `holds` checks only that the
       generation is open, so the assert passes and the registration check
       refuses. Both asserts, the publication's and `displace_table`'s, use
       that open-generation `holds`.

     **Evidence, red first, deterministic.** The rebuild gets a
     `#[cfg(test)]` hook between taking the registration and establishing
     the ancestors (`hooks::reach`, as `REBUILD_OPENED` uses). At the hook,
     the test drives the parent's declared-child admission of the module,
     then lets the rebuild run on. It requires that:
     - the drive registered nothing and dispatched no pass;
     - a prepared generation stamped with the earlier registration, and
       published after the hook, ends unpublished;
     - the module's generation was not closed between the rebuild's open
       and its displacement. A close counter in the scheduler's test hooks
       reads this.

     Today the drive dispatches a pass and the publication lands, so the
     row is RED. The negative leg is a rebuild with no concurrent drive,
     which proceeds as today. The cell51 loop at 0 failures in 2,000 runs
     is supporting measurement, not the proof.
  **Bounded.** The repair touches the scheduler's state and its six report
  entries, the work packet, the prepared generation, one publication check
  and the rebuild's fallback. There are thirteen report call sites in
  `src/`. All of it is inside `src/`, so the public-API delta is +0.
  If `dev` finds a report path outside that set, `qa` files an action for
  it rather than widening this change.
- **A write about a module's own attempt** (S130, ACT-1132; designed
  2026-12-13, not built). Rules 1–4 gate a pass's reports; this rule
  extends the gate to every record an attempt writes about its own
  module. Such a write carries the registration that made the attempt
  and counts only while it is current; a stale one does nothing, or
  dispatches a pending re-registration, as rule 2 says of reports.
  - The registration names its module, so a write takes no separate
    module argument. The optional registration parameters and the
    wrappers that pass none retire.
  - A compiler either owns its module's registration or visits on another
    module's behalf. A visitor holds none, so it cannot write an
    own-attempt record. An own-attempt write without a registration does
    not compile.
  - Holders: a pool pass; a load claim, from its grant through its fresh
    queueing or its restore's end, publication keeping the claim's
    registration; a rebuild, from its hold, for every later plan write
    about the module; the eval thread's turn, under its module's current
    registration read at the turn's start.
  - A claimant whose prologue fails ends its claim with the located
    error. Starting a failed generation stays the plan owner's, under its
    hold.

  The census of today's ungated writes, the evidence and the falsifiers
  are in [S130 band §1](s130-src-defects.md#1-registration-gated-writes-and-the-rebuilds-hold-act-1132-act-1127).
  Private to `src/`.
- **6. One attempt in flight per module** (S130; user rulings Q-0010
  item 1, "we should cancel previous attempts somehow so that only one can
  be in flight", and Q-0054, "A, queue model"; designed 2026-12-13, revised
  2026-12-14, not built). Drawing a new registration enqueues a newer
  version, and an attempt under an older one is superseded.
  - An unstarted packet, including a gapped pass's resumption, is purged
    when taken.
  - A started pass runs to its end, error or not. Its publication is
    refused (rule 4), its reports and diagnostics are suppressed (rule 2),
    and it makes one end report that records no outcome. The scheduler
    dispatches the newer version only after that report.
  - The rebuild's hold draws the registration first, which purges queued
    packets, then waits for the end report and for open claims and cached
    loads.
  - Load claims and restores are short, and are waited out, not superseded.
  - The token rule above guards every write in between, so a superseded
    attempt leaves no scheduler record, cache file or diagnostic. Its table
    writes are displaced by the newer version's prologue.
  - No pass is stopped mid-way, and no notice is printed. The checks sit at
    binary boundaries (the take and publication), so the public API is +0.

  Answers to `qa`'s seven statements, the reload interleavings and the seam:
  [S130 band §1.5](s130-src-defects.md#15-one-attempt-in-flight-per-module-q-0010-item-1).
- **Fresh dependency of a restored module.** `M.o` embeds slot indices from
  the build that wrote it, and nothing shows that a fresh rebuild of unchanged
  source assigns the same ones. The slot-layout key closes that
  ([§7.6.3](#763-slot-layout-identity-act-1052)): a dependency that will be
  built fresh has no layout to match, so `M` misses. A dependency already
  being built has its live table's layout. One not yet loaded is keyed by
  its stored `.meta` only if its own restore verdict holds
  ([§7.6.5](#765-a-regenerated-modules-key-r-meta-span), *A member that will
  not restore*). Before that rule, a stored `.meta` whose module then
  missed was taken as the layout (condition 33). The table half is closed
  by the claim: a fresh load creates its table before its claim ends, and the
  walk waits for a claim's end, not for the dependency's typecheck
  (*The walk waits for a claimed table*). Holding the load until such a
  dependency leaves typecheck stays undesigned: it deadlocks when that
  dependency expands a macro homed in `M`.
  - Falsifier for both halves: after a cold run, delete only `c`'s cache
    entry, then restore `a` warm in the REPL and under `--run`, and compare
    with `--no-cache`.
- **One claim per load (S126 intake, designed 2026-12-01; built in S126
  Wave 2; its three review findings designed 2026-12-02 and not yet in
  source).**
  A module is loaded by exactly one claimant, and the claim precedes every
  table for it. This replaces the earlier assertion that concurrent discovery
  is idempotent, which the S126 restart fault refutes
  ([QA intake](../../tests/plan/s126-evidence-delta.md#163-intake-a-call-through-an-unset-slot-on-a-restarted-repl)).
  - *The fault, read from a checkpoint core* (`fail-1-153` of `qa`'s pair
    stress, `cfb2eae1`). The `(p.b/bf)` turn's JIT binds
    `__cranelisp_got_p_db` to a live, allocated, all-null slab in the
    eval thread's heap. No code for `bf` exists anywhere in the image, the one
    priority worker is parked for want of work and the nice worker is parked.
    Nothing will ever fill the slot, so the fault is not a turn released
    before an in-progress publication, and qa's provisional mechanism is
    refuted. The eval thread's heap also holds the path of `p/b.o`, and that
    pair's cache holds a valid `p.b` entry and a stale `p.a` entry, so in
    that pair `p.b` was the restored child.
  - *Mechanism, placed by reading.* A restore is three separate steps with no
    claim: `cache_restore.rs::try_cache_hit_load` tests
    `symbol_tables.contains_key`, then `install_cached_table` inserts
    unconditionally (`cranelisp_types::install_module`, which replaces a live
    table), then `register_module_cached` registers, and returns no hold when
    the module is already registered (`scheduler.rs`, its idempotency guard).
    Two restorers, or a restore of a module already registered, therefore
    leave standing a table whose slots are allocated with null words and
    whose load nobody holds. The execution wait finds nothing outstanding
    and the turn runs. Each face follows:
    - *Zero word:* the standing table's unloaded slot.
    - *Non-zero word:* the replacing insert drops the earlier table and frees
      its 8 KiB slab while a JIT built before the replacement still names it.
      glibc writes free-list links into a freed chunk's first words, which
      point into `main_arena` (a C-library data page) or at another heap
      chunk, as the 20 cores show. This is the same cause, not a second one.
    - *`in-memory codegen incomplete for 'p.b'`:* the eval thread drives
      `p.b` between another thread's table install and its registration. The
      table is visible, so the drive waits as for a module in flight, and the
      scheduler, which has no entry, answers `InmemIncomplete`. A fresh load
      has the same window: `register_dep` creates the table before
      `register_module`.
  - *Not placed: the second route.* Which thread restores or registers `p.b`
    beside the turn's own drive is not read from source. The observation that
    places it: rerun the pair stress with `CRANELISP_MODULE_TRACE=1` and the
    thread name on each `cache hit (.meta valid) for` and registration line;
    a failing pair shows the two `p.b` loads and their threads. The repair
    below does not depend on the answer.
  - *Why one child misses on the first restart.* Each child's manifest entry
    is written when its object pass ends. The child that finishes while `p`
    is still waiting on its children is deferred and re-recorded at shutdown
    against the saved `p`; the one written after `p` settles records `p`
    before the turn's `(defn fresh)` and save, so it misses next start. The
    order varies, so either child can miss: qa's traced pair missed `p.b`,
    the failing pair above missed `p.a`. The miss is safe and is not a
    defect; it is what puts a restored and a compiled sibling into one
    restart. A written entry whose member republishes is not re-recorded;
    the trigger to change that is a measured start-up cost.
  - **The claim.** Under the scheduler lock, a load registers the module as
    claimed and unpublished, with its object load held for a restore, if and
    only if the module is not registered. Every load route takes it before it
    creates or installs any table for the module: restore (dependency,
    import, export, declared child, trait home, prelude) and fresh
    registration alike.
    - The winner installs its table into a vacant entry only. A load never
      replaces a live table. An occupied entry under a won claim is a
      contradiction: the restore withdraws the claim and fails the module.
    - The winner runs the platform re-resolution before the install, so a
      failed re-resolution leaves no table (*A failed platform
      re-resolution*, below, closes with it).
    - Publication follows the install and the session environment: the
      generation publishes and the typecheck waiters are satisfied then,
      as now. *Table before readiness* keeps its meaning; registration no
      longer implies readiness.
    - The loser installs nothing and registers nothing. It answers *in
      flight*, and the caller waits on the module through the dependency
      edge exactly as for any module in flight. The eval drive waits to
      publication, the execution wait then covers the winner's held load,
      and a pool referrer is requeued by the publication. A restore walk is
      the exception: it needs the table, not the publication (*The walk
      waits for a claimed table*, below).
    - A table exists only for a registered module, or for one with the
      scheduler's loaded record. `register_dep_for_eval`
      no longer seeds a table before its wait; the claimant creates it.
      The entry takes a claim too, and a platform's install is one
      ([the S130 band §20.6](s130-src-defects.md#206-no-table-without-a-load-follow-up)).
    - The claimant's section from its won claim to its table performs no
      dependency load and no wait: a restore re-resolves its platforms and
      installs, and a fresh load reads, parses and creates its table. A
      thread therefore never waits on a claim it holds, and every wait for a
      claimed table is bounded by that section. The entry's claim is the one
      exception: it is held while a dotted entry's ancestors load. No thread
      waits for its end, because the entry already has a table.
    - A refused restore (session-environment refusal, failed walk) ends its
      claim through the scheduler's failure path, which wakes every waiter.
  - **Satisfied means published.** `try_cache_hit_load` answers *satisfied*
    only for a module whose table exists and which is ready for declaration
    (§6.11): the one predicate the Pass-0 declaration gate reads
    (`fq_module_is_loaded`), so a restore and a declaration cannot
    disagree on one module (Principle 07). A table for a module that is not
    ready answers *in flight*. That covers a fresh dependency's table
    between its claim's end and its publication, which holds no
    definitions yet. Before this rule an importer took the existing table as
    satisfied and `install_imports` reported a false `'name' not found in
    module 'dep'`, the Sprint 60 Round 4 shape. Every caller already handles
    *in flight* by waiting, so the rule adds no caller branch. A module the
    scheduler does not track, such as `primitives`, is satisfied only with
    the loaded record.
    - The rule does not cover a qualified reference's
      `has no member` refusal
      ([QA §17.2](../../tests/plan/s126-evidence-delta.md#172-intake-module-pb-has-no-member-bf-once)).
      That refusal is decided before any load route is consulted, so it is
      designed in [§6.3.2](#632-the-gap-verdict-reads-readiness-before-the-tables).
  - **The walk waits for a claimed table.** Relocating `M.o` needs each
    referenced table, not its publication (*Tables before link*). A walked
    reference edge that answers *in flight* without a table is claimed by a
    load inside its claimant section. The walk waits on the scheduler until
    that claim ends: by publication of a restore, by a fresh load's queueing,
    or by failure. Each of those ends after the table exists, or with no
    table only through failure. The walk then requires the table: a
    dependency that stands `Failed`, or has no table, fails the walk with its
    cause, and `M` fails with it before its hold releases.
    - *Why the walk waits rather than defer the load.* The alternative keeps
      `M`'s load unclaimable until the scheduler sees each awaited claim end.
      That adds a per-module awaited set that the ladder, the recogniser's
      claim and the execution wait must all read. The wait is bounded by the
      claimant section above, so a parked walk costs one thread for that
      section. One wait, in one place, is the smaller mechanism
      (Principle 06).
    - The wait ends at the claim's end, not at the dependency's typecheck,
      so the macro deadlock that rules out holding the load through typecheck
      (*Fresh dependency of a restored module*, above) cannot form.
    - The wait holds no symbol-table guard and no check-state lock, because
      the claimant section takes table entries.
    - An edge with a table at the walk needs no wait, whatever its readiness.
  - **A published restore owns its end.** Publication ends the claim, so the
    claim's drop no longer fails the module, and before this rule a panic
    during the walk skipped `end_restore`. The module then stayed published
    and awaiting its walk forever, and the worker's panic guard failed only
    the module it was processing. The rule makes publication return the
    restore's remaining obligation as one value. That value owns the
    object-load hold and the module's end, and nothing else can end the
    restore.
    - The walk borrows it, and the restore ends it by value with the walk's
      result, as `end_restore` does now. The hold is released after the
      end, so a failing walk fails `M` before its load could become
      claimable.
    - Dropping it unended, including while unwinding out of the walk, fails
      `M` with a restore-abandoned error through the scheduler's failure
      path, then releases the hold. Every waiter wakes, `M`'s load is
      unavailable, and the execution wait reports the failure.
    - A nested restore inside the walk owns its own end the same way, so an
      unwind fails each published restore on the stack, innermost first.
    - This is the claim's ownership rule carried across publication: from
      the won claim to the restore's end, exactly one value owns the
      module's outcome.
  - **Mode parity.** All three rules sit in `try_cache_hit_load` and the
    scheduler, which the REPL, `--run` and the `--link` precompile share. The
    linked stub restores nothing (Principle 11).
  - **Consistency with S126 Wave 2.** The repair touches only the load
    routes, not publication
    ([§6.3 there](s125-binary-clean.md#63-publish_prepared_generation_with-decomposed-not-excepted)).
    The drain
    ([§6.2 there](s125-binary-clean.md#62-1087-the-owed-trace-recompile))
    stays before the execution wait; a restored module is never owed, since
    it is loaded, not planned. The claim removes the one path that replaced a
    live table, so the canonical slab the drain's generation token and
    install name can no longer be swapped out under them. The three
    review-finding rules keep this: the walk's wait and the restore's owned
    end run inside a restore, which ends before any turn's execution wait,
    and *satisfied* changes only which load-route answer a caller waits on.
  - **Evidence, for `dev`(`src/`), red first.** Two `#[cfg(test)]` hooks in
    `cache_restore.rs`, in the style of §6.1's hook after the table copy:
    *before install* (validity passed, nothing installed or claimed) and
    *table visible* (the restorer's table is in `symbol_tables`, before the
    restore returns). The rows sit with `cached_project` in that file's tests.
    1. *Two restorers.* The before-install hook runs a second restore of the
       same module on the same thread. After both return: the slab base read
       inside the hook is the standing table's (nothing replaced it), exactly
       one registration holds the module's load, and after the execution
       wait the standing table's slot word for each restored callable is
       non-null. As built, the outer restore replaces the inner table and its
       registration returns no hold: red on the first two clauses.
    2. *Table visible.* The table-visible hook asserts the module is
       registered, then, after the restore returns, the eval drive of the
       module and its declaration wait succeed. As built the module is
       unregistered in the hook and the wait answers `InmemIncomplete`: red.
    3. *Fresh window.* Row 2 for a fresh declared child, with the hook after
       `register_dep`'s table creation. Red as built.
    4. *Control.* Both hooks idle: one restore, one hold, the slot filled,
       the wait succeeds. This separates "the loser yielded" from "no second
       load ran".
    Wrong implementations the rows reject: the source as it stands; a
    vacant-only install with registration still after it (row 2); a loser
    that falls through to a fresh registration, which seeds an empty table
    (row 1, slot clause); a claim taken after the install (rows 1 and 2).
    A re-check of `contains_key` just before an unconditional insert passes
    row 1 and is still a race; review rejects it against the rule that the
    claim is the scheduler's registration.
  - **Evidence for the review findings, for `dev`(`src/`), red first.** Rows
    1 to 4 stay. The fixture is a `cached_project` whose `a.o` references
    `b` and whose `a` walks a cache-hit `c`, all three valid. Three more
    `#[cfg(test)]` hooks sit in `cache_restore.rs`:
    - *claimed*, thread-local, runs on a restorer after its won claim and
      before its platform re-resolution: claimed, with no table;
    - *walk waits*, thread-local, runs on a walker as it begins to wait for
      a claimed dependency's table;
    - *load released*, runs on a restorer at the moment its object-load hold
      releases, and records, for each reference edge, whether its table
      exists, and whether the restored module stands `Failed`.

    Each row drives the interleaving through hooks and reads state, never a
    sleep or a timeout. A row that holds a thread releases it on every
    path, so a red row fails rather than hangs.
    5. *Walk waits for a claimed table (finding 1).* Thread Y restores `b`
       and parks in *claimed* until signal S. Thread X restores `a`; X's
       *walk waits* sends S. After X returns, the test sends S again, which
       is idempotent, and joins Y. Assert: *load released* on X recorded
       `b`'s table present and `a` not failed, and after the execution wait
       `a`'s slot word for each restored callable is non-null. As built,
       the walk accepts *in flight*, *walk waits* never fires and *load
       released* records `b`'s table absent: red.
    6. *A failed claimant fails the walk (finding 1, failure leg).* Row 5,
       except that Y's *claimed* panics after S, and Y catches the unwind.
       Assert: X's restore of `a` returns an error naming `b`, `a` stands
       `Failed`, *load released* recorded `a` failed, and a claim request
       for `a`'s load answers *unavailable*. As built, X's restore returns
       `Ok` and `a` is not failed: red. Row 5 is this row's negative leg.
    7. *Satisfied means published (finding 2).* A fresh load of `b` parks in
       *table visible*, after `register_dep` creates `b`'s table and before
       its claim ends. From the hook, a second thread with its own
       `ModuleCompiler` calls `try_cache_hit_load(b)` and then runs a Pass-0
       `(import [b [g]])` for a module `d`, and the hook joins it. Assert:
       the answer is *in flight* and the import blocks on `b`. As built the
       answer is *satisfied* and the import fails with `'g' not found in
       module 'b'`: red. Negative legs: once `b` publishes, the same two
       calls answer *satisfied* and install `g`; `primitives` answers
       *satisfied* at once.
    8. *A walk that unwinds fails its restore (finding 3).* *Table visible*
       panics when its module is `c`, which fires inside `a`'s walk. The test
       catches the unwind around the restore of `a` and reads state only.
       Assert: `a` stands `Failed` with the restore-abandoned error, a claim
       request for `a`'s load answers *unavailable*, and `c` stands `Failed`.
       As built `a` stays published and awaiting its walk, not `Failed`:
       red. Row 4 is the negative leg: with no panic, `a` completes.

    Wrong implementations these rows reject: a walk that still accepts
    *in flight* (row 5); a wait that returns on a failed claim as if it
    had a table (row 6); a readiness test added to only some callers of
    `try_cache_hit_load`, rather than its answer (row 7); a restore whose
    end stays a separate call after publication (row 8). Review also rejects
    two shapes no row separates:
    - a walk that waits for the dependency's publication or typecheck
      instead of its claim's end, which passes row 5 but reopens the macro
      deadlock;
    - an unwind guard in the walk beside the published restore's own
      ownership, which is a second owner of the module's end.
  - **What `qa` should allocate.** Rows 1 to 8 are the deterministic
    evidence, at the module tier. Each window lies inside one thread's
    claimant or walk section, which a process test cannot hold open, so
    there is no deterministic public reproduction. The pair stress is
    corroboration, not the measurement. For the review findings it adds
    one count: zero cached loads failed on an unresolved
    `__cranelisp_got_*` symbol, read from the session's error output. The
    fresh-dependency falsifier above remains the end-to-end check for a
    restored module beside a fresh dependency. Its `--run` and REPL legs
    carry parity.
  - **Closure.** `qa` reruns the 8,400-pair stress at 28 workers on the
    repaired build: zero `SIGSEGV` and zero `(p.b/bf)` refusals, against 129
    and 11 at the checkpoint. *Refuted if* the repaired build still deviates;
    the trace observation above then names the route the claim missed.
  - *Assurance.* Structural once built: a table is installed only by a won
    claim into a vacant entry, no route seeds a table for an unregistered
    module, and one value owns a module's outcome from its won claim to its
    restore's end. Measured by rows 1 to 8. The pair stress corroborates.
    *Asserted, with a named falsifier:* the claimant section performs no
    dependency load and no wait, so no walk waits on its own thread's claim.
    A walk parked on a claim that its own thread holds refutes it, and it
    would appear as a hung row 5 or a hung restore whose module trace shows
    one thread both claiming and waiting.
- **Generic-only modules have no object.** A module whose only definitions are
  slot-less templates writes no `.o`; its metadata restores and it registers with
  nothing to load. A missing `.o` with codegen targets is a miss.
- **No swallowed failures.** A restored callable whose address the `.o` does not
  define is a hard load error. A published NULL slot would be reachable from its
  callers.
- **A failed platform re-resolution is a cache miss.** If a recorded DLL cannot be
  loaded, the restore returns a miss and passes its claim to the fresh load.
  The re-resolution precedes the install, so no decoded table is left
  standing (*One claim per load*). No test exercises the branch (§16.0).
- **Restoration parity.** A restored world must match a fresh one ([restoration parity](#75-restoration-parity)).
- **Assurance.**
  - *Structural:* the hold is released on every exit and spans the whole
    walk; a published restore's end is owned by one value, which an unwind
    ends as failed; every cached-object load holds a claim; every claim ends, including
    by unwinding; every REPL code-running step has passed the execution wait.
    Review confirms that the claim value and the readiness value have no
    constructor outside the scheduler.
  - *Measured:* a claim honours the hold and is exclusive; an abandoned claim
    fails its module and wakes a waiter parked before it; the execution wait
    waits for held, claimable and claimed loads, reports a failed one, and
    passes at once when none is outstanding. Scheduler rows with planted
    faults carry these. End to end, the RR-1 cell, its `c`-first sibling and
    the expression-turn cell show face (ii) as zero across QA's allocated
    sessions.
  - *Asserted, with the loader's unresolved-symbol hard error as falsifier:*
    every table that `M.o` references is reached by the walk (§7.6.1 *Risk*).

### 7.2 Backend entry points

- `compile_to_module` is generic over the Cranelift `Module`. It serves the JIT for
  fresh builds and the object module for the nice worker's `.o` and `--link`. It fills
  GOT slots and returns compilation artefacts. It never owns the `Arc<Jit>`; int
  attaches `Code::Jit` afterwards (§5.2).
- `cache::load_cached_object` maps a cached `.o` into a `Linker` and returns
  per-target addresses; int stores the addresses in the GOT and attaches
  `Code::Linker`.

### 7.3 Cache schema versioning (Decision 34)

The nice worker stamps `SymbolTable.schema_version` with backend's
`CACHE_SCHEMA_VERSION` on every write. On load, a version or build-id mismatch is a
`CacheStale` reason like any other: the entry is treated as missing, the module is
rebuilt fresh and the next write replaces the stale files. Staleness produces no
user-visible message. Backend owns the constant. When it steps is `arch`'s
obligation ([public-API discipline](../arch/AGENTS.md#public-api-discipline)):
a change after which a cached artifact would be wrong to serve steps it in the
same change-set. That covers a persisted-shape change, a change to which
programs the compiler accepts, and emitted code that behaves differently or
meets the runtime differently for an unchanged program. The build identity is
the package version and the commit, so two builds of one commit share it, as
do two builds made without git. It does not stand in for a step.

Per-module validity is backend's manifest check: the global keys, then the
module's own source hash, then its dependency record
([dependency record and validity](#76-dependency-record-and-validity)).

### 7.4 Linker retention

- Every entry restored from one `.o` holds a clone of the same `Arc<Linker>`; the
  mapped pages unmap when the last clone drops (§5.3).
- Cache-hit owner publication drops a displaced owner rather than pooling it. It is
  one of the two non-pooling paths `session-transaction.md` §6.1 names.
- Result drop-glue addresses follow the same rule as callable code. A fresh-JIT
  `DropGlueArtifact.jit_address` is usable only while paired with its
  `Code::Jit(Arc<Jit>)`; a cache-hit address from `Linker::get_symbol` only while
  paired with `Code::Linker`'s `Arc<Linker>`. The armed program-result owner carries
  the pair through display, exit conversion and the glue call. Linked startup needs
  no host `Arc`, because system-linked text stays mapped until process exit
  (`result-owner.md`).

### 7.5 Restoration parity

A restored module holds every relationship the fresh build holds. Each restore
step is the same call the fresh path makes, at the equivalent lifecycle point
(Principle 11). Do not add a cache-only parallel path. `try_cache_hit_load`
returns `Result<bool, CranelispError>`:

- **Miss, `Ok(false)`, falls through to a fresh build.** This covers:
  - a stale or absent manifest entry (§7.6);
  - every sidecar the backend decoder refuses as `CacheStale`
    (`design/backend/module-caching.md` §14.7);
  - a macro clause off the canonical ABI;
  - malformed trait-impl provenance;
  - an unrestorable trait home or platform.
- **`Err`, never downgraded to a miss.** This covers conflicting live state,
  such as a trait-impl record that diverges from its home's live occupant, and
  a failure in a dependency registration the restore recurses into.
- **The coherence refusal on restore is a program error** (spec §7.3, *Impl
  coherence and declaring module*; user ruling 3 (b), S127 wave 6). The
  types crate decides it with one predicate at the pair's shell key, which
  `stage_trait_impl_shell` and `enrol_written_trait_impl` share.
  - **A divergent occupant from a different `impl_module`** is the
    coherence refusal. `enrol_cached_written_impls`
    (`process_form/cache_restore.rs`) returns it with `?` from
    `walk_restored_module`, so the restore ends failed and the error is the
    writer's load error.
  - **A divergent occupant from the same module** keeps the types crate's
    cache-staleness error, which is also an `Err` and not a miss.

  A miss would rebuild the writer from source, and the rebuild would stage
  the same pair against the same occupant and meet the same refusal. So a
  miss would only add a compile, and it would put a cache layer between the
  user and the language's diagnostic.

  Verified 2026-12-09: no site in `src/` turns an
  `enrol_written_trait_impl` error into "stale, rebuild". The only misses
  before enrolment are `prepare_cached_trait_homes`'s `Ok(false)`, for
  malformed provenance and for a trait home not yet published, and none
  of them reads the occupant. No change is needed in `src/`.
  - **Location.** A `WrittenTraitImpl` carries no span, so the restored
    refusal locates at the writer module, where a source build locates it
    at the `impl` form. The message is the predicate's in both. A span on
    the record would be a types-crate carrier change for `arch`. Spec §7.3
    requires the declaring module to be named, not a location.
  - **Which module the message names.** When two files meet, the module
    that enrolled first is the holder, and parallel loading can change
    that order. If the refusal names only the holder as the declaring
    module, its content then depends on load order. This goes to `arch`,
    as the predicate's owner: the meeting case should name both modules,
    holder and proposer, so a source run and a cache-restored run report
    the same pair of modules.
  - **The REPL's save and restart paths** need nothing new.
    - A refused turn publishes nothing, so regeneration writes nothing of
      it (REPL §15.6).
    - Restart and reload re-meet persisted impls through these same two
      writers, so §18.8's "impl coherence on reload and restart is
      governed by §7.3" holds by construction.
    - Unloading or rebuilding a module removes the shells it wrote into
      foreign homes (`reset_module_session_state`, `written_here`). So
      reloading it never meets its own earlier shell as staleness.

    A session saved before S127 can hold an implementation in a
    non-declaring module, which the old behaviour accepted. On restart it
    is refused as a program error under §7.3, which is the ruled outcome.
    `docs` may want to note it for users carrying such sessions.
  - **Falsifiers:**
    - a restored writer whose coherence refusal is reported as a cache
      diagnostic, or followed by a source rebuild;
    - a cache-restored run whose refusal names a different pair of modules
      from the source run's.

| Relationship | Fresh path | Restore rule |
|---|---|---|
| Declared children | `dependency.rs::drive_submodules` after the parent's cluster commits, each child through the load drive (`drive_load`) | The same drive, over the persisted `submodules` (`cache_restore.rs::register_cached_submodules`), after the parent table installs, so a child's `super` import sees it. Private and public children take one path, and an existing child is a no-op. The restored parent is published, not terminal, until those children complete, as a fresh parent is ([§6.11](#611-module-cycles-at-publication), *A restored parent*; built at `a205a29f`). |
| Trait impls the module wrote | The typecheck producer appends `WrittenTraitImpl` records (`design/arch/trait-impl-cache-carrier.md`) | Restore each foreign trait home first. After the writer table installs, re-enrol every record through the types-owned `enrol_written_trait_impl`. `Enrolled` and `AlreadyEnrolled` succeed; a divergence is an error, never a silent pick. An empty record vector is trusted as written: never default it, rescan the trait home or rebuild it from mangled names. |
| Module aliases | Session `ModuleAliases`, keyed by `cranelisp_types::module_alias_key` (`design/arch/module-alias-scoped-lookup.md`) | Rebuilt from the persisted `imports` and `submodules` by the same writers. The resolver in [§6.9](#69-bare-module-names-in-import-and-export) resolves each import alias's target. The map is unserialized session state, so aliases add no cache field. |
| Import and re-export targets | The resolver in [§6.9](#69-bare-module-names-in-import-and-export), over the cluster's declared children | The same resolver, over the restored table's `submodules`. The restore walk never reads a persisted bare spelling as an absolute module. |
| Monomorphic instances | `Concrete` entries in the demanding module's table, each with its `minted_from` link | Restored with that table; no separate step. |
| Platform functions | Platform load wraps the DLL's GOT (`design/arch/platform-interface.md` §6.4) | The persisted declarations re-run the same load; a failure is a miss ([cache-hit flow](#71-cache-hit-flow-inside-register_module)). |
| Lookup dependencies | Typecheck and the macro recogniser record into staging, and publication unions them into the table ([lookup dependencies](#762-lookup-dependencies)) | Restored with the table; no separate step. The restore walk loads each module they name, since the restored code reads it ([§7.6.2](#762-lookup-dependencies), *A restore edge*); a module with no file is skipped. |

The types crate defines lifecycle legality of a decoded table. The backend
decoder maps only an instance-key mismatch from `validate_lifecycle` to
`CacheStale`, and restore adds no further check. The restore path must not grow
an int-private copy of a lifecycle rule to close that gap (§16.0).

### 7.6 Dependency record and validity

A cached module restores only if every source its artefact was derived from is
unchanged. An importer's `.meta` and `.o` embed more than its dependencies'
declared signatures. They also embed GOT slot indices, ADT layouts, expanded
macros, monomorphic instances compiled from generic bodies, and types inferred
through the dependency. Any of these can change when a module deeper in the
graph changes, even though the direct dependency's own source does not.

- **The record is the transitive closure.** A module M's manifest entry maps
  every module reachable from M through its edges to the identity of the
  version M was compiled against: its source hash and, from S124, its
  authored slot layout ([§7.6.3](#763-slot-layout-identity-act-1052)). M
  itself is excluded.
  - Direct-import hashes alone are insufficient. In `c → a → b`, an edit to `b`
    can change `a`'s published types or slot layout while `a`'s source stays the
    same, so a restored `c` would use the stale interface.
  - Validating recursively through other modules' current manifest entries is
    also unsound: a rebuilt `a` rewrites its own entry to match the new `b`.
- **Edges.** A module's edges are:
  - every import spec whose names list loads, and every re-export whose
    names list loads, resolved through the module's spec resolver. **A
    name-less import or export is no edge** (revised 2026-12-16, S130, on
    `qa`'s grade-C defect: [S130 band §18](s130-src-defects.md#18-a-null-import-is-no-dependency-of-the-record)).
    Language §8.3.7 says a null import "does not trigger module loading or
    resolution", so a module compiled with one read nothing of its target.
    What it does read through it, a qualified reference by an alias-only
    spec, is recorded where it is read: as a callee module or a lookup
    dependency below. The earlier text kept every null and alias-only
    target "because qualified access still reads the target", which
    predates lookup dependencies, and the record then waited forever on a
    module the session never loads. `names_load` (`src/imports.rs`) is the
    one test, as for reference edges;
  - every declared child;
  - the prelude, when the module's prelude-fallback bit is set;
  - every callee module: the storage home of each callable M's bindings
    call ([callee-module edges](#761-callee-module-edges));
  - every lookup dependency: each module whose table answered a qualified
    reference while M compiled ([lookup dependencies](#762-lookup-dependencies)).

  A module's **reference edges** are the modules it makes an image load
  ([tracing §5.1](../arch/tracing.md#51-which-modules-a-form-covers)). One
  enumerator returns them ([§7.6.4](#764-reference-edges-and-the-covered-trace-set-row-b10)):
  - each import and each re-export whose names list loads, resolved through
    the module's declared children. The null-import rule is `names_load` in
    `src/imports.rs`, which every int reader of "does this spec load" calls:
    the Pass-0 handlers, the reload edges, the static closure, test
    selection and the restore walk. A name-less import or export is no
    reference edge; a use through it makes its target a callee module;
  - every callee module, including one named only by a qualified reference,
    and a platform module the module imports or calls;
  - the prelude, when the module's fallback bit is on.

  A declared child is not a reference edge, and no lookup dependency is one.
  The restore walk ([cache-hit flow](#71-cache-hit-flow-inside-register_module))
  registers each reference edge and then enrols the declared children; it
  finds the session-installed edges (`primitives`, platform modules and the
  prelude) already present. The covered trace set reads the same edges.
  The reload edges (`dependency_record::reload_edges`)
  are a different set, with lookup dependencies and without
  declared children. No other int reader composes a copy of the reference
  edges.
  Define the edge set once (Principle 7). The fallback bit has one
  structural rule, which the restore environment and the record builder
  share. Two kinds of module are not source edges:
  - `primitives` and `macros`, which are compiler-owned and keyed by the build
    identity and compiler fingerprint;
  - platform modules, which the record keys by the interface the session
    loaded instead of a source hash
    ([§7.6.6](#766-platform-members-act-1139)).

  A module that declares a child also holds one member that is not an
  edge: the fingerprint of its child classification
  ([§7.6.7](#767-child-classification-members-row-mp-1); designed S130,
  not built).

  The edges are read from a module's table. Only the nice worker writes a
  record ([§7.7](#77-one-generation-beside-an-entry-act-1083)), and its
  table carries the structural declarations.
- **Whole-source hashes.** Each member is keyed by its whole source, not by its
  interface. An importer's artefact contains code compiled from its
  dependencies' generic and macro bodies, so an interface hash would have to
  cover those bodies. Interface hashing remains backend's future optimisation
  (`design/backend/module-caching.md` §12).
- **Record from settled state (Principle 26).** A writer builds M's record when
  it writes M's manifest entry, from the versions this session loaded:
  - a member's hash is the one the session stashed when it loaded that module,
    whether by a fresh registration or a cache hit. It is never a re-read of the
    file at write time;
  - a restored member contributes itself and its own validated record. The
    writer does not walk the restored member's table, whose dependencies may
    still be building;
  - a fresh member's edges come from its live table, which is complete once its
    typecheck is.

  A member is unsettled if it is not loaded, not yet typechecked, or has no
  stashed hash. An empty or partial map is never recorded as a stand-in.
  - **Defer, retry once, then drop.** If any member is unsettled when M is
    written, M's entry is deferred. The deferred entries are retried once
    object codegen has drained, immediately before the manifest flush. An
    entry still unsettled then is not written. If M has no earlier manifest
    entry, the next session rebuilds M. Otherwise the earlier entry stays and
    still keys the rewritten `.meta` and `.o`
    ([rewritten restored modules](#762-lookup-dependencies)). The intended
    outcome is a miss or a sound hit, never stale service. §7.6.2 grades the
    retained-entry case.
  - **Why deferral is needed.** A declared child that imports `super`
    typechecks while its parent still waits on it, so its writer meets an
    unfinished parent.
  - **Prelude edge.** A prelude edge is dropped when the session holds no
    prelude table, because no prelude file resolved. Without this, no module
    of a prelude-less project would ever be recorded (*Known gaps*).
- **One builder, one writer.** Every manifest write builds its record with
  this one builder: the nice worker's object write and its no-object write
  (generic-only, types-only and imports-only modules). The index worker
  writes no record ([index-worker isolation §3.3](index-worker-isolation.md#33-the-cache-channel);
  built at `f2317af0`).
- **Validation.** Validity is backend's `check_manifest`: the global keys, M's
  own source hash, and a current-hash map that int builds from exactly the keys
  M's entry records.
  - A member's current hash is the hash of the file that the loading handler
    would resolve for that path now.
  - A member that cannot be resolved or read is a miss.
  - Int's validity query takes a source of current hashes, not a caller-built
    map, so no int caller can run the dependency comparison over nothing
    (Principle 18).
  - Session cache state keeps each restored module's validated record for the
    builder. A fresh registration of that module supersedes it.
- **Compatibility.** The manifest's shape is unchanged. Its module-to-hash map
  holds the closure, which lookup dependencies enlarge. Callee-module edges
  read an existing persisted fact. Lookup dependencies add one persisted
  `SymbolTable` field to `.meta.json` under cache schema 30. Backend owns that
  bump (§7.3). A schema-29 sidecar is stale and its module rebuilds. Any new
  build identity already invalidates every older `.meta` and discards the
  manifest.
- **Known gaps.** Each open gap below can serve a stale artefact silently.
  Gap 5 is closed and keeps its number.
  - **Status.** Gap 1's correction is committed at `56e4d2e1` and reviewed,
    and QA judged the evidence adequate on 2026-09-26 (§7.6.2). Its
    empty-publication defect, LD-9, is corrected and reviewed in the uncommitted tree (§7.6.2.1). No user ruling accepts gaps 2–4 or 6; their disposition is
    open (§16.0). QA's evidence plan
    lists gap 4 as an unallocated accepted residual. This design does not
    accept it on the user's behalf.
  - **Gap 5** was closed in S130 (§7.6.6), on the user's ruling Q-0006.
  - **Gap 7 (C-A)** is the only user ruling.

  The gaps:
  1. **Qualified references outside `callees`.** Before
     [lookup dependencies](#762-lookup-dependencies), only a qualified
     callable target was an edge. The user approved the carrier for the
     other kinds on 2026-09-26; §7.6.2 records int's half and its status.
  2. **Version conflicts in one closure.** The builder resolves a member
     reached both through a walked edge and through a restored member's record
     to the walked (loaded) hash. Between two restored records, the first one
     reached wins. The two hashes differ only after a same-session source
     change. When they do, recording the newer hash can let an importer
     restore next session against a restored member that was derived from the
     older version. A builder unit pins the rule as built; no end-to-end
     fixture is constructed.
  3. **Write-time stash reads.** The builder reads the stash when the entry is
     written or retried, not when the importer was compiled. The REPL's
     per-turn persist refreshes a module's stash. So an importer compiled
     before a redefining turn, but written after it, records the dependency's
     new hash. Falsifier: needs nice-worker ordering control, which no fixture
     has yet.
  4. **Same-session disk edit.** A dependency is edited on disk after this
     session loaded it, and a same-session importer then restores. The disk
     hash can then match a record written against the edited file while the
     live module is still the older version. Falsifier: in the REPL, edit
     `b.cl` without reloading it, then `/import` a cached `a`.
  5. **Platform signatures: closed.** A platform library's interface that
     changes without a `.cl` edit makes each importer's record miss
     ([§7.6.6](#766-platform-members-act-1139)).
  6. **Absent prelude.** A module cached while no prelude resolved records no
     prelude member, so adding a prelude later does not invalidate it. A
     prelude name that collides with an explicit import makes bare use
     ambiguous under a fresh build (`spec/08-modules.md` §8.8.1), so the
     cached run would wrong-accept. Falsifier: cache `a`, which uses bare `f`
     from `(import [u [f]])`, with no prelude; add a `prelude.cl` exporting
     `f`; compare with `--run --no-cache`. The stored format has no absence
     sentinel.
  7. **Corrupted or hand-edited cache content.** The user declined hardening
     (`tests/plan/s122-evidence-delta.md` §C-A).

#### 7.6.1 Callee-module edges

**Status: built; QA evidence adequate as a bounded correction (2026-09-25).**
The user approved this as a private correction. It reads the existing public
`SymbolTable` API and adds no public API, carrier, field or schema change.
Evidence and limits: [F1 acceptance](../../tests/plan/s122-evidence-delta.md#f1-acceptance-and-qr-classification-2026-09-25).

- **The fact.** Typecheck resolves each reference once. It records the
  terminal storage identity of each `Plain` or `TraitMethod` callable in the
  binding's `callees`; trait-method edges name the implementing module
  (`crates/cranelisp-typecheck/src/program/callees.rs`). `callees` is
  serialized on `Life::Template` and `Life::Concrete`. Every `.meta.json` and
  the index worker's private table therefore already hold it.
- **One enumeration (Principle 7).** `src/callee_edges.rs::binding_callees`
  is the one crate-private enumeration of a binding's callees across
  callables, overload arms and macro clauses, in template and concrete lives.
  Redefinition's blocking-dependent scan and the cache both call it; neither
  keeps a copy.
  - It is generic over the code store: redefinition reads live
    `Binding<Code>` values, and the restore walk reads the decoded
    `SymbolTable<(), ()>` before it is installed.
  - It sits outside `redefine` so that `cache` does not depend on it.
  - It enumerates a recorded resolved fact. It is not a scan for identity
    (Principle 24).
- **The callee-module set.**
  `cache/dependency_record.rs::callee_modules` gives the module of every
  enumerated identity in a table. It excludes the table's own module and
  compiler-owned modules through the filter every other edge uses.
- **Record consumers.**
  - `ModuleEdges::of_table` unions the callee-module set with the declared
    edges. The nice worker's writes and `build_dependency_record`'s walk of
    fresh members use this constructor, so the closure follows callee edges
    transitively.
  - `session_v4/index_worker.rs::index_typecheck_into_private` takes its
    declared edges from the structural peel. After the staged publish succeeds,
    it adds the callee-module set of the private module table. A failed index
    typecheck writes nothing.
- **Restore consumer.** `process_form/cache_restore.rs::try_cache_hit_load`
  loads each callee module.
  - `extract_cached_specs` extracts the set before the table is moved.
  - The callee walk runs after the import and re-export walks.
  - Imports, re-exports and callee modules share the per-dependency step
    `register_cached_dependency` (Principle 11). It skips compiler-owned
    modules, `prelude` and installed modules, resolves the file, tries a cache
    hit, and otherwise registers the module fresh.
  - The null-import skip applies to import specs only. A module that is both
    a null-import target and a callee is loaded, because the fresh build
    auto-loads it (`spec/08-modules.md` §8.5.4).
  - Callee modules are not carried as `ImportSpec` values, which would
    misrepresent them as imports.
  - The walk installs no names in the restoring module, as §8.5.4 edge 10
    requires.
  - A callee cycle stops at the installed-module check, as an import cycle
    does.
- **Unchanged.**
  - Explicit edges, their restore walks and the null-import rule for import
    specs.
  - The validated record is never used as the restore list: it is the
    staleness key. Since S130 it holds no null-import target, which §8.3.7
    never loads (§7.6, *Edges*).
  - The builder's settlement, deferral and prelude rules (Principle 26).
  - The manifest and `.meta.json` shapes. This correction changed neither;
    lookup dependencies later add one `.meta.json` field (§7.6.2).
- **Failure direction.** An unresolvable or unloaded callee module makes the
  record unsettled, or makes validation miss. Either way the next session
  rebuilds the module. The correction can lose a cache hit; it cannot serve a
  stale one.
- **Redefinition.** `callees` is replaced when a body re-settles, so the
  edges follow REPL redefinition without over-approximating.
- **Risk.** `callees` completeness now gates cache validity and restore
  loading, as well as redefinition blocking. A missed callee becomes stale
  service or an unresolved GOT, not only a missed blocker.
- **Limits.** The correction covers only references recorded in `callees`.
  The five kinds in [lookup dependencies](#762-lookup-dependencies) stayed RED
  with unchanged faces. That measurement is not acceptance evidence for this
  correction.
- **Evidence.** Independent review accepted the change, and QA judged the
  evidence adequate ([F1 acceptance](../../tests/plan/s122-evidence-delta.md#f1-acceptance-and-qr-classification-2026-09-25)).
  - **Acceptance.** Both callable guards in `tests/cache.rs` failed for the
    intended reasons before the correction, and pass on the delivered source
    in `dev`'s full-suite run and `test`'s cache-target run. The `cache_dep_*`, restored-chain
    and CD-1 cells stayed GREEN.
    - `cache_fq_only_dependency_change_under_cached_importer_matches_uncached_run`:
      the cached run's exit code matches the uncached run after `b` gains a
      `defn` ahead of `f`. The code was 99 against 11 before the correction.
    - `cache_fq_only_dependency_change_not_imported_by_entry_matches_uncached_run`:
      the warm run restores `b`, which no import names. It previously failed
      with `unresolved symbol: __cranelisp_got_b`.
  - **`cache/dependency_record` units.**
    - The callee-module set covers every callable kind, in template and
      concrete lives. A decoded table yields the same set.
    - It excludes the module itself and compiler-owned modules.
    - A table without callees yields exactly its declared edges.
    - A fresh member whose only link to a module is a callee brings that
      module into the closure.
    - A callee module with no loaded source leaves the record unsettled.
  - **`index_worker` unit.** A module that reaches a loaded module only
    through a qualified call records that module among its edges.
  - **`redefine`.** The existing blocking-dependent units stay GREEN.
  - The restore walk has no unit tier; the second guard is its measurement.
    The null-import rule is fenced by FN-1, which runs its restore leg since the
    alias-only registration repair (`bc675d86`).
    The callee-cycle rule is asserted with a falsifier.

#### 7.6.2 Lookup dependencies

**Status: built at `56e4d2e1` (2026-09-26); reviewed with no blocking or
required finding; [QA judged the evidence adequate](../../tests/plan/s122-evidence-delta.md#adequacy-2026-09-26).** The int unit rows, the QR and LD
cells and one full suite pass on the delivered source. The LD-6 fault arming
was observed before the final lint edits; the LD-8 deferral trace was
re-observed on the final binary ([evidence plan](../../tests/plan/s122-evidence-delta.md#qualified-lookup-dependencies--evidence-delta-2026-09-26)).
Int adds no public API: it consumes the approved types recorder unchanged.
The user approved module-wide insert-only maintenance, the exact types API and
cache schema 30 (`sprints/archive/sprint-122.md` §"Lookup dependency implementation
approval — 2026-09-26"). [Qualified lookup dependencies](../arch/interfaces.md#qualified-lookup-dependencies)
defines the fact, carriers and maintenance. This section designs int's
producer, consumers and lifecycle within them.

- **Int's producer: qualified macro heads.** Typecheck records every other
  qualified kind. Int records the macro-head module (§6.8), for two reasons:
  - macro recognition runs before typecheck;
  - a head's expansion leaves no reference to the head's module in the
    expanded form.

  Int records the module after alias substitution, never the alias. It records
  nothing for `/expand`.
- **Attempt state until publication.** Expansion runs before the cluster's
  staging table exists. The recognised modules therefore accumulate in the
  cluster attempt, beside the expanded forms.
  - A dependency gap returns the already-expanded prefix as its continuation,
    and a retry does not re-expand that prefix (§6.2;
    `s117-conformance-recovery.md` §2.1). The accumulated modules therefore
    travel in the continuation.
  - The continuation is one value, the remaining forms plus the set. The
    pool worker, the eval retry loop and the redefinition re-check loop each
    store and return it whole. Its only empty-set constructor is the one for
    unexpanded source, so a holder cannot drop the set while keeping an
    expanded prefix without rebuilding the value from source.
  - A retry from the top starts empty, because its source is unexpanded. A
    gap after the attempt's final publication continues from empty source,
    because that publication already recorded the set.
  - A failure drops the attempt, so nothing unsettled is recorded
    (Principle 26).
- **Recording at publication.** Every staged publication an attempt makes
  records the attempt's accumulated modules into that publication's prepared
  staging after its check succeeds, through the types recorder. Live
  publication consumes that staging and unions the set into the table.
  - Recording follows the publication plan. The plan dry-runs publication on
    a cloned table map, which codegen reads; that clone lacks the recorded
    set. Neither the plan nor codegen reads lookup dependencies, so the order
    changes no outcome. A new reader of lookup dependencies between plan and
    publication must read the prepared staging, not the plan's tables.
  - **An attempt that owes a fact publishes.** The final check makes no
    staged publication only when the attempt owes the live table nothing.
    The owed facts are its checkable entries and its accumulated lookup
    dependencies. See
    [the empty-publication correction](#7621-empty-publication-correction).
    A whole-file rebuild owes nothing further: its fresh table already holds
    none of the prior generation
    ([session transaction §7.3.1](session-transaction.md#731-the-whole-file-rebuild)).
  - The finalize path without a session commits directly and records no
    macro heads. Only unit harnesses reach it; every production compiler
    context carries the session.

  Two kinds of publication exist:
  - **The final cluster check.** Every mode reaches it through
    `process_cluster_once`, so there is one site (Principle 11).
  - **Macro checkpoints** (`s117-conformance-recovery.md` §2.1). A checkpoint
    publishes before the final cluster and survives that cluster's failure.
    It therefore records the modules accumulated so far. This can include a
    module recognised for an unrelated earlier form. Module-wide granularity
    makes that harmless.
  - **Clause staging.** A checkpoint typechecks its clause bodies in a
    scratch staging table, then publishes a separately assembled table.
    Typecheck's lookup dependencies land in the scratch table, so the
    checkpoint must carry them into the published table with its retained
    instances. Otherwise every qualified reference in a macro body is lost.
- **Consumers.**
  - **One table-recorded edge set.** A table's recorded edges are its
    callee modules plus its lookup dependencies, filtered by the same edge
    rule as every other edge (own module and compiler-owned modules
    excluded). `ModuleEdges::of_table` takes this one union (Principle 7).
    For row AC-1, `of_table` also adds the derived proper ancestors of the
    lookup dependencies. No other reader of the stored set takes them, and
    the stored set does not change (built S127;
    [load drive §5](s127-module-load-drive.md#5-lookup-dependencies-and-failure-records-row-ac-1)). Recording is unfiltered
    apart from the types recorder's own-module rule, so a clause body records
    the compiler-owned `macros`; the filter belongs to the consumer.
  - **A restore edge, and no other load edge.** Since S130 the restore walk
    loads each module that a restored table's look-ups name, as a fresh compile
    would have. It was ignored until then, on the claim that no difference could
    be seen. A constructor is compiled in place, so a type's home named by a
    path is recorded as a look-up alone, and each cached start failed with
    "keying drift" ([S130 defects §39](s130-src-defects.md#39-a-start-from-the-cache-loads-everything-a-restored-module-reads-pr3), LK1).
    The object load and `--link` add no edge of their own: they take the
    modules that the session holds.
  - **Not a redefinition blocker.** Blocking-dependent detection still reads
    `callees` only.
- **Table lifecycle.** Census of 2026-09-26 (production `src/`):
  - The session never swaps a live module table. Since S127 it removes
    one only through `drop_table`. That has two callers. The first is the
    unload operation
    ([load drive §2.6](s127-module-load-drive.md#26-unloading-a-module)),
    which removes the whole module. It is used for:
    - the retirement of a child whose declaration its parent's save removes;
    - a refused code turn's discard of what it loaded;
    - a failed `/mod` load's unloading of a failed module's subtree;
    - the save route's unloading of a failed ancestor's subtree, and of an
      ancestor failure that nothing reaches any longer.

    The second is the refusal of an undeclared rebuild
    ([load drive §2.1](s127-module-load-drive.md#21-the-readiness-condition)).
    It drops only the table and keeps the module held and watched.
  - A table starts in one of two ways:
    - empty, at first fresh registration, the entry's included, followed by a
      full compile;
    - decoded by a cache restore, carrying the persisted set of the compile
      that wrote it;
  - A reload recompiles every form onto the existing table (`Replace`
    preserves slots). A REPL turn compiles its forms onto it. Both union into
    the set.
  - Consequences:
    - no path installs a table and then compiles only part of its module, so
      a table's set covers every form compiled into it;
    - within a session no set shrinks. A qualified reference dropped by
      redefinition or reload stays recorded;
    - a stale member costs misses only. It heals once a session misses the
      module's entry and compiles it onto a new empty table.
- **Rewritten restored modules.** A restored module's set can name a module
  this session never loaded, if that member has no file now: restore loads
  every other one (§39 of the S130 defects). If the module is rewritten, its
  record reaches that member and stays unsettled.
  - Rewrites include a REPL turn, the quit-time final persist and a
    dependent re-check.
  - The entry is deferred, then dropped. The earlier entry remains
    (§7.6, *Defer, retry once, then drop*).
  - **Defining turn.** The persisted source changes, so the earlier entry's
    own hash misses next session. The module rebuilds.
  - **Dependent re-check.** It follows a dependency whose source changed. The
    earlier record holds that dependency's older hash, so it misses.
  - **Expression turns and the quit-time persist.** Source and dependencies
    are unchanged, and the earlier entry was validated this session. It
    restores the rewritten artefact, which adds only session-local expression
    wrappers.
  - A module compiled on an empty table, the entry included, never reaches
    this state, because a qualified lookup answers only from a loaded table.
  - **Accepted cost.** A defining turn in a restored module with a
    lookup-only member forces one rebuild of that module next session. No
    object is loaded to avoid it.
- **Assurance.** Grades follow QA's allocation, whose evidence QA judged
  adequate on 2026-09-26. LD-9 subsequently went RED to GREEN; its
  correction and required review repair are complete (§7.6.2.1).
  - **Carried across a gap.** *Measured* for the pool worker by the carry row
    and LD-6: seeding the resumed set empty turned both RED while LD-7 stayed
    GREEN. *Asserted* for the eval and redefinition holders, which hold the
    same value. Falsifier: a REPL turn expands an FQ macro head, gaps on an
    unloaded module, and the next session serves the old expansion after the
    head's macro changes.
  - **Macro heads recorded: asserted, with a named falsifier.** All compiling
    recognition passes through the one cluster recogniser, whose path QR-5
    and LD-6 measure. Falsifier: a qualified macro head expanded outside that
    recogniser whose home change leaves a cached run equal to the pre-change
    run.
  - **Retained earlier entry is sound.** *Measured* for the expression turn
    and the quit-time persist by LD-8, which passes on the delivered source.
    Its arming, the observed deferral of the restored module's entry, was
    re-observed on the final binary (see the evidence plan adequacy record).
    *Asserted* for the dependent re-check. Falsifier:
    a rewrite of a restored module that leaves its source and every recorded
    member unchanged, yet whose rewritten artefact executes code compiled
    against a module version its earlier record does not hold.
- **Acceptance guards.** One `tests/cache.rs` cell (`--run`) per kind was RED
  with its explicit-import sibling GREEN before this change
  ([QR classification](../../tests/plan/s122-evidence-delta.md#f1-acceptance-and-qr-classification-2026-09-25)).
  The type-only kind is a memory-safety exposure: a stale importer
  under-releases. A constructor-only home the importer's object does not bind
  already restored correctly (`cache_qualified_constructor_only_home_restores_warm`).
  LD-2 to LD-8 cover re-export chains, rewrites of restored modules, the
  load fence, warm spellings, the carry and clause bodies.

  | Kind | Guard |
  |---|---|
  | Re-export first hop (`b/f`, where `b` re-exports `c/f`) | `cache_qualified_reexport_first_hop_change_matches_uncached_run` |
  | Constructor, value and pattern positions | `cache_qualified_constructor_tag_change_matches_uncached_run` |
  | Dotted accessor | `cache_qualified_accessor_field_order_change_matches_uncached_run` |
  | Type-only reference | `cache_qualified_type_only_field_change_matches_uncached_allocator_counts` |
  | FQ macro head | `cache_qualified_macro_head_expansion_change_matches_uncached_run` |

- **Int unit rows** (submodule × scenario; Principle 23):
  - `cache/dependency_record`:
    - the table-recorded edges of a table carrying both callees and lookup
      dependencies are their union, without its own or compiler-owned
      modules;
    - a decoded table yields the same set;
    - a fresh member whose only link is a lookup dependency brings that
      module into the closure;
    - a lookup member with no loaded source leaves the record unsettled;
    - a restored member settles from its record without its lookup members
      being loaded.
  - `process_form`:
    - an alias-qualified macro head publishes the target module, not the
      alias;
    - a bare head publishes nothing;
    - a cluster whose check fails publishes nothing;
    - **the carry row:** an FQ macro-head expansion, then a later reference to
      an unloaded module (gap, then retry), publishes the head's module;
    - **the checkpoint row:** a qualified reference inside a macro clause
      body reaches the published macro table.
  - `expander`: `/expand` of a qualified macro head changes no table.
- **Rejected.**
  - *Walking schemes and concrete views for type and constructor homes*
    (formerly B1). It would enumerate one relation a second time, beside
    resolution's record (Principle 7).
  - *A session-side, unpersisted set of macro homes* (formerly C1). A restored
    module's rewrite would drop it, which is the original under-keying.
  - *Recording at recognition directly into the live table.* It would record
    from unsettled state. It would also write the table the recogniser is
    reading.
  - *Loading lookup dependencies on restore, for validity.* Validity needs
    only their hashes (the user's 2026-09-26 direction), and it still reads
    no more. They are loaded since S130 for another reason: the restored
    module's code reads them (§39 of the S130 defects).
  - *Settling an unloaded member from the module's own earlier record.* This
    keeps a hit after a defining turn. It needs the earlier record retained
    past the source refresh, plus a second settlement rule. Build it only if
    the rebuild cost is measured to matter.
  - Optimisation-aware selectivity is
    [ACT-0992](../../sprints/actions/ACT-0992-optimisation-aware-cache-invalidation.md).

##### 7.6.2.1 Empty-publication correction

**Status: implemented and independently reviewed, uncommitted (2026-09-26).**
LD-9 and its allocated module evidence pass. The required R-1 correction
passed its finding-scoped re-review.

- **Regression (LD-9, RED to GREEN).** Before correction, `(b/m)` expanded to `(begin)`, leaving
  the cluster with no checkable entry and no reload demand. The final check
  returned no prepared publication. `finalize_cluster` dropped the
  attempt's accumulated set on that arm, so `a`'s entry was written without
  `b`. After `m` changes to expand to a `defn` that `main` calls, the cached
  run restores the stale `a` and fails, while the uncached run exits 99. The
  anchored sibling, where `a` also defines `anchor`, is GREEN.
  - Guard:
    `tests/cache.rs::cache_qualified_macro_head_with_empty_expansion_change_matches_uncached_run`
    ([allocation](../../tests/plan/s122-evidence-delta.md#post-checkpoint-qa-batch--db-1-r1-v-ld-9-and-citation-pass-h1h4-2026-09-26)).
  - The same arm drops the set for any expansion that leaves no checkable
    entry, such as one yielding only structural forms. An expansion yielding
    only macro definitions records through its checkpoint.
- **Correction: one publication decision over everything the attempt owes.**
  - The prepare step takes one decision, "nothing to check, yet something to
    publish", starting from an empty staging. Do not add a second one.
  - The attempt's lookup dependencies travel into the prepare step as the
    owed value. The value's own emptiness test is the whole no-publication
    condition. A fact later added to what an attempt owes joins that value,
    so the decision cannot omit it (Principle 7, Principle 26). The whole-file
    rebuild's established reference is a check input, not an owed fact, and
    does not join it.
  - The prepare step records the set into every prepared publication it
    returns, including the empty one. This replaces the caller's recording
    after the call, so the final check has one recording site. Recording
    still follows the publication plan; the note in §7.6.2 stands.
  - An empty publication with no targets builds no JIT. Its scheduler
    notification equals the one for no publication. Staged publication
    unions the set into the live table, as the
    [interfaces maintenance fact](../arch/interfaces.md#qualified-lookup-dependencies)
    requires.
  - An attempt owing nothing still makes no publication.
- **Unchanged.** Public API, the types recorder, the cache schema, the macro
  checkpoint's recording, the restore walk and every other mode path. All
  three modes reach this through `process_cluster_once` (Principle 11).
- **Grade.** *Structural* at the decision: the one emptiness test destructures
  the owed value exhaustively, so a fact added to it does not compile (E0027)
  until the decision names it. That an owed fact joins the value, and that
  its term is correct, rest on this design rule and the unit rows below.
  *Measured* by LD-9 and the positive unit rows observed RED then GREEN;
  the negative rows remained GREEN.
  - The REPL turn path shares the core, so it is *asserted*. Falsifier: a
    REPL turn `(b/m)` with an empty expansion, whose persisted module
    restores next session after `m` changes, differs from `--no-cache`.
- **Unit rows** (Principle 23):
  - `worker`:
    - a cluster with no checkable entry and a lookup set
      returns a prepared publication whose staging holds the set;
    - the same cluster with an empty set returns no publication.
  - `process_form`, beside the §7.6.2 rows: a module whose only form is an
    FQ macro head expanding to `(begin)` publishes the head's module. The
    negative leg is a bare head with the same expansion, which publishes
    nothing.
- **Rejected.**
  - *Record into the live table on the no-publication arm.* This bypasses
    staged publication, which the interfaces maintenance fact requires, and
    adds a second recording site.
  - *A caller-side empty commit in `finalize_cluster`.* This duplicates the
    prepare step's empty-staging arm and its decision (Principle 7).
  - *Always publish.* Imports-only modules and empty turns would pay a
    publication plan for no owed fact. It would also overwrite their
    unresolved-dispatch product. Neither cost is measured as acceptable.
  - *Synthesise a placeholder form for an empty expansion.* This invents
    source the program does not contain.

#### 7.6.3 Slot-layout identity (ACT-1052)

**Status: built at `3c4c0f7b`, with the backend's `CACHE_SCHEMA_VERSION` 34
and the `dependency_hashes` rustdoc correction at `f3f9cc47`; the stored
layout ends at a `.meta` rewrite at `c53a3f4b`; the shared decode that
repays its warm-start cost is built at `2d3a5b3e`, and the cost obligation
is closed (*Cost* below).** Private to `src/`. No
public API change: `CachedModuleRef::dependency_hashes` stays a map of opaque
strings and `check_manifest` is unchanged ([BC](../arch/bounded-contexts.md)
§6, the cached object's validity record). It changes what a persisted value
means, which the schema bump records.

**The fault.** An importer's object embeds the GOT slot index of each
callable it calls in a dependency. A REPL language-type change with no caller
gives the callable a fresh slot and retires the old one
([session transaction §7](session-transaction.md#71-the-commit-gate-is-the-single-slot-policy-authority)),
and the faithful write persists the moved layout (§8.2 there). A later edit
that restores the text leaves the dependency's source hash unchanged, so an
importer compiled against the old layout validates and calls a retired slot.
`qa` confirmed the mechanism with a control that differs only in whether the
slot moves (ACT-1052, K-6).

**The rule.** Each member of a record is keyed by its *derivation key*: its
source hash together with a fingerprint of its authored slot layout.

- **Authored slot layout.** The map from each codegen target of the member's
  table to its slot index, excluding minted instances (`minted_from:
  Some(_)`) and the synthetic `__expr`. This is the set another module's
  object can embed: an instance is minted in the module that demands it
  ([monomorphisation §3.7](../typecheck/monomorphisation.md#37-cross-module-body-recheck-scoping)),
  and no other module refers to `__expr`. Retired slots are not
  part of it; only live assignments are.
- **Writing.** The record builder keys each walked member, fresh or restored,
  by its stashed source hash and the layout of its live table when the entry
  is written. An inherited member keeps the key its restored record holds.
- **Validating.** The current key of a member is its current source hash
  (as today) and the layout of the version the session will link the
  importer against:
  1. the member's live table, when the session holds one: a terminal table,
     a restored table, or the table of a load still in flight, which matches
     nothing. The entry is such a load while a dotted entry's ancestors load
     ([S130 band §29](s130-src-defects.md#the-preload-goes));
  2. otherwise the authored layout of the member's stored `.meta`, when
     the member's own restore verdict is that it restores from that
     `.meta` ([§7.6.5](#765-a-regenerated-modules-key-r-meta-span), *A
     member that will not restore*);
  3. otherwise none, which is a miss.

  Rule 1 reads whatever table the session holds, published or not
  (*Tables that have not published*, below).
- **One current-key source.** Today's current-hash source becomes the
  current-key source, and every validity query goes through it: the
  dependency handlers' restore check, the index worker and the lifecycle's
  own query. No caller compares layouts itself (Principle 7).

**Tables that have not published.** Rule 1 accepts a member's table whether
or not the member has published. `ModuleSources::live_layout`
(`src/cache/dependency_record.rs`) reads any table in the session's tables
and consults no scheduler state. The record builder is different: it
requires a fresh member's terminal typecheck, because it records the edges
the member settled (Principle 26). Validation needs only the layout the
importer will link against, which is the live table's at any moment. A
session holds a table that has not published in three windows:

| Window | Table | Matches the importer's record when |
|---|---|---|
| A fresh load, from `register_dep` (`src/process_form/dependency.rs`) to its publication | Empty: no authored slot | The recorded layout is empty too, that is, the member has no function, implementation method or macro clause |
| A fresh load, from the publication's table write (`worker.rs::publish_prepared_generation_with`) to `notify_source_pass_ready`, which spans the batch's JIT | Complete | Fresh numbering reproduces the recorded layout, as it does for an unedited module compiled cold |
| A restore, from `install_cached_table` (`src/process_form/cache_restore.rs`) to the restored module's registration | The stored table | Always, for the layout the member's own restore validated |

Each match is sound: the importer's object embeds only the member's slot
numbers, those numbers equal the recorded ones, and the slots hold code
before the program runs.

What this means for the two races the module rows guard:

- *The restored-parent race* ([§6.11](#611-module-cycles-at-publication),
  *A restored parent*, face 1). A declared child imports `super`, so its
  publication waits on its parent's signatures, and the child cannot be in
  the second window when its parent is validated. Only the first window
  applies, and only to a child with an empty authored layout that some other
  route registered before the parent was checked. The S124 fault needs a
  child method that the parent's completion reader resolves, and such a
  child has a non-empty layout. No deterministic end-to-end route opens.
- *The mixed-restore race*
  ([binary design §6.1](s125-binary-clean.md#61-read-publication-before-the-tables-1090)).
  A restored `m` whose member `p` is in the second window is keyed by `p`'s
  complete table and restores, while `p` is still unpublished. That is the
  mixed state. Reaching it needs `p` registered by a fresh module before
  `m` is validated, and `m`'s check must fall inside `p`'s JIT interval.
  The interleaving decides it, and an end-to-end cell cannot hold the window
  open. A fresh module that registers `p` and is in the trace form's static
  closure also makes the body wait for `p`'s publication, which closes the
  planning window. The module rows remain the race's only discriminating
  guard.

*Evidence for `qa`.* No end-to-end cell is owed. One module row would pin the
second window, which no row covers: in `src/cache/dependency_record/tests.rs`,
a member whose table holds a complete matching layout while its scheduler
state is not terminal keys its importer `Valid`, and the same member with an
empty table keys it `Stale`. *Falsifier for this answer:* a deterministic
launch sequence in which a restored module's validated record names a member
that publishes after the module restores, observed as a module-trace hit for
the importer while the member is still compiling.

**Why not the alternatives.**

- *Make slot layout a function of source.* Not possible without renumbering
  live slots, which cached objects and frozen code embed (§8.1 there).
- *Invalidate importers when a module's layout moves.* A sweep of the
  manifest at write time would cover this face, but it is a second mechanism
  beside validation, it acts only at the next flush, and it cannot see a
  dependency rebuilt fresh with different numbering.
- *A typed layout field on the manifest.* Returns to `arch`'s gate and buys
  nothing the opaque key does not.

**Cost.** `dev` measured an exemplar warm `--run` (debug) at about 0.96 s
before the change and 1.23 s after it. A rise of over a quarter on the path
the cache exists to make fast is material.

- **Attribution** (`dev`'s profile of a warm debug `--run
  exemplar/tests.cl`). The run made 37 cache checks over 1,030 member keys,
  in about 400 ms.
  - The stored half takes about 300 to 308 ms: 36 decodes of a member's
    `.meta`, made only to read its layout.
  - The modules' own restore decodes the same files again, about 302 ms in
    35 decodes. That cost predates the change.
  - The live half, fingerprinting loaded members, takes 7 to 8 ms.
  - Re-reading and hashing source takes about 90 ms, which predates the
    change.

  The added cost is therefore a second decode of a file the session decodes
  anyway.
- **The remedy: one decode per stored `.meta`.** `ObjectCache` holds the
  decoded stored module, not only its layout. Validation's rule 2 reads the
  layout from it, and the member's metadata restore takes the same value
  instead of reading the file again. The held value exists only while the
  session holds no table for the member. It ends when the session first
  holds a table for the member, whether by that restore or by a fresh load,
  and when its `.meta` is rewritten (`ObjectCache::write_meta`, as built at
  `c53a3f4b`). Validation reads a live table whenever one exists (rule 1),
  so it never needs a held value after that point. Correctness never depends
  on the hold, because a missing value is decoded from the file. It uses the
  backend's public `try_load_cached_module` and `CachedModule` unchanged, so
  it is private to `src/`. It changes no persisted value, no schema and no
  public item.
- **Why this meets the bar.** Validation and the metadata restore share one
  decode per restored member, so the decode the change added is gone. What
  remains of the added cost is the live half, 7 to 8 ms, which is not
  material. The live half therefore gets no memo.
- **Measured at `2d3a5b3e`** (`qa`, four warm debug runs of `--run
  exemplar/tests.cl`): 0.89 to 0.94 s, against 0.96 s before the change. The
  bar is met.
- **The object load's decode is not part of this obligation.** A restored
  member is still decoded twice: once for validation and its metadata
  restore, and once more when its object is loaded
  (`worker.rs::load_cached_module_via_linker`, 33 of 70 decodes on that
  run). The second read predates S124, so it is in the 0.96 s baseline; the
  attribution above omitted it. No requirement or bar asks for it, so the
  design asks for nothing further.
  - *Potential extension.* The object load takes the facts it needs from
    the decode the metadata restore already took, or from the restored
    table, instead of reading the file again. *Trigger:* a warm-start
    requirement, or a profile in which that decode is the largest share of
    a warm start the project wants faster.
- **Not taken: a manifest self-key.** Recording each member's derivation key
  in its own manifest entry would remove validation's decode, but the
  member's restore would still decode the file. It saves a decode only for a
  member that validation reads and the session never restores: one in 36
  here. It needs a schema bump in `dev` (backend) and a change to the rule
  "the module itself is never a member". *Trigger:* a profile in which
  validation decodes a material number of members that are never restored.
- **Falsifier.** With the shared decode, the warm start stays materially
  above 0.96 s, or the profile shows more than one decode for a restored
  member outside its object load. The cost is then elsewhere and is profiled
  again. Neither was observed at `2d3a5b3e`.
- **What `dev` builds** (`src/cache.rs`, `src/process_form/cache_restore.rs`).
  The held decoded module in place of the held layout, the take at the
  metadata restore, and the end when the session first holds a table.
  Module rows:
  - a validation followed by the member's restore decodes the file once;
  - a rewrite between them makes the restore read the new file;
  - a member loaded fresh after validation holds no decoded value;
  - `a_stored_meta_overwrite_is_read_by_the_next_validation` stays green.

**Constraints for `dev`.**

- A live-table read during validation takes a read guard on the member's
  table only, and never while the caller holds a mutable guard on the same
  map shard.
- The key's string form is private. It must not be equal to any
  source-hash-only string, so a record written before the change is a miss
  even without the schema bump.

**Gaps it does not close.** §7.6's gaps 2 and 3 apply to the layout half as to
the hash half: a write-time read can record a layout the importer was not
compiled against. *Falsifier for the rule as a whole:* another derived fact
that a REPL increment can change while the source text returns to an earlier
version, observed as a stale restore whose members' keys all match.

**Evidence (for `qa`).** K-6 and its control in `--run`, `--link` and the REPL
`/mod` leg. Unit rows: a layout move with an unchanged hash makes a record
stale; an unchanged layout and hash keeps it valid; a minted instance or
`__expr` slot change does not invalidate; a member with no live table and no
stored `.meta` is a miss; a member being built fresh is a miss; an S123-era
record is a miss.

#### 7.6.4 Reference edges and the covered trace set (row B10)

**Status.** Designed 2026-11-19 to the user's ruling on trace coverage
(Reading A, `sprints/archive/sprint-124.md`, Notes) and to `arch`'s contract that the
set is rooted at the finished module in every mode
([tracing §5.1](../arch/tracing.md#51-which-modules-a-form-covers), row B10
in [§5.1.1](../arch/tracing.md#511-how-the-set-reaches-the-backend)).
The enumerator and the restore walk landed at `69cd9c18`, the covered set
and both callers at `f8c55626`. Re-read against source at `ed6f4d87` for
two corrections:

- **C1, ACT-1087:** the object pass waits for the prelude (*Settled
  members*, below). Private to `src/`; no public change.
- **C2, ACT-1086:** a form in a generic library function is covered from
  the library (*The form's home*, below), to `arch`'s row B10-C2 and its
  template-module read, decided at `26fbee2f`.

**The enumerator.** One crate-private function in
`src/cache/dependency_record.rs` returns a module's reference edges (§7.6),
read from its table. It is generic over the table's store parameters, so a
decoded `.meta` table and a session table answer alike.

- Each import and each re-export whose names list loads, resolved through
  the table's declared children (§6.9). Whether a spec loads is `names_load`
  in `src/imports.rs`, the null-import rule's one source; the enumerator
  calls it and states no rule of its own.
- Every callee module (§7.6.1), before the record's compiler-owned
  exclusion, so a platform module the module calls is an edge here.
- The prelude, when the module's fallback bit is on and the session holds a
  prelude table: the record's prelude rule (§7.6, *Prelude edge*), read from
  the same place.
- Never the module itself, and never a declared child.

**Consumers.**

1. **The restore walk.** `walk_restored_module` registers each reference
   edge of the decoded table in place of its three loops over imports,
   re-export targets and callee modules, and then enrols declared children
   as today. Since S130 it also walks the prelude, when the module receives
   it, and the modules its look-ups name; `register_cached_dependency` loads
   each as any other, and skips one with no file (§39 of the S130 defects). Registration order
   becomes the set's order. A miss registers without blocking, so the order
   changes no result. That is asserted; the restore rows and REPRO-1081's
   routes are its falsifiers.
2. **The covered set.** A second crate-private function beside it returns
   the value of B10's `trace_modules` for a root module and a set of
   tables: the transitive closure of reference edges from the root, each
   member's edges read from its own table; plus `primitives`; less the root
   and `macros`, whose GOT no image defines.

**The finished module at a JIT batch.** No pre-pass and no recompilation is
needed for an ordinary form. No JIT batch compiles an ordinary form of a
module file before the file's last reference edge exists. What the session
holds at that batch:

- **Imports.** A module file is one cluster (§6.2). Its Pass-0 peel records
  every `import`, `export`, `mod` and `platform` form of the whole file
  before any body is expanded or checked (§6.1; `attempt_cluster` runs the
  prologue before Pass 2). An import that a macro expansion produces is
  recorded during Pass 2, which still precedes the ordinary batch. Every
  import and re-export edge is present at that batch wherever the form
  stands, so an import written below the form is not a live case.
- **Callee modules.** Every ordinary form of the file joins one HM cluster,
  which is typechecked whole into one staging table
  ([conformance recovery §1](s117-conformance-recovery.md#1-one-ordinary-hm-cluster-with-source-ordered-macro-checkpoints)).
  Typecheck records each binding's callees there, including a function used
  as a value through a qualified name. A dependency gap retries from the
  top, and codegen runs only for the attempt that reaches `Done` (§6.3).
- **The view.** The one ordinary codegen batch compiles against the
  prepared view: a copy of the live tables with the whole staging published
  into the root's table
  ([§1.1.1 there](s117-conformance-recovery.md#111-prepared-module-view-and-got-isolation);
  `worker::plan_staging_commit_inner`). The root's callee modules in that
  view are those of every ordinary form in the file.

So the set derived from that view is the finished module's. In `arch`'s
falsifier, the binding that calls `(g x/f)` records `x` as a callee in the
same staging `g` is compiled from. A cold `--run` therefore covers `x`, as
the cached object and `--link` do. A whole-file rebuild is one `Replace`
cluster, so it holds too.

**The one earlier batch: a macro checkpoint.** A `defmacro` publishes its
clauses at its source position, before the ordinary batch
([§1.1.2 there](s117-conformance-recovery.md#112-a-complete-defmacro-is-its-own-publication-checkpoint)).
A trace form in a clause body is compiled from the checkpoint's view, which
lacks the callee modules of the file's ordinary forms. The set passed is
that view's closure, a subset of the finished module's.

- **Why the difference is not observable.** A trace records calls made
  inside its extent.
  - A clause may call only already-committed macros of its module and
    already-available dependency modules, whose tables are final.
  - Its arguments are syntax, so no function value from another module
    reaches it.

  Every module the extent can enter is therefore in the checkpoint's set.
  The nice worker's object covers the finished set; its extra members
  receive no call from the clause.
- **Grade: asserted, with a named falsifier.** A trace form in a macro
  clause records fewer frames when the clause is compiled cold than when it
  runs from a restored object.
- **Not chosen.**
  - *A pre-pass for the file's callee modules.* Callees are typecheck's
    resolution product. A scan of written qualifiers is a search for
    identity (Principle 24). It misses macro-produced references and
    trait-implementation homes, and can name a module that never gets a
    table, which B10 makes a codegen error.
  - *Recompiling clause bodies at the module's end.* A second compile of
    published code, for no observable difference.

**Derived once, at commit planning.** The covered set is derived where the
exact batch is: at the commit-planning step that every prepared publication
shares, ordinary cluster and macro checkpoint alike, from the prepared view.
It is stored on the prepared turn beside the batch. The codegen call passes
the stored set and does not derive it again (Principle 7, Principle 26). The
nice worker derives the set from the session tables at its object pass,
with the same function.

**Settled members.** The set is read from members' slot claims. A member
fixes its claims when it publishes a generation: a fresh cluster's commit,
or a restore. A member read before then makes the set depend on scheduling.
A listed member with no table is a codegen error under B10.

The root's own edges are published at its batch. Its imports are behind
the signature barrier, and its callee modules behind the gap that loaded
them. Two kinds of member can still be unpublished.

1. **A module reached through a restored member's callee or re-export
   edge.** The restore walk registers such an edge without waiting, and the
   root's barrier waits on written imports only. The case needs the
   restored member to hit while the edge misses. The member's record keys
   the edge's whole closure, so that happens only when the edge's own entry
   is absent, stopped or dropped (§7.6, *Defer, retry once, then drop*;
   §7.7).
   - **Rule.** Commit planning answers a dependency gap on the first
     unpublished member, through the one dependency seam
     (`drive_module_dep`, §6.2). The cluster retries when that member
     publishes. A macro checkpoint takes the gap path its clause check
     already has. The gap names a module, like the prologue's; it is
     int-private and is not a `ResolutionGap`, which names a symbol or a
     type.
   - **No deadlock.** A wait closes a cycle only when the member's
     publication waits on the root through reference edges. The publication
     check refuses that program in every mode (§6.11), and the acyclicity
     check before every recorded wait reports it rather than hanging. A
     parent that awaits its declared children has already published, so a
     child that imports `super` does not wait.
2. **The prelude, for a module compiled before it publishes.** The
   population and the accepted residual are `arch`'s
   ([tracing §5.1](../arch/tracing.md#51-which-modules-a-form-covers),
   *Not met in source*): the declared children of the modules the prelude
   depends on, and the modules those children load. Waiting at the batch
   would deadlock `prelude → parent → child → prelude`, which is why the
   signature barrier excludes the edge (§6.12). The JIT batch's walk covers
   the prelude as it stands and does not follow its edges.

**The object pass waits (C1, ACT-1087).** The object pass is off every
publication path, so it can wait for any member, the prelude included.
It reads members through the same published predicate as commit planning.
An unpublished member defers the pass until that member publishes or
fails.

- **Why it is needed.** At `ed6f4d87` the nice worker reads every member
  as published (`|_| true` in `emit_object`). A child of a prelude
  dependency reaches its terminal pool, and its object pass becomes
  claimable, before its parent is terminal (FIXME 0342's deferral). The
  prelude is still blocked in Pass 0 on that parent's re-export
  (`handle_export` waits on an in-flight target), so its live table
  records no later `export`. The object therefore covers the prelude with
  only the edges recorded so far. The cache keeps that object valid, and
  restores and `--link` use it. This is why `qa` sees the frame missing in
  every launch, not only the first (ACT-1087).
- **The rule.** The walk takes one choice, made by its caller, for an
  unpublished prelude:
  - commit planning reads it as it stands;
  - the object pass answers it as unpublished, like any other member.
  The settled-member predicate itself is the one commit planning uses
  (ready for declaration, or failed).
- **Deferral.** An object pass answered with an unpublished member goes
  back to the object queue, held on that member. It becomes claimable
  again when the member reaches its terminal pool or fails. It reports no
  object completion while held, so `--run`'s object wait and the `--link`
  flush wait for it.
- **No deadlock.** No publication, and no wait a publication makes, waits
  on object completion. The prelude has published or failed before an
  entry's batch runs, so it has before any object wait or flush. When the
  session begins to wait for objects, a pass still held on an unpublished
  member stops through the object pass's existing stop record, naming the
  member. The stop refuses `--link` (T-LINK-STOP) and leaves `--run`
  to compile the module next launch. Asserted; falsifier: that stop
  observed in any program that builds.
- **What it changes.** A module's object and its record are a function of
  the program, as B10 states. The settled-member case 1, which was asserted
  for the nice worker, becomes structural: the pass cannot read an
  unpublished member.
- **What remains** is `arch`'s accepted residual, the cold JIT batch: a
  first `--run`, a `--no-cache --run` and a REPL start omit the frame, and a
  later `--run` and `--link` record it.

**Which modules compile while the prelude is unpublished.** `arch` asked
whether a module outside its population can reach a JIT batch while the
prelude holds a table and has not published. On the paths read at
`ed6f4d87`, none can.

- **A fresh load.** The `Replace` arm of `process_cluster_once` injects the
  prelude before its Pass-0 peel. The first module to find no prelude table
  registers the prelude and blocks on it before it registers any dependency
  of its own. While the prelude is in flight, the only modules registered
  are those the prelude's own load activity registers, transitively:
  - its imports and re-exports, which must have the implicit import off,
    or the cycle is refused (§6.12);
  - the declared children those modules enrol;
  - every module any of these loads, by an import, a re-export or a
    qualified reference.

  This is `arch`'s population, read transitively and including loads by
  qualified reference.
- **A REPL turn** takes the `Additive` arm, which does not inject. It runs
  only after startup, and startup's entry batch waited on the prelude.
- **A prelude rebuild** is eval-synchronous. The reload order puts each
  module whose implicit import is on after the prelude (§6.12), apart
  from this same population.
- **A module the prelude reaches only through `export` or a qualified
  reference** while its implicit import is on can compile against the
  in-flight prelude (§6.12, *Reach the static gate does not see*). The
  publication check then refuses the program, so no trace runs.
- **Grade: asserted, with a named falsifier.** The falsifier is a JIT
  batch outside the population whose commit planning reads the prelude
  while the scheduler does not hold it ready for declaration. The
  scheduler trace shows it.

**The form's home (C2, ACT-1086).** A form covers from the module whose
source holds it; an instance belongs to its template's module
([tracing §5.1](../arch/tracing.md#51-which-modules-a-form-covers)). The
crossing is `arch`'s row B10-C2: each target travels with its own covered
set (`cranelisp_backend::CodegenTarget`), and `CallableArm::template_module`
names an instance's template module
([§5.1.1 there](../arch/tracing.md#511-how-the-set-reaches-the-backend)).
This section is int's half.

- **Why it is needed.** A generic or constrained function from another
  module is instantiated in the demanding module and compiled in that
  module's batch
  ([monomorphisation §3.7](../typecheck/monomorphisation.md#37-cross-module-body-recheck-scoping)).
  At `ed6f4d87` commit planning roots one set at the batch's module
  (`worker::covered_set`), and the backend covers that set and
  `module_path`. In ACT-1086's subject the form in `m/run`'s instance,
  compiled in `app`'s batch, therefore covers `app`'s closure, which holds
  `z`. The control's monomorphic `run` compiles in `m`'s own batch.
  Read from source, not executed.
- **The module of origin.** A target's module of origin is its arm's
  `template_module()`, and the batch's module where that is `None`. Int
  reads it there and nowhere else
  ([Principle 24](../arch/principles/24-resolve-once.md)).
- **One set per module of origin.** Commit planning collects the distinct
  modules of origin among the batch's targets. For each one, it derives
  that module's covered set over the same prepared view, by the same walk
  with the same settled-member and prelude rules. It then adds the module
  of origin itself, because row B10-C2's set is whole and the backend adds
  nothing. A module of origin other than the batch's is a dependency of the
  batch's module, already published, so it adds no unpublished-member case.
- **Pairing.** The prepared turn stores the batch's targets and one set per
  module of origin. The JIT caller pairs each target with its set as
  `CodegenTarget`s and passes them; it derives nothing. The object pass
  derives the sets the same way from the session tables, under C1's
  predicate, and pairs them the same way. Every target gets a set,
  including a body that holds no form.
- **The prompt observation.** The REPL records `app/af` for `(run af)`
  because the prompt's module is the batch's. The batch modes record no
  frame because a function value taken in its own unit is called past its
  slot, which is the backend's (tracing §3.5, *Every call to a slotted
  function goes through its slot*). After C2 no mode covers `app` for this
  form, so all give 40.

**A REPL turn and a later turn.** Spec §4.12.3 does not say whether a
prompt form covers the program when it was entered or when it runs.
[Tracing §5.1](../arch/tracing.md#51-which-modules-a-form-covers) records
the question as open with the user, and current behaviour stands. What the
rule above does there:

- Each turn is its own cluster (§6.2). Its batch derives the set from the
  prepared view of the prompt's current module at that turn. A function the
  turn defines covers that module's closure as it stands then, including
  modules the turn itself loads.
- A later turn that loads a module, by `/import`, an `import` form or a
  qualified reference, adds the edge only for the forms it compiles. The
  earlier function is not recompiled, because no redefinition recompiles a
  dependent
  ([session transaction §5.2](session-transaction.md#52-no-symbol-is-left-broken)).
  A third turn that calls it records no frame inside the new module, unless
  the function was redefined after the load. A function that the module's
  file defined behaves the same when a turn extends the module.
- In the next session the entry module is compiled again from its saved
  source as one cluster (§7.6.2, *Table lifecycle*), so the same function
  then covers every module the saved file reaches. A non-entry module
  extended at the prompt and restored from the cache covers its table as
  its last object pass found it.

**What each caller passes.** At `ed6f4d87` the production callers of
`compile_to_module` are two. Each passes, after C2, one `CodegenTarget`
per batch target, paired with the set of that target's module of origin
(*The form's home*):

- `worker::compile_and_publish_prepared` is the one JIT caller. It serves
  pool-worker clusters, eval-thread clusters (each `--run` and `--link`
  entry and each REPL turn) and macro checkpoints, and pairs the targets
  with the sets stored on the prepared turn.
- The nice worker's `emit_object` derives the sets from the session tables.
  Until C1 it reads every member as published.
- `worker::inline_jit_codegen_for_names` is `#[cfg(test)]`. It and the
  backend's test callers pass the set their fixture means.

No caller branches on mode or on which module is the entry
([Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md)).

- **The entry module** covers the whole program, because every module the
  program loads is reached from the entry by an import or a call. A
  declared child the entry never imports is not covered; nothing calls into
  it except through a trait implementation it writes. That such a call
  records the child as a callee module is asserted; the falsifier is an
  entry form that calls a trait method whose implementation lives in such a
  child.
- **A REPL turn** compiles in the prompt's current module through the same
  prepared turn. Its view holds the turn's own callee modules, so a call at
  the prompt through a null import is covered.

**Why declared children are not covered.** A declared child is not an
import. A fresh parent enrols its children only after its own cluster
commits (`process_form/dependency.rs::drive_submodules`), so a child
can have no table at the parent's batch, and B10 makes a listed module with
no table a codegen error.

**Routed to `arch`.** Nothing open. Row B10-C2 and the template-module
read decided C2's crossing, tracing §5.1 now names C1, and the population
question is answered above.

**Build order.** Steps 1 and 2 of B10 landed at `69cd9c18` and
`f8c55626`. The remaining steps are `arch`'s A2 and A3
([interfaces, remaining build order](../arch/interfaces.md#the-unattributed-codegen-failure-row-b15)).

- **C1 (A2)** builds alone in `src/` and changes no public item. It lands:
  - the walk's caller-chosen treatment of an unpublished prelude;
  - the object pass reading the published predicate;
  - the hold and release on the object queue, and the stop when objects
    are awaited.

  It turns REPRO-1087's restored and linked legs green, with the control
  unchanged. The cold legs stay RED, carried as `arch`'s accepted
  residual.
- **C2 (A3c)** follows the types read (A3a) and is one commit with the
  backend's `CodegenTarget` and discovery change (A3b), from one tree.
  `dev`(`src/`) lands:
  - the module-of-origin read and one covered set per module of origin,
    the module itself included, at commit planning, stored on the prepared
    turn;
  - the JIT caller pairing each target with its stored set;
  - the object pass deriving and pairing the same sets;
  - the test caller passing its fixture's set per target.

  It turns REPRO-1086's subject legs green, with the control and the
  entry-function subject unchanged. Every existing trace cell that records
  a call in the form's own module is the falsifier of the set listing that
  module.

**Module rows.** Steps 1 and 2 landed with theirs, in the
`src/cache/dependency_record/` and `worker` tests.

C1:

- `cache/dependency_record`: with the prelude unpublished, the walk the
  object pass asks for answers the prelude as unpublished; the walk commit
  planning asks for covers it and follows none of its edges;
- the object queue: a held pass reports no completion; it runs when its
  member publishes, and when its member fails; a pass still held when
  objects are awaited stops with the located cause;
- `nice_worker`: a child of a prelude dependency, built before the prelude
  publishes, gets an object whose set holds a module the prelude re-exports.

C2:

- `worker`, at commit planning:
  - a batch holding an instance whose template lives in `m` stores a set
    for `m` that holds `m` and excludes the batch's module and its other
    callees;
  - a batch of only its own definitions stores one set, for the batch's
    module, which holds that module;
  - every target the codegen call receives carries the set of its module
    of origin;
- `nice_worker`: the object pass pairs the same targets with the same sets.

**Cells.**

- **REPRO-1086 and REPRO-1087** are `test`'s, as the filings allocate
  them. C1 and C2 turn the legs named above.
- **For `qa`:** whether the macro-checkpoint falsifier, the population
  falsifier above and C1's stop become cells.

**Clean house.** C1 touches `src/cache/dependency_record.rs`,
`src/session_v4/nice_worker.rs` and `src/scheduler.rs`. C2 touches
`src/worker.rs`, `src/session_v4/nice_worker.rs` and
`src/cache/dependency_record.rs`. Neither changes
`src/process_form/dependency.rs`, so ACT-1079 is not drawn in and stays
carried.

#### 7.6.5 A regenerated module's key (R-META-SPAN)

**Status: built and accepted (S126 Phase 5).** The regeneration key
(`src/cache.rs::regeneration_key`) and the restore verdict
(`ObjectCache::restore_verdict` in `src/cache.rs`, over `ValidityQuery` in
`src/cache/dependency_record.rs`, and read by `try_cache_hit_load` in
`src/process_form/cache_restore.rs`) are built in the
uncommitted tree. `qa` accepted the fix and condition 33's rule
([S126 evidence §26.8](../../tests/plan/s126-evidence-delta.md#268-addendum-the-restore-verdict-read-in-one-full-run-2026-12-02)).
Both are private to `src/`: no cross-crate item, no persisted field and no
`CACHE_SCHEMA_VERSION` step.

**The invariant.** A module's manifest key is the hash of a text only when
reading that text built the module's table. A restore installs the decoded
table whole, spans included, so a hash-matched restore is sound only for
such a table. This is the premise that
[session persistence §2.4.2](session-persistence.md#242-backing-file-rehydration)
and [io integration §1.4](io-integration.md#14-each-definitions-written-origin-row-wo-1)
rely on.

**The fault** (R-META-SPAN, confirmed by `qa` in
[S126 evidence delta §25.4](../../tests/plan/s126-evidence-delta.md#254-lead-1-r-meta-span-confirmed)).
After a REPL definition turn, `write_backing_file`
(`src/session_v4/lifecycle.rs`) records the regenerated file's hash as the
module's loaded source and marks its object stale. The `.meta` is then
written from the live table under that hash. The table's spans describe
the text as the session read or entered it, so a later restore of the module
as a dependency locates refusals at pre-rewrite offsets. The located
positions can lie past the end of the file. Regeneration renders every form again
([session persistence §1](session-persistence.md)). As a result, no offset
shift maps the old spans onto the new text.

**The rule.**

- **The regeneration key.** A successful regeneration write records, as the
  module's loaded source, a key derived from the written file's hash. Its
  private string form is never equal to any plain source hash or to any
  derivation key built from one. Every reader of the module's loaded source
  gets this key: the module's own manifest entry (`record_loaded_module`)
  and every importer's member key (`build_dependency_record`). No plain
  hash for the module escapes until a read replaces the key.
- **A read restores the plain key.** A load, reload, `/mod` recompile or
  entry recompile records the plain hash of the text it compiled
  (`record_source_hash`), after an inline body is cut from it. Only a read
  makes positions the file's.
  *Census, by reading, 2026-12-22.* Each path that compiles a module from a
  file, or gives it a table that is not its file's:

  | Path | Records |
  |---|---|
  | The entry at startup (`register_module_with_source`) | the text it compiled |
  | A dependency, a child, a prelude, a cycle's fresh load (`register_dep`) | the text it compiled |
  | A cache restore | the hash it was validated against |
  | A reload, its dependents, and `/mod`'s recompile (`rebuild_from_file`) | the text it compiled |
  | A session's write of the file | a regeneration key |
  | `rebuild_empty`, and a table its file did not receive | divergence: nothing is stored |
  | A module that waits | nothing, and no pass runs for it |

  The first two and the reload record through one function,
  `SharedState::record_read_source`. Until 2026-12-23 the reload recorded
  nothing, so the earlier hash stayed beside the new object, and a file put
  back to its earlier text answered with the later one (RH1;
  [S130 source defects §35](s130-src-defects.md), row 6p). A rebuild from a
  kept text is keyed by that text's hash. A reload that fails leaves the stored
  entry as it was, hash and object. No schema step is needed for
  the wrong entries: schema 50 has not been committed (the last commit has
  44), so it discards every entry a committed compiler wrote. A cache that an
  uncommitted build wrote at 50 can still hold one, and is to be deleted. If
  a commit takes 50 without this repair, the repair steps it to 51.
- **An entry leaves the disk before the files it names are replaced**
  (built 2026-12-23; S130 source defects §35, point 10, row 6q).
  *The fault.* The manifest was written once, by `flush_manifest`, when a
  session ends or a batch run drains its object work. A session ended by a
  signal had already replaced a module's `.meta` and `.o`, and the manifest
  on disk still paired the module with the earlier text. Shown by a run with
  a hangup: a cached start answered 4 over a file with 3.
  *The rule.* On disk, an entry names only files that its own pass wrote.
  `commit_meta`, the one place that begins to replace a module's files, does
  this first (`CacheState::retire_entry`), under the lock it already holds:
  1. if the manifest on disk may name the module, it is written again without
     it, by the existing `write_manifest`. A failed write stops the pass, and
     the earlier files and entry stand;
  2. the entry is removed from the manifest in memory;
  3. the `.o` is removed, the `.meta` written and the `.o` published, as today.

  The entry returns to memory when the pass records it, and to disk at the
  flush. Step 2 also stops a flush in the middle of a pass, or after a pass
  that stopped, from writing the earlier entry back.
  `CacheState` gains one field, the names the manifest on disk holds: read at
  the start, set at each write, empty when there is no manifest, and "unknown"
  when one was discarded for another compiler or polarity, so that one is
  written over too. The write
  in step 1 also leaves out every module the session compiled from source and
  has not flushed, so modules reloaded together mostly share one write, and it
  marks the manifest to be flushed. Leaving out too much costs a compile and is
  never wrong.

  | The process ends | On disk |
  |---|---|
  | before step 1's rename | the earlier entry, `.meta` and `.o`: right |
  | after it, at any point before the flush | no entry: the module is compiled from its file |
  | before the flush's rename | the same |
  | after it | the new entry with its own files: right |

  Each file is written beside its target, flushed and renamed, so no reader
  sees part of one. *Structural* for the end of the process, since every
  replacement goes through `commit_meta`. For a power loss it is *asserted*: it
  needs the file system to keep the order of renames in one directory tree.
  *Cost.* At most one manifest write for each module the manifest on disk
  names, once until the next flush; a module reloaded again costs nothing.
  **Every start compiles its entry module again,** so every cached start removes
  the entry's own entry and writes the manifest twice, where it wrote it once.
  This section first said that a start that compiles nothing pays nothing; no
  such start exists. Measured by `dev`, with the repair and without: 55 ms and
  48 on a one-line program, 140 and 108 in another set of runs, and 2.73 s and
  2.67 on the exemplar. `sprint` accepts this for S130, since it removes a
  silent wrong value. After a signal,
  the modules that session compiled, and their importers, are compiled again
  at the next start.
  *Schema.* No persisted shape changes. Entries that earlier builds paired
  wrongly are discarded by 50 while it is uncommitted, under the condition
  above for RH1.
  *Not taken:* removing the whole manifest at a session's first write is one
  line, but each closed terminal would then compile the whole project again.

  *A cheaper form, for later (proposed, not built).* An entry need not leave
  the disk when the pass would write **the same entry**: the same source hash
  **and** the same dependency record.
  - *The text alone is not safe.* `user.cl` is unchanged and `lib.cl` goes from 3
    to 4. `user`'s object is compiled again against 4, beside an entry that
    says `lib` at 3. Put `lib.cl` back after a signal, and that entry
    validates with an object made from 4: this fault again.
  - *The text and the record are safe, by reading.* The record holds the key of
    every module in the closure, slot layout and platforms included, and the
    manifest's global keys are this compiler's. So the new files are made from
    what the entry names, which is all that any restore relies on. If the
    process ends in the middle of the pass, the entry stands beside an old
    `.meta` or a new one with no `.o`, which is a miss, or beside a whole
    new pair, which is right. A typed turn's key is a regeneration key and never
    matches, so its entry leaves the disk as now.
  - *How.* The pass builds its record before `commit_meta`, outside the cache's
    lock, which the record's builder takes. If the record is unsettled or
    differs, the entry leaves as now. If the pass records an entry equal to
    the one in memory, the manifest is not marked to be flushed. A cached start
    then writes no manifest at all, one fewer than before this repair.
  - *Size:* 30 to 40 lines in `src/`; no schema step and no backend change.
    *Rows it needs:* the program above ended by a signal, 3 (plant: the text
    compared alone); a start over an unchanged project leaves the manifest's
    bytes and its modification time (plant: always removed); a record unsettled when
    the pass begins, so the entry leaves.
- **Faithful writes continue.** The `.o` and `.meta` are still written from
  the live table after every definition turn, so slot numbers persist
  ([session transaction §8.2](session-transaction.md#82-faithful-writes);
  [ownership inference §5.6](../arch/ownership-inference.md), persistence
  facts (i) and (ii)). Only the key changes.
- **A wholesale restore refuses it.** `try_cache_hit_load` validates
  against the plain current hash. The key cannot match, so the module is
  missed and compiled from its file. That compile writes a read-built entry
  only in a session that drains its object work: a run whose `main`
  returns, whatever its exit code, a `--link`, or a REPL at exit. A `--run`
  refused at the batch gates returns before the manifest flush and records no
  entry, so each refused run compiles the module again. The first
  draining session writes the entry, and the run after it hits
  ([S126 evidence §26.7](../../tests/plan/s126-evidence-delta.md#267-addendum-the-warm-hit-clause-the-importer-evidence-and-reviews-finding-2026-12-02),
  the warm-hit clause).
- **Importers miss.** Recompiling the edited module and its dependents is
  what [REPL §14.7](../../repl/spec/14-file-watching.md) describes.
  - *An importer recorded after the write* keys the module by the
    regeneration key. Its next current key for the module is built from the
    plain hash, so the importer is missed.
  - *An importer recorded before the write* keys the module by its plain
    hash, so the key alone does not reach it. The next rule does.

**A member that will not restore (condition 33).** An importer is keyed
against a member's stored `.meta` only when that `.meta` will be restored.

- **The fault.** `q` imports `m`. `q` was recorded against `m`'s plain hash
  and its persisted layout, and then a REPL definition turn rewrote `m.cl`
  byte-identically. `m`'s entry now holds the regeneration key, and its
  `.meta` is rewritten with the same layout. In the next batch run, `q` is
  validated before the session holds a table for `m`. Rule 2 of
  [§7.6.3](#763-slot-layout-identity-act-1052) therefore keys `m` by the
  file's plain hash and the stored layout, which match `q`'s record, so
  `q` restores. `m` then misses on its own entry and is compiled with fresh
  numbering, and `q`'s object calls slots that fresh `m` never filled
  (`qa`, condition 33: SIGSEGV where the uncached run exits 20).
- **The general gap.** Rule 2 treats the stored `.meta` as a prediction of
  the version the session will link `q` against. The prediction is right
  only if `m` itself restores from that `.meta`. The regeneration key is one
  way it fails. Others exist without a regeneration: `m`'s entry deferred and
  then dropped (§7.6) while its `.meta` stands; and a `.meta` whose object is
  missing (§7.7, the failure rows). Each is the
  [§7.1 fresh-dependency residual](#71-cache-hit-flow-inside-register_module)
  reached through rule 2. The harm needs a persisted layout that differs
  from fresh numbering, which REPL language-type redefinitions produce.
- **The rule.** A member's restore verdict is the answer `try_cache_hit_load`
  would reach from the stored files and the current sources:
  - its manifest entry validates (`validate`: the global keys, its own
    source key against its file's plain hash, and the current key of each
    member its entry records); and
  - its stored `.meta` decodes, its macro clauses pass the clause-ABI gate,
    and the object gate does not answer *missing*.

  Rule 2 of §7.6.3 keys a member by its stored `.meta`'s layout only when
  the member's restore verdict is *restores*. Otherwise the member has no
  current key, and the importer is a miss. Rule 1 is unchanged: a member
  with a live table is keyed by that table's layout, whatever its own entry
  says, because the live table is the version the session links against.
- **One decision (Principle 07).** `try_cache_hit_load` reads its own
  module's verdict through the same function, and the member keys read it
  through the current-key source. A prediction for a member and its own
  restore therefore cannot disagree on any gate the verdict holds. Every
  validity reader inherits the rule: the dependency handlers, the index
  worker and the nice worker's generation check.
  *Grade:* structural for the gates the verdict holds, since the prediction
  and the restore are one function, and pinned at the session tier by
  test 5's invariant. The residual below is asserted with a named
  falsifier.
- **Recursion.** A member's verdict validates the member's own record, whose
  tableless members need their verdicts in turn. Within one validity query:
  - a module whose verdict is in progress is taken as *restores* when it is
    met again. A cycle of mutual imports then restores exactly when every
    member's own conditions hold, and the query terminates;
  - each module's verdict and plain hash are computed once and reused.
- **Why this is not the recursion §7.6 rejects.** §7.6 rejects validating
  an importer through its members' current entries *instead of* its own
  transitive record, because a rebuilt member rewrites its entry. Here the
  importer's own record is still compared member by member. The member's
  verdict is an added conjunct, so it can only turn a hit into a miss.
- **Cost.** A member's record is, apart from version conflicts (§7.6, gap
  2), a subset of its importer's transitive record. With the per-query memo,
  a query therefore hashes about the same files it hashes today. The
  verdict's decode is the decode rule 2 already holds for the layout
  (§7.6.3, *Cost*), so no decode is added. The added work is one
  comparison of each tableless member's record. Not measured. *Falsifier:*
  a warm debug `--run exemplar/tests.cl` materially above the 0.89–0.94 s
  measured at `2d3a5b3e`, or a profile showing more source hashes per
  query than the importer's record holds. `dev` measures the warm run once
  with the change, as part of it.
- **Constraints for `dev`.**
  - `validate` runs under the cache state's lock. The verdict recursion
    runs inside that same call, against the manifest it already holds. It
    never takes the lock again.
  - The verdict reads the held decode for its gates and releases the decode
    map's guard before it recurses.
  - The verdict has no session effect. Recording the source state for the
    watcher, the claim, platform re-resolution and the trait-home
    preparation stay in `try_cache_hit_load`, after the verdict.
- **Residual.** `try_cache_hit_load` has gates that act on the session and
  so stay outside the verdict: the platform-declaration scope gate, the
  trait-home preparation and the platform re-resolution. A member whose
  verdict is *restores* can still miss at one of these.
  - The scope gate refuses only a module whose fresh build also refuses the
    form, so the run fails on that refusal, not on a wrong slot.
  - The other two, and a source file edited between the importer's query and
    the member's (§7.6, gap 4), remain. They are graded *asserted, with a
    named falsifier*: a process in which a restored module's validated
    record names a member that the session then loads fresh, with a layout
    other than the recorded one. A module-trace run shows it as a hit for
    the importer and no hit for that member.
- **Measured against `qa`'s fixture** (`design`, 2026-12-02, debug binary
  from the working tree, which carries the key and not this rule). The
  four files and two REPL sessions are those of
  [§26.7](../../tests/plan/s126-evidence-delta.md#267-addendum-the-warm-hit-clause-the-importer-evidence-and-reviews-finding-2026-12-02),
  rebuilt in a session scratch directory that is not retained.
  - *Subject, as built:* `--run p.cl` ends on SIGSEGV (139), with a hit
    for `q` and none for `m`. `--no-cache` exits 20. *Control:* exit 20,
    with hits for `q` and `m`.
  - *The verdict on the stored state after session B.* It was evaluated by
    a script over the manifest and the files, computing the own-source and
    recursive member conjuncts. The binary's own run shows that the
    existing conjuncts pass for `q`. In the subject, `m`'s entry holds
    `regenerated:6883…`, and `m.cl`'s plain hash is `6883…`, so `m`'s verdict
    is *does not restore* and `q` is a miss. In the control, `m`'s entry holds
    the plain hash, so both restore, as the binary showed.
  - *The outcome under the rule.* The subject's stored state was copied,
    and `q`'s recorded key for `m` was replaced so that `q` misses as the rule
    directs. Run 1 restored neither module and exited 20. Runs 2 and 3 hit
    `q` and `m` and exited 20.
  - *The R-META-SPAN sequence* (§26.1, with the settling session). It is
    unchanged under the rule, because `p` is the entry and no cached importer
    records `m`. The hot run misses `m` and locates at `m.cl:3:1`,
    `66..72`. After the settling session, the warm run hits `m` and locates
    the same.
- **No start reads the entry's stored table.** The entry is compiled from its file into an
  empty table. A preload that kept its slots is deleted ([S130 band §29](s130-src-defects.md#the-preload-goes)).
- **Other validity readers.** The index worker and the nice worker's
  generation check validate against the plain hash, and they treat the key
  as stale. Each then takes its uncached path. That is conservative, and
  nothing more is designed.
- **Divergence is unchanged.** A regeneration that does not write still
  diverges the module and retires its files
  ([§4.3 there](s125-binary-clean.md#43-the-cache-never-ahead-of-the-file-1102)).

**Why not the alternatives.**

- *Re-span the table against the regenerated text.* Positions include
  more than origins: they include declaration spans, template bodies and
  macro clause forms. The regenerated text is a new rendering, so
  recovering them means reading the file again. That would be a second
  producer of positions beside the read path (Principle 7), and it would
  cost a compile at every turn.
- *Retire the module's files at the write, which is the divergence path.*
  The `.meta` would be gone after every REPL definition. The arch facts that REPL definitions persist would no
  longer hold. Green cells pin those facts, for example
  `tests/repl_persist_redefine.rs::persist_abi_change_redefinition_restart_runs_correctly_from_cache`.
- *Keep the startup hash.* A later save that restores the original text
  would then hit a table holding the REPL's definitions.

For condition 33:

- *Refuse a member whose entry holds a regeneration key.* This closes the
  regeneration face only. A deferred-and-dropped entry and a missing object
  would still be predicted as restoring. It would also be a second copy of
  part of the validity decision (Principle 07).
- *Sweep importers' entries when a regeneration writes.* This is the
  invalidation sweep that §7.6.3 rejects: it is a second mechanism beside
  validation, it acts only at the next flush, and it cannot see the other
  faces.
- *Load every member before the importer is validated, and use rule 1
  only.* This replaces the prediction with the fact, but it reorders the
  load protocol. The importer's restore would wait on each member's load,
  which risks the deadlock §7.1 names for a member that expands a macro
  homed in the importer (*Fresh dependency of a restored module*). It also
  loads members for an importer that may then miss.

**What changes for evidence.** A dependency rewritten by a REPL definition turn is
no longer restored on the next run. Some cells assert that it is, and `test`
revises them:

- R-META-SPAN's cell,
  `tests/spec_09_macros.rs::s126_meta_span_after_repl_backing_file_rewrite`,
  asserts `cache hit (.meta valid) for m` as a precondition. Under this rule
  that clause can never pass. The cell keeps its location clauses, which are
  red today. It replaces the precondition with these clauses:
  - the hot run does not restore `m` from the REPL-written entry. This
    clause comes after the location clauses, so the red stays on location;
  - a further unchanged run hits `m` and locates at the same position. This
    is the positive control that the hash-matched restore resumes and stays
    sound.
- `tests/cache.rs::cache_repl_rewrite_of_restored_module_then_lookup_change_matches_uncached_run`,
  the edge-supplied leg with `hit_after_rewrite`, asserts that the
  unchanged run after `DEFINE_H` hits `a`. Under the rule that run misses
  and rewrites `a`'s entry from a read, and a second unchanged run hits. The
  lookup-change discrimination then runs against that read-built entry.
- Any other cell that asserts a hit for a module after a REPL definition
  turn whose regeneration wrote it. `qa` attributes each such flip to this
  rule and not to a regression.
- Under condition 33's rule, a cell that asserts a hit for an importer
  whose recorded member then misses. K-6's importer already misses on the
  layout move, and `test`'s condition-33 cell in `tests/cache.rs` asserts
  the value, which flips green. The rule reaches beyond the cells that cross
  a regeneration write: a member whose object is missing no longer
  restores, so its importer misses. Two fixtures remove a dependency's
  object, and `test` revises both
  ([S126 evidence §26.8](../../tests/plan/s126-evidence-delta.md#268-addendum-the-restore-verdict-read-in-one-full-run-2026-12-02)):
  - `tests/cache.rs::s124_restored_parent_child_object_removed_run` and its
    `_link` and `_repl` twins remove a declared child's object and asserted
    that the parent hits.
    The parent now misses with its child, so the cells assert `!parent_hit`
    and keep their value clauses. They become the end-to-end witness of the
    missing-object face. The race they guarded keeps its module rows
    ([§6.11](#611-module-cycles-at-publication), *A restored parent*);
  - `tests/trace.rs::s124_1090_mixed_restore_subject` removes `p.o` and
    asserted that `m`, which records `p`, restores. With no live table for
    `p` when `m` is checked, `m` misses. The subject reaches the mixed
    restore by rule 1 instead: the entry also imports `p`, so `p` holds a
    live table when `m` is checked. It no longer reaches the publication
    window (§7.6.3, *Tables that have not published*).

**Module tests** (`dev`(`src/`)). All six are built in the uncommitted tree
and were red first on `dev`'s record: tests 1 to 4 in
[§26.7](../../tests/plan/s126-evidence-delta.md#267-addendum-the-warm-hit-clause-the-importer-evidence-and-reviews-finding-2026-12-02),
tests 5 and 6 in
[§26.8](../../tests/plan/s126-evidence-delta.md#268-addendum-the-restore-verdict-read-in-one-full-run-2026-12-02),
which accepted them.

1. `src/session_v4/persistence_tests.rs::a_regenerated_dependency_is_compiled_from_its_rewritten_file`.
   - *Fixture:* `m.cl` is the R-META-SPAN fixture, with blank lines before
     `(make)`.
   - *Session 1 (REPL):* `(import [m [bad]])`, `/mod m`, `(defn extra [] 1)`,
     then `wait_object_complete` and `shutdown`. The test asserts as
     preconditions that the file was rewritten and that `m`'s `.meta`
     exists.
   - *Session 2 (batch):* registers an entry that imports `m`.
   - *Assertions:* `m` is not a cached module, and
     `written_origin("bad")` is `(make)`'s span in the rewritten file.
   - *Before the change:* `m` restores with the pre-rewrite span.
2. `an_importer_of_a_regenerated_module_is_not_restored`, in
   `persistence_tests.rs`. `q` imports `m` after the definition turn, so its
   record holds the regeneration key. The batch session does not restore
   `q`.
3. `src/cache.rs`, unit tests:
   - an entry recorded under a regeneration key is `Stale` against the plain
     hash of the same text, and the key's string form differs from both the
     plain hash and a derivation key built from it;
   - a read recorded after it (`record_source_hash`) restores the plain key;
   - a member keyed by a regeneration key does not match its plain current
     key.
4. `a_regenerated_entry_is_numbered_afresh_and_relocates_from_its_file`, in `persistence_tests.rs`: a regenerated entry is compiled from its
   file with fresh slots, and `written_origin("bad")` is the rewritten span. Before
   row MN1's repair this test asserted that the stored slots were kept.
5. `an_importer_recorded_before_a_regeneration_is_not_restored_over_a_fresh_member`,
   in `persistence_tests.rs`: condition 33 at the session tier.
   - *Fixture:* `m.cl` holds `(defn a [] 10)` and `(defn f [] 20)`; `w.cl`
     is empty; `q.cl` imports `m`'s `f` and defines `(defn qf [] (f))`;
     `p.cl` imports `q`'s `qf`, and its `main` returns
     `(primitives/pure (qf))`.
   - *Session A (REPL, entry `m`):* `(defn f [] "s")` and then
     `(defn f [] 20)`, so `f`'s persisted slot differs from fresh numbering.
     Drain the objects, then shut down.
   - *Session B (REPL, entry `m`):* `/mod w`, `(import [q [qf]])`, then
     `/mod m` and `(defn f [] 20)`. Drain the objects, then shut down.
     *Preconditions:* `m.cl` is
     byte-identical before and after the definition; `q`'s `.meta` exists;
     and `q`'s manifest entry records `m`.
   - *Session C (batch):* `batch_registering(root, "p")`.
   - *Assertions.* The invariant is stated over the session, not the
     fixture: for every module restored from the cache, each member of its
     validated record is either restored too or holds a live table whose
     authored layout equals the recorded one. Then `q` is not a cached
     module.
   - *Control.* The same sequence without session B's `/mod m` definition.
     `q` and `m` are both cached modules. This arms the restore path.
   - *Before the change:* `q` is cached and `m` is not, so the invariant
     fails on `q`'s member `m`.
6. Restore-verdict unit rows, in `src/cache/dependency_record/tests.rs`,
   over a project fixture with a stored `.meta` and manifest. Each is a
   validity query for an importer `q` whose recorded key for `m` matches
   `m`'s file and stored layout:
   - `m`'s own entry holds a regeneration key: `q` is `Stale`. Red before
     the change;
   - `m` has a `.meta` and no manifest entry, as a deferred-and-dropped
     entry leaves it: `q` is `Stale`. Red before the change;
   - `m`'s `.meta` has codegen targets and its object is missing: `q` is
     `Stale`. Red before the change;
   - `m`'s own entry is valid: `q` is `Valid`. This is the negative leg;
   - `m` holds a live table whose layout matches, and its own entry is
     stale: `q` is `Valid`. Rule 1 does not consult the member's entry;
   - `a` and `b` import each other and both entries are valid: each is
     `Valid`, and the query terminates. With `b`'s entry under a
     regeneration key, `a` is `Stale`.

#### 7.6.6 Platform members (ACT-1139)

**Status: built in S130 Wave 3c** (`src/cache/dependency_record.rs`,
`src/platform.rs`). The mechanism and the evidence are in
[the S130 band §7](s130-src-defects.md#7-a-rebuilt-platform-invalidates-its-importers-act-1139).
Private to `src/`: `check_manifest` and the record's map of opaque strings
are unchanged. It changed what a stored record means, so the backend's
`CACHE_SCHEMA_VERSION` stepped with the wave.

**The fault.** An importer's object calls a platform effect through
`__cranelisp_got_platform_<name>` at the effect's manifest index, and its
typecheck fixed the effect's signature and scheduling class
([platform interface §5.1](../arch/platform-interface.md#51-the-exported-got--the-dlls-facts)).
While the record excluded platform modules, a library rebuilt with an effect
moved, retyped or reclassified, and no `.cl` edit, left the importer's
entry valid. Only a dependency restores; the entry module is always built
from source. The exposed objects are therefore exactly the non-entry
modules that call a platform.

**Why the gate does not.** The layout-hash gate
([io integration §2.5](io-integration.md#25-layout-hash-gate)) compares the
library's embedded schema with one the host regenerates from the library's
own signatures and the current type modules. It binds the library to its
type modules. It reads no cached object, and the schema it hashes is the
closure of the types the signatures name, so it does not change when an
effect moves slot, takes another scalar type or changes scheduling class.
A fresh gate on the entry's `platform` form therefore says nothing about
an importer compiled against the earlier library.

**The rule.** A platform is a member of every record whose module reaches it,
keyed by the interface the session loaded.

- **The interface key.** A fingerprint of every fact the load stages into
  the `platform.<name>` table, effect by effect in manifest order: name,
  slot, signature text, scheduling class, poll shape, docstring and
  parameter names. It is computed once, when the load stages the table,
  and published with the table in the one retain step
  ([io integration §2.4](io-integration.md#24-registration-checked-aside-published-with-the-library)).
  A published platform table therefore always has its key. The key's form
  cannot equal a source member's key.
- **The platform's own edges.** The modules its signatures name. They join
  the closure as ordinary source members, so a type-module edit invalidates
  an importer that reached the type only through the platform.
- **Writing.** The builder keys a platform member by the key the session
  published for it. A record that names a platform the session never
  published is unsettled and not written (Principle 26). An inherited
  member keeps the key its restored record holds.
- **Validating.** A platform member's current key is the key of the
  platform the session holds now, never a read of the library on disk.
  None is a miss. A platform the entry has not yet declared when the
  importer is validated is therefore a miss, and the importer builds
  fresh, as it would cold (Principle 11).
- **A platform is recognised by its namespace.** No source module is named
  `platform` (user ruling, Q-0065), so a path under `platform.` is always a
  platform's. The builder and the edge sets test that prefix, and a platform
  has no file, no ancestor and no reload. The refusal that makes this true is
  [the S130 band §19](s130-src-defects.md#19-no-source-module-is-named-platform-q-0065).

*Grade.* Structural for the key's coverage: the binary stages a platform
effect from one projection of its descriptor, and the fingerprint
destructures that projection without a rest pattern, so a staged fact
added later does not compile until it is placed in the key. Measured by
`rebuilt_platform_with_reordered_effects_rebuilds_its_importer_run`
(`tests/cache.rs`). *Falsifier:* a warm run that restores a
non-entry importer after its platform's interface changed.

**Gaps it does not close.** A platform reloaded at the REPL with a changed
interface rekeys records written after the reload, including those of
importers compiled before it: gap 3's class. The `--link` archive is
resolved apart from the library (io integration §2.2), and a skew between
them is the linked start's check, not the record's.

#### 7.6.7 Child-classification members (row MP-1)

**Withdrawn 2026-12-14 under the ruling "D": the record gains no member for
row MP-1.** The heading is kept for the anchor other documents cite.

- **No fact is needed.** A written path has one meaning. The module it names
  is already a member of the record, as an import edge, a reference edge, or
  a declared child's full path. A top-level module that appears later
  changes no accepted module's meaning, so no validity rule changes.
- **The schema step stays.** `CACHE_SCHEMA_VERSION` +1, because accepted
  programs change meaning: a cached module holds the bindings its imports
  made, so one compiled under the short name would restore a child where its
  source now names a top-level module. The step discards every such cache,
  and no restore code reads an old binding. It rides a step the wave already
  takes ([S130 review §4](../../sprints/s130-architecture-review.md#4-persistence-and-abi)).
- **Evidence.** No public input writes a cache under the earlier schema, so
  no cell can present one. `qa`'s cell C9 holds the parity of a restored and
  a fresh module: a module restored from a cache written under the new
  schema answers as the same module compiled fresh. The step itself, that the
  version moves and an old cache is discarded, is `review`'s to read in the
  change-set; it carries no cell.

### 7.7 One generation beside an entry (ACT-1083)

**Status (read at `79a8c94c`).** Retirement and the index's removal are
built at `f2317af0`, atomic object publication at `3dbc3db5`, and the
failure record with the `--link` refusal at `79a8c94c`. One generation
therefore holds within a process. The cache owner (*One cache owner*,
below; ACT-1085, closed by `qa`) is built in S125 (`src/cache.rs`, the
project directory's owner lock), so a second process on the same project
uses a private directory. The refusal's location
(*Under `--link`*, below) also waits on the user. Private to `src/`. No
inter-crate public API, carrier, persisted field, schema or ABI change, except
as the refusal's location states.

- **The invariant.** A module's `.meta` and `.o` are one generation: one
  object pass wrote them. A writer records a module's manifest entry only
  after it has settled both files for that generation. A `.meta` with
  codegen targets and no `.o` is a miss (§7.1), never an inconsistency. An
  `.o` at its final path is always complete.
- **Who writes.**
  - Only the nice worker's object pass writes a module's `.meta`, `.o` and
    manifest entry. The index feed writes none of them
    ([index-worker isolation §3.3](index-worker-isolation.md#33-the-cache-channel)).
    `--link` writes only its own startup objects.
  - Within a process, the scheduler's object claim runs one pass per module
    at a time. A turn that lands during a pass bumps the module's object
    generation, so the module is claimed and rewritten again before
    `wait_object_complete` returns and the manifest is flushed.
  - Across processes, only the cache owner reads or writes the project's
    cache directory (*One cache owner*, below).
- **Every `.meta` write retires the module's object first** (built).
  `ObjectCache::write_meta` is the one `.meta` writer. It removes the
  module's existing `.o` before it writes the `.meta`.
  - A `.o` that is already absent is no error. Any other removal failure
    stops the write: no `.meta` is written and no entry is recorded, so the
    earlier generation stands whole.
  - The object pass stops on any failure before or at the `.meta` write: the
    cache directory cannot be created, the old object cannot be retired, or
    the `.meta` cannot be written. It writes no `.o` and records no entry.
- **The object is published atomically** (built at `3dbc3db5`). The pass writes the
  `.o` bytes to a temporary file in the cache directory, flushes it to disk,
  and renames it onto the object path. Only then does it record the entry.
  - The temporary's name is unique to the writing process and to the write,
    so no two writes share it.
  - On a failed write or rename, the pass removes the temporary as far as
    it can and records no entry. A temporary left by a killed process is
    never read: restore reads only the object path.
  - *The failure.* A direct write to the object path can stop part-way: a
    short write, a full disk, or the process ending, as a `--test` child
    does at a fault ([test runner §6.5](test-runner.md)). The restore treats
    any non-empty object file as present (§7.1). An entry that is still
    valid for the current sources can then key a truncated object. That
    happens when the pass rewrote a restored module whose sources did not
    change, as a REPL turn into it does, and the manifest kept the earlier
    entry (*Unchanged*, below).
  - *Likelihood and residual.* Rare: it needs a failure inside one write and
    a still-valid entry. The impact is a load of a truncated object, which
    is wrong or crashing code, not a miss.
  - *Why this control.* It is the same temporary-and-rename shape the
    backend uses for the `.meta` and the manifest. It removes the partial
    state instead of detecting it, and costs one flush and one rename per
    object written, on a nice worker. A restore-side check would need a
    length or digest in the `.meta`, which is a persisted field in the
    backend's format and goes to `arch` and the user. Int writes its own
    helper rather than reach the backend's, which is private to that crate.
  - A partial object left by a compiler built before this change is never
    keyed. A compiler built at another commit or version fails the
    manifest's global keys and the `.meta`'s build identity, so its first
    run misses on every entry. Two builds of one commit share that identity
    (§7.3); the schema step at `d9f9515a`, after this change, makes every
    earlier entry miss as well.
- **Every outcome leaves one generation or a miss:**

  | Outcome of the object pass | Files left | Entry |
  |---|---|---|
  | Object published | the new `.meta` and the new `.o` | recorded |
  | No codegen targets | the new `.meta`, no `.o`; the restore registers nothing to load | recorded |
  | Retirement fails | the earlier pair, untouched | none recorded |
  | `.meta` write fails after retirement | the earlier `.meta`, no `.o` | none recorded |
  | Codegen, emit, `.o` write or rename fails | the new `.meta`, no `.o`: a miss under any entry | none recorded |
  | Process ends at any step | as the row for the step it reached | none recorded |

- **Under `--link`, a pass that publishes no object fails the link** (built
  at `79a8c94c`). The object pass records each module whose pass stopped,
  with the stage and the failure's cause. The link refuses before it runs
  the startup objects or the system linker, with an error that names each
  module and its cause, when any module has such a record. Without the
  refusal the link proceeded without that object, and the system linker
  could fail later on an unresolved symbol that named neither. A later
  successful pass for the module clears its record. The REPL and `--run`
  read no record: the code they run is in memory, and a stopped pass is
  only a later miss.
  - *Its location* (designed; waits on the user). No source form causes
    the refusal. Its cause is the cache directory, the disk or the object
    pass, and its subject is the program being linked. The design intends
    no position. It is a refusal of the program, so it renders as the
    missing-`main` refusal does
    ([io-integration §1](io-integration.md#1-running-a-program)): the entry
    file, `error`, the `module error` category and the message, with no
    line, column or span.
  - *As built,* it carries the synthetic location and renders at the entry
    file's `1:1` with `0..0`, the degenerate span that REPL §5.5 rejects.
    REPL §5.1 and §5.5 except only the missing-`main` refusal from the
    location requirement, so the intended form needs a second exception
    from `spec`, which is the user's ruling. A positionless rendering also
    needs a typed batch outcome beside `BatchError::MissingMain` (row D12),
    which goes to `arch` and the user's gate. A located rendering would
    have to invent a form, so this design does not propose one.
  - `dev` builds nothing for the location until both are decided.
- **One cache owner per project directory** (built in S125; ACT-1085,
  closed by `qa`).
  - *What governs two processes today.* Nothing does. The REPL's session
    lock is an in-session admission rule over failed modules
    ([REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock)); it is
    not a lock between processes. The REPL, `--run`, `--link` and a `--test`
    child each open `{project_root}/.cranelisp-cache` with no exclusion, and
    the REPL and CLI specifications say nothing about two processes on one
    project. Within the compiler's own process tree there is never a second
    writer. The `--test` supervisor compiles nothing, its children run one at
    a time, and a REPL's test child runs without the cache
    ([test runner §6.5](test-runner.md)).
  - *The failure.* Two user-launched processes on one project, such as a
    REPL left open while `cranelisp --run` or `--test` runs in another
    terminal, interleave freely. Process A writes `.meta` A; B retires the
    object and writes `.meta` B; A writes object A and records its entry; B
    exits before it writes its object. The disk now holds `.meta` B beside
    object A. A reader can likewise decode one process's `.meta` and load the
    other's object. The manifest is one file that each session writes whole
    when its object work drains, so the last flush also replaces the other
    process's entries.
  - *Likelihood and residual.* The workflow is ordinary, because the
    watcher invites an open REPL beside other commands. The impact is a
    later warm run that silently executes code that differs from its
    source. The residual is material.
  - *The rule.* A session is the cache's transaction boundary. At
    construction, before it reads the manifest, a session that uses the
    cache tries to take an exclusive advisory lock on a lock file in the
    project's cache directory, through the standard library's file lock,
    without waiting.
    - Taken: the session is the owner. It holds the lock for its life, and
      the operating system releases it when the process ends, including at
      a fault or a kill.
    - Not taken, for any reason: the session uses a fresh private cache
      directory, outside the project, removed when the session ends. It
      reads nothing from the project's cache and writes nothing to it. This
      covers `--link`, whose objects and startup objects are written to the
      private directory, so `--link` keeps working.
    - `--no-cache` sessions and the REPL's test child take no lock.
  - *Why the session, and why this shape.* A per-module or per-pass lock
    does not close the fault, because the manifest is a whole-session
    snapshot and the last flush still overwrites the other process's
    entries. A generation stamp in both files is a persisted field in the
    backend's format. Waiting for the lock would hang a batch command behind
    an open REPL. The private directory leaves every command's result
    unchanged and costs the second process only a cold compile. The owner
    pays one file open and one lock call per session.
  - *Visible behaviour.* None beyond timing. The private directory is
    reported under `CRANELISP_MODULE_TRACE`. `spec` may state the one-owner
    rule in the CLI specification; no semantics change, so no ruling is
    needed.
  - *Out of contract.* A cache directory shared between hosts over a
    network filesystem, whose advisory locks may not exclude, and a writer
    that is not cranelisp.
  - *Falsifiers.* Two concurrent sessions on one project, followed by a
    warm run, give a result that differs from `--no-cache`. Or a single
    session with no other process present compiles cold, which means the
    lock is refused on that filesystem.
- **Why at the writer and the session.** Each detector the faults above
  admit needs a persisted field. Retirement makes a new `.meta` beside an
  older object unwritable through `ObjectCache`. Atomic publication makes a
  partial object unwritable at the object path. The owner lock makes a
  second process's writes unreachable from the project directory.
- **Unchanged.** The retained earlier entry of a deferred-then-dropped
  record (§7.6, *Defer, retry once, then drop*) still keys a rewritten pair.
  The pair is one generation; its soundness against that entry is §7.6.2's.
- **Grade.**
  - *Within a process: structural* for every `.meta` written through
    `ObjectCache::write_meta` and every `.o` published by the object pass.
    The backend's `serialize::write_meta` is public, so a call to it from
    `src/` outside `ObjectCache`, or an object written straight to its final
    path, is a review reject (§12.1, item 20). *Measured* by REPRO-1083 and
    the module rows below.
  - *Across processes: asserted.* With the owner built (S125), the rule is
    structural within the binary, because the session constructs its one
    `ObjectCache` at a single site that decides the directory. Exclusion
    between processes rests on the operating system's advisory lock,
    asserted with the falsifiers above (*One cache owner*).
- **Warm-start cost.** One file removal per `.meta` write, and one flush and
  rename per object written, all on a nice worker. The owner adds one lock
  call per session. The restore and validation read nothing more. A module
  rebuilds only where its earlier generation was already unsound.
  *Expectation:* the exemplar's warm debug `--run` stays in the 0.89 to
  0.94 s band `qa` measured at `2d3a5b3e` (§7.6.3). *Falsifier:* it rises
  materially above that band, or a warm run rebuilds a module whose source
  and recorded members are unchanged since a successful object pass.
- **Residual: a rewrite while the module's own cached load is outstanding.**
  This is the review lead at `worker.rs::load_cached_module_via_linker`. The
  object load reads the `.meta` and the `.o` again from disk, and stores the
  `.meta`'s slot assignments in the live GOT. Only the object pass rewrites
  those files, and it rewrites a restored module only after a turn compiles
  into it. If that happens while the module's cached load is still held,
  claimable or claimed, the load can read a newer `.meta`. It can also find
  no `.o`, which is a load failure that refuses code-running steps (§7.1),
  instead of a mismatched pair.
  - Not observed, and no run in ACT-1083 needs it.
  - *Falsifier:* a defining turn into a restored module, issued before its
    object load ends, then a code turn that calls it, differs from
    `--no-cache`.
  - *Closure, if it is observed:* the object pass waits out the module's
    cached load, as a reload's settle wait does (§7.1, *A claim ends inside
    its registration*, ACT-0994), or the load takes its slot map from the
    restore's decode (§7.6.3, potential extension).
- **As built (`f2317af0`; `src/cache.rs`, `src/session_v4/nice_worker.rs`).**
  The retirement inside `ObjectCache::write_meta`, and the pass's stop on a
  failed `.meta` write. Module rows:
  `a_meta_write_retires_the_modules_object`,
  `a_meta_left_without_its_object_is_a_miss_at_restore` and
  `an_object_that_cannot_be_removed_stops_the_meta_write` (`src/cache.rs`);
  `an_object_pass_with_no_codegen_targets_retires_the_earlier_object`
  (`src/session_v4/nice_worker.rs`). The miss row removes the object outright,
  so it does not exercise a failed write; the publication rows below do.
- **As built (`3dbc3db5`, `79a8c94c`; `src/cache.rs`,
  `src/session_v4/nice_worker.rs`, `src/session_v4/lifecycle.rs`).**
  - *Publication.* The pass writes to a temporary unique to the process and
    the write, flushes it and renames it onto the object path; a failed step
    removes the temporary. Module rows
    `a_stopped_object_publication_leaves_a_miss` (`nice_worker.rs`; RED
    against the direct write, which left a truncated object at the object
    path) and `a_published_object_holds_its_bytes_alone_in_the_directory`
    (`cache.rs`).
  - *Failure record.* `ObjectCache` keeps each module's latest stop with its
    stage and cause, and a later successful pass clears it. `link_by_name`
    refuses while any record stands. Module rows
    `a_pass_stopped_at_its_metadata_stands_until_a_later_pass_succeeds` and
    `a_pass_stopped_at_its_object_stands_until_a_later_pass_succeeds`
    (`nice_worker.rs`), `a_link_refuses_a_stopped_object_pass_before_the_system_linker`
    and its negative `a_clean_link_session_holds_no_record_and_links`
    (`lifecycle.rs`).
  - Stay green: the rows built at `f2317af0`, and
    `a_stored_meta_overwrite_is_read_by_the_next_validation`.
- **What `dev` built for the owner** (S125; ACT-1085;
  `src/session_v4/lifecycle.rs`, `src/cache.rs`). Module row: with one
  session alive on a project root, a second session on the same root uses a
  private directory, and leaves the project's cache files byte for byte as
  they were. The row must turn RED when the lock is removed. Negative: after
  the first session ends, a new session uses the project's cache.
- **An object pass persists the generation it claimed, or nothing**
  (S127 wave 6; `qa` §19.47; the review of `dev`'s ACT-1127 fix, finding
  1). Verified against source on 2026-12-09.
  - **What is wrong today.** The claim is a module name
    (`try_take_object_codegen`). The pass reads the live table and the
    source hash when it writes them (`write_module_meta`,
    `record_loaded_module`). Completion compares the shared
    `object_claimed_gen` with `object_gen`, and the next claim overwrites
    `object_claimed_gen`. Re-registration bumps the generation and clears
    `object_working` (`scheduler.rs`), but the bump comes after
    `displace_table` has installed an empty table (`lifecycle.rs`). So a
    pass can persist one of two things:
    - an empty displaced table under the saved source's hash (`qa`'s case);
    - a stale snapshot over a newer pass's correct metadata, which a
      completion check against fields the newer claim rewrote then accepts
      (the review's case).

    The ACT-1127 fix (`drop_table` removes the table in one step, and
    `MetaWrite::Unloaded`) closes only the unload instance.
  - **The rule:** every artifact a pass writes comes from one generation,
    the one its claim names. These are the `.meta.json`, the `.o` with its
    appended path, and the manifest entry with its source hash. Otherwise
    the pass writes nothing. It is stated once here, and the writer is not
    patched per case.
    1. **The pass owns its claim.** The claim returns `ObjectClaim { module,
       generation }`, and the pass carries it through every write and into
       completion. The carrier is the existing `object_gen`, read into the
       claim. Completion sets `object_done` only when the claim's
       generation is still current. `object_claimed_gen` stops being the
       authority, so a later claim cannot vouch for an earlier pass.
    2. **A generation is opened before its state changes and closed when
       it is settled** (amended 2026-12-09 after review's re-review). Two
       scheduler operations bracket every change to a module's table or
       source hash.
       - **Open** draws a new generation from the scheduler-wide counter.
         It is the existing `bump_object_generation`, and it now also
         excludes the module from the object-claim scan.
       - **Close** marks the current generation settled and queues it for
         a claim (`mark_object_stale` becomes this).

       A module is claimable only when its current generation is closed,
       which the scheduler records as `closed_gen == object_gen` (Principle
       26). Because open draws a new generation, any later open reopens it,
       so there is no counter to unbalance.

       A module is claimable when its generation is closed and its pool is
       terminal (`TypecheckDone`). The claim scan already requires the
       terminal pool, so a close inside a pass that is still running makes
       nothing claimable.

       **Close sites** (ratified 2026-12-09):
       - **`typecheck_done_locked`**, which is the source pass's
         `notify_source_pass_ready`, `notify_typecheck_done`, and a settled
         restoration. Added by `dev` after run47 stalled on generations
         that opened and never closed. It is sound because `TypecheckDone`
         is reached only by a pass that has published, or by a restore
         that installed its cached table. A failed generation goes to
         `Failed` through `notify_module_failed_locked` without closing. A
         rebuild re-registers to `TypecheckFirst` before its pass, so its
         placeholder table sits inside an open generation whose only way to
         `TypecheckDone` is its own pass's publication;
       - **the end of a live publication** (`mark_object_stale` in
         `publish_prepared_generation_with`). A publication that ends
         unpublished restores the state it found;
       - **regeneration's `mark_object_stale`**, right after its open.

       **Each opener and what closes it.** "Never" is intentional where
       stated.

       | Opener | Closed by |
       |---|---|
       | Re-registration (`scheduler.rs`) | Its pass's `typecheck_done_locked`; never if the pass fails |
       | `displace_table` in the whole-file rebuild (`install_fresh_generation`) | The rebuild pass's `typecheck_done_locked`; never if the rebuild fails, which is the rule's "or nothing" |
       | `displace_table` in `rebuild_empty` | The empty pass's `typecheck_done_locked`, which closes, but the write must be nothing (below) |
       | The startup entry's source hash (`lifecycle.rs`) | The entry's `typecheck_done_locked`; never if the entry fails |
       | A reload's source hash (`lifecycle.rs`) | The rebuild pass's `typecheck_done_locked`; never if the rebuild fails |
       | A dependency load's source hash (`dependency.rs`) | That load's `typecheck_done_locked` or settled restoration; never if the load fails |
       | Regeneration's new hash (`lifecycle.rs`) | The `mark_object_stale` that follows it |
       | A live publication's open (`worker.rs`) | The end of that publication |
       | `drop_table` (`settle.rs`) | Never: the module leaves the session |

       **`rebuild_empty` must write nothing.** It gives an entry that
       failed at startup an empty table and registers it again with empty
       source. Its pass reaches `TypecheckDone` and closes. The recorded
       hash is still that of the failing file, so the pass would persist an
       empty table as a valid hit for that source. The next session would
       then restore an empty entry instead of reporting the failure. That
       is ACT-1127's class, derived from source and not reproduced. The
       existing carrier fixes it: `rebuild_empty` calls
       `ObjectCache::record_divergence` for the entry when it opens. That
       makes `write_meta` return `MetaWrite::Diverged`, so nothing is
       written until a regeneration or reload brings the table and the file
       back into agreement. This is a change for `dev`(`src/`), red-first.
       The row starts the session on a failing entry, lets its object pass
       run, and requires that the entry's `.meta.json` is absent. Removing
       the divergence call turns the row red.
       **The opener is structural: a token** (S127 wave 6; `qa` §19.49;
       the review's re-check). The rows above show that claims are
       excluded while a generation is open. They do not show that the
       opener runs before the mutation. ACT-1127 was a late opener, and a
       late opener compiles today, so the ordering is made unconstructable:
       - **The type.** `OpenGeneration` is `pub(crate)`, `#[must_use]`, and
         neither `Clone` nor `Copy`. Its fields are private: the module and
         the generation drawn. Its only constructor is the scheduler's
         opener, `open_object_generation(&ModuleFullPath) -> OpenGeneration`,
         which `bump_object_generation` becomes.
       - **What it proves.** Holding it proves that the module's generation
         was opened before this point, so no pass can be claimed against
         what follows until a close. Each mutation reads the module from
         the token and takes no separate module argument, so opening one
         module and mutating another cannot be written.
       - **The mutations that require it.** Each changes a module's table or
         its recorded hash:
         - `displace_table(&OpenGeneration)`, from `install_fresh_generation`
           and `rebuild_empty`;
         - `drop_table`'s removal, which goes through
           `remove_table(OpenGeneration)`;
         - the live publication's write, where `publish_under_guard` takes
           the token;
         - `ObjectCache::record_source_hash(&OpenGeneration, hash)` and
           `record_regenerated_source`, at the startup entry, at a
           dependency load and at regeneration. They become `pub(crate)`.
       - **Its relation to the bracket.** The token proves open-before-
         mutation. It does not carry the close, because most closes happen
         on another thread when the pass ends (`typecheck_done_locked`).
         Where open and close fall in one function, the close consumes the
         token. Those are the live publication, through
         `OpenGeneration::close(self)`, which is today's
         `mark_object_stale` or its restore when the publication ends
         unpublished, and regeneration. Elsewhere the token is dropped
         after its mutation, and the drop does nothing.

         A token kept until after a close would mutate a closed generation,
         which is the late-ordering hole again. So each mutation
         `debug_assert`s that the token's generation is still current and
         open. The token never outlives the function that opened it.
       - **Sites where the token does not fit, each under another
         mechanism.**
         - **Re-registration** opens and resets the module's state in one
           critical section under the scheduler lock, and it mutates no
           table. The ordering is structural by the lock.
         - **A cache restore's install into a vacant entry** creates the
           module's first generation. Nothing is claimable until its
           restoration settles and the pool turns terminal, so the
           terminal-pool gate covers it.
         - **Writes into a foreign trait home's table:** SH-1's shell
           staging, commit and rollback, and `reset_module_session_state`'s
           removal of written shells. `dev` found that a home's `.meta.json`
           persists its whole `symbols` map, foreign shells included. As
           built, rollback and removal therefore take the home's token.
           `arch` then ruled, in a row beside IC-1 in
           [interfaces](../arch/interfaces.md), that no `Decl::ImplShell`
           is persisted. The writer's `WrittenTraitImpl` is the only
           persistence authority, and restore re-enrols every shell from
           the writer's records (trait-impl carrier §5 and §7). `dev` of
           `cranelisp-types` omits shells from the persisted form at the
           schema step from 42 to 43. Once that lands:
           - **staging needs no home token.** `stage_trait_impl_shell`, in
             the types crate, cannot take one, and it changes no content a
             snapshot persists;
           - **rollback and removal need none either.** Verified against
             source on 2026-12-10. `rollback_trait_impl_shell` writes only
             the shell's key in `symbols`: it restores the prior binding,
             which `stage_trait_impl_shell` admits only when it is itself a
             shell, or removes the key. Its revision count lives in the
             transaction registry, which is not persisted.
             `remove_written_shell` removes only that key. Neither touches
             snapshot content, so neither can make a pass persist a stale
             table. `dev`(`src/`) drops the home's token, and the open and
             close of the home's generation that came with it, in the same
             change-set as the omission and not before. Until then the
             shells are persisted and the token is needed. Dropping it also
             ends a rewrite of the home's `.meta.json` after every foreign
             removal.

           **Falsifier:** a trait home's `.meta.json` whose bytes differ
           according to whether a foreign shell was staged, rolled back or
           removed before the pass.
       - **A close settles only its own generation** (the review's
         re-check, finding 1, 2026-12-10). Today `OpenGeneration::close`
         and `restore` call `mark_object_stale`, which closes whatever
         generation is current. When two opens of one module overlap, A's
         close can therefore close B's generation before B mutates.
         - **The home rollbacks dissolve.** Concurrent shell rollbacks
           opening one trait home (`impl_shells.rs`) is the overlap the
           review found. Once IS-1 stops persisting shells, rollback and
           removal take no home token (*Writes into a foreign trait home's
           table*, above), so they open nothing and cannot overlap.
         - **The general rule: close compares and sets.** Under the
           scheduler lock, `close` and `restore` set `object_closed_gen` to
           the token's generation only if that generation is still current.
           Otherwise they do nothing: a later open has superseded the
           token, and its own close will settle the module. This is the fix
           for any overlap, and it costs one comparison.
         - **One writer per module** (revised 2026-12-10: the order this
           bullet judged unknown was observed in cell51). The order is: A
           opens, B opens, mutates and closes, and only then A mutates. It
           arose because the eval thread's rebuild and a worker's drive both
           wrote `text.str`. §7.1 rule 5 closes it. The rebuild takes the
           registration first, so only the owner of a module's current
           registration publishes, and so closes, it. Any other opener's
           publication ends unpublished, and its `restore` closes nothing,
           because the generation was already open when it opened. A load
           claimant cannot open one after the hold either: the hold waits
           out an open claim and no claim is won after it (§7.1, rule 5,
           S130).

           The mutation assert therefore checks what the safety needs: that
           the module's generation is open (`object_closed_gen !=
           object_gen`). Today `holds` also requires that the token's own
           generation is current. A non-owner's open that changed nothing
           can make the owner's token stale while leaving the generation
           open, and that is safe.
           The assert is the measurement. Its detection proof is a module
           row that interleaves two tokens of one module in that order.
       - **Edits of persisted fields take the bracket** (the review's
         re-check, finding 2; verified against source 2026-12-10). The
         `.meta.json` serialises the whole table, so both of these change
         snapshot content:
         - `module_preamble`, a serialised field of `SymbolTable` with no
           `serde(skip)`;
         - a callable's docstring.

         Both edits are made by the session's `save_document_edit` since
         S130, inside its own bracket. When this was found, they ran before
         `regenerate_backing_file` opened. An outstanding claim could
         therefore persist the edited table under the old source hash. If
         regeneration is then skipped, for example because the session is
         locked and `regenerate_backing_file` returns early, the next
         session restores a docstring or preamble that the file does not
         hold.

         **The fix** (corrected 2026-12-10 after the review's re-check,
         which found that the first version could hang the object wait).
         Each edit opens, mutates through the token, records the module as
         diverged from its file (`ObjectCache::record_divergence`), and then
         closes. `leave_open` is deleted.

         The first version left the generation open until regeneration
         closed it. If regeneration declined to write, nothing closed it.
         This happens when the session is locked, or when the
         inline-module preservation guard refuses. A claim outstanding
         from before the edit then completed against an older generation
         and left `object_done` false (`complete_object_claim`). The claim
         scan skips open generations, but `wait_object_complete` waits on
         `object_done`, so `/quit` could hang with no failed module.

         The divergence carrier gives both properties without an open that
         nobody closes:
         - **Persistence exclusion.** `record_divergence` deletes the
           module's stored `.meta.json` and `.o`. While the module diverges,
           `write_meta` answers `MetaWrite::Diverged` and writes nothing.
           The next session therefore finds no metadata to validate.
           `cache_validity_check` returns nothing, `try_cache_hit_load`
           answers `Miss`, and the module is rebuilt from its file, which
           lacks the edit. Verified against source 2026-12-10. A
           regeneration that does write ends the divergence, because
           recording the written file's hash (`record_regenerated_source`)
           clears it (`a_recorded_source_ends_the_divergence`). Its own
           open and close then queue the write of the edited table under
           the new hash.
         - **Termination.** The close leaves the module claimable at a
           current generation. A claim outstanding from before is
           superseded and re-queued, and the next pass answers `Diverged`
           and settles. `complete_object_claim` then sets `object_done`,
           because the generation matches, so the wait returns.

         **Evidence, red first; it runs the completion wait.** The row:
         1. takes an object claim on the current module;
         2. applies an agent docstring edit while that claim is
            outstanding;
         3. makes regeneration decline, through the preservation guard;
         4. completes the old claim, then runs `wait_object_complete` with
            a bounded timeout on the test thread.

         The wait must return, and no `.meta.json` may hold the edit:
         `record_divergence` has deleted it, so it is absent or unchanged. Today the wait times out, so the row is
         RED. The negative leg is the same edit with a regeneration that
         writes: the wait returns and the `.meta.json` holds the edited
         docstring.
         The same applies to any later edit of a serialised table field
         outside a publication: it opens first.
       - **Still +0.** Every type and function named is inside `src/`,
         which has no public-API baseline. Nothing goes to `arch`.
       - **Evidence.** The token is structural, so the ordering legs need
         no detection proof beyond compiling. The `debug_assert` is a
         measured check: a planted mutation after a close turns a module
         row red, and the suite stays silent without the plant. The claim-
         exclusion rows stay as they are.

    3. **The snapshot is checked.** The pass clones the table and reads the
       source hash, then reads the current generation. If it differs from
       the claim, the pass writes nothing (`MetaWrite::Superseded`). A
       snapshot that passes belongs to a closed generation, so it is a
       published table and the hash of the source that compiled it. It is
       never a displaced placeholder, because a placeholder's generation
       is open and was never claimable.
    4. **The commit is serialised and monotone.** Under the cache owner's
       existing lock (`ObjectCache`'s state mutex, which `write_meta`
       already takes), the pass writes only when its generation is at least
       the highest generation committed for the module, and then records
       its own. An old pass that resumes after a newer pass wrote is
       refused there, so it writes nothing.

       A pass that passed its check but committed after a bump, with no
       newer pass committing, leaves its own generation's pair: its source
       hash and its table. That pair is consistent. Its hash no longer
       matches the saved source, so the next session misses and rebuilds.
       The scheduler lock is never taken while the cache lock is held.
  - **No public-API change.** The scheduler, the cache owner and the nice
    worker are all inside `src/`, so nothing goes to `arch`.
  - **Seams for the interleaving tests** (review findings 2 and 3). Each
    test must pause the production operation itself, not resume after it
    returns. `dev` adds `#[cfg(test)]` hooks in the style of
    `cache_restore`'s `hooks::load_released`:
    - **In the rebuild, after `displace_table`'s open and before
      re-registration** (`install_fresh_generation`). At the hook, the test
      attempts a claim; it must get none. The test then makes the saved
      source fail. No `.meta.json`, `.o` or manifest entry may be written
      for the generation. Removing the claim exclusion turns the row red.
    - **In a live publication, between its open and its close.** At the
      hook, a claim must get none. After the close, a claim gets the
      published generation, and its snapshot passes.
    - **In `compile_module_object`, between the snapshot check (step 3)
      and the commit (step 4).** The test pauses an old pass there,
      rebuilds, lets a new pass commit, then resumes the old one. The
      metadata must hold the new generation, and the old pass must report
      `Superseded`. Removing step 4's monotone check turns the row red.

    Each hook gets a negative leg: with the hook armed but no interleaving,
    the write lands as today.
  - **Falsifiers:**
    - a `.meta.json` whose table is not the one compiled from the source
      its hash names;
    - a module marked object-done whose newest generation was never
      written;
    - any write that carries no claim;
    - a claim granted while the module's generation is open.

---

## 8. REPL flow

An executed `EvalResult::Val` is an ownership-bearing result, not a freely
copyable display tuple. REPL formatting observes the live value completely and
then consumes its armed owner, invoking canonical type glue exactly once for an
owning result. Definition/bare-symbol display does not fabricate ownership. IO
unwrapping occurs once at the program-driver boundary; the formatter has no
private IO-result release path. See `result-owner.md` §§2, 4.2, and 4.4.

### 8.1 Eval cursor + defn_order append

Per `facades/int.md` invariants 9 + 10: definitions append to `current_repl_module` (not `user`); `Sess::eval` for a defining form calls `Sched::append_form(current_repl_module, sexp)` and waits for that single symbol's typecheck + jit. The whole module is NOT re-typechecked.

`SymbolTable::append_defn_order(&mut self, sym: Symbol)` — brief per-eval `&mut SymbolTable` window (microseconds). The same shape as Phase 0; the only other `&mut SymbolTable` operation. `defn_order` records canonical first-registration ordering; redefinition replaces in place, preserving original position. (Per Decision 39.)

### 8.2 Introspection populate (Decision 38, mode-conditional)

After `process_form` succeeds for an eval, when the session populates introspection (§4.3):

```text
introspection.insert(fq, Introspection {
  source: Some(eval_text),     // for REPL evals; for file-based modules, sliced from file Arc<str> at parse-time
  sexp: Some(expanded.clone()),
  // the compiled pieces: written after publication by the one code-facts writer (§4.3.1)
  // NB: no `disasm` field — derived on demand (§4.3, §8.2.1)
})
```

Production batch (`RunMode` without introspection) skips the populate path entirely.

### 8.2.1 `/disasm` — on-demand disassembly (Decision 41)

`/disasm <name>` does NOT read a stored field. The handler
(`src/repl/commands.rs::handle_disasm`) re-derives the disassembly at the keystroke:

```text
handle_disasm(name):
  if name empty -> usage line
  fq = introspection_key(name)                   // the resolution /clif and /info read through (REPL §3.10)
  match read_owner_code(fq):                     // the one owner-code read, §4.3.2
    Current, one body (piece) ->
      match cranelisp_backend::produce_disasm(&fq, &piece, &shared.symbol_tables):
        Ok(text) -> "; disasm for <name>\n{text}"
        Err(_)   -> "no disassembly available for '<name>'"   // the slot holds other code
    Current, several bodies -> refusal naming the count, pointing to /clif
    Restored                -> refusal: restored from the object cache
    No code | Not recorded  -> "no disassembly available for '<name>'"
```

Design points:

- **The artifact is the bridge.** `produce_disasm` takes the
  `FunctionArtifacts` the binary recorded for that body, so size and address
  arrive as one compile's facts about one function. The backend reads the code
  only while `fq`'s live slot holds the artifact's address
  ([compile-to-module §11.1](../backend/compile-to-module.md#111-the-slot-check)).
  The binary's currency check selects the piece; the backend's check guards
  the memory read. A name with no current piece, or a batch session, gets a
  refusal and no read.
- **Symbol-table lookup is backend-side.** `produce_disasm` resolves `fq`'s
  slot itself; int hands it the `FQSymbol`, the artifact and the symbol
  tables. `fq` is `introspection_key`'s resolution, so a module-qualified
  spelling names the same symbol for `/disasm` as for `/clif` and `/info`.
- **Why not eager?** See the §4.3 disasm note — disasm is the most expensive
  metadata and rarely read; deriving it on the keystroke keeps every REPL eval
  cheap (Principle 6 — complexity has a budget; the production-batch path pays
  nothing, the REPL pays only when asked).

This closed the S86 ledger guard `disasm_command_shows_native_code_for_compiled_fn`
(spec: `repl/spec.md §3.1`).

### 8.2.2 `/info` macro card — clause-count line (`repl/spec.md §11.2.2`)

`/info <macro>` renders through `format_def_entry` → `format_macro_display`
(`src/repl/format_type.rs`). Per `repl/spec/11-macro-introspection.md` §11.2.2 the macro card MUST, for a
**multi-clause** macro, emit a clause-count summary line after the per-clause
signature lines:

```
:user/cond ; defmacro - Multi-way conditional
; [x] -> Sexp
; [x body & rest] -> Sexp
  2 clauses
```

Current `format_macro_display` emits the `:module/name ; defmacro` line, the
docstring comment, and one `; <params> -> Sexp` line per clause — but NOT the
count line. That omission is the S86 ledger guard
`info_multi_clause_macro_shows_clause_count` (spec: `repl/spec.md §11.2.2`).

Design points:

- **Rendering home is `format_macro_display`.** The clause count is computed
  from the same `clauses: &[MacroClauseInfo]` slice the renderer already
  iterates — `clauses.len()`. No new data is needed; `clauses_meta` is already
  carried on the `DefKind::Macro` entry, so the count datum is available — this
  is a rendering gap, not a data gap.
- **Format: `  N clauses`** — two leading spaces, no `;` prefix (it is a summary
  line, not a comment line), matching the spec worked example exactly. Append it
  as the final line of the returned string.
- **Gate on `clauses.len() > 1`.** The spec's single-clause worked example
  (`/info when`) shows NO count line; only the multi-clause example carries it.
  Emit the line only when there is more than one clause. (Pluralisation is moot
  under this gate — the count is always ≥ 2, so a fixed `"clauses"` is correct;
  no `clause`/`clauses` branch needed.)
- **Scope: `format_macro_display` only — do NOT touch `/sig` or bare display
  divergently.** `/sig` renders macros through a *different* path
  (`format_entry_sig`, NOT `format_macro_display`), so it is unaffected and its
  `[Tested]` guards (`bare_macro_lookup_shows_clause_signature`) stay green.
  `format_macro_display` is ALSO reached by the bare-`defmacro` display
  (`format_def_entry` at the eval-result site) and `/info`; both existing guards
  there (`defmacro_display_single_clause`, `defmacro_display_multi_clause`,
  `bare_macro_lookup`) assert with `contains`, so appending the count line to a
  multi-clause macro is non-breaking. The single-clause guards never trip the
  `> 1` gate.
- **No interface delta.** Pure int-side rendering; `clauses_meta` already on the
  symbol-table entry. /arch Phase-2 confirmed no `cranelisp-types` change.
- **Resolver split.** This is the `/repl` half of the Stage-A pair (the spec
  format question is `/repl`-owned: `repl/spec.md §11.2.2` is the normative
  contract); the rendering lives in `src/` (the `/int`-owned surface). See the
  Phase-4 wave note below on whether the two src/ fixes are one `/dev`
  invocation or two.

### 8.3 `regenerate_backing_file` (Decision 39)

Regeneration renders the module's structural fields and each selected entry's
authored-form introspection record, rehydrating missing records from the
backing file first. It writes nothing if any selected entry has no authored
form. [Session persistence §§1–2](session-persistence.md) owns the sections,
record writers, rehydration and refusal. Introspection is the only store of
per-definition authored text; the cache metadata carries none
([Session persistence §2.4.2](session-persistence.md#242-backing-file-rehydration)).
Cited principle: P7.

### 8.4 Watcher integration

Per `facades/int.md` invariants 7 + 8 + bounded-context §6.2:

1. REPL startup loads the entry module and waits for every registered module's in-memory readiness before the first prompt. Afterwards, a REPL step waits only before it runs compiled code, until no load is in flight ([load before execution](#71-cache-hit-flow-inside-register_module), *No load in flight*).
2. `set_repl_input_active(true)` opens the watcher window during `read_line`; `set_repl_input_active(false)` closes on input submission.
3. Watcher events do NOT flow directly into compilation. They cross to the REPL cadence at a poll point and become one reload plan: each changed module and its dependents is rebuilt whole from its saved file, in dependency order ([REPL lifecycle §1.2](repl-lifecycle.md#12-poll-and-reload); [session transaction §7.3](session-transaction.md#73-the-watcher-and-reload-path)).

`watch.rs` owns the `notify`-based watcher and the `WatcherChannel` mpsc. The REPL polls at prompt boundary; the prompt-window mechanism is the closure that prevents mid-input watcher interleave.

### 8.5 Slash commands — composed flows over the existing primitives

Per `facades/int.md` §"Composed introspection flows": slash commands are composed flows over `CompilerSession` accessors and other facade calls — not new facade surface. The 17 commands (`/sig`, `/doc`, `/help`, `/type`, `/info`, `/source`, `/sexp`, `/ast`, `/clif`, `/disasm`, `/time`, `/mem`, `/list`, `/imports`, `/exports`, `/expand`, `/mod`, `/reload`, `/run-tests`) all dispatch through `Sess::process_commands`, which decodes the input into a `SlashCommand` enum and either reads the introspection store directly (`/source`/`/sexp`/`/clif`/`/disasm`/`/time`), composes a frontend / typecheck call (`/expand`), or composes a runtime-side primitive (`/mem`, `/run-tests`).

Universal output format (Sprint 14): `:Type {value|name} ; {classification} - {docstring}` + optional related symbol comment lines. Defined in `repl/spec.md`; implemented across `Sess::format_*` family.

#### 8.5.1 `/mod` target

Status: **designed 2026-09-29** (ACT-1010 M2, NAV-1). Private to `src/`.

**Rule.** `/mod <name>` switches only to an existing module and never creates
one. A module not yet loaded is loaded by the switch. An unknown name reports
an error naming it and leaves the current module unchanged
(`repl/spec/03-slash-commands.md` §3.9; `repl/spec/08-module-demos.md`,
Scenario 7). The user ruled on
2026-09-29 that `<name>` is read by the language's module-name resolution,
with that code shared; `spec` records the ruling in
`repl/spec/03-slash-commands.md` §3.9. Bare `/mod` returns
to the entry module.

**Flow.** `/mod` adds no resolver and no loader of its own:

1. **Name.** The typed `<name>` starts at the top level, subject to the
   current module's explicit aliases. Under the ruling "D" no resolver reads
   it as a child of the current module
   ([§8.5.2](#852-the-module-argument-of-exports-and-doc)).
2. **Loaded.** If the session holds a table for the resolved module, switch
   to it. A cache-installed generation is first recompiled from source
   ([session persistence §2.4.5](session-persistence.md#245-editing-a-cache-installed-module)).
   A module standing failed is loaded: `/mod` switches, and the session
   lock refuses code turns in every module.
3. **Search.** Otherwise locate its file with `pipeline::resolve_module_file`,
   the root-then-lib search every `import` and qualified reference uses. No
   file reports `Module '<name>' not found.` through the error line; the
   current module and the set of tables stay unchanged.
4. **Load.** Otherwise load it through the language's load-on-reference: the
   dependency drive a qualified reference at the prompt runs
   (`drive_module_dep`, §6.2), then the eval thread's wait
   (`register_dep_for_eval`). The wait ends when the module's in-memory code
   is complete, not at its publication, because the switch makes it the
   module turns publish into ([§6.11](#611-module-cycles-at-publication),
   *`/mod` is not a declaration read*). Build the eval thread's `ModuleCompiler` once
   for `eval.rs` and `/mod`; do not add another inline construction. A
   cache hit takes step 2's recompile. On success, switch; `sync_watcher`
   after the turn watches the file (REPL §14.1). On failure, report the load
   error, the chained §8.5.4 edge-5 diagnostic, and do not switch. A
   failing ancestor is found by the settle after the wait
   ([load drive §2.3](s127-module-load-drive.md#23-a-failed-ancestor-fails-the-attempt);
   built S127). That is a failed load although the target
   compiled: `/mod` does not switch (REPL §3.9). The failed load's record
   ([REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock)) then
   resets only the modules this load left `Failed`, records each one that
   failed in its own source in the failed set, which locks the session
   (REPL §3.9, §14.5), lets each one a dependency refused wait, and purges
   the never-compiled tables, so no phantom remains.

**Structure.** `set_current_module` no longer creates a table: `/mod` is its
only production caller and reaches it only with a loaded module, so the
current module always has a table without a create-if-absent. The one
other caller is the switch after a save retires a dotted entry, which
first loads `user` or registers it empty and then switches
([load drive §2.5](s127-module-load-drive.md#25-a-child-whose-declaration-a-save-removes);
REPL §14.2; built S127). `/mod user` never creates it. The
`install_module_session_env` call in `handle_mod` existed for the blank table;
a loaded module already carries its session environment from its load or
restore, so the call is removed once the rows below show that environment
unchanged.

**Consequences.**

- A startup-failed dependency has no table after recovery
  ([REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock)), so `/mod` to
  it loads it, reports its failure and stays put. It still stands failed,
  and its file stays intact.
- A module loaded from a file this way is compiled from source this session,
  so regeneration writes every definition the file held.
- Loading a module that stood failed and whose saved file has since been
  fixed, before the watcher polls, compiles it while it still stands
  failed. The next poll's reload of that file removes it from the failed
  set.

**Module evidence (`dev`).**

- `handle_mod` on an unknown name returns the error naming it and leaves the
  current module and the set of tables unchanged.
- On an unloaded file-backed module it loads the file and switches; the
  module's definitions resolve.
- A declared submodule's short name names the top-level module, not the
  child (§8.5.2).
- On a file that fails to compile it reports the error, stays put, leaves
  no table and leaves the module standing failed; the session-lock rows
  are [REPL lifecycle §1.3.2](repl-lifecycle.md#132-module-evidence-dev).

End to end: NAV-1, NAV-2 and the six NAV-3 fixture repairs
([navigation](../../tests/plan/s122-evidence-delta.md#mod-navigation-nav-1nav-3));
`tests/repl_persist.rs::persist_mod_definition_keeps_dependency_source_failed_at_startup`
stays green.

#### 8.5.2 The module argument of `/exports` and `/doc`

Status: **designed 2026-12-13, revised 2026-12-14 under the ruling "D", not
built.** Private to `src/`.

**Rule.** `/mod`, `/exports` and `/doc <module>` read a module name the way
an import does: from the top level, with no implicit child shorthand
([REPL §3.5, §3.9](../../repl/spec/03-slash-commands.md);
[§17.5.1](../../repl/spec/17-embedded-agent.md)). `/doc q` not finding a
declared child `user.q` is the rule; `user.q` reaches it. An explicit alias
of the current module is a module name: with `(import [(user.q p) []])`,
`/mod p` switches to `user.q` (REPL §3.9). Each command loads a module that
is not yet loaded: §17.5.1 requires it for `/doc`, §3.5 recommends it for
`/exports`, and §3.9 requires it for `/mod`.

**Read in source (2026-12-13, re-read 2026-12-14), before Wave 3b built
the step below.**

- `handle_doc` tries the definition reading first. When no candidate
  answers, it keys the tables by the typed name. A loaded module with no
  preamble then answers "unknown symbol", although §17.5.1 requires a
  no-preamble line that differs from "not found".
- `handle_exports` went through a lifecycle lookup that tried the current
  module's child first, and read only loaded tables (§6.9.1).
- `/mod` went through its own resolver construction (§6.9.1).
- Neither `/doc` nor `/exports` loads anything, and both take `&self`.

**One step for the module argument.** It answers a loaded module or the
report to print.

1. **Name the module.** Read the typed name through the alias walk a
   qualified argument at the prompt already takes (`resolve_symbol_arg`'s
   `substitute_module_alias` over the current module). A name led by no
   alias is its own full path. §6.9.1 deleted the two earlier readers, so
   this walk is the only reading (`module_argument`, as built). The walk
   reads `super` (row MP-1d), so the commands need no step of their own
   (§6.9.2). When the walk answers no module (`super` in a top-level
   module), report `Module 'super' not found` at once: steps 2 to 4 do not
   run, and no file is consulted.
2. **Loaded:** answer the module.
3. **No file** (`pipeline::resolve_module_file`): report
   `Module '<name>' not found`.
4. **Load** through `load_module_by_reference`, `/mod`'s drive, wait and
   settle (§8.5.1 step 4). The wait ends at in-memory completion, so the
   module's public names and its preamble are present.

**Failure.** `/mod` keeps its outcome: no switch, and the failed load's
record, which locks the session (REPL §3.9, §14.5). `/doc` and `/exports`
take a code turn's outcome
([load drive §2.3](s127-module-load-drive.md#23-a-failed-ancestor-fails-the-attempt),
the route table): report, discard what the load registered, record nothing,
and leave the session unlocked. Appendix D S130-Q11 confirms that REPL §14.5
names neither command as a lock trigger. Both handlers become `&mut self`
for the load.

**`/doc`'s order is unchanged.** The definition reading comes first, and the
module step runs only when no candidate answers (§17.5.1, *Ambiguity note*).
A module with no preamble prints the no-preamble line, which differs from
"not found". A preamble that is present but empty prints as present.

**Module evidence (`dev`)**, beside the handlers in `src/repl`:

- `/doc q` and `/exports q` with a declared child `user.q` and no top-level
  `q` report `Module 'q' not found`. `/doc user.q` and `/exports user.q`
  answer the child (C15, restated).
- `/doc q` and `/exports q` with a top-level `q` and a declared `user.q`
  answer the top-level module.
- `/mod q` with a declared child switches to a top-level `q`, or reports it
  not found. `/mod user.q` switches to the child.
- `/doc` and `/exports` on an unloaded file-backed module load it and answer
  it (C19). A file that fails reports the failure, leaves no table and leaves
  the session unlocked.
- `/doc` on a loaded module with no preamble prints the no-preamble line.
- A definition and a module of one name: `/doc` answers the definition.
- In `a.b`, `super` names `a` to all three commands. In a top-level module,
  `super` reports `Module 'super' not found`, also with a top-level
  `super.cl` on disk, and nothing loads (the session's module set is
  unchanged). `/source super/f` in a top-level module reports the same
  error through `resolve_symbol_arg`.
- An import alias `p` → `user.q` is the module `user.q` to all three
  commands, and `p.r` names `user.q.r`. This inverts
  `tests/repl_lifecycle.rs::mod_import_alias_neg_not_a_module_name`, which is
  `qa`'s and `test`'s.

### 8.6 Live redefinition — guarded publication and slot versioning

`repl/spec/18-redefinition.md` §18 is normative: a replacement is fully checked
and compiled before live state changes, and an ordinary callable redefinition
never recompiles a dependent, marks a symbol broken or installs a trap. Int
realizes it inside the ordinary prepared transaction:

- the guard rejects a declaration-class or visibility change and a
  language-type change with a blocking dependent; inferred ownership modes are
  not compared ([session transaction §2.4](session-transaction.md#24-ownership-modes-are-not-compared));
- an admitted generic base or overload family rematerializes its prior
  concrete instances into the same candidate (`design/int/s122-closure.md` §2);
- the commit gate's `RedefKind` decides slot reuse versus a fresh slot, and
  every displaced compiled owner enters the session retention pool.

A reload of a saved file is not a redefinition: it is a whole-file rebuild
whose only redefinition check is the §14.8 type boundary.

Full design: **`session-transaction.md`**. The S102 persistence and dev-loop
cures it relies on are in **`s102-defect-wave.md`**.

---

## 9. Error formatting (Decisions 39 + 42)

Every stage's failure reaches the user as a `CranelispError`, whose
`Display` gives the category, the position and the message. There is one
rendering in every mode (Principle 11): the REPL prints it through
`style::error_line`, the watcher notice and the startup report embed it, and
batch modes add a `file:line:col: error:` prefix in `main.rs::format_error`.

- **The position.** As built, `Display` prints the internal byte span, and
  `format_error` reads the file again to derive line and column. REPL §5.1
  requires Unicode scalar values. [S130 band §17](s130-src-defects.md#17-a-presented-span-counts-unicode-scalar-values-q-0062-b)
  is the design: an error carries its presented position from where its text
  is in hand, and presentation converts nothing. It is not built.
- **`PlatformError`** carries an `ErrorLocation` in every variant. The
  `(platform "name")` form's span is set where the library is loaded.
- **`CompilationError`** (backend) never reaches the formatter itself. The
  binary's one codegen conversion (§9.1) turns it into a `CranelispError`
  with the subject already presented.
- **`Warning`** carries a byte span that no presentation prints.

### 9.1 The compiler-stage SUBJECT is presented, never carried — RULING (S119, FIXME 0915 item 4)

`/qa` split FIXME 0915 (S118 P6 close): items 1–3 (the doubled located prefix,
`user/user/…`, and the `0..0` span) were backend frame-composition defects,
closed by the backend's Rules 1–3
([release contract §7.2.1](../backend/non-concrete-release-contract.md)).
Item 4, **the subject presentation**, is int's, and this is its ruling.

Two kinds of noun reach the user that never should
(`repl/spec/05-error-presentation.md` §5.5):

| Seen | What the user wrote |
|---|---|
| `codegen failed for __expr in user: …` | the expression they just typed |
| `codegen failed for` an instance key, an overload arm's or a macro clause's generated label | the definition they wrote (`then`) |

**Ruled: the binary presents the subject; the backend carries it as data.**
This is Decision 39: coordinates and identities travel as data, and int
formats them. The backend's `CodegenFailed` carries the failing
`CallableTarget` it was given (row CE-1,
[interfaces](../arch/interfaces.md)). That target is correct data: it is the
compilation unit that failed and what a `/clif` or `/disasm` probe reaches.
Only its rendering to a human is the binary's.

Four normative statements:

1. **One presentation, in one function, and nowhere else.** The binary's
   codegen conversion takes a `CompilationError` and the symbol tables the
   failed compile ran against, and returns the `CranelispError`. It maps the
   target to the name the user would write:
   - the entered-form wrapper (the binding the binary itself names,
     `SYNTHETIC_EXPR_WRAPPER`, in the turn's module) → "this expression",
     with the error's location pointing at the form;
   - an overload arm or a macro clause → its owning declaration;
   - a binding whose table entry is a monomorphised instance → its template's
     owner, read by `CallableArm::template_owner()`;
   - any other binding → itself, as qualified, never re-composed.

   **It is a projection, not a resolver.** It never resolves a spelling and
   never re-derives a key or a mangle. Its one table read is admissible on
   `arch`'s four conditions
   ([S130 review §3.4](../../sprints/s130-architecture-review.md#34-row-ce-1-the-codegen-subject)):
   1. the key is the error's own `CallableTarget`, through
      `SymbolTable::callable_target`; no key is built from text;
   2. the tables are the ones the failed compile ran against: a failed turn
      discards its staged tables, so the read happens in the conversion and
      cannot wait for the formatter;
   3. a missing entry, or an arm that is not an instance, presents the
      target's own owner; no fallback parses;
   4. statement 3's labelled secondary comes from the same target.

   `ModuleFailed` has a module as its only subject, which the user can act on,
   so it is converted without a table read. `SymbolNotCompilable` is
   `/disasm`'s refusal, which discards it; were it converted, it takes the
   same rules.
2. **It applies once per error, in the conversion, at every compile site.**
   All six sites that receive a `CompilationError` call it: the prepared
   turn's codegen (`worker::compile_and_publish_prepared`), the trace
   recompile (`trace_recompile::compile_from_view`), the object pass
   (`session_v4/nice_worker::emit_object`), the two platform release units
   (`exe::write_release_object`, `platform/releases::register_releases`) and
   the test-only `worker::inline_jit_codegen_for_names`. The object pass
   records the converted error's rendering as its stop cause. The two release
   sites keep the `platform` form's span as the location; they replace only
   the location, never the text. The formatter (§9) then renders the result as
   any other `CranelispError`; a per-command rewrite would be the
   `display-envelope-mirror` class.
3. **Presentation must not erase the investigative handle.** Where the internal
   identity is the only way to reach the failing artifact (`/clif`,
   `/disasm`), the conversion may keep it in the same diagnostic as a
   *labelled* secondary, never as the headline noun. For an instance that is
   the instance's own table key. The self-documenting-REPL principle is that
   the diagnostic's central noun is actionable at the prompt.
4. **The conversion is the only renderer of a codegen failure.**
   `CompilationError` has no `Display` and no outward conversion (row CE-1),
   so a site that skips the projection does not compile. The conversion writes
   Rule 3's sentence over the presented subject (subject once, module as a
   separate noun) and leaves the location as data, so the `CodegenError`'s
   own rendering adds Rule 1's one located prefix.

**Read in source at `cacc2f7a`: none of this is built.** Three sites convert
through the backend's `From` impl and three render through
`CompilationError`'s `Display`, so an `__expr` or an instance key is still
the rendered noun. The earlier note here declined re-composing the message
in the binary as a second renderer of the backend's text. Under row CE-1 the
backend has no renderer, so that objection no longer applies. It is not
built in S130: the user carried FIXME 0915 on 2026-12-13 (Q-0007 B), and its
trigger, a user-visible codegen message whose subject is `__expr` or a
compiled instance's key, schedules the build. The design is retained: a
backend step then the binary's in one change-set, with the mechanism and its
cells in
[S130 band §8](s130-src-defects.md#8-the-codegen-subject-row-ce-1-fixme-0915).
Until then that message is the falsifier.

**Evidence.** The projection's cells are module cells at the conversion,
which reach every target kind without a public trigger. The §5.5 e2e frame
guard needs a codegen refusal a user can reach; FIXME 0907's refusal, which
was the only one, is closed, and whether another exists is `qa`'s S130
finding (review §6, item 2). The rider rides that guard if one exists; it
gets no private guard keyed on a message's text.

**Non-goal.** The `Bind`/`IO` undiscoverability the FIXME calls "the sharpest
part" is 0907's (they are seeded by `src/bootstrap.rs`, which is why `Pure`
introspects and `Bind` does not). It is recorded there and is not this rider.
Under the user's ruling of 2026-11-22, `IO` is opaque with `pure` as its
public interface, so no IO constructor is owed a user-visible name.

---

## 10. Concurrency model

This section is an overview; the structural diagrams live in `design/int/concurrency/` (target-state, scheduler-lifecycle, dependency-protocol-target, symbol-publication-target, compilation-cadence-batch-run).

**Shape** (from `facades/int.md` §"SharedState" + Decision 38):
- Workers spawn only after fallible bootstrap inside `CompilerSession::new` has
  produced the complete seed world; each receives its own `Arc<SharedState>`
  clone (refcount bump). They live for the session — never per-call
  `thread::scope`. Joined on `Drop` via `WorkerPool`.
- `take_priority_work_blocking` parks workers on a condvar inside `CompileScheduler`; wakeups come from `enqueue_jit` / `register_module` / `notify_*`.
- A worker that hits a dependency gap returns to the pool and its module is requeued; only the REPL eval thread and the whole-session initiator wait on readiness (§6.2).
- The IO trampoline forks Par nodes onto rayon (rayon pool size from `SessionSettings`).

**Invariants**:
1. Workers never see `&mut SharedState` — only `&shared.*`. All mutation through interior mutability of contained types.
2. Per-symbol mutability discipline (§4.1) — no whole-module `&mut SymbolTable` after Phase 0.
3. Scheduler is *the* coordination authority — there is no separate `DependencyService`. The runtime/platform diagrams' merge of work-dispatch + wait/release into one structure is binding.
4. One orchestrator per module: a module is claimable or owned, never both, and in-progress cluster state stays on the owner's frame (§6.2 and Invariant SW in `signature-body-prepass.md`).
5. GOT slot writes are atomic-Release; reads are atomic-Acquire (Decisions 31 + 23). REPL redefinition retargets atomically before the old `Arc<Jit>` can drop.
6. A mutual import is a deterministic cycle error at the import site, not a deadlock (§1 constraints; §6.2).

The audit's F4 (worker orchestration split across files) collapses under the target shape: priority + nice loops both live in `worker.rs` (or `workers/` subtree); scheduler state in `scheduler.rs`; `SharedState` in `session_v4.rs`.

---

## 11. Observability — three ring buffers + introspection

The observability surface has four sinks, all int-owned. `observability.md` is
the canonical carrier for activator semantics, placement constraints and dump
mechanics; this table is the one-glance map, and `src/sched_dump.rs`'s SIGUSR1
live-state snapshot (a fifth instrument, not a sink) is in its §8.

| Sink | Activator | What it observes | Implementation |
|---|---|---|---|
| Scheduler trace | `CRANELISP_SCHEDULER_TRACE=1\|*\|<module-list>` | Worker lifecycle, scheduler dispatch, pool transitions, `is_typechecked` hit/miss | `src/observability.rs` (+ `observability/tests.rs`) |
| IO trace | `CRANELISP_IO_TRACE=1\|*` | IO trampoline transitions, platform effects, Par fork-join | `src/io_trace.rs` |
| GOT trace | `CRANELISP_GOT_TRACE=1\|*` | GOT-slot writes: JitWrite, LinkerWrite, Redefinition, SlotFreeze | `src/got_trace.rs` |
| Introspection store | `RunMode::Repl` only (D1 §4) | Per-symbol metadata: source, sexp, the compiled pieces (§4.3) | `SharedState.introspection` |

The first three are per-thread `VecDeque<Event>` ring buffers with FIFO overflow; activated by env-var; flushed to stderr at session end (with merge-sort across threads via shared `TRACE_ANCHOR` `Instant`; the IO sink's cross-thread half is currently unreachable — `observability.md` §10). Sinks 2 + 3 are reached via observer-callback contracts owned by their originating crates: `cranelisp_intrinsics::register_io_observer(...)` (Decision 40 — the registration host moved to intrinsics with the D43 split of the former `cranelisp-runtime`) and `cranelisp_backend::register_got_observer(...)` (FIXME 0099). `main` registers the observers when the activator is on, no-ops otherwise; the relaxed-load null check costs one branch per call site in the unregistered case.

**The pattern is uniform across the three ring buffers**: each crate that originates events defines the taxonomy (`IoEventTag` / `GotEventTag` / scheduler events), exposes a registration function, and emits through the registered observer. int implements the ring-buffer state, formatter, and dump.

The fourth sink (introspection) is a per-key store, not a ring; it serves slash commands and the rich error formatter. It overwrites on REPL redefinition (per the Decision 31 carry-forward invariant — same key, fresh data).

**Production-batch cost** (`--link` and `--run`): zero — `shared.introspection == None` means no populate paths run; no observers are registered, so the ring-buffer call sites no-op after the relaxed load + null check.

---

## 12. Quality attributes

| Attribute | This crate's stewardship |
|---|---|
| Simplicity (P6) | 2026-04-23 src audit (Git history), F1+F2+F5 are the operative complexity gaps. The 38/39/41 simplification removes three dimensions (per-form RefMut, `module_sources`, the int-side post-loop unpacking after `compile_to_module`). The S64 module decomposition (§3.3) closes the rest. Decision 35/41's `Code` enum is single-cleavage Cranelift exposure — one site, not scattered. |
| Maintainability (P1, P2) | Audit's "split `session_v4.rs` by responsibility" is the centrepiece. Per-symbol mutability + `process_form`-as-sole-crossing closes F3. The three-instance observability pattern (alongside introspection) closes F7's "long historical narratives in hot paths" by routing rationale into `design/int/observability.md`. |
| Observability | §11. Four sinks; one pattern; all production-batch zero-cost. The four-pattern uniformity is a deliberate design choice — once a developer learns the IO-trace shape, the GOT-trace and scheduler-trace shapes are mechanically the same. |
| Concurrency-safety (P4) | §10 invariants. Decision 31 reclaim safety invariant ("Arc-refcount-zero means no fn pointer reachable") is upheld by the GOT swap discipline + the language-level "function values are heap closures, not raw code pointers" rule. Per-symbol mutability discipline removes the per-form whole-module write lock. |
| Performance (P6) | One JIT per compile batch (§5.2); a long-lived per-worker JIT (withdrawn Decision 28) coalesces batches and defeats reclaim. Persistent worker pool (Decision 27) avoids per-module thread spawn cost. Cache-hit-via-`LoadObject` skips codegen entirely on cache-hit. Production batch zero-overhead introspection (`shared.introspection == None`) and zero-overhead observer ring buffers (no observer registered → relaxed load + null-check branch). |
| Testability (P5) | `process_form` is a free function over `&SharedState` — testable with a synthetic SharedState. The scheduler's wait/notify primitives are unit-testable in isolation. `Introspection` populate paths are conditional on a single discriminator — easy to assert in integration tests. The observer contracts are unit-testable: register a captured-events observer; assert events fired in the expected order. |

At the typed result exit, one owner state machine accepts three keyed
code-housing adapters; scalar results stay call-free; observe-before-release and
exact-once behaviour are unit-testable with recorded callbacks
(`result-owner.md` §7).

### 12.1 Standing review rejects

Each item names a structure int must not reintroduce. The subject document
carries the rule; this list is the review checklist.

1. **A second lifecycle representation** — an int predicate re-deriving slot
   legality, origin×state legality, concreteness or tombstone conservation
   (`design/arch/symbol-table-lifecycle.md`).
2. **A source-form instantiation replay** — re-injecting an `__expr` or any
   other form to re-mint instances; reload carries demands as data
   (`design/int/s122-closure.md` §2).
3. **A cache-specific parallel** — child, written-impl or alias restoration on
   the restore branch only; a silent pick on written-impl divergence; any
   tolerance for an empty `written_trait_impls` vector ([restoration parity](#75-restoration-parity)).
4. **An alias outside the one mint** — a `module_aliases.insert` key not produced
   by `cranelisp_types::module_alias_key`, a bare-key fallback beside the
   scoped walk, or a substitution that accepts an undeclared alias.
5. **A name-shape test in presentation** — branching on `def`, `-def`, a
   `*-def` suffix, `stdlib` or a module identity (Principles 10 and 19).
6. **A projected macro presentation** — a presentation scheme, parallel store,
   post-publication scan, dry invocation typecheck or cache field predicting the
   type of invoking a macro (`s117-conformance-recovery.md` §6).
7. **A compensating RC walk in `src/marshal.rs`** — the releaser is intrinsics'
   `consume_sexp` (`macro-turn-ownership.md`, protocol Rule 5).
8. **A lexical annotation test** — a `starts_with(':')` or string-prefix
   dispatch standing in for `Sexp::Annotated`
   (`design/arch/annotated-sexp-node.md` §7).
9. **A GOT-cursor write or a direct platform pointer store** — manifest slots
   are ordinary claims and the DLL owns its slab
   (`design/arch/platform-interface.md` §6.4).
10. **A panic at the platform load boundary** — manifest refusals are located,
    diagnosed load errors.
11. **A macro-specific publication writer** — macro checkpoints publish through
    the ordinary prepared publication, including `fresh_jit_drop_glues` pairs.
12. **A split compiled publication or early owner release** — publishing before
    every compiled owner attaches, owner-bearing ordinary staging, or dropping a
    returned owner before refused GOT cells are restored
    (`design/arch/symbol-table-lifecycle.md` §4.4).
13. **A retained temporary macro world or replayed checkpoint** — any
    `PreparedMacroTurn`, `TurnCheckWorld`, `TurnDelta`, candidate-clause
    invocation, reserved unpublished slot or cross-module rollback; or a retry
    that re-expands an already-committed macro (`s117-conformance-recovery.md`
    §1.1.2).
14. **A binding-shaped closure gate** — any exposure predicate over `Binding`
    beside the [candidate-shaped export-closure gate](#67-public-candidate-exposure--the-export-closure-gate).
15. **A bootstrap lifecycle panic** — `unwrap`, `expect` or `unreachable!`
    asserting a fallible lifecycle transition during session construction.
16. **Dependent recompilation on an ordinary redefinition** — re-typechecking,
    recompiling, breaking or trap-patching a dependent where §18 requires
    rejection (`session-transaction.md` §0).
17. **A second program-result releaser or an unguarded release target** — a
    release key re-derived from the observed type, a raw glue address without
    its `Code` owner, or an `IO`-specific release or ownership branch in a
    formatter (`result-owner.md` §7). The `#io` display marker reads no
    memory and decides no ownership, so it is not such a branch.
18. **A second bare-module-name rule** — deciding what a bare `import` or
    `export` module name refers to from symbol-table registration, a file probe
    or form order. Reading a persisted spelling as an absolute module outside
    the one resolver is also rejected
    ([§6.9](#69-bare-module-names-in-import-and-export)).
19. **A pre-typecheck rewrite that mints or shares a span** — a node built by
    an int AST transform whose span is not that of the written node it
    replaces in the same role, or one span on two output nodes
    ([bind-chain analysis §3.6](bind-chain-analysis.md#36-reconstruction)).
20. **A cache artefact written beside another generation** — a `.meta`
    written other than through `ObjectCache::write_meta`, an index-branch
    cache write, a manifest entry recorded before its `.o` is settled, an
    `.o` written straight to its final path, or a session that reads or
    writes the project's cache directory without holding its owner lock
    ([§7.7](#77-one-generation-beside-an-entry-act-1083)).
21. **An orchestration function left over budget when opened** — a change
    that opens a function over `src/AGENTS.md`'s ~100-line budget, such as
    `compile_and_publish_prepared`, `load_cached_module_via_linker` or
    `link_by_name`, leaves it either decomposed into cohesive steps or with a
    recorded exception in `src/AGENTS.md` that names what keeps it whole.
    The design of the change states which. No extraction campaign is
    implied; a function nobody opens is not touched ([S125 binary clean §7](s125-binary-clean.md#7-filings)).

---

## 13. Decision register (int-relevant)

Active Decisions affecting int (operative this sprint or constraint-bearing):

| Decision | Headline | Status for int |
|---|---|---|
| 30 | Form-by-form scheduler deadlocks on mutual imports | Resolved: a mutual import is a cycle error at the import site ([§6.2](#62-cluster-orchestration)) |
| 31 | One `JITModule` per batch; `Arc<Jit>` on entry; custom Drop | Operative (§5.3); no current test observes reclaim |
| 35 | `Code` owns lifetime only; addresses live in the GOT | `Code` lives in `cranelisp-backend`; int re-exports it and instantiates the session table (§5.1) |
| 40 | `trace.rs` + `io_trace.rs` relocate to int; runtime exposes `IoObserver` | Operative (§11) |
| 41 | Backend publishes slot addresses and returns artifacts | Operative for slot publication and artifacts; int attaches `Code` (§7.2). The compile batch, not the symbol, is the JIT unit (§5.2) |
| 42 | `PlatformError` adopts `ErrorLocation`; lives in `cranelisp-types` | Operative (§9) |

Legacy Decisions (outcome embodied in architecture; located through [the decision index](../arch/decisions/README.md)) — int-specific embodiments include 9, 21, 22, 23, 24, 25, 26, 32, 33, 34, 36, 37, 38, 39. Each of these is "as-built" inside int today; the source code reflects the commitment.

Retracted/superseded Decisions deleted (rely on git for history) include 28 (per-worker persistent JIT — superseded by 31).

---

## 14. As-designed vs as-built

The S64 destination rows this section once tracked have landed (verified
against source 2026-09-21): gap orchestration matches typed `CheckError::Gap`;
the GOT, IO and scheduler trace sinks live in `src/`; `PlatformError` is a
structured `cranelisp-types` enum; `display.rs` lives in `src/`; the legacy v3
`session.rs` is deleted; and the god-file decomposition is complete (§3.3).
`src/lib.rs` exports ten public modules; no filing currently tracks narrowing it
further. Open Binary/int work is §16.0.

---

## 15. Subordinate topic docs

`design/int/AGENTS.md` §"Document index" is the triage of record: it names the
master, the durable subsystem docs, the active subordinate feature docs, the
reference lineage and the historical records, and it is the collection
declaration those documents are established through. Do not maintain a second
inventory here — a per-doc table in the master decays against the directory it
describes, and the S64 table that stood here had drifted on counts, on
dispositions never executed, and on files since deleted.

---

## 16. Open obligations

### 16.0 Open Binary/int obligations (verified against source 2026-09-21)

The S121 C6 visit delivered most of its bundles; these obligations remain open
in source. Each owning filing stays the tracker; this list is the design intent.

- **S130: the binary defect band (designed 2026-12-13; not built).**
  Registration-gated writes and the rebuild's one-operation hold
  (ACT-1132, ACT-1127; §7.1), one text per plan root (L-1), regeneration
  from the turn's own record (L-7;
  [session persistence §1.1](session-persistence.md#11-trigger)), the
  removal of a declared child's short name and one module per alias-led
  spec (row MP-1, ruling "D"; §6.9), the capacity diagnostic's
  binary part, and the bootstrap's part of moving `Result` and `race` to
  the library ([S130 band](s130-src-defects.md)), and the bootstrap's
  seeded constructor views through the strict builder (row R18-1, band
  §14). The capacity diagnostic's types and typecheck steps are row MC-1,
  approved; the rest changes no inter-crate public API. The codegen
  subject's projection (FIXME 0915; §9.1; public half row CE-1) is designed
  in the band's §8 and not built in S130: the user carried it on its
  trigger (Q-0007 B, 2026-12-13).

- **S127: the module-load drive and the REPL's load-failure routes
  (designed 2026-12-05 to 2026-12-07; built in S127, `cc59af49`; checked
  against source 2026-12-12).** One part is open: the rebuild reads its
  file a second time instead of using the text that the declaration phase
  read ([load drive §2.5](s127-module-load-drive.md#25-a-child-whose-declaration-a-save-removes),
  step 1). One drive serves
  every route to a module, refusing an undeclared or parentless child
  (row SM-1). A settle finds a failed ancestor: a code turn is refused as
  that input only and unloads what it loaded, `/mod` locks, and a save's
  rebuild is reported failed without locking. A save that retires the
  current module switches to the entry module with a warning, or to
  `user`, created empty when absent, when it retires a dotted entry
  ([load drive](s127-module-load-drive.md) §1–§2;
  [REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock)). No
  inter-crate public-API change.

- **S126: R-MACRO-WARM, load before clause execution (designed 2026-12-03;
  built in S126 Phase 5, uncommitted; `review` pending).** Before a macro
  clause runs, the cluster recogniser claims or
  awaits the cached-object load of every module in the clause's reach: the
  home module and its reference edges, transitively. It refuses the
  expansion when a reached load has failed
  ([§7.1, *Load before clause execution*](#71-cache-hit-flow-inside-register_module)).
  The four module rows there and both end-to-end cells, the transitive
  twin `s126_macro_warm_transitive_cross_module_expansion` included, are
  reported green. No inter-crate public-API change. Open until commit.

- **S126: introspection of the running code, on row PF-1 (P5-5 and
  condition 45; designed 2026-12-03; built in S126 Phase 5, uncommitted;
  `review` pending).** Each owner's record holds
  its compiled pieces, one backend `FunctionArtifacts` per target. One writer
  records them from publication and from the drain's recompile
  (§4.3.1). One read serves `/clif`, `/info` and `/disasm`, shows a piece
  only while its target's slot holds its address, and refuses restored code
  and a name with several bodies under `/disasm` (§4.3.2). The writer is
  `code_facts::record_installed_code` and the read
  `code_facts::read_owner_code`. The §4.3.3 module rows were written red
  first; `dev` reports them and conditions 43 and 45 green. Open until
  commit and the phase's public-API baseline regeneration for row PF-1.

- **S126: R-META-SPAN, a regenerated module's key (designed 2026-12-02;
  the key is built in the uncommitted tree; condition 33's rule is not in
  source).** A regeneration write keys the module so that no wholesale
  restore or importer accepts the REPL-written entry. An importer is keyed against a member's stored
  `.meta` only when that member will itself restore
  ([§7.6.5](#765-a-regenerated-modules-key-r-meta-span)). `dev`(`src/`)
  builds module tests 5 and 6 there red first, then the rule. `test` revises
  the cells listed there.

- **S126: no load in flight at execution, and the test runner on the
  driver (designed 2026-12-02; built in S126 Phase 5 Wave 3; `qa` accepted,
  [S126 evidence delta §23](../../tests/plan/s126-evidence-delta.md#23-row-dq-2-adequacy-and-r24-property-4-2026-12-02);
  awaits commit).** Row DQ-2 widens the REPL's
  execution wait to every load that can still run compiled code
  ([§7.1, *No load in flight*](#71-cache-hit-flow-inside-register_module)),
  so the REPL meets the program driver's second caller obligation
  ([io integration §1.3](io-integration.md#13-no-other-host-thread-runs-compiled-code-during-a-call)).
  The test runner calls each test through the driver
  ([test runner §6.2](test-runner.md#62-execute)).

- **S126 intake: one claim per load (designed 2026-12-01; built in S126
  Wave 2).** A restarted REPL calls through an unset or freed GOT slot
  because a module restore installs its table and registers it without a
  claim
  ([§7.1, *One claim per load*](#71-cache-hit-flow-inside-register_module)).
  Present at `cfb2eae1`. Review of the build found three faults, designed
  2026-12-02 in the same section and not yet in source: a walk that accepts
  a dependency claimed elsewhere before its table exists, *satisfied* for
  an unpublished table, and a published restore whose end an unwind skips.
  `dev`(`src/`) builds them red first against rows 5 to 8; `qa` allocates
  those rows and closes with the pair stress. The pair stress's one
  `has no member` refusal is a separate fault: the gap verdict reads
  readiness after the tables. It was designed 2026-12-02 in
  [§6.3.2](#632-the-gap-verdict-reads-readiness-before-the-tables) and built
  in S126.

- **S125 (designed 2026-11-26, Phase 3; not in source at `4c844f62`).**
  [The binary clean and green](s125-binary-clean.md) designs the focus band:
  - opaque `IO` (row IO-T): `IO` is seeded with no constructors, and
    `primitives/pure` is a host-promised built-in. Step 3 carries the
    backend's lowering and schema walk and two platform-schema
    regenerations;
  - `/type` as a check-only turn;
  - display through row D-1 and one marker classifier;
  - the persistence selector, authored order and cache agreement, and the
    S125-Q5 refusal to redefine a macro-generated definition;
  - the anchored module-file resolver, per-expansion qualification, a
    complete index, and a reference through a mount loading its owner
    (1079, designed in §6.13);
  - commit planning's read order (1090) and the 1087 control. Both left
    S125 with the trace deferral (user, 2026-11-26) and were built in S126
    Wave 2 (§6 there, with §6.3's decomposition owed);
  - Defect A: caller text inside a macro argument is never qualified
    ([expansion qualification §2.7](expansion-qualification-scope.md#27-caller-text-is-never-qualified),
    built in Phase 6b), and its `--run` location
    ([reanchoring §2.2](macro-diagnostic-reanchoring.md#22-attribution-in-a-multi-form-cluster), designed).

  When each lands, its substance folds into the subject document named
  there: session persistence §§1.3 and 1.4, expansion qualification §1,
  index isolation §3.1, and §7.6.4 here.

- **S124 (designed 2026-11-16, Phase 3).** Designed to the user's Phase 2
  rulings and the 2026-11-17 approvals of rows D8, R10-9, D10 and D11 and
  rulings on S124-Q4 to Q6, and the 2026-11-17 approval of row R10-10, the
  S124-Q8 ruling, the scoping of ACT-1063 and ACT-1065, and row D12 with
  its category condition (`sprints/archive/sprint-124.md`, Notes), and to `arch`'s S124 contracts
  ([approved changes](../arch/interfaces.md#approved-changes-not-yet-in-source-s124)).
  ACT-1050 and ACT-1065 landed at `32e434dc` (W4), D4 at `441e31ea`, and
  D3 and D10 at `42e6d929`. W8 landed the cycle-precedence mount reach at
  `2dec7450`, the regeneration corrections at `74aa7a52`, D7 at `7cceedc4`,
  the entry-module fact at `109f008b`, ACT-1061 at `b3e3887e`, ACT-1036 at
  `e294852f`, ACT-1052 at `3c4c0f7b` with the backend's bump at `f3f9cc47`,
  ACT-1016 Face 1 at `f95f0a3a`, the declaration readiness gate (ACT-1016
  Face 2) at `870aacd8`, the definition origin across a dependency retry at
  `98ea54a0`, the end of a stored layout at a `.meta` rewrite at
  `c53a3f4b`, ACT-0973's refusal at `68f042d5` after the exemplar's split
  (`efa4d8df`), the refusal of a `main` whose result type is not fixed at
  `098f0980`, and ACT-1052's shared decode at `2d3a5b3e`.
  - *Phase 5 under the delivery principles (designed 2026-11-19; not in
    source at `e6ad49f1`):*
    - ACT-1077, a regression S124 caused and owed under *no decay*, with
      ACT-0981 taken under *clean house* in the same change-set:
      [bind-chain analysis §3.8, §5.3 and §7](bind-chain-analysis.md#7-open-obligations).
    - Int's half of row B10, the covered trace set:
      [§7.6.4](#764-reference-edges-and-the-covered-trace-set-row-b10),
      landed at `69cd9c18` and `f8c55626`.
  - *Corrections designed 2026-11-20, landed:*
    - C1, the object pass waits for the prelude (ACT-1087), in
      [§7.6.4](#764-reference-edges-and-the-covered-trace-set-row-b10);
      landed at `fe385164` for the restored and linked launches. The first
      launch is fixed by the owed trace recompile
      ([S125 binary clean §6.2](s125-binary-clean.md#62-1087-the-owed-trace-recompile)),
      built in S126 Wave 2.
    - C2, a form's coverage from its module of origin (ACT-1086), in the
      same section, as `arch`'s row B10-C2; landed with the backend's half
      at `94749709`.
    - The observed type of an executed expression has no default
      (FIXME 0929's binary site):
      [result owner §4.3.1](result-owner.md#431-the-observed-type-has-no-default);
      landed at `793af750`.
  - Row B8's binary followers landed at `07bb8e84`: three test fixtures that
    install an extern (`src/agent/mod.rs`, `src/imports/tests.rs`,
    `src/session_v4/bare_primitive_value_path_tests.rs`) lost the removed
    sibling-slot argument. No production site in `src/` changed. The same
    commit moved the backend's `CACHE_SCHEMA_VERSION` from 34 to 35, so
    every older sidecar is a miss.
    - *Carried past S124, not scheduled:* ACT-1079, ACT-1068, ACT-1005,
      ACT-1062's display reader, ACT-1081's outcome clause, ACT-1082, the
      cache owner (ACT-1085, built in S125) and the location of the `--link` refusal. Each
      stays recorded on its failing test or its filing; the items below
      that name them record designs, not schedule.
  - The location of the batch `discover-tests` refusal (ACT-1036's last
    leg) landed at `52de1aad`, and ACT-1081's rules 1 and 2 at `b8b6df58`
    and `9580856a`.
  - ACT-1081's restored-parent leg of rule 1 landed at `a205a29f` (§6.11,
    *A restored parent*), its failure paths for a parent that declares
    children at `9ea2b291`, and the failed-walk rule for a restored module
    that declares none at `a812faaa`.
  - *Cached-object generation (ACT-1083):* the index pass writes no cache
    artefact
    ([index-worker isolation §3.3](index-worker-isolation.md#33-the-cache-channel)),
    and every `.meta` write retires the module's object first; both landed
    at `f2317af0`. Atomic object publication landed at `3dbc3db5`, and the
    failure record with the `--link` refusal at `79a8c94c`
    ([§7.7](#77-one-generation-beside-an-entry-act-1083)).
  - *Still open (read at `79a8c94c`):*
    - ACT-1081's error clause (whether a `mod` declaration can close a
      cycle), which waits on the user's ruling;
    - two `dev`(`src/`) module rows owed for ACT-1081's restored-parent
      failure paths (§6.11, *Failure paths as built*);
    - the gap's module for an alias-spelled member-absent reference
      (ACT-1082, [§6.3.1](#631-locating-a-gap-at-its-reference-site)), at
      `arch` and the user's gate;
    - Face 1's fresh-load gap (§6.11, *Failed dependency*).
  - *Designed, waiting on the user:* the
    location of the `--link` refusal of a stopped object pass (§7.7).
  - *Built in S126 Wave 5 and reviewed:* row WO-1, each module's
    table carrying its definitions' written origins, which `qa` observed
    missing as T-1036: a macro-produced function restored from cache that a
    `discover-tests` refusal reports at its expansion's synthetic offset
    ([io-integration §1.4](io-integration.md#14-each-definitions-written-origin-row-wo-1);
    [test runner §7.3](test-runner.md#73-batch-refusal-of-discover-tests)).
  - *Designed, not scheduled; waits on the user:* a qualified reference through a mount loads
    the mount's owner (ACT-1079,
    [§6.13](#613-import-and-export-entries-and-export-mounts-s124)), with
    the §6.12 walk's revealed-owner edge.
  - *Cached-object validity (ACT-1052):* [§7.6.3](#763-slot-layout-identity-act-1052).
    The record keys each member by source hash and authored slot layout.
  - *Import and export entries and mounts (D3; ACT-0997, ACT-1055,
    ACT-1056):* [§6.13](#613-import-and-export-entries-and-export-mounts-s124).
  - *Export cycles (ACT-1016):* Face 2 is the declaration readiness gate and
    Face 1 the failed-dependency refusal, both in [§6.11](#611-module-cycles-at-publication).
  - *Mode-ABI gate removed (D7; ACT-0953):*
    [session transaction §2.4](session-transaction.md#24-ownership-modes-are-not-compared).
  - *Platform forms outside the entry (ACT-0973):*
    [io-integration §2.1](io-integration.md#21-form-routing).
  - *`main` refusal location (ACT-1036), including a `main` that is not a
    function:* [io-integration §1](io-integration.md#1-running-a-program).
    Each refusal about an existing `main` is located at the written form
    that declared it, read from the definition's written origin
    ([io-integration §1.4](io-integration.md#14-each-definitions-written-origin-row-wo-1)).
    The declaration's own span is synthetic for a macro-produced `main`.
  - *`HeapCategory::Value` removed (D4).* The result owner's two `Value` arms
    delete ([result owner §1.1](result-owner.md#11-classification-is-a-shared-predicate-not-an-absence-test)).
    The value display's flattened-word arm deletes in the same change-set:
    after D4 such a value is a heap object, and a display that still read the
    word as the field would print a pointer as `(Box <address>)`. The display
    then renders it through its ordinary nullary-or-heap branch, and asks no
    layout predicate of its own. Its four flattened-word module rows become
    heap-shaped rows of the same displays; REPL §1.5's guarantees are
    unchanged.
  - *Mount and import-alias sharing a spelling (S124-Q4, ruled B):*
    [§6.13](#613-import-and-export-entries-and-export-mounts-s124). Equal
    targets form one `Public` entry; different targets refuse in either order.
  - *A `/sh` save is reported before the next prompt (ACT-1061, S124-Q6
    ruled A):* [REPL lifecycle §1.2](repl-lifecycle.md#12-poll-and-reload),
    Poll points. The post-turn poll after a `/sh` turn compares every
    recorded source, so recognition does not wait on notification delivery.
  - *Macro-before-use in regeneration order (S124-Q5, ruled A):* the
    constraint the carried ACT-1005 correction must keep is recorded in
    [session persistence §1.4](session-persistence.md#14-dependency-ordering).
    Nothing is built in S124; the present grouping already satisfies it.
  - *An inline `bind` continuation loses its type (ACT-1050), in source at
    `32e434dc`:*
    [bind-chain analysis §3.6](bind-chain-analysis.md#36-reconstruction).
    The rewrite rebuilds each sequential step from the spans of the nodes it
    consumed, so no span names two nodes. No published type changes, and
    nothing is asked of typecheck.
  - *A user function spelled `bind` is taken for the primitive (ACT-1065),
    in source at `32e434dc` except the renamed-import row, which lands with
    D3
    ([bind-chain analysis §7](bind-chain-analysis.md#7-open-obligations)):*
    [bind-chain analysis §3.1](bind-chain-analysis.md#31-pattern-recognition).
    The pass resolves each callee once, through the committed
    `ResolutionScope` behind a lexical layer and the cluster's own
    declarations. A step is the primitive only when that resolution reaches
    the one identity bootstrap installs. The same answer supplies the
    platform-effect class and the timer leaf, so the pass's split-spelling
    lookups are deleted. The root already consumes `ResolutionScope`: no
    public API changes.
  - *A "no `main`" refusal (S124-Q8, ruled B):*
    [io-integration §1](io-integration.md#1-running-a-program). One gate
    produces it as row D12's `BatchError::MissingMain`, and `src/main.rs`
    renders it as the formatter's line without a position, keeping the
    `module error` category.
  - *A trait-method or multi-arity `main` (ruled 2026-11-17, spec §10.6):*
    [io-integration §1](io-integration.md#1-running-a-program). The gate
    already gives both the required outcome: a trait method never binds the
    entry table's `main`, so it takes the "no `main`" refusal; a
    multi-arity `main` is not a single callable, so it takes the located
    refusal of ACT-1036. No further change.
  - *A cached load across re-registration (ACT-0994), designed and not
    scheduled:* the persistence group carries past S124 by the user's third
    deferral (`sprints/archive/sprint-124.md`, Notes). Design:
    [§7.1](#71-cache-hit-flow-inside-register_module), *A claim ends inside
    its registration*. The reload's settle wait also waits out the module's
    cached load, and a loaded completion acts only while its module is still
    claimed. Private to `src/`; the scheduler module rows carry the
    evidence.
  - *An inline primitive as a value (ACT-1063): no correction belongs to
    this surface* (read 2026-11-17). Typecheck accepts `(let [b bind] …)`
    and records the value reference: the backend passes its arity and
    known-function reads and refuses at its GOT-slot read
    (`fn_as_value.rs`, `emit_wrapper_call`). The wrapper already has an
    inline-primitive arm for the Vec primitives. It has none for the four IO
    combinators, whose lowering is the backend's (`IoCombinator`). The
    backend's wrapper arm is the correction, and it needs nothing from int.
    - *A latent representation fault int owns, not part of the correction.*
      `src/bootstrap.rs` installs `bind`, `select` and `sleep` (`race` was removed in S130) as
      host-promised callables, which claims a host symbol imported by name.
      None exists, because the backend lowers each one inline. Their
      truthful state is `Life::Inline`. If the backend keys its wrapper arm
      on that state, int's bootstrap change joins the correction and ACT-1063
      crosses two surfaces: the user's named-carry condition. Keyed on the
      `IoCombinator` classification of the resolved entry, as the Vec arm is
      keyed on the entry's kind, it stays one surface. That choice is
      `design`(backend)'s. Changing the bootstrap state alone would send
      these combinators down the wrapper's Vec arm, so it must not land
      alone. After ACT-1065 the pass no longer reads this state (§3.7).
  - *S123 rows in `src/`.* R10-3 landed at `1e4b0ce4`, deleting the root's
    cache-packet writer with the backend's family. K11-d moves the root's test-only `lenient_from_expr`
    calls to the types `test_support` path; the root's dev-dependency on
    `cranelisp-types` enables `test-support`. D2, D5, D6, D9, R10-1, R10-2,
    R10-5 to R10-7 and K11-a to K11-c have no consumer in `src/` (read
    2026-11-16).
  - *Rows approved 2026-11-17, in `src/`.* R10-9 (superseding R10-6) and
    R10-10 move every root reader and writer of a heap layout to the
    intrinsics definitions, so no layout value is restated in `src/` (read
    2026-11-17):
    - `src/display.rs` reads the backend's `heap::{HeapAdt, HeapVec}`; it
      moves to `cranelisp_intrinsics::alloc::HeapAdt` and
      `vec_runtime::{LEN_OFFSET, DATA_PTR_OFFSET}`.
    - `src/session_v4/test_runner/run.rs` reads the backend's
      `HeapAdt::field_offset` for a failed test's reason; it moves to
      `alloc::HeapAdt`.
    - `src/session_v4/test_runner.rs` names no backend struct. It writes and
      reads all three layouts as literal offsets. Its ADT allocator writes
      the tag and fields and sizes the payload, and moves to
      `alloc::HeapAdt`'s offsets and payload size. Its test-wrapper closure
      is written and its capture read, and both move to
      `alloc::HeapClosure`. Its Vec reader of module paths and its Vec
      builder read the data pointer, and they read and write the length; both
      move to `vec_runtime::{LEN_OFFSET, DATA_PTR_OFFSET}`. Writing the length
      uses the same constant as reading it, so R10-10's two root edges cover
      the writes.
    - Not taken: the module-path reader could use the published
      `vec_runtime::with_vec_strings` and stop reading the Vec layout. That is
      a new root consumer edge no packet row names; it goes to `arch` if
      wanted.
    D8 and D11 have no consumer change in `src/`: nothing
    in the root calls the spark or trace exports, and `src/marshal.rs` calls
    `heap_string::string_read` by Rust path, which D11 keeps (read
    2026-11-17). D10 is the impl-identity part of §6.13.
  - **Order and dependencies.**
    1. Independent of the other surfaces, in any order: ACT-1036, ACT-0973,
       ACT-1016, ACT-1052, ACT-1081. ACT-1052 carries a cache-schema bump.
       ACT-0973's refusal lands after the exemplar moves its platform
       declaration to its entry. ACT-1081's error clause lands after the
       user's ruling; its other two rules do not wait on it.
    2. D3: after the types carrier and the frontend producer, as one
       callee-first migration with its own schema bump. The impl-identity
       part (row D10) lands in D3's migration and shares D3's bump. The mount
       writer lands only with its mixed-pair branch (§6.13) and the
       import-alias writer's duplicate refusal.
    3. D7: with the types removal, after `qa` allocates the mode-change
       redefinition cell.
    4. D4: in the backend's D4 change-set, after the structural close.
    5. R10-3: in the backend's R10 change-set, after D2. K11-d: with the
       types change-set.
    6. ACT-1050 (landed at `32e434dc`): in the producer-correction row of
       the backend's order
       ([release contract §7.7](../backend/non-concrete-release-contract.md#77-order)).
       It lands after the census's first reading, which is `qa`'s named
       refuter of the attribution and would lose its subject if the fix came
       first. It lands before the zero read, and so before close step 2,
       which would refuse the subject. It is independent of items 1 to 5 and
       landed without a cache-schema step. The reason recorded then, that a
       build-id change invalidates cached objects, does not hold between two
       builds of one commit (§7.3). The S126 step from 37 to 42
       (`d9f9515a`) invalidates every object cached before it, so no object
       holding the pre-fix code is restored. Emission acceptance: an attributed
       re-baseline limited to functions with a rewritten sequential step.
       Each such continuation's symbol takes the `fn` form's span, and an
       unused heap parameter gains its release. Any other diff is a defect.
       ACT-1065 lands in the same change-set, because both edit chain
       collection and reconstruction. Its acceptance is in
       [bind-chain analysis §7](bind-chain-analysis.md#7-open-obligations).
    7. R10-9 and R10-10's root readers and writers: in the same callee-first
       migration as the backend's deletion, after intrinsics' additions and
       before K11-a.
    8. ACT-1061: independent of items 1 to 7; a `dev` change in the watcher
       and the `/sh` dispatch, with its unit test at the poll seam.
    9. ACT-1036 and S124-Q8 (row D12): one change-set, because both edit
       the gate. The definition-origin span lands first in it, with its
       unit test at the attribution seam; then the located refusals, the
       single producer and `BatchError`, and the renderer last.
  - **Found while reading, routed elsewhere.**
    - ACT-1039 is not int's. Trace discovery skips a slot whose GOT word is
      0 at codegen (`trace_codegen.rs`, `discover_traced_fns_from_tables`).
      `--run` compiles the entry as one batch and fills its slots at
      publication, after codegen; the REPL published `fib` in an earlier
      turn, and `--link` compiles after publication. The mode divergence
      follows from discovery reading run-time slot contents at compile time.
      Int's batching is the prepared turn every mode shares and should not
      change to serve it. `qa`'s refuter (`CRANELISP_GOT_TRACE`) confirms or
      refutes this before `design`(backend) places the fix.

- **S123 (designed 2026-11-15, Phase 3).** Designed to the
  user's Phase 3 rulings (`sprints/archive/sprint-123.md`) and arch's
  [fault and environment contract](../arch/bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics) (bounded contexts §4b invariants 13 and 18, and §6).
  Each item's design, and its build status, lives in the section named here.
  - *Agent on by default:* [agent §6.3–§6.4](agent.md#63-provider-selection).
    The default feature set gains `agent`, the provider fallback is removed,
    and the banner reports the activation answer.
  - *Environment files and baked switches:* [environment](environment.md).
    The supply is built (W3); environment §2.4–§2.5 record the readings
    taken on `dev`'s open points.
  - *Faults end the process (host side):*
    [io-integration §1.2](io-integration.md#12-a-fault-ends-the-process-the-host-side),
    [observability §7.1](observability.md#71-process-exit-and-panic-wiring)
    and [test runner §6.5](test-runner.md#65-the-test-child). This deletes
    ACT-1041's host locus. S126 row PN-1 removed the language panic itself,
    so a fault in a macro clause or a platform dispatch is what ends the
    process.
  - *Broken symbols:* [session transaction §5.2](session-transaction.md#52-no-symbol-is-left-broken).
    The redefinition guard is the compile-time refusal. The superseded
    residue was deleted in W4, and P13 is built in the W4 tree.
  - *ACT-1047, ACT-1048 and ACT-1020:* [REPL lifecycle §1.2](repl-lifecycle.md#12-poll-and-reload)
    (Absent is a recorded state; A deleted backing file needs nothing) and
    [§6](repl-lifecycle.md#6-project-root-resolution).
  - *Entry settled at publication (W1):* [§6.1.2](#612-the-entry-is-settled-before-the-eval-thread-owns-it).
  - *Failed-dependency refusal prefix (W1):* [§6.11](#611-module-cycles-at-publication),
    Diagnostic.
  - *ACT-1035:* [session transaction §2.5](session-transaction.md#25-trait-implementation-redefinition);
    built in W4.
  - **Deltas at the user gate.** `arch` settled them as rows of the S123
    API packet, retired at the S124 close and in Git at `d4e930a7`; the
    user approved each on 2026-11-15 or 2026-11-16:
    1. Packet row P8, consumed as stated: `src/exe.rs` calls
       `capture_runtime_switches` at `--link`, the startup stub imports
       `cranelisp_install_runtime_switches`, and `cranelisp-exe-bundle` adds
       its `pub use`. Int names no switch.
    2. Packet row P11, withdrawn by S126 row PN-1: intrinsics no longer
       publishes `PANIC_REPORT_PREFIX` or `PANIC_EXIT_STATUS`, and the test
       supervisor classifies an ending by exit status or signal and the final
       stderr line only ([test runner §6.5](test-runner.md#65-the-test-child)).
    3. Rows P1–P5 and P9 remove items the binary consumes today. Int deletes
       those consumers in the same change-sets: the REPL's trap arm and
       `runtime error:` display, `trampoline`'s slot read, the expander's
       slot read, the runner's per-test bracket, `compose_dispatch_error`, and
       the stub's error block and drain call.
    4. Packet row P12, root crate (no baseline): `CompilerSession::run_tests`
       is the child's engine. It writes one record per test and returns
       `Result<(), CranelispError>`. `session_v4::supervise_tests` returns
       the unchanged `TestRunReport`. Built; the signatures are the packet's,
       and [test runner §6.5](test-runner.md#65-the-test-child) adopts them
       ([§2](#2-public-surface), item 4).
    5. Packet row P13, after the residue deletion: remove
       `cranelisp_backend::compile_trap_stub`, `cranelisp_types::Life::Broken`
       with `SymbolTable::mark_broken`, `BrokenProvenance` and
       `BrokenTransition`, and the match arms on `Broken`. `arch` finds no
       cache-schema bump: a broken entry is never written
       ([session transaction §8.3](session-transaction.md#83-broken-modules-are-not-persisted)).
       Scheduling, with packet B3 at S123 close or in S124, is the user's.
       Both halves are built in the W4 tree, uncommitted:
       `compile_trap_stub` and `Life::Broken` are gone
       ([session transaction §5.2](session-transaction.md#52-no-symbol-is-left-broken)).
    6. `env_files` is binary-private (`mod env_files` in `main.rs`). As
       built, the root library also gains `pub mod agent_activation`
       ([agent §6.3](agent.md#63-provider-selection)): `pub mod agent`'s
       public `AgentLink` carries its `DormantReason`, and
       `AgentState::activation` returns its `AgentActivation`, so the module
       must be public. No packet row names it. The root crate has no baseline;
       whether the new item needs the user gate is `arch`'s ruling.
  - **Evidence conditions for `qa`**, proposed here and allocated in
    [the S123 evidence delta](../../tests/plan/s123-evidence-delta.md):
    - *Agent:* a plain `cargo build` REPL prints the banner line.
      `--no-agent` reports off. An unset provider is dormant and names the
      variable even with `ANTHROPIC_API_KEY` present, and transmits nothing.
      An unrecognised value is dormant and names that value. The agent-free
      build's banner says the agent is not built in, and that build keeps the
      `--agent` and `--yes` errors.
    - *Environment:* the §4 unit rows of [environment](environment.md).
      End to end: a project `.env` supplies a `CRANELISP_*` switch;
      precedence is process over `.env` over user file; `XDG_CONFIG_HOME`
      relocates the user file; a foreign key such as `PATH` is ignored;
      `CRANELISP_ENV_FILE` and `CRANELISP_USER_ENV_FILE` redirect and
      `CRANELISP_NO_ENV` disables both; a malformed line, on a foreign key
      too, and an unreadable file are located startup errors without a
      value. The suite's repository-level declaration must not depend on a
      developer's files.
    - *Baked switches:* a runtime switch set at `--link` takes effect in the
      executable without being in its environment; set only at run time, it
      has no effect; agent variables are absent from the executable's bytes.
    - *Faults, host side:* a fault ends the process with its one report, no
      `codegen error` and no `0..0`, in every mode, after the output already
      written. TTY history keeps the line that ended the REPL. Trace sinks
      flush on a fault exit. A platform dispatch fault ends the process with
      its message. The panic cells were retired with the panic category in
      S126.
    - *Test runner:* a test that ends its child is one failed test, by
      status or by signal, and the run continues in `--test` and
      `/run-tests`; a test after it still runs. A
      `/run-tests` whose test references `discover-tests` fails with the
      §16.6 diagnostic and runs no test. A REPL child writes no cache file.
      Negative leg: a passing run's report is unchanged from today's.
    - *Broken symbols:* a language-type change with only a template caller is
      refused, naming it. After the residue's deletion the §18 cells stay
      green, together with `qa`'s S122 generic-edit probe shape.
    - *ACT-1047:* FC-1 with its control, plus the load leg (`(k)` gives 9 and
      the file holds `k` and `h`).
    - *ACT-1048:* the Deleted backing file row of
      [REPL lifecycle §1.3.2](repl-lifecycle.md#132-module-evidence-dev),
      under the user's 2026-11-16 ruling: no detection, notice or consent.
    - *ACT-1020:* `cranelisp core.str` loads `core/str.cl` in `--run` and the
      REPL, and a REPL empty start with that target writes `core/str.cl`.
      Control: an undotted target.
    - *ACT-1035:* the REPL cell and both controls. The `begin … keep` and
      `begin` without `keep` pair from
      [session transaction §2.5](session-transaction.md#25-trait-implementation-redefinition)
      discriminates the mechanism.

- **`--test` and the shared test runner (S122, ACT-0988).** Implemented as
  [test runner](test-runner.md) describes, and QA judged it adequate
  ([runner adequacy](../../tests/plan/s122-evidence-delta.md#shared-test-runner--final-adequacy-2026-09-28)).
  Open: the user's Phase-5 acceptance.

- **Batch missing entry (S122 K1, ACT-1004).** Entry registration refuses a
  missing entry file for every batch mode
  ([§6.1.1](#611-a-missing-entry-source-file)). Implemented, reviewed and
  QA-adequate on 2026-09-30. Open: commit, the fresh final run (K4) and the
  user's Phase-5 acceptance.

- **Persistence corrections (S122, ACT-0998).**
  - Records are written only from published state
    ([session persistence §2.4.1](session-persistence.md#241-who-writes-a-record)),
    and a cache-installed module is recompiled before `/mod` makes it current
    ([§2.4.5](session-persistence.md#245-editing-a-cache-installed-module)).
    Both are implemented in the working tree. QA judged them adequate on
    2026-09-28, subject to the review repairs its delta names. Open: commit
    and the user's Phase-5 acceptance.
  - **Restart boundary.** A reload that would change a
    live type's structure fails with the restart remedy (REPL §14.8, §18.5).
    The design is the guard's type pass
    ([session transaction §2.6](session-transaction.md#26-type-re-establishment-repl-185-148)).
    A reload's outcome is the reloaded module's own state
    ([§1.3 Outcome](repl-lifecycle.md#13-failed-module-and-the-session-lock)). The imported-module
    case relies on the barrier fail-fast
    ([error cascade §4.1](step9-error-cascade.md#41-cascade-construction)).
    Each of these sections names its guards. There is no public API change.
    - The open design risks are the §1.3 Outcome coverage hypothesis and
      §4.1's order-dependent stranding face. Each is asserted with a named
      falsifier, and neither is measured.
  - **Session lock (Phase 6b, user rulings of 2026-10-01).** A module
    standing failed, after a save, at startup or in a `/mod` load, locks the
    session: every code turn is refused, no backing file is regenerated, the
    dependents of a failed module wait, and `/quit` and EOF exit 0 (REPL
    §14.5, §0.1). The §14.8 refusal is one cause of the one failed set
    ([REPL lifecycle §1.2, §1.3.1](repl-lifecycle.md#131-session-lock)). It
    replaces the per-module lock and the startup repair at the prompt, and
    repairs ACT-1044's parse-failure exit. Designed 2026-10-01; the source
    reservation is [S122 closure §8](s122-closure.md#8-session-lock-phase-6b).
    Delivery and acceptance status is in the
    [evidence delta](../../tests/plan/s122-evidence-delta.md) and the
    ACT-1010 and ACT-1044 filings.
  - **Whole-file rebuild (ACT-1007, ACT-1012, qualified dependents).** A
    reload rebuilds its module from a fresh table that keeps the module's GOT,
    so everything its saved source omits — definitions of every class,
    imports, macros, impls — leaves scope, introspection and the regenerated
    file
    ([session transaction §7.3](session-transaction.md#73-the-watcher-and-reload-path);
    [§6.10](#610-the-import-generation)). Dependents, including modules that
    reach it only through qualified references, rebuild after it in the same
    plan or lock
    ([REPL lifecycle §1.2](repl-lifecycle.md#12-poll-and-reload)).
    - The user approved the quiescent whole-file boundary on 2026-09-29.
      It adds no public API (+0/−0 on every guarded baseline), cache schema
      or ABI change.
    - Status: implemented with the retirements in session transaction
      §7.3.5, and QA judged it adequate on 2026-09-29
      ([rebuild adequacy](../../tests/plan/s122-evidence-delta.md#whole-file-rebuild-and-qualified-dependents--final-adequacy-2026-09-29)).
      Open: the user's Phase-5 acceptance. The earlier per-definition removal
      and candidate-withdrawal designs are withdrawn.
    - Guards: C2, RM-1 to RM-5, FL-3, FQR-1 and FQR-2 end to end, and the
      module rows in session transaction §7.3.4 and REPL lifecycle §1.2
      and §1.3.1.
- **Annotation-mirror tail** (re-verified in source 2026-09-30). No filing
  tracks it: FIXME 0708, its former tracker, is retired, so this entry is the
  record. Four lexical `src/` mirrors of the retired pre-fold annotation shape
  survive and each goes one way:
  `worker::leading_annotation_len` (a constant-`0` stub) deletes with its
  caller's `annotation_prefix` plumbing and its pin test;
  `save.rs::is_bare_colon` and `expander::is_annotation_symbol` are re-expressed
  as matches on `Sexp::Annotated`; `pretty.rs::is_type_annotation_list`, its
  `pp_type_annotation_list` helpers and the `starts_with(':')` symbol-role arms
  delete, because the printer's `Sexp::Annotated` arms already render the
  annotation. The printer deletion removes a wrong-accept, not dead code: a
  macro can mint a symbol spelled with a leading colon, which is not an
  annotation and must render with an ordinary role. Its arming evidence is a
  printer unit row that fails before the deletion — a hand-built
  `(:Int 42)`-shaped list with a colon-spelled head symbol takes no
  type-annotation span — plus colour-off identity and colour-on span rows.
- **Import-alias key mint: closed.** The private `alias_key` helper is gone, and
  `cranelisp_types::module_alias_key` is the only key source (§12.1 reject 4).
  Since S130 an alias is checked and written apart: `src/imports.rs`'s
  `check_import_alias` and `check_export_mount` build the key and answer the entry,
  and it is written only once every module of the form is loaded and checked
  ([S130 band §24](s130-src-defects.md#24-a-refused-import-of-several-modules-keeps-its-first-half-im2)).
- **Located platform-signature refusal.** A manifest signature whose checked
  type retains a free type variable is refused structurally:
  `SymbolTable::install_platform` requires a concrete type, and
  `platform::platform_install_error` reports that refusal as a load error
  naming the platform function and quoting its written signature
  ([total concreteness](../arch/total-concreteness.md) §3.5). It stays a
  diagnosed load error, never a panic. Unit rows:
  `src/platform/tests.rs::platform_sig_with_type_variable_is_refused_quoting_the_signature`
  and its concrete control.
- **Load-boundary lifecycle validation.** The cache decoder treats only an
  instance-key mismatch as stale ([restoration parity](#75-restoration-parity)). Whether other invalid decoded
  lifecycle states can restore is unmeasured. The falsifier is a decoded table
  with any other invalid lifecycle state that restores instead of regenerating.
  The user deferred hardening; `qa` holds it as an accepted residual
  (`tests/plan/s122-evidence-delta.md` §C-A). Any fix belongs to the
  types/backend owners.
- **Dependency-record validity (CD-1; source read 2026-09-25).** The
  [dependency record](#76-dependency-record-and-validity) is realised at
  `94486f24`: every writer records its closure through the one builder, and
  validity is driven by the recorded keys. The `cache_dep_*` and restored-chain
  cells in `tests/cache.rs` guard it. Open:
  - **Callee-module edges (review F1).** Built
    ([callee-module edges](#761-callee-module-edges)); both callable guards
    pass on the delivered source. QA judged the evidence adequate as a bounded
    correction ([F1 acceptance](../../tests/plan/s122-evidence-delta.md#f1-acceptance-and-qr-classification-2026-09-25)). CD-1 discharges §7.6's opening sentence for
    qualified callable references only. The FN-1 null-import fence is armed.
    Open: the user's Phase-5 acceptance.
  - **Qualified-reference kinds outside `callees`.** Int's half of
    [lookup dependencies](#762-lookup-dependencies) is committed at
    `56e4d2e1`, and its guards pass. Review found no blocking or required
    finding. QA judged the evidence adequate on 2026-09-26. Open: the user's
    Phase-5 acceptance.
  - **LD-9:** [empty-publication correction](#7621-empty-publication-correction)
    implemented and reviewed, uncommitted. Its regression and allocated unit
    evidence pass; R-1 is resolved. QA judged the evidence adequate, subject
    to that now-completed review repair.
  - **RR-1 (REPL cache-restore race).** The user prioritised it on
    2026-09-27.
    - Face (i): §7.1's *restore before load* and its claim are committed at
      `236aa44d`. QA's remeasure found zero face (i) sessions in 2000.
    - Face (ii), a REPL SIGSEGV at the first call, is attributed by a
      discriminating control: a REPL turn executes into a restored module
      whose load is outstanding. Its correction is §7.1's *load before
      execution*. The same `src` visit makes the claim a scheduler-minted
      value that ends on every path (*one load entry*), closing review R-1
      and R-2. Committed at `236aa44d`; review found no blocking finding.
      `test`'s stress found zero failures of any face in 2000 sessions, and QA
      judged the evidence adequate on 2026-09-27. Open: the `fixed=` sha
      stamps and the user's Phase-5 acceptance.
    - All of it is private to `src/`, with no public API, carrier, schema or
      ABI change.
    - Open residuals: §7.1's fresh-dependency residual and the five
      *load before execution* exclusions, including *Claim and
      re-registration* (review FA-1, QA intake).
  - **Unaccepted gaps 2–4 and 6** (version conflict, write-time stash,
    same-session disk edit, absent prelude). These need a disposition
    through `sprint`. Gap 5 (platform signatures) is closed (§7.6.6).
  - **Deferred-entry drop (review F2).** A deferred entry is retried before the
    flush, so a child that imports `super` is recorded once its parent
    settles. An entry still unsettled then is not written; an earlier entry
    for the module stays (§7.6.2 grades that case). No `tests/cache.rs`
    cell covers a `super`-importing child or a mutual-import pair; that is
    `qa`'s fence gap.
  - **Index `.meta` structural fields.** The index-written table has empty
    `imports`, `exports` and `submodules`, so a restore from it walks none of
    its dependencies. ACT-1083's correction removes the index write
    ([index-worker isolation §3.3](index-worker-isolation.md#33-the-cache-channel)),
    which retires this gap with it.
  - **Behaviour change and unmeasured points.** A changed recorded dependency
    is a miss. Restore-time closure hashing and the trait-home reverse
    dependency are unmeasured.
  - **`dev` cleanup (review F5, F6).** `introduce_module` is an uncalled
    cache-install path that skips validity. Two compiler-owned module lists
    are duplicated.
- **Bare import and export module names (IR-1; implemented 2026-09-27).**
  The private correction applies §8.11.2's declared-child rule through one
  resolver. The former RED cell now passes:
  `tests/spec_08_modules.rs::import_and_export_of_undeclared_file_backed_child_resolve_to_root_module`.
  [§6.9](#69-bare-module-names-in-import-and-export) is the correction. It is
  built, independently reviewed and QA-adequate, with no public API, carrier,
  schema or ABI change. The residuals in §6.9 retain their QA intake status.
- **Restore after platform failure (re-verified 2026-12-02).**
  `reresolve_cached_platforms` now runs after the claim and before
  `install_cached_table`, so a platform-load miss leaves no table and passes
  its claim to the fresh load
  ([cache-hit flow](#71-cache-hit-flow-inside-register_module)). No test
  exercises this branch. The falsifier: a cached module whose recorded DLL is
  absent at restore. The fresh build must report the load error, and no
  importer may install from the module before it publishes. Attribution
  belongs to `qa`.

---

## 17. Sketch consultation

**Skipped.** The sketch was single-threaded and had no scheduler, no workers, no SharedState, no per-batch JIT, no observer contracts, no introspection store — none of int's load-bearing structures have a sketch antecedent. Decisions 31, 38, 39, 40, 41, 42 are all post-S58 reframings or pre-implementation commitments. Sketch consultation would have produced synthetic comparison content without value.
