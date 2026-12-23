// cranelisp library: pipeline, REPL, and shared functionality.
//
// Only the modules that `src/main.rs` imports via `use cranelisp::...` need to
// be `pub mod`. Everything else is narrowed to `pub(crate) mod` — internal to
// the library crate, used by sibling modules but not part of the binary-facing
// surface. The int bounded context (a binary, no `public-api.txt` boundary) is
// described in `design/arch/bounded-contexts.md` §6 + the `design/int/` design
// docs + per-item source rustdoc.
//
// External consumers (binary + legacy tests via `cranelisp::...`):
// - `observability`   — `src/main.rs:12` (panic-hook install, flush)
// - `session_v4`      — `src/main.rs` (`CommandResult`, `CompilerSession`, `RunMode`,
//                       `SessionSettings`; `--test` reads a `TestRunReport` from
//                       `supervise_tests`, and the test child runs
//                       `CompilerSession::run_tests`)
// - `got_trace`       — `src/main.rs:14`
// - `io_trace`        — `src/main.rs:14`
// - `style`           — `src/main.rs:66` (`init_color`)
pub mod got_trace;
pub mod io_trace;
pub mod observability;
pub mod session_v4;
pub mod style;
pub(crate) mod styled;
// trace_recompile — the owed trace recompiles of defect 1087.
pub(crate) mod trace_recompile;
// trace_ring — the exit-safe per-thread ring the three trace sinks share.
pub(crate) mod trace_ring;

// cluster — the cluster-atomic typecheck orchestration hot path (src/AGENTS.md
// §Cluster-atomic orchestration). `process_cluster` is the SOLE crate-crossing
// where `ResolutionGap` values become scheduler calls. The `ProcessedCluster`
// it returns is committed by the prepared publication. Live on every
// eval/`--run`/`--link` turn.
pub mod cluster;

// WorkerPool — entry point for the worker thread pool owned by
// `CompilerSession` (bounded-contexts.md §6).
pub mod worker_pool;

// ObjectCache — entry point for the on-disk `.o` + sidecar cache owned by
// `SharedState` (bounded-contexts.md §6).
pub mod cache;

// Internal — accessed only via `crate::*` paths inside the library.
pub(crate) mod bind_chain_analysis;
// bootstrap — synthetic-module mount (FIXME 0242). int reconstructs the
// special-forms / intrinsic-type / macros / Option / IO / Trace / TestResult
// seeding that the deleted `cranelisp_typecheck::register_builtins` body
// performed, building entries directly via `ModuleEntry::def` + plain struct
// literals. See `design/arch/fixmes/0242-*`.
pub(crate) mod bootstrap;
// imports — int-side import/export installer (int plan §1.4). Writes per-symbol
// `ModuleEntry::Import` bindings + module-path aliases; replaces typecheck's
// struck `register_imports`/`register_exports`. See `design/arch/fixmes/0242-*`
// §S76-addendum (2) + bounded-contexts.md §2 invariants 2+8.
pub(crate) mod callee_edges;
pub(crate) mod code;
// code_facts — the compiled pieces an introspection record holds: one writer
// for both install paths and one read (design/int/int.md §4.3.1–§4.3.2).
pub(crate) mod code_facts;
pub(crate) mod display;
pub(crate) mod exe;
pub(crate) mod expander;
pub(crate) mod imports;
pub(crate) mod inline_mod;
pub(crate) mod link;
pub(crate) mod marshal;
// session_setup — session-construction helpers independent of `CompilerSession`
// (CacheState, ProjectConfig, lib/platform-dir assembly, prelude resolution,
// bind-chain analysis application). Formerly named
// `session.rs`; the v3 `CompilerSession`/`Session` god-type it once held was
// deleted in a prior sprint (FIXME 0109 Wave A — verified no v3 type remains;
// renamed to shed the misleading "v3 lingering" connotation).
pub(crate) mod pipeline;
pub use pipeline::project_root_candidate;
pub(crate) mod platform;
// result_owner — the ONE program-result owner (arch ruling 9,
// `design/int/result-owner.md`). `pub` because `OwnedProgramResult` rides the
// binary-facing `EvalResult::Val` / `CompilerSession::trampoline` surfaces that
// `src/main.rs` consumes; the int bounded context has no `public-api.txt`
// boundary, so this widens nothing outside the binary. That justification is
// per-ITEM, not per-module: `OwnedProgramResult` (+ its observation/release
// methods) is the whole `pub` surface — every other item in the module is
// `pub(crate)`, `GlueTarget` included (FIXME 0899).
pub(crate) mod pretty;
pub(crate) mod readiness;
pub mod result_owner;
pub(crate) mod session_setup;
pub(crate) mod source_file;
pub(crate) mod source_text;
// process_form — the cluster / per-form gap-orchestration family extracted
// from worker.rs (FIXME 0109 Wave C). `process_cluster_once` +
// the form walk (`form_walk`) + their family-private helpers. The permanent home
// named in `design/int/int.md` §3.3 Wave-D target map.
pub(crate) mod process_form;
// redefine — the redefinition guard, the commit gate's slot classification,
// the retention pool and the `/refs` reverse index
// (`design/int/session-transaction.md`).
pub(crate) mod redefine;
// eval — REPL eval form-chain extracted from session_v4.rs (FIXME 0109 Wave D).
// `eval` + `process_form_cluster`/`process_single_form` (eval-thread dep-retry
// loop) + `codegen_and_execute` + `check_bare_symbol_introspection` +
// `register_dep_for_eval`. The §3.3 Wave-D target home.
pub(crate) mod eval;
// repl — slash-command dispatch, prompt/banner formatting, line-editor entry
// points, introspection-display helpers; extracted from session_v4.rs
// (FIXME 0109 Wave D). The §3.3 Wave-D target home.
pub(crate) mod repl;
pub(crate) mod save;
pub(crate) mod sched_dump;
pub(crate) mod scheduler;
// syntax — the `/syntax` topic-indexed core-language cheat-sheet (design/int/
// agent.md §22, repl/spec.md §17.17). UNCONDITIONAL (default build) — the
// command is not feature-gated; only the agent *pull* of it rides the `agent`
// feature. A pure delimiter parser over the embedded `syntax/cheatsheet.txt`.
pub(crate) mod syntax;
// The template-reference census (`design/int/expansion-qualification-scope.md`
// §5.8): measurement only, on when `CRANELISP_TEMPLATE_CENSUS` names a file.
pub(crate) mod template_census;
pub(crate) mod thread_util;
// trace — DELETED S76 (FIXME 0256, trace ruling 2026-06-04). The 12
// `cranelisp_trace_*` bodies + the descriptor-driven formatter now live in
// `cranelisp_intrinsics::trace` and are published via `intrinsics_table()`;
// `Jit::new(symbol_tables)` registers them. int hosts no `(trace ...)` runtime.
pub(crate) mod watch;
pub(crate) mod worker;

// The agent's activation answer and its banner line, in every build: an
// agent-free build answers "not built in" (design/int/agent.md §6.3).
#[cfg_attr(
    not(feature = "agent"),
    allow(dead_code, reason = "an agent-free build constructs only `NotBuiltIn`")
)]
pub(crate) mod agent_activation;

// agent — the embedded LLM advisor, entirely `#[cfg(feature = "agent")]`:
// feature-off ⇒ this module does not exist; that is the agent-free build
// (design/int/agent.md §1, §3.1; src/AGENTS.md §"Embedded agent"). Holds the dispatch classifier
// (`classify_for_agent`) + the live `agent_turn` model↔tool loop (provider
// selection, harvester, primer, pull-as-visible-commands). The `rig-core`
// optional dep rides this feature.
#[cfg(feature = "agent")]
pub mod agent;
