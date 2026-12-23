// cranelisp main: pipeline-v4.md §2.2 structure.
//
// Four modes: Run (--run), Test (--test), Link (--link), Repl (default).
// One CompilerSession, one code path. Workers are persistent.
//
// Embedded agent (REPL-only). The `agent` Cargo feature is in the default set;
// `--no-default-features` builds the supported agent-free binary. A REPL
// session enables the agent unless `--no-agent`, and it activates only with an
// explicit `CRANELISP_AGENT_PROVIDER` whose configuration is complete
// (`repl/spec/17-embedded-agent.md` §17.4, §17.10). Configuration comes from the
// environment after the environment-file supply, never `Cranelisp.toml`. On an
// agent-free build `--agent` and `--yes`/`-y` are usage errors and `--no-agent`
// is accepted (`repl/spec/00-cli-invocation.md` §0.6).

// Sprint 99 Wave 0.2 — thread-caching global allocator (parallelism-perf
// measurement pre-wave). Feature-gated + OFF by default: with the feature
// absent this entire item does not exist, NO allocator static is emitted, and
// the default system allocator is used — byte-identical to a build without this
// change (arch ruling 4 + R2, `sprints/SPRINT.md` Wave 0). `#[global_allocator]`
// MUST bind at the binary root, which is this crate (`[[bin]] cranelisp`,
// path = "src/main.rs"); the `--run` JIT path the Wave-0.3 harness measures
// executes entirely in-process here. (`cranelisp-exe-bundle` is a `staticlib`
// library crate, not a binary root, so it is intentionally NOT touched.)
//
// The harness builds this variant with:
//     cargo build --release --features thread-caching-alloc
// or runs it directly with:
//     cargo run --release --features thread-caching-alloc -- --run <fixture>
#[cfg(feature = "thread-caching-alloc")]
#[global_allocator]
static GLOBAL_ALLOC: mimalloc::MiMalloc = mimalloc::MiMalloc;

use std::path::{Path, PathBuf};
use std::process;
use std::time::Instant;

use cranelisp_types::{CodegenBehaviour, CranelispError, ModuleFullPath};

use cranelisp::observability;
use cranelisp::session_v4::{BatchError, CommandResult, CompilerSession, RunMode, SessionSettings};
use cranelisp::{got_trace, io_trace, project_root_candidate};

// Sprint 106 (FIXMEs 0544 + 0551): the REPL input abstraction — TTY (rustyline
// line editor + per-project history) vs non-TTY (raw fd-0 line reads, byte-
// identical output). See `src/repl_input.rs`.
mod repl_input;
// The startup environment-file supply (`design/int/environment.md` §2).
mod env_files;
use repl_input::{ReadOutcome, ReplInput};

// ---------------------------------------------------------------------------
// Action enum (pipeline-v4.md §2.1)
// ---------------------------------------------------------------------------

#[cfg_attr(test, derive(Debug, PartialEq))]
enum Action {
    Run,
    /// `--test` (`repl/spec/00-cli-invocation.md` §0.2.2): supervise a test
    /// child of this binary and report. This process compiles nothing
    /// (`design/int/test-runner.md` §6.5).
    TestSupervisor,
    /// `--test` with the internal child arguments: compile as `--run` does,
    /// then run the tests and stream their records for the supervisor.
    TestChild(TestChildSpec),
    Link,
    Repl,
}

/// The test child's internal arguments (`design/int/test-runner.md` §6.5).
/// Their spellings are not part of the public CLI
/// (`repl/spec/00-cli-invocation.md` §0.2.2, Internal child arguments); the
/// supervisor in `cranelisp::session_v4::test_runner` writes the same three.
#[cfg_attr(test, derive(Debug, PartialEq))]
struct TestChildSpec {
    records: PathBuf,
    /// The REPL's module selection; `None` walks the entry chain.
    modules: Option<Vec<cranelisp_types::ModuleFullPath>>,
    resume_after: Option<cranelisp_types::FQSymbol>,
}

const CHILD_RECORDS_FLAG: &str = "--test-child-records";
const CHILD_MODULE_FLAG: &str = "--test-child-module";
const CHILD_RESUME_FLAG: &str = "--test-child-resume";

impl Action {
    fn codegen_behaviour(&self) -> CodegenBehaviour {
        match self {
            Action::Link => CodegenBehaviour::ObjectOnly,
            Action::Run | Action::TestSupervisor | Action::TestChild(_) | Action::Repl => {
                CodegenBehaviour::InMemoryAndObject
            }
        }
    }

    /// A REPL's test child compiles in memory only: the REPL's own workers
    /// write the same cache entries (`design/int/test-runner.md` §6.5).
    fn forces_no_cache(&self) -> bool {
        matches!(
            self,
            Action::TestChild(TestChildSpec {
                modules: Some(_),
                ..
            })
        )
    }

    /// The session's run-mode (D1 ruling §4). This is the ONLY legitimate place
    /// `Action` becomes `RunMode`; it is threaded onto `SharedState` as the
    /// explicit REPL-vs-batch signal (introspection gating + layout-hash gate),
    /// replacing the former `introspection.is_some()` proxy. `--test` compiles
    /// exactly as `--run` does (Principle 11).
    fn run_mode(&self) -> RunMode {
        match self {
            Action::Run | Action::TestSupervisor | Action::TestChild(_) => RunMode::Run,
            Action::Link => RunMode::Link,
            Action::Repl => RunMode::Repl,
        }
    }
}

/// The fully-resolved launch configuration produced by [`parse_args`] and
/// consumed by [`run`] — the CLI surface reduced to one value (Principle 6 param
/// budget; replaces the former 8-element tuple threaded between them).
struct LaunchSpec {
    action: Action,
    project_root: PathBuf,
    entry_module: String,
    settings: SessionSettings,
    agent_enabled: bool,
    auto_accept: bool,
    is_rule3: bool,
    output_override: Option<PathBuf>,
    /// The command line without the program name and `--test`: the test
    /// supervisor starts its child with these.
    test_client_args: Vec<std::ffi::OsString>,
}

/// The raw flags recognised by the argument parse loop, before resolution into a
/// [`LaunchSpec`]. Grouped so the flag loop is a helper under the param budget.
#[derive(Default)]
#[cfg_attr(test, derive(Debug, PartialEq))]
struct ParsedFlags {
    no_color: bool,
    no_cache: bool,
    priority_workers: Option<usize>,
    nice_workers: Option<usize>,
    action_run: bool,
    action_test: bool,
    action_link: bool,
    output_override: Option<PathBuf>,
    agent_off: bool,
    yes: bool,
    target: Option<String>,
    child_records: Option<PathBuf>,
    child_modules: Vec<String>,
    child_resume: Option<String>,
}

// The usage line. The agent-related advertisement is cfg-split so usage never
// names a flag that immediately errors (MINOR-#3 consistency): an agent-capable
// build advertises `--agent`/`--yes` (accepted); a feature-off build advertises
// ONLY `--no-agent` (the sole still-valid agent flag — `--agent`/`--yes`
// hard-error there, FIXME 0539).
#[cfg(feature = "agent")]
const USAGE: &str = "usage: cranelisp [target] [--run | --test | --link] [-o <path>] [--no-color] \
                     [--no-cache] [--priority-workers N] [--nice-workers N] \
                     [--agent | --no-agent] [--yes]";
#[cfg(not(feature = "agent"))]
const USAGE: &str = "usage: cranelisp [target] [--run | --test | --link] [-o <path>] [--no-color] \
                     [--no-cache] [--priority-workers N] [--nice-workers N] \
                     [--no-agent]";

// ---------------------------------------------------------------------------
// Main (pipeline-v4.md §2.2)
// ---------------------------------------------------------------------------

fn main() {
    // The trap handler is in place before any thread or language frame, so a
    // stack exhaustion on any thread reports one line (interfaces row SD-1).
    cranelisp_intrinsics::panic::install_trap_handlers();
    // Argument parsing is pure; the environment supply follows it and precedes
    // every environment read and every thread, because `set_var` is sound
    // only then (`design/int/environment.md` §2.1).
    let spec = parse_args();
    if let Err(e) = env_files::supply(&spec.project_root) {
        eprintln!("error: {e}");
        process::exit(1);
    }

    // Observability (`design/int/observability.md` §7.1): the guards flush on
    // `main()` return, the panic hooks on a Rust unwind, and the exit hook on
    // every `exit`, including the runtime terminator's, which ends the process
    // on a fault.
    register_trace_exit_hook();
    io_trace::install_panic_hook();
    got_trace::install_panic_hook();
    observability::install_panic_hook();
    // Wire the typecheck-crate `SymbolTableEnsure` trace hook through
    // to this crate's scheduler-trace sink. Cross-crate install: the
    // typecheck crate cannot depend on this binary, so the forwarding
    // function pointer is installed here. See
    // `design/int/heisenbug-race-closure.md §3d''` (Sprint 61 Wave 3,
    // H6 race-closure fix).
    observability::install_symbol_table_ensure_hook_to_scheduler_trace();
    // Register observability observers per FIXMEs 0099 + 0103 (Decision 40).
    // No-op when their respective env vars are unset; the producer-side
    // emit hot path is a relaxed-load null check.
    io_trace::install_if_enabled();
    got_trace::install_if_enabled();
    // S101: arm the intrinsics `[RC_STATS]` at-exit printer when the env var
    // is set. The printer registers lazily on the FIRST tallied RC/alloc op
    // (`cranelisp-intrinsics/src/rc.rs::ensure_stats_atexit`), so a session
    // whose heap traffic is all static literals would exit silently and a
    // stats-reading harness (e.g. the L-R1(f) bounded-leak fence) could not
    // distinguish "no ops" from "died before exit". Poking the exported
    // tally hook once guarantees the line is emitted whenever the env var is
    // on; the single +1 on `rc_inc` is uniform across sessions and the
    // alloc/dealloc fields the fences read are untouched.
    if std::env::var_os("CRANELISP_RC_STATS").is_some() {
        unsafe extern "C" {
            #[link_name = "runtime/rc_stat_inc"]
            fn cranelisp_arm_rc_stats() -> i64;
        }
        // SAFETY: `runtime/rc_stat_inc` is a zero-arg statically-linked
        // export from cranelisp-intrinsics; calling it only bumps an atomic
        // counter and registers the atexit printer.
        unsafe {
            cranelisp_arm_rc_stats();
        }
    }
    let _io_flush = io_trace::IoTraceFlushGuard::new();
    let _got_flush = got_trace::GotTraceFlushGuard::new();
    let _sched_flush = observability::SchedulerTraceFlushGuard::new();

    cranelisp::style::init_color(spec.settings.no_color);

    // Captured before `run` consumes `spec` — the error path names the entry file.
    let entry_file = entry_file(&spec.project_root, &spec.entry_module);

    if let Err(e) = run(spec) {
        eprintln!("{}", format_batch_error(&e, &entry_file));
        process::exit(1);
    }
}

/// The entry module's file under the project root, by the resolver's module
/// mapping: the error formatter's fallback location.
fn entry_file(project_root: &Path, entry_module: &str) -> PathBuf {
    project_root_candidate(&ModuleFullPath::from(entry_module), project_root)
}

/// The category the missing-`main` refusal renders under: the subject is the
/// entry module's contents. It restates `CranelispError::ModuleError`'s
/// display label (`design/int/io-integration.md` §1, Rendering).
const MISSING_MAIN_CATEGORY: &str = "module error";

/// Render a batch outcome's error once: a compiler error through
/// [`format_error`]; a missing `main` as the formatter's shape without a
/// position, naming the entry file (`repl/spec/05-error-presentation.md`
/// §5.5).
fn format_batch_error(error: &BatchError, entry_file: &Path) -> String {
    match error {
        BatchError::Compiler(error) => format_error(error, entry_file),
        BatchError::MissingMain { entry_file } => format!(
            "{}: error: {MISSING_MAIN_CATEGORY}: entry module has no 'main' function — batch mode requires (defn main [] ...)",
            display_file(entry_file)
        ),
    }
}

/// A file as the error formatter names it: the file name alone when it is in
/// the working directory, otherwise the path.
fn display_file(file: &Path) -> String {
    match (std::env::current_dir().ok(), file.file_name()) {
        (Some(cwd), Some(fname)) if file.parent() == Some(&cwd) => {
            fname.to_string_lossy().into_owned()
        }
        _ => file.to_string_lossy().into_owned(),
    }
}

/// Format a compiler error as `file:line:col: error: …`. The position is the
/// one the error carries (`design/int/s130-src-defects.md` §17.3); no file is
/// read. An error about no text stands at `1:1` of the file it names, or of
/// the entry file.
fn format_error(err: &CranelispError, entry_file: &Path) -> String {
    let loc = err.location();
    let file = loc.file().unwrap_or(entry_file);
    let (line, col) = match loc.line_col() {
        Some(range) => (range.start.line, range.start.col),
        None => {
            debug_assert!(
                loc.span == cranelisp_types::Span::SYNTHETIC,
                "an error reached the batch formatter with its position unfixed: {err}"
            );
            (1, 1)
        }
    };
    format!("{}:{line}:{col}: error: {err}", display_file(file))
}

/// Drain all observability traces to stderr. Safe to call when the traces
/// are disabled — each `flush_to_stderr` short-circuits on the filter.
fn flush_traces() {
    observability::flush_to_stderr();
    io_trace::flush_to_stderr();
    got_trace::flush_to_stderr();
}

extern "C" fn flush_traces_at_exit() {
    flush_traces();
}

/// Register the process-exit flush. It neither exits nor changes the status,
/// and a flush consumes both the rings and the published registries, so it
/// and the guards print each event once.
fn register_trace_exit_hook() {
    // SAFETY: `flush_traces_at_exit` is a plain `extern "C" fn()` that does
    // not unwind: the trace sinks read destroyed thread-locals as empty.
    unsafe {
        libc::atexit(flush_traces_at_exit);
    }
}

// ---------------------------------------------------------------------------
// run() — the single pipeline entry point (pipeline-v4.md §2.2)
// ---------------------------------------------------------------------------

/// One CompilerSession, one code path. Workers are persistent for the
/// session lifetime. Run/Link/REPL differ only in what happens after
/// compilation.
fn run(spec: LaunchSpec) -> Result<(), BatchError> {
    let LaunchSpec {
        action,
        project_root,
        entry_module,
        settings,
        agent_enabled,
        auto_accept,
        is_rule3,
        output_override,
        test_client_args,
    } = spec;
    if let Action::TestSupervisor = action {
        return Ok(run_test_supervisor(&test_client_args)?);
    }
    let project_root: &Path = &project_root;
    let entry_module_name: &str = &entry_module;
    let output_override = output_override.as_deref();

    // `agent_enabled` / `auto_accept` reach `s.enable_agent` only in an agent
    // build.
    #[cfg(not(feature = "agent"))]
    let _ = (agent_enabled, auto_accept);

    // §2.2: CompilerSession::new(settings, project_root, entry_module_name).
    // Workers are spawned and parked on condvars immediately. S78 §1: the
    // entry module name (the CLI target, or `"user"` default) seeds the REPL
    // cursor / check-state / test-runner "home" — the entry module is ordinary,
    // `"user"` is only its default name.
    let mut s = CompilerSession::new(settings, project_root.to_path_buf(), entry_module_name)?;

    // §3.1: Register the entry module. Front-end work (resolve, parse,
    // extract declarations) then enqueue for typechecking. Workers wake
    // and do expand+typecheck+codegen.
    //
    // S102 CS-0489 (repl/spec/15-session-persistence.md §15.2.3): the startup outcome is CAUGHT, not
    // `?`-propagated — REPL mode degrades a broken backing file to a
    // form-by-form entry load and still reaches a prompt (the repair path);
    // `--run`/`--link` keep the exit-1 contract (the `startup?` re-raise in
    // their arms below).
    let startup = s.register_module(entry_module_name);

    match action {
        // §7: Run mode (spec §12.6).
        // main : IO _ is enforced upstream (a non-IO main is rejected before
        // this point), so what reaches here is always an IO result. The exit
        // code is the inner Int value when main is `IO Int`; any other inner
        // IO result yields exit code 0.
        Action::Run => {
            startup?;
            s.wait_inmem_complete().map_err(CranelispError::from)?;
            // `design/int/result-owner.md` §4.3 — the binding order is
            // **observe → release → object-wait/shutdown → trace flush →
            // exit**. `trampoline` hands back the ONE program-result owner;
            // the exit-code conversion is the observation, and the
            // type-directed release happens while the word is still live and
            // BEFORE any teardown.
            let result = s.trampoline(entry_module_name)?;
            let exit_code = result.exit_code();
            result.release();
            s.wait_object_complete().map_err(CranelispError::from)?;
            s.shutdown();
            process::exit(exit_code);
        }
        Action::TestSupervisor => {
            unreachable!("invariant: the test supervisor returned before the session was built")
        }
        // §6.5: the test child compiles as `--run` does, then runs the tests
        // and records each for its supervisor. It writes no report.
        Action::TestChild(child) => {
            startup?;
            s.wait_inmem_complete().map_err(CranelispError::from)?;
            s.run_tests(
                &child.records,
                child.modules.as_deref(),
                child.resume_after.as_ref(),
            )?;
            if child.modules.is_none() {
                s.wait_object_complete().map_err(CranelispError::from)?;
            }
        }
        // §8: Link mode.
        Action::Link => {
            startup?;
            s.wait_object_complete().map_err(CranelispError::from)?;
            s.link_by_name(entry_module_name, output_override)?;
        }
        // §6: REPL mode.
        Action::Repl => {
            run_repl(
                &mut s,
                project_root,
                entry_module_name,
                agent_enabled,
                auto_accept,
                is_rule3,
                startup,
            );
        }
    }

    s.shutdown();
    Ok(())
}

/// `--test` (§0.2.2): supervise the test child, then write the warnings to
/// stderr, the report to stdout and exit with the report's code. This process
/// builds no session and compiles nothing (`design/int/test-runner.md` §7.1).
fn run_test_supervisor(client_args: &[std::ffi::OsString]) -> Result<(), CranelispError> {
    use std::io::Write;
    let report = cranelisp::session_v4::supervise_tests(client_args, None)?;
    for warning in report.warnings() {
        eprintln!("warning: {}", warning.message);
    }
    let mut stdout = std::io::stdout().lock();
    let _ = writeln!(stdout, "{}", report.text());
    // `process::exit` skips destructors, so flush explicitly.
    let _ = stdout.flush();
    drop(stdout);
    process::exit(report.exit_code());
}

/// The REPL arm of [`run`] (§6): startup recovery, prologue, the read-eval loop,
/// and the EOF/persist epilogue. The final `s.shutdown()` is the caller's.
///
/// It returns nothing: `/quit` and end of input exit with status 0 and reprint
/// nothing, locked or not (`repl/spec/00-cli-invocation.md` §0.1;
/// `design/int/repl-lifecycle.md` §1.3.1, Exit), so no session-end outcome may
/// reach `main`'s error path.
fn run_repl(
    s: &mut CompilerSession,
    project_root: &Path,
    entry_module_name: &str,
    agent_enabled: bool,
    auto_accept: bool,
    is_rule3: bool,
    startup: Result<(), CranelispError>,
) {
    use std::io::{self, Write};

    let stdout = io::stdout();
    let mut stdout = stdout.lock();

    repl_prologue(
        s,
        entry_module_name,
        is_rule3,
        agent_enabled,
        auto_accept,
        startup,
        &mut stdout,
    );

    // Sprint 106 (FIXMEs 0544 + 0551): the single input abstraction. On an
    // interactive TTY it is a rustyline editor (history + inline editing,
    // per-project `.cranelisp_history`); on piped/redirected stdin it reads
    // fd 0 line-by-line WITHOUT read-ahead (byte-identical output). The
    // same abstraction backs the agent consent-line read (§15.2), so there
    // is never a second reader desyncing line discipline against it.
    let mut input = ReplInput::new(project_root, &mut stdout);

    let buffer = repl_read_eval_loop(s, &mut input, &mut stdout);

    // EOF reached. If a form was still being accumulated (unbalanced
    // parens awaiting a continuation line that never came), it is an
    // incomplete submission — report the parser's diagnostic rather
    // than silently discarding it. A complete form at the prompt is
    // submitted/executed, so an incomplete form at EOF MUST error
    // (repl/spec.md §5.1 + spec/05-definitions.md §5.13.2; user ruling
    // 2026-06-09; FIXME 0142). Slash commands and whitespace/comment-
    // only buffers are not incomplete forms. While the session is locked
    // the pending form is dropped unevaluated and unreported (§14.5).
    // The flush is a turn too: a save made while idle is reloaded first, and
    // a failure it reports locks the session before the form is admitted.
    poll_watcher(s, &mut stdout);
    let pending = buffer.trim();
    if !pending.is_empty()
        && !pending.starts_with('/')
        && !s.parens_balanced(&buffer)
        && !s.is_locked()
    {
        match s.eval(&buffer) {
            Err(e) => {
                let _ = writeln!(stdout, "{}", cranelisp::style::error_line(&e.to_string()));
            }
            // The parser should reject an unbalanced form; if it
            // somehow parses, surface any result for symmetry with the
            // in-loop path.
            Ok(Some(mut result)) => {
                let text = s.format_turn_answer(&result);
                // The turn's display is complete — release the owning result
                // exactly once (`design/int/result-owner.md` §4.2).
                result.release_program_result();
                s.pretty_print(&text, &mut stdout);
            }
            Ok(None) => {}
        }
        show_save_error(s, &mut stdout);
    }

    s.settle_turn_files();
    show_save_error(s, &mut stdout);

    let _ = writeln!(stdout);
    // S101 R18: pin the final `.o`/`.meta` persist to the session's
    // FINAL table state (expression turns mutate the table without a
    // per-turn persist trigger), then drain it deterministically. The wait
    // returns at the first `Failed` module, whose error was reported when it
    // failed; the object writes still pending are abandoned and the next
    // session compiles those modules from source.
    s.flush_final_persist();
    let _ = s.wait_object_complete();
}

/// After a turn's answer, show the save it lost
/// (`repl/spec/15-session-persistence.md` §15.1).
fn show_save_error(s: &mut CompilerSession, stdout: &mut std::io::StdoutLock<'_>) {
    use std::io::Write;
    if let Some(error) = s.take_save_error() {
        let _ = writeln!(stdout, "{}", cranelisp::style::error_line(&error));
    }
}

/// The REPL read-eval loop: prompt, read a line (accumulating unbalanced forms),
/// route agent input (agent build), dispatch slash commands / eval, and poll the
/// watcher. Breaks on EOF or `/quit`; returns the leftover input buffer (a
/// possibly-incomplete pending form) for the caller's EOF handling.
fn repl_read_eval_loop(
    s: &mut CompilerSession,
    input: &mut ReplInput,
    stdout: &mut std::io::StdoutLock<'_>,
) -> String {
    let mut buffer = String::new();
    let mut compile_ms: u64 = 0;
    let mut eval_ms: u64 = 0;

    loop {
        // The state the startup or the last line left, whichever path took it.
        #[cfg(debug_assertions)]
        {
            let untracked = s.untracked_tables();
            assert!(
                untracked.is_empty(),
                "internal error: the session holds a table for a module that nothing \
                 loads: {untracked:?}"
            );
        }

        poll_search_index_notice(s, input, stdout);

        // Fresh-form prompt when the buffer is empty, continuation prompt
        // while an unbalanced form is being accumulated. On the non-TTY
        // branch `read_line` writes this to stdout verbatim (byte-identical
        // to the pre-S106 `write_prompt`); on the TTY branch the editor
        // owns the prompt via `readline`.
        let prompt = if buffer.is_empty() {
            s.prompt_string(compile_ms, eval_ms)
        } else {
            s.continuation_prompt_string(compile_ms, eval_ms)
        };
        let line = match input.read_line(&prompt, stdout) {
            ReadOutcome::Line(l) => l,
            // Genuine EOF (Ctrl-D / closed stdin). FIXME 0551 (B): a
            // transient `WouldBlock`/`EINTR` is retried inside `read_line`,
            // NOT surfaced here as EOF — only a true terminal breaks.
            ReadOutcome::Eof => break,
        };

        buffer.push_str(&line);

        // Slash commands are complete on a single line regardless of
        // paren balance — their arguments may contain unbalanced parens
        // (e.g., `/sh echo '(broken' > file.cl`).
        if !buffer.trim_start().starts_with('/') && !s.parens_balanced(&buffer) {
            buffer.push('\n');
            // Loop back: the top prints the continuation prompt.
            continue;
        }

        let input_str = buffer.trim().to_string();
        buffer.clear();

        // A save made while the REPL sat idle at the prompt is reloaded before
        // anything dispatches the turn, so the turn observes it and a
        // definition cannot regenerate over it (`design/int/repl-lifecycle.md`
        // §1.2, Poll points).
        poll_watcher(s, stdout);

        // §5.3 dispatch classifier + §15.2 `/ask` interception (agent build
        // only; `try_agent_dispatch` diverts + returns `true` when the input
        // routes to the agent). Feature-off this call is absent and the
        // `process_commands` path below is byte-identical.
        #[cfg(feature = "agent")]
        if try_agent_dispatch(s, &input_str, input, stdout) {
            // Loop back: the top prints the next prompt.
            continue;
        }

        match s.process_commands(&input_str, stdout) {
            CommandResult::Nothing => {}
            CommandResult::Quit => break,
            CommandResult::Final(text) => {
                s.pretty_print(&text, stdout);
            }
            CommandResult::Compile(src) => {
                handle_compile_result(s, &src, &input_str, stdout, &mut compile_ms, &mut eval_ms);
            }
        }

        // What is owed to a file is written after every turn, and its error
        // shown (`design/int/s130-src-defects.md` §32).
        s.settle_turn_files();
        show_save_error(s, stdout);

        // A save made during the turn is reported at the prompt boundary.
        poll_watcher(s, stdout);

        // Loop back: the top prints the next prompt.
    }

    buffer
}

/// One watcher poll point: watch newly loaded files, reload changed ones and
/// print each notification as REPL metadata (`repl/spec/10-terminal-styling.md`
/// §10.3 R6; `design/int/repl-lifecycle.md` §1.2, Poll points).
fn poll_watcher(s: &mut CompilerSession, stdout: &mut std::io::StdoutLock<'_>) {
    use std::io::Write;
    let notices = s.poll_watcher();
    // The write tried before a reload's plan is reported before it.
    show_save_error(s, stdout);
    for msg in notices {
        let _ = writeln!(stdout, "{}", cranelisp::style::repl_metadata_line(&msg));
    }
}

/// REPL startup prologue: wait for (or recover from) the entry-module load, transfer
/// eval-thread ownership, arm the watcher + importable index, wire the agent,
/// scaffold a rule-3 `Cranelisp.toml`, print the startup report and banner.
fn repl_prologue(
    s: &mut CompilerSession,
    entry_module_name: &str,
    is_rule3: bool,
    agent_enabled: bool,
    auto_accept: bool,
    startup: Result<(), CranelispError>,
    stdout: &mut std::io::StdoutLock<'_>,
) {
    use std::io::{IsTerminal, Write};

    #[cfg(not(feature = "agent"))]
    let _ = (agent_enabled, auto_accept);

    // Wait for the entry module (and the prelude) to be ready. §15.2.3: a
    // failed startup load still reaches the prompt. Recovery records what
    // failed, which locks the session (§14.5), and reports it below.
    let startup = match startup {
        Ok(()) => s.wait_inmem_complete().map_err(CranelispError::from),
        Err(e) => Err(e),
    };
    let recovery = match startup {
        Ok(()) => None,
        Err(error) => Some(s.recover_startup_failure(entry_module_name, &error)),
    };

    // S78 §3 / B1: startup typecheck is done — the eval thread now
    // becomes the entry module's SOLE orchestrator. Transfer ownership
    // so the scheduler never requeues the entry onto the pool for a
    // concurrent re-typecheck while the eval thread drives it.
    s.mark_entry_eval_owned();

    // Initialize file watcher now that modules are loaded.
    s.init_watcher();

    // S91 Pillar 3: arm the importable-symbol burn-down EAGERLY at REPL
    // start-up (R17 — eager-from-REPL-startup). REPL-only by
    // construction: this is the SOLE arming point, so `--run`/`--link`/
    // `--release` never enumerate the worklist (batch-mode-inert, R9).
    // The nice workers drain it BEHIND object codegen (index warm-up in
    // the slack); a `/search` issued before the burn-down completes
    // serves partial results + an "indexing N modules…" note.
    s.arm_importable_index();

    // Record the agent's activation answer (active, dormant or off) before
    // the banner reports it. REPL-only; an agent-free build has no agent.
    #[cfg(feature = "agent")]
    s.enable_agent(agent_enabled, auto_accept);

    // S91 FIXME 0410: scaffold a default `Cranelisp.toml` when the REPL
    // is pointed at a §0.5 rule-3 project-root directory lacking one.
    // REPL-only (this arm) + rule-3-only (the `is_rule3` gate) + never
    // overwrite + graceful on a read-only dir — all enforced by
    // `scaffold_project_config`. A new file emits the §0.5.7
    // `[created Cranelisp.toml]` notice; an existing file is a silent
    // no-op. The scaffold is resolution-neutral (every key commented).
    // A newly-created file (Ok(true)) emits the §0.5.7 notice; an
    // existing file (Ok(false)) or a graceful write failure is a
    // silent no-op — never fatal, the REPL launch proceeds regardless.
    if is_rule3 && matches!(s.scaffold_project_config(), Ok(true)) {
        let _ = writeln!(stdout, "[created Cranelisp.toml]");
    }

    // §15.2.3: the startup report — one notification per module standing
    // failed — prints before the banner, followed by a usable prompt.
    if let Some(report) = recovery.as_ref().and_then(|recovery| recovery.report()) {
        let _ = writeln!(stdout, "{report}");
    }

    // §15.2.2 startup restore notice (FIXME 0674): when startup restored a
    // NON-EMPTY backing file, emit `; resumed N definitions from <file>` before
    // the banner. SUPPRESSED for an absent/empty backing file — a fresh dir
    // reaches the prompt with no extra output. INTERACTIVE (TTY) ONLY: this is
    // startup chrome, and the §10.8 scripted/piped contract keeps non-TTY output
    // byte-identical (the same gate `poll_search_index_notice` uses) — a
    // non-TTY session's restore transcript must not diverge from its fresh-mode
    // sibling (the `output_equivalence` mode-parity harness). R6 metadata (dim).
    if std::io::stdin().is_terminal()
        && let Some(notice) = s.startup_restore_notice(
            &cranelisp_types::ModuleFullPath::from(entry_module_name),
            recovery.as_ref(),
        )
    {
        let _ = writeln!(stdout, "{}", cranelisp::style::repl_metadata_line(&notice));
    }

    s.print_banner(stdout);
}

/// S108 (spec §17.19.3): emit the one-shot `search index complete.` completion
/// notice at the clean prompt boundary — BEFORE the prompt is written, no
/// mid-line interleave, by the sole writer (this thread). It fires at most once,
/// and only after a "indexing N modules…" not-ready note was shown this session
/// (timing (b), USER-CONFIRMED). INTERACTIVE (TTY) ONLY (I-3): the
/// async-delivery constraint §17.19.3 (2) forbids perturbing the byte-identical
/// scripted/piped contract (§10.8) — a non-TTY session can latch `note_shown`
/// (the inline `indexing N…` note is synchronous `/search` output served on the
/// non-TTY branch too), so gating on `note_shown` alone is not enough; gate on
/// the TTY branch so the completion path is unreachable on non-TTY.
fn poll_search_index_notice(
    s: &mut CompilerSession,
    input: &mut ReplInput,
    stdout: &mut std::io::StdoutLock<'_>,
) {
    use std::io::Write;
    if input.is_interactive() && s.take_search_index_completion_notice() {
        // §10.3 R6 (ReplMetadata) — dim; FIXME 0561 resolves the
        // metadata role to dim (was italic). Plain under `--no-color`.
        let _ = writeln!(
            stdout,
            "{}",
            cranelisp::style::repl_metadata_line("; search index complete.")
        );
    }
}

/// §5.3 dispatch classifier + §15.2 `/ask` interception (agent build only).
/// Returns `true` when the input routed to the agent (the caller loops back);
/// `false` when it should flow through `process_commands`/`eval` unchanged.
///
/// §15.2 — `/ask` is intercepted here so the Build write gate has the consent
/// line-reader (the next input line). The reader is a `FnConsent` closure over
/// `&mut input` — the SAME abstraction the loop reads from (§10.8: no parallel
/// reader), alive only for the agent call, dropped before the next top-of-loop
/// read. §5.3/§7.4 dormant fall-through (arch ruling e3f7d57): the
/// `Classify::Agent` route DIVERTS only when the agent is ACTIVE (a provider is
/// reachable); dormant / `--agent` OFF ⇒ the input flows through
/// `process_commands`/`eval` exactly as the feature-OFF build does. The dormant
/// short-circuit inside `agent_turn` stays the guard for the explicit `/ask`
/// door ONLY (`ask_text` is unconditional).
#[cfg(feature = "agent")]
fn try_agent_dispatch(
    s: &mut CompilerSession,
    input_str: &str,
    input: &mut ReplInput,
    stdout: &mut std::io::StdoutLock<'_>,
) -> bool {
    let ask_text: Option<String> = input_str
        .strip_prefix("/ask")
        .filter(|r| r.is_empty() || r.starts_with(char::is_whitespace))
        .map(|r| r.trim().to_string());
    let agent_text: Option<String> = if s.agent_is_active() {
        match s.classify_for_agent(input_str) {
            cranelisp::agent::Classify::Agent(text) => Some(text),
            _ => None,
        }
    } else {
        None
    };
    if let Some(text) = ask_text.or(agent_text) {
        let mut consent = cranelisp::agent::types::FnConsent(|| input.read_consent_line());
        s.agent_turn(&text, stdout, &mut consent);
        drop(consent);
        poll_watcher(s, stdout);
        return true;
    }
    false
}

/// Evaluate a `CommandResult::Compile` source form and render the outcome:
/// value on `Ok(Some)`, backing-file regen on `Ok(None)`, the
/// error line on `Err`; update the prompt's `compile_ms`/`eval_ms` timings and
/// (agent build) record the turn on the recent-turn ring.
fn handle_compile_result(
    s: &mut CompilerSession,
    src: &str,
    input_str: &str,
    stdout: &mut std::io::StdoutLock<'_>,
    compile_ms: &mut u64,
    eval_ms: &mut u64,
) {
    use std::io::Write;

    #[cfg(not(feature = "agent"))]
    let _ = input_str;

    let t0 = Instant::now();
    match s.eval(src) {
        Ok(Some(mut result)) => {
            let t1 = Instant::now();
            let text = s.format_turn_answer(&result);
            // The turn's value feedback is complete (the §1.3 confirmation).
            // Release the owning result
            // exactly once, before control returns to the prompt
            // (`design/int/result-owner.md` §4.2). Inert for scalar results
            // and for definition turns.
            result.release_program_result();
            let t2 = Instant::now();
            *compile_ms = (t1 - t0).as_millis() as u64;
            *eval_ms = (t2 - t1).as_millis() as u64;
            s.pretty_print(&text, stdout);
            // E5 (agent.md §5.5) — record this green eval turn
            // on the agent's recent-turn ring, with the IDENTICAL
            // string the user just saw (Principle 7: reuse the
            // display boundary's own output, not a re-render). A
            // no-op when the agent is unconfigured. Feature-off
            // this call is absent → the read loop is byte-identical.
            #[cfg(feature = "agent")]
            s.record_repl_turn(
                input_str,
                cranelisp::agent::types::ReplTurnOutcome::Ok(text.clone()),
            );
        }
        Ok(None) => {
            *compile_ms = t0.elapsed().as_millis() as u64;
            *eval_ms = 0;
        }
        Err(e) => {
            *compile_ms = t0.elapsed().as_millis() as u64;
            *eval_ms = 0;
            let _ = writeln!(stdout, "{}", cranelisp::style::error_line(&e.to_string()));
            // E5 (agent.md §5.5) — record this ERRORED eval turn
            // on the agent's recent-turn ring with the VERBATIM
            // diagnostic the user just saw. A failed form never
            // commits, so this ring is the only place the agent
            // can see it when the user asks "why doesn't that
            // typecheck?" No-op when the agent is unconfigured;
            // feature-off this call is absent (byte-identical).
            #[cfg(feature = "agent")]
            s.record_repl_turn(
                input_str,
                cranelisp::agent::types::ReplTurnOutcome::Error(format!("Error: {e}")),
            );
        }
    }
    show_save_error(s, stdout);
}

// ---------------------------------------------------------------------------
// Argument parsing
// ---------------------------------------------------------------------------

fn parse_args() -> LaunchSpec {
    let args: Vec<String> = std::env::args().collect();
    let flags = parse_arg_flags(&args);

    let action = select_action(&flags).unwrap_or_else(|message| {
        eprintln!("error: {message}");
        eprintln!("{USAGE}");
        process::exit(1);
    });

    let agent_enabled = agent_enabled(&flags, &action);

    // §0.6.2: `--yes` auto-answers the write-consent gate of an active agent;
    // it is inert otherwise.
    let auto_accept = flags.yes && agent_enabled;

    // Resolve (project_root, entry_module) per spec §0.5.1. `is_rule3` flags
    // the directory-as-project launch (the §0.5.7 scaffold trigger).
    let (project_root, entry_module, is_rule3) = resolve_target(flags.target.as_deref());

    let codegen_behaviour = action.codegen_behaviour();
    let run_mode = action.run_mode();

    let settings = SessionSettings {
        no_color: flags.no_color,
        no_cache: flags.no_cache || action.forces_no_cache(),
        codegen_behaviour,
        priority_workers: flags.priority_workers.unwrap_or(1),
        nice_workers: flags.nice_workers.unwrap_or(1),
        run_mode,
    };

    LaunchSpec {
        action,
        project_root,
        entry_module,
        settings,
        agent_enabled,
        auto_accept,
        is_rule3,
        output_override: flags.output_override,
        test_client_args: test_client_args(std::env::args_os().skip(1)),
    }
}

/// The supervisor's child arguments: the client's own arguments without its
/// mode flag (`design/int/test-runner.md` §6.5). The child adds `--test` back.
fn test_client_args(args: impl Iterator<Item = std::ffi::OsString>) -> Vec<std::ffi::OsString> {
    args.filter(|arg| arg != "--test").collect()
}

/// The mode the flags select, or the usage error that rejects them (§0.3).
/// At most one mode flag is allowed (§0.2.1, §0.2.2), and `-o <path>` names the
/// `--link` artifact, so no other mode accepts it (§0.2.1.1).
fn select_action(flags: &ParsedFlags) -> Result<Action, String> {
    let action = match (flags.action_run, flags.action_test, flags.action_link) {
        (false, false, false) => Action::Repl,
        (true, false, false) => Action::Run,
        (false, true, false) => test_action(flags)?,
        (false, false, true) => Action::Link,
        _ => return Err("only one of --run, --test and --link may be given".to_string()),
    };
    if !flags.action_test && has_child_arguments(flags) {
        return Err("unknown flag: test-child arguments require --test".to_string());
    }
    if flags.no_cache && matches!(action, Action::Link) {
        return Err("--no-cache is not supported with --link".to_string());
    }
    if flags.output_override.is_some() && !matches!(action, Action::Link) {
        return Err("-o <path> is only supported with --link".to_string());
    }
    Ok(action)
}

fn has_child_arguments(flags: &ParsedFlags) -> bool {
    flags.child_records.is_some() || !flags.child_modules.is_empty() || flags.child_resume.is_some()
}

/// `--test` alone is the supervisor; with the record file it is the child.
fn test_action(flags: &ParsedFlags) -> Result<Action, String> {
    let Some(records) = flags.child_records.clone() else {
        if has_child_arguments(flags) {
            return Err(format!(
                "{CHILD_RECORDS_FLAG} is required by the test-child arguments"
            ));
        }
        return Ok(Action::TestSupervisor);
    };
    let resume_after = match &flags.child_resume {
        None => None,
        Some(text) => Some(
            parse_test_name(text)
                .ok_or_else(|| format!("{CHILD_RESUME_FLAG}: not a test name: {text}"))?,
        ),
    };
    let modules = (!flags.child_modules.is_empty()).then(|| {
        flags
            .child_modules
            .iter()
            .map(|m| cranelisp_types::ModuleFullPath::from(m.as_str()))
            .collect()
    });
    Ok(Action::TestChild(TestChildSpec {
        records,
        modules,
        resume_after,
    }))
}

/// A test's FQ name as the supervisor writes it: the module path, which
/// contains no `/`, then `/` and the symbol.
fn parse_test_name(text: &str) -> Option<cranelisp_types::FQSymbol> {
    let (module, symbol) = text.split_once('/')?;
    (!module.is_empty() && !symbol.is_empty()).then(|| cranelisp_types::FQSymbol {
        module: cranelisp_types::ModuleFullPath::from(module),
        symbol: cranelisp_types::Symbol::from(symbol),
    })
}

/// The argument-recognition loop: walk `args`, matching each flag into
/// [`ParsedFlags`]. Cross-flag validation + resolution into a [`LaunchSpec`] is
/// the caller's ([`parse_args`]). A malformed flag exits the process here.
fn parse_arg_flags(args: &[String]) -> ParsedFlags {
    let mut flags = ParsedFlags::default();
    let mut i = 1;

    while i < args.len() {
        match args[i].as_str() {
            "--no-cache" => {
                flags.no_cache = true;
                i += 1;
            }
            "--no-color" => {
                flags.no_color = true;
                i += 1;
            }
            "--priority-workers" => {
                flags.priority_workers = Some(require_worker_count(args, i, "--priority-workers"));
                i += 2;
            }
            "--nice-workers" => {
                flags.nice_workers = Some(require_worker_count(args, i, "--nice-workers"));
                i += 2;
            }
            "--run" => {
                flags.action_run = true;
                i += 1;
            }
            "--test" => {
                flags.action_test = true;
                i += 1;
            }
            "--link" => {
                flags.action_link = true;
                i += 1;
            }
            CHILD_RECORDS_FLAG => {
                flags.child_records = Some(PathBuf::from(require_value(args, i)));
                i += 2;
            }
            CHILD_MODULE_FLAG => {
                flags.child_modules.push(require_value(args, i).to_string());
                i += 2;
            }
            CHILD_RESUME_FLAG => {
                flags.child_resume = Some(require_value(args, i).to_string());
                i += 2;
            }
            // §0.2.1.1 `-o <path>` / `--output <path>` — the `--link` output-path
            // override (S106, FIXME 0550). Takes the next argument as the path.
            "-o" | "--output" => {
                if i + 1 < args.len() {
                    flags.output_override = Some(PathBuf::from(&args[i + 1]));
                    i += 2;
                } else {
                    eprintln!("error: -o requires a path");
                    eprintln!("{USAGE}");
                    process::exit(1);
                }
            }
            // §0.6.1–§0.6.2: `--agent` and `--yes`/`-y` name agent capabilities,
            // so an agent-free build refuses them (`agent_flag_refusal`).
            // `--no-agent` is accepted in both builds. The `-y` arm must stay in
            // the recognised set: the `_` arm would take it as the target.
            "--agent" => {
                refuse_unless_built_in(AgentFlag::Agent);
                i += 1;
            }
            "--yes" | "-y" => {
                refuse_unless_built_in(AgentFlag::Yes);
                flags.yes = true;
                i += 1;
            }
            "--no-agent" => {
                flags.agent_off = true;
                i += 1;
            }
            arg if arg.starts_with("--") => {
                eprintln!("error: unknown flag: {arg}");
                eprintln!("{USAGE}");
                process::exit(1);
            }
            _ => {
                if flags.target.is_some() {
                    eprintln!("error: unexpected argument: {}", args[i]);
                    eprintln!("{USAGE}");
                    process::exit(1);
                }
                flags.target = Some(args[i].clone());
                i += 1;
            }
        }
    }

    flags
}

/// §0.6.1: the agent is enabled in a REPL session unless `--no-agent`;
/// `--agent` asks for the same state. It never takes part in a batch mode.
fn agent_enabled(flags: &ParsedFlags, action: &Action) -> bool {
    !flags.agent_off && matches!(action, Action::Repl)
}

/// Whether this binary contains the embedded agent.
const AGENT_BUILT_IN: bool = cfg!(feature = "agent");

/// A flag that names an agent capability.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AgentFlag {
    Agent,
    Yes,
}

/// The usage error for an agent flag on a binary without the agent, or `None`
/// when the flag is accepted (§0.6.1–§0.6.2). It is a recognised flag refused
/// for a reason, never `unknown flag`.
fn agent_flag_refusal(flag: AgentFlag, agent_built_in: bool) -> Option<&'static str> {
    if agent_built_in {
        return None;
    }
    Some(match flag {
        AgentFlag::Agent => {
            "--agent is not supported: this binary was built without the agent feature"
        }
        AgentFlag::Yes => {
            "--yes is not supported: this binary was built without the agent feature \
             (no agent write-consent gate to auto-answer)"
        }
    })
}

/// Exit with a usage error when this binary cannot honour `flag`.
fn refuse_unless_built_in(flag: AgentFlag) {
    if let Some(message) = agent_flag_refusal(flag, AGENT_BUILT_IN) {
        eprintln!("error: {message}");
        eprintln!("{USAGE}");
        process::exit(1);
    }
}

/// The value following a value-taking flag, exiting with a usage error when it
/// is missing.
fn require_value(args: &[String], i: usize) -> &str {
    match args.get(i + 1) {
        Some(value) => value,
        None => {
            eprintln!("error: {} requires a value", args[i]);
            eprintln!("{USAGE}");
            process::exit(1);
        }
    }
}

/// Parse the numeric argument following a worker-count flag
/// (`--priority-workers` / `--nice-workers`), exiting with the flag-specific
/// error on a missing or non-numeric value.
fn require_worker_count(args: &[String], i: usize, flag: &str) -> usize {
    if i + 1 < args.len() {
        args[i + 1].parse().unwrap_or_else(|_| {
            eprintln!("error: {flag} requires a number");
            process::exit(1);
        })
    } else {
        eprintln!("error: {flag} requires a number");
        process::exit(1);
    }
}

/// Resolve a positional target to (project_root, entry_module) per spec §0.5.1.
///
/// Rules:
/// 1. No target → (cwd, "user")
/// 2. Target has `/` → (directory portion, final component)
/// 3. Target is an existing directory *and not a `.cl` file* → (target, "user")
/// 4. Bare name → (cwd, target)
///
/// The `.cl` extension is stripped if present. Project root is resolved to
/// an absolute path.
fn resolve_target(target: Option<&str>) -> (PathBuf, String, bool) {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    resolve_target_from(target, &cwd)
}

/// Core of `resolve_target`, with the base directory passed explicitly so the
/// rules are unit-testable independent of the process cwd.
///
/// Rule 3 (directory-as-project) fires only when the target names a directory
/// AND there is no `<target>.cl` file beside it. Per spec §8.11.1 the project
/// root is the directory *containing the entry file*; a `.cl` file passed as
/// the target IS the entry, and a same-named directory is its submodule
/// directory (§8.2.5 child-directory resolution), not a project-root override.
/// Without this precedence, a project whose entry file declares `(mod child)`
/// — which creates a sibling `<entry>/` directory — would be misread as a
/// directory target and the compiler would hunt for a non-existent
/// `<entry>/user.cl` (FIXME 0121).
///
/// The third tuple element is `true` only when Rule 3 (directory-as-project)
/// fired — the §0.5.7 scaffold trigger. Rules 1/2/4 return `false` (the bare
/// no-target REPL and entry-`.cl` launches MUST NOT scaffold).
fn resolve_target_from(target: Option<&str>, cwd: &Path) -> (PathBuf, String, bool) {
    let target = match target {
        None => return (cwd.to_path_buf(), "user".to_string(), false),
        Some(t) => t,
    };

    // Strip .cl extension if present.
    let target = target.strip_suffix(".cl").unwrap_or(target);

    let path = Path::new(target);

    if target.contains('/') {
        // Rule 2: has directory component.
        let dir = path.parent().unwrap_or(Path::new("."));
        let module = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("user")
            .to_string();
        let project_root = make_absolute(dir, cwd);
        (project_root, module, false)
    } else if cwd.join(target).is_dir()
        && !project_root_candidate(&ModuleFullPath::from(target), cwd).is_file()
    {
        // Rule 3: existing directory with no same-named entry file. This is the
        // §0.5.7 scaffold trigger (`is_rule3 = true`).
        let project_root = make_absolute(Path::new(target), cwd);
        (project_root, "user".to_string(), true)
    } else {
        // Rule 4: bare name (resolves to `{cwd}/{target}.cl`), which also
        // covers the case where both `{target}.cl` and `{target}/` exist —
        // the file is the entry, the directory holds its submodules.
        (cwd.to_path_buf(), target.to_string(), false)
    }
}

/// Resolve a possibly-relative path to absolute using a base directory.
fn make_absolute(path: &Path, base: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        base.join(path)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cranelisp_types::{FQSymbol, ModuleFullPath};

    // spec: repl/spec/05-error-presentation.md §5.5 (missing-`main`
    // exception), §5.1 item 1 — the missing-`main` outcome renders as the
    // formatter's shape without a position: the entry file, `module error`
    // and `main`, and no line, column or span. A located refusal keeps them.
    #[test]
    fn missing_main_renders_without_a_position() {
        let file = std::env::current_dir().unwrap().join("p.cl");
        let missing = format_batch_error(
            &BatchError::MissingMain {
                entry_file: file.clone(),
            },
            &file,
        );
        assert!(
            missing.starts_with("p.cl: error: module error: ") && missing.contains("'main'"),
            "{missing}"
        );
        assert!(
            !missing.contains("0..0") && !missing.contains("p.cl:1:"),
            "{missing}"
        );

        let mut refusal = CranelispError::CodegenError {
            message: "main must return `IO _`".to_string(),
            location: cranelisp_types::ErrorLocation::from_span(cranelisp_types::Span {
                start: 0,
                end: 1,
            }),
        };
        refusal.locate_in(Some(&file), "(defn main [] 1)");
        let located = format_batch_error(&BatchError::Compiler(refusal), &file);
        assert!(
            located.starts_with("p.cl:1:1: error: codegen error"),
            "{located}"
        );
    }

    /// Spec §8.11.1: the project root is the directory *containing the entry
    /// file*. When the target names a `<name>.cl` file in cwd, that file is the
    /// entry (project root = cwd, module = name) — even if a `<name>/`
    /// directory also exists holding the file's submodules. This is the FIXME
    /// 0121 root: a `(mod child)` entry creates a sibling `<entry>/` directory,
    /// and Rule 3 must NOT mistake it for a directory-as-project target.
    #[test]
    fn entry_cl_file_wins_over_same_named_submodule_directory() {
        let tmp = tempfile::tempdir().unwrap();
        let cwd = tmp.path();
        std::fs::write(cwd.join("main.cl"), "(mod child)\n(defn main [] 0)").unwrap();
        std::fs::create_dir(cwd.join("main")).unwrap();
        std::fs::write(cwd.join("main/child.cl"), "(defn helper [] 1)").unwrap();

        // Both `main.cl` (with extension) and bare `main` must resolve to the
        // FILE as the entry, with project root = cwd.
        for target in ["main.cl", "main"] {
            let (root, module, is_rule3) = resolve_target_from(Some(target), cwd);
            assert_eq!(root, cwd, "target {target:?}: project root must be cwd");
            assert_eq!(
                module, "main",
                "target {target:?}: entry module must be 'main'"
            );
            assert!(
                !is_rule3,
                "target {target:?}: an entry-`.cl` launch is NOT a rule-3 scaffold trigger"
            );
        }
    }

    // spec: repl/spec/00-cli-invocation.md §0.5.5, §0.5.6; spec/08-modules.md
    // §8.1 — a dotted entry's file is `core/str.cl`, so an existing
    // `core/str.cl` keeps a same-named `core.str/` directory from reading as a
    // Rule 3 project; `core.str.cl` is not the entry's file.
    #[test]
    fn dotted_entry_file_follows_the_module_mapping_in_the_rule_3_probe() {
        let tmp = tempfile::tempdir().unwrap();
        let cwd = tmp.path();
        std::fs::create_dir(cwd.join("core.str")).unwrap();
        std::fs::create_dir(cwd.join("core")).unwrap();
        std::fs::write(cwd.join("core/str.cl"), "(defn main [] 0)").unwrap();
        assert_eq!(
            resolve_target_from(Some("core.str"), cwd),
            (cwd.to_path_buf(), "core.str".to_string(), false),
            "the mapped entry file wins over the directory"
        );

        std::fs::remove_file(cwd.join("core/str.cl")).unwrap();
        std::fs::write(cwd.join("core.str.cl"), "(defn main [] 0)").unwrap();
        assert_eq!(
            resolve_target_from(Some("core.str"), cwd),
            (cwd.join("core.str"), "user".to_string(), true),
            "control: a literal `core.str.cl` is not the entry's file"
        );
    }

    // spec: repl/spec/00-cli-invocation.md §0.5.5 Error Handling; spec/08-modules.md
    // §8.1 — an error with no file of its own is located in the dotted entry's
    // mapped file.
    #[test]
    fn an_unfiled_error_is_located_in_the_mapped_entry_file() {
        let tmp = tempfile::tempdir().unwrap();
        let file = entry_file(tmp.path(), "core.str");
        assert_eq!(file, tmp.path().join("core").join("str.cl"));
        let error = CranelispError::TypeError {
            message: "unfiled".to_string(),
            location: cranelisp_types::ErrorLocation::unknown(),
        };
        let line = format_error(&error, &file);
        assert!(line.starts_with(&format!("{}:", file.display())), "{line}");
    }

    // spec: repl/spec/05-error-presentation.md §5.1 — the batch line shows one
    // line, column and span, all in scalars of the text the error was fixed
    // in, whatever its file holds when it is printed
    // (design/int/s130-src-defects.md §17.3, Presentation).
    #[test]
    fn a_batch_error_shows_the_position_it_carries() {
        let tmp = tempfile::tempdir().unwrap();
        let file = tmp.path().join("user.cl");
        let text = ";é\n\"é\" missing\n";
        std::fs::write(&file, text).unwrap();
        let mut error = CranelispError::TypeError {
            message: "undefined variable: missing".to_string(),
            location: cranelisp_types::ErrorLocation::from_span(cranelisp_types::Span::new(9, 16)),
        };
        error.locate_in(Some(&file), text);
        let expected = format!(
            "{}:2:5: error: type error at 7..14: undefined variable: missing",
            file.display()
        );
        assert_eq!(format_error(&error, Path::new("elsewhere.cl")), expected);
        std::fs::write(&file, "\n\n\n").unwrap();
        assert_eq!(format_error(&error, Path::new("elsewhere.cl")), expected);
    }

    /// Rule 3 still fires for a genuine directory target with no same-named
    /// `.cl` file beside it: `cranelisp myproj` → (myproj, "user").
    #[test]
    fn directory_target_without_entry_file_resolves_to_user() {
        let tmp = tempfile::tempdir().unwrap();
        let cwd = tmp.path();
        std::fs::create_dir(cwd.join("myproj")).unwrap();
        std::fs::write(cwd.join("myproj/user.cl"), "(defn main [] 0)").unwrap();

        let (root, module, is_rule3) = resolve_target_from(Some("myproj"), cwd);
        assert_eq!(root, cwd.join("myproj"));
        assert_eq!(module, "user");
        assert!(
            is_rule3,
            "a directory-as-project target IS the §0.5.7 scaffold trigger"
        );
    }

    /// Rule 1: no target → (cwd, "user"). NOT a scaffold trigger — the bare
    /// no-target REPL launch MUST NOT scaffold (§0.5.7 rule-1 MUST NOT).
    #[test]
    fn no_target_resolves_to_cwd_user() {
        let tmp = tempfile::tempdir().unwrap();
        let (root, module, is_rule3) = resolve_target_from(None, tmp.path());
        assert_eq!(root, tmp.path());
        assert_eq!(module, "user");
        assert!(
            !is_rule3,
            "the bare no-target launch is NOT a rule-3 trigger"
        );
    }

    /// Rule 2: a target with a directory component splits into
    /// (directory, final-component). NOT a rule-3 scaffold trigger.
    #[test]
    fn target_with_directory_component_splits() {
        let tmp = tempfile::tempdir().unwrap();
        let cwd = tmp.path();
        let (root, module, is_rule3) = resolve_target_from(Some("examples/hello.cl"), cwd);
        assert_eq!(root, cwd.join("examples"));
        assert_eq!(module, "hello");
        assert!(
            !is_rule3,
            "a directory-component target is NOT a rule-3 trigger"
        );
    }

    /// Rule 4: a bare name that matches neither a directory nor a file still
    /// resolves to (cwd, name) — the session reports the missing file later.
    /// NOT a rule-3 scaffold trigger.
    #[test]
    fn bare_name_resolves_to_cwd_module() {
        let tmp = tempfile::tempdir().unwrap();
        let cwd = tmp.path();
        let (root, module, is_rule3) = resolve_target_from(Some("nope"), cwd);
        assert_eq!(root, cwd);
        assert_eq!(module, "nope");
        assert!(
            !is_rule3,
            "a bare missing-name target is NOT a rule-3 trigger"
        );
    }

    // spec: repl/spec/00-cli-invocation.md §0.6.1–§0.6.2 — an agent-free
    // build refuses `--agent` and `--yes` for a stated reason; a build with the
    // agent accepts them.
    #[test]
    fn agent_flags_are_refused_only_without_the_agent() {
        for flag in [AgentFlag::Agent, AgentFlag::Yes] {
            assert_eq!(agent_flag_refusal(flag, true), None, "{flag:?}");
            let message = agent_flag_refusal(flag, false).expect("refused");
            assert!(message.contains("agent feature"), "{message}");
            assert!(!message.contains("unknown flag"), "{message}");
        }
        assert!(
            agent_flag_refusal(AgentFlag::Agent, false)
                .unwrap()
                .starts_with("--agent ")
        );
        assert!(
            agent_flag_refusal(AgentFlag::Yes, false)
                .unwrap()
                .starts_with("--yes ")
        );
    }

    // spec: repl/spec/00-cli-invocation.md §0.6.1 — enabled by default in the
    // REPL, `--no-agent` wins over `--agent`, never enabled in a batch mode.
    #[test]
    fn agent_is_enabled_in_the_repl_unless_no_agent() {
        let enabled = |args: &[&str]| {
            let flags = flags_of(args);
            agent_enabled(&flags, &select_action(&flags).unwrap())
        };
        if AGENT_BUILT_IN {
            assert!(enabled(&[]));
            assert!(enabled(&["--agent"]));
            assert!(!enabled(&["--agent", "--no-agent"]));
            assert!(!enabled(&["--no-agent", "--agent"]));
        }
        assert!(!enabled(&["--no-agent"]));
        assert!(!enabled(&["--run", "x.cl"]));
    }

    /// Parse `args` as the binary would, with a leading program name.
    fn flags_of(args: &[&str]) -> ParsedFlags {
        let argv: Vec<String> = std::iter::once("cranelisp")
            .chain(args.iter().copied())
            .map(String::from)
            .collect();
        parse_arg_flags(&argv)
    }

    // spec: repl/spec/00-cli-invocation.md §0.5.3 — target before or after the mode flag is equivalent
    #[test]
    fn target_before_or_after_mode_flag_parses_identically() {
        for mode in ["--run", "--link"] {
            let target_first = flags_of(&["dir/mymod", mode]);
            let target_last = flags_of(&[mode, "dir/mymod"]);
            assert_eq!(target_first, target_last, "mode {mode}");
            assert_eq!(target_first.target.as_deref(), Some("dir/mymod"));
        }
    }

    // spec: repl/spec/00-cli-invocation.md §0.2.2 Test Mode (`--test`) — `--test` parses the target, worker flags, `--no-cache` and agent flags exactly as `--run` does
    #[test]
    fn test_flag_parses_target_and_modifiers_as_run_does() {
        let modifiers = [
            "--no-cache",
            "--priority-workers",
            "2",
            "--nice-workers",
            "3",
            "--no-agent",
            "--no-color",
        ];
        for target_first in [true, false] {
            let argv = |mode: &'static str| -> Vec<&str> {
                let mut v = vec![mode];
                v.extend(modifiers);
                if target_first {
                    v.insert(0, "dir/t");
                } else {
                    v.push("dir/t");
                }
                v
            };
            let test = flags_of(&argv("--test"));
            let run = flags_of(&argv("--run"));
            assert!(test.action_test && !test.action_run);
            assert_eq!(
                ParsedFlags {
                    action_test: false,
                    action_run: true,
                    ..test
                },
                run
            );
        }
    }

    // spec: repl/spec/00-cli-invocation.md §0.2.2 Test Mode (`--test`) — `--test` selects the test action, compiled as `--run` is
    #[test]
    fn test_flag_selects_test_action_with_run_mode_and_in_memory_codegen() {
        let action = select_action(&flags_of(&["--test", "t"])).expect("a valid invocation");
        assert_eq!(action, Action::TestSupervisor);
        assert_eq!(action.run_mode(), RunMode::Run);
        assert_eq!(
            action.codegen_behaviour(),
            CodegenBehaviour::InMemoryAndObject
        );
    }

    // spec: design/int/test-runner.md §10 `main.rs` row 4 — `--test` selects
    // the supervisor and `--test` with the child arguments the child, which
    // compiles as `--run` does; a REPL child, which has a module selection,
    // writes no cache.
    #[test]
    fn test_flag_with_child_arguments_selects_the_child() {
        let chain = select_action(&flags_of(&["--test", "t", CHILD_RECORDS_FLAG, "/r"]))
            .expect("a child invocation");
        assert_eq!(
            chain,
            Action::TestChild(TestChildSpec {
                records: PathBuf::from("/r"),
                modules: None,
                resume_after: None,
            })
        );
        assert_eq!(chain.run_mode(), RunMode::Run);
        assert!(!chain.forces_no_cache(), "a --test child writes the cache");

        let repl = select_action(&flags_of(&[
            "--test",
            CHILD_RECORDS_FLAG,
            "/r",
            CHILD_MODULE_FLAG,
            "a.b",
            CHILD_MODULE_FLAG,
            "c",
            CHILD_RESUME_FLAG,
            "a.b/test-x",
        ]))
        .expect("a REPL child invocation");
        let Action::TestChild(spec) = &repl else {
            panic!("expected the child, got {repl:?}");
        };
        assert_eq!(
            spec.modules,
            Some(vec![ModuleFullPath::from("a.b"), ModuleFullPath::from("c")])
        );
        assert_eq!(
            spec.resume_after,
            Some(FQSymbol {
                module: ModuleFullPath::from("a.b"),
                symbol: cranelisp_types::Symbol::from("test-x"),
            })
        );
        assert!(
            repl.forces_no_cache(),
            "a REPL child compiles in memory only"
        );
    }

    // spec: design/int/test-runner.md §10 `main.rs` row 4 — the child
    // arguments alone, or a selection without the record file, are a usage
    // error; so is a resume point that is not a test name.
    #[test]
    fn child_arguments_without_test_or_records_are_usage_errors() {
        for args in [
            &[CHILD_RECORDS_FLAG, "/r", "t"][..],
            &["--run", CHILD_RECORDS_FLAG, "/r", "t"][..],
            &["--test", CHILD_MODULE_FLAG, "a"][..],
            &[
                "--test",
                CHILD_RECORDS_FLAG,
                "/r",
                CHILD_RESUME_FLAG,
                "no-slash",
            ][..],
        ] {
            assert!(select_action(&flags_of(args)).is_err(), "{args:?}");
        }
    }

    // spec: design/int/test-runner.md §10 test-child row 4 — the supervisor's
    // child arguments are the client's arguments less `--test`, so a
    // `--test` client's `--test` is not repeated; a REPL client's arguments
    // pass unchanged.
    #[test]
    fn supervisor_child_arguments_drop_only_the_mode_flag() {
        let args = |list: &[&str]| -> Vec<std::ffi::OsString> {
            list.iter().map(std::ffi::OsString::from).collect()
        };
        assert_eq!(
            test_client_args(args(&["t", "--test", "--no-cache"]).into_iter()),
            args(&["t", "--no-cache"])
        );
        assert_eq!(
            test_client_args(args(&["t", "--nice-workers", "2"]).into_iter()),
            args(&["t", "--nice-workers", "2"])
        );
    }

    // spec: repl/spec/00-cli-invocation.md §0.2.2 Test Mode (`--test`) — `--test` with `--run`, with `--link` or with `-o` is a usage error
    #[test]
    fn test_flag_combined_with_another_mode_or_output_is_a_usage_error() {
        for args in [
            &["--test", "--run", "t"][..],
            &["--link", "t", "--test"][..],
            &["--test", "-o", "x", "t"][..],
            &["--run", "--link", "t"][..],
        ] {
            assert!(select_action(&flags_of(args)).is_err(), "{args:?}");
        }
        assert_eq!(select_action(&flags_of(&["t"])), Ok(Action::Repl));
        assert_eq!(select_action(&flags_of(&["--run", "t"])), Ok(Action::Run));
        assert_eq!(
            select_action(&flags_of(&["--link", "-o", "x", "t"])),
            Ok(Action::Link)
        );
    }

    // spec: repl/spec/00-cli-invocation.md §0.5 — target between options; a value stays adjacent to its option
    #[test]
    fn target_between_options_keeps_option_values_adjacent() {
        let between = flags_of(&["--run", "t", "--no-cache"]);
        assert_eq!(between, flags_of(&["--run", "--no-cache", "t"]));
        assert_eq!(between, flags_of(&["t", "--run", "--no-cache"]));
        assert!(between.action_run && between.no_cache);

        // The value after a value-taking option is that option's value, never
        // the positional target, whichever side of it the target sits on.
        let workers_first = flags_of(&["--priority-workers", "3", "t", "--run"]);
        assert_eq!(
            workers_first,
            flags_of(&["--run", "t", "--priority-workers", "3"])
        );
        assert_eq!(workers_first.priority_workers, Some(3));
        assert_eq!(workers_first.target.as_deref(), Some("t"));
    }

    // spec: repl/spec/00-cli-invocation.md §0.2.1.1 — `--output <path>` is equivalent to `-o <path>`
    #[test]
    fn output_long_form_equals_short_form_in_any_position() {
        let short = flags_of(&["--link", "-o", "out/p", "t"]);
        let long = flags_of(&["--link", "t", "--output", "out/p"]);
        assert_eq!(short, long);
        assert_eq!(short.output_override, Some(PathBuf::from("out/p")));
        assert_eq!(short.target.as_deref(), Some("t"));
    }
}
