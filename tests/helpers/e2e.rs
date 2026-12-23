//! E2E harness for Cranelisp subprocess tests.
//!
//! Implements the `Cranelisp` builder + `CrInvocation` + `CrOutput`
//! per `tests/plan/helpers-api.md`. Per-test fresh `tempfile::TempDir`
//! by construction. Pipe-then-parse-stdin pattern only.
//!
//! Subprocess only — no `cranelisp::session_v4::CompilerSession`, no
//! `SharedState`, no internal-API construction. Per the strategy
//! direction recorded in `memory/project_test_strategy.md` (2026-05-03).

#![allow(dead_code)]

use std::ffi::OsString;
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

use regex::Regex;

pub const COMPILATION_NESTING_LIMIT: usize = cranelisp_frontend::COMPILATION_NESTING_LIMIT;

/// Output of the single turn bracketed by evaluated integer sentinels.
/// Place `818181` before the turn and `919191` immediately after it.
pub fn marked_repl_turn(out: &CrOutput) -> &str {
    marked_turn_text(&out.stdout)
}

pub fn marked_turn_text(stdout: &str) -> &str {
    let (_, tail) = stdout
        .split_once(":primitives/Int 818181")
        .expect("opening sentinel evaluated");
    let (turn, _) = tail
        .split_once(":primitives/Int 919191")
        .expect("closing sentinel evaluated");
    turn
}

// =============================================================================
// Errors
// =============================================================================

/// Failure modes the harness can hit before `CrOutput` is produced.
#[derive(Debug)]
pub enum CrError {
    /// `target/debug/cranelisp` not found at the expected path.
    BinaryNotFound(PathBuf),
    /// Spawn failed (permission, ENOENT on a CWD, etc.).
    SpawnFailed(io::Error),
    /// Child did not exit within the configured timeout.
    Timeout(Duration),
    /// Child reached its bound; stderr was retained after killing it.
    TimeoutCaptured { duration: Duration, stderr: String },
    /// Writing piped stdin failed (broken pipe, child died early).
    StdinWriteFailed(io::Error),
    /// Fixture source path is missing or unreadable.
    FixtureMissing(PathBuf),
    /// `link_then_run`: the compiler exited successfully but the executable
    /// §0.2.1.1 places beside the source was not produced, so nothing ran.
    LinkedExecutableMissing(PathBuf),
}

impl std::fmt::Display for CrError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CrError::BinaryNotFound(p) => {
                write!(
                    f,
                    "cranelisp binary not found at {} — run `cargo build` first",
                    p.display()
                )
            }
            CrError::SpawnFailed(e) => write!(f, "spawn failed: {e}"),
            CrError::Timeout(d) => write!(f, "child did not exit within {d:?}"),
            CrError::TimeoutCaptured { duration, stderr } => {
                write!(f, "child reached bound {duration:?}; stderr:\n{stderr}")
            }
            CrError::StdinWriteFailed(e) => write!(f, "stdin write failed: {e}"),
            CrError::FixtureMissing(p) => {
                write!(f, "fixture missing or unreadable: {}", p.display())
            }
            CrError::LinkedExecutableMissing(p) => write!(
                f,
                "link succeeded but the expected linked executable {} was not produced",
                p.display()
            ),
        }
    }
}

impl std::error::Error for CrError {}

// =============================================================================
// PreludeVariant
// =============================================================================

/// Curated test prelude variants. Stored as fixture files under
/// `tests/fixtures/preludes/`; the harness copies the right one to
/// `prelude.cl` in the per-test TempDir.
#[derive(Debug, Clone, Copy)]
pub enum PreludeVariant {
    /// No prelude file dropped.
    None,
    /// `(import [primitives [*]])` only — bare primitive names, no
    /// traits, no ADTs, no operators. File: `preludes/primitives-only.cl`.
    PrimitivesOnly,
    /// Option, Result, Num, Eq, Ord — `tests/fixtures/preludes/test-standard.cl`
    /// (currently the existing `tests/fixtures/prelude.cl` content).
    TestStandard,
}

impl PreludeVariant {
    /// Filename under `tests/fixtures/preludes/` for this variant.
    /// `None` returns `None`.
    fn fixture_filename(&self) -> Option<&'static str> {
        match self {
            PreludeVariant::None => None,
            PreludeVariant::PrimitivesOnly => Some("primitives-only.cl"),
            PreludeVariant::TestStandard => Some("test-standard.cl"),
        }
    }
}

// =============================================================================
// Mode
// =============================================================================

#[derive(Debug, Clone)]
enum Mode {
    Repl,
    Run(String),
    Test(String),
    Link(String),
    LinkThenRun(String),
}

// =============================================================================
// Cranelisp builder
// =============================================================================

/// One Cranelisp invocation. Builder pattern: configure, then run.
///
/// Defaults:
///  - mode: REPL (no `--run`, no `--link`)
///  - prelude: NONE (no prelude file dropped; binary's auto-discovery
///    finds nothing in the fresh TempDir)
///  - stdin: empty
///  - lib_dirs: empty
///  - env: clean — no trace flags, no special vars
///  - cwd: a fresh per-test TempDir (held inside the builder)
pub struct Cranelisp {
    /// Per-test TempDir. Held until the resulting `CrOutput` drops so
    /// fixtures and `.cranelisp-cache/` survive for inspection.
    tmpdir: tempfile::TempDir,
    mode: Mode,
    stdin: String,
    env: Vec<(String, String)>,
    /// Env keys to REMOVE from the inherited environment before spawn.
    /// Needed for presence-gated vars (e.g. `CRANELISP_NO_OWNERSHIP`) whose
    /// "off" polarity a test must pin regardless of the ambient runner env —
    /// the L-B2(i) suite-polarity lane runs the whole suite under
    /// `CRANELISP_NO_OWNERSHIP=1`, and polarity-META tests must not inherit it.
    env_remove: Vec<String>,
    linked_environment: Option<Vec<(String, String)>>,
    linked_directory: Option<PathBuf>,
    /// Opt-in: tolerate `EPIPE` on the piped-stdin write because the child is
    /// EXPECTED to exit before reading it. See
    /// [`Cranelisp::expects_exit_without_reading_stdin`]. Default `false` — a
    /// broken pipe against a child that should have read its input is a real
    /// failure and stays a hard error.
    stdin_unread_ok: bool,
    cli_flags: Vec<String>,
    /// Directories under TempDir to add to CRANELISP_LIB.
    lib_dirs: Vec<PathBuf>,
    /// Use the workspace stdlib/ directory for CRANELISP_LIB.
    use_workspace_stdlib: bool,
    /// Use the workspace target/debug/ for CRANELISP_PLATFORM_PATH.
    use_workspace_platforms: bool,
    /// Hard wall-clock cap.
    timeout: Duration,
    address_space_limit: Option<u64>,
    file_size_limit: Option<u64>,
}

impl Cranelisp {
    /// Construct a fresh builder backed by a per-test `tempfile::TempDir`.
    pub fn new() -> Self {
        let tmpdir = tempfile::tempdir().expect("TempDir creation");
        Cranelisp {
            tmpdir,
            mode: Mode::Repl,
            stdin: String::new(),
            env: Vec::new(),
            env_remove: Vec::new(),
            linked_environment: None,
            linked_directory: None,
            stdin_unread_ok: false,
            cli_flags: Vec::new(),
            lib_dirs: Vec::new(),
            use_workspace_stdlib: false,
            use_workspace_platforms: false,
            timeout: Duration::from_secs(30),
            address_space_limit: None,
            file_size_limit: None,
        }
    }

    // === Mode (mutually exclusive) ============================================

    /// Run as REPL (default). Equivalent to no `--run`/`--link`.
    pub fn repl(mut self) -> Self {
        self.mode = Mode::Repl;
        self
    }

    /// Batch run via `--run <file>`.
    pub fn run(mut self, file: &str) -> Self {
        self.mode = Mode::Run(file.to_string());
        self
    }

    /// Compiler-run tests via `--test <file>` (repl/spec/00-cli-invocation.md §0.2.2).
    pub fn test(mut self, file: &str) -> Self {
        self.mode = Mode::Test(file.to_string());
        self
    }

    /// Link via `--link <file>` only — produces an executable, does not run it.
    pub fn link(mut self, file: &str) -> Self {
        self.mode = Mode::Link(file.to_string());
        self
    }

    /// Link via `--link <file>` and then exec the produced binary.
    ///
    /// On compiler success the entry-stem executable beside `file` is run and
    /// its status and output are returned; if it is absent, `try_output` is
    /// `Err(CrError::LinkedExecutableMissing)`. On compiler failure the
    /// compiler's own `CrOutput` is returned.
    pub fn link_then_run(mut self, file: &str) -> Self {
        self.mode = Mode::LinkThenRun(file.to_string());
        self
    }

    // === On-disk fixture composition =========================================

    /// Drop a file at `rel_path` under the per-test TempDir; creates parent dirs.
    pub fn file(self, rel_path: &str, contents: &str) -> Self {
        let full = self.tmpdir.path().join(rel_path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent)
                .unwrap_or_else(|e| panic!("create_dir_all {}: {e}", parent.display()));
        }
        fs::write(&full, contents).unwrap_or_else(|e| panic!("write {}: {e}", full.display()));
        self
    }

    /// Convenience: drop `user.cl` with the given contents (the conventional entry).
    pub fn user(self, contents: &str) -> Self {
        self.file("user.cl", contents)
    }

    /// Convenience: drop `prelude.cl` with the given contents at TempDir root.
    pub fn prelude(self, contents: &str) -> Self {
        self.file("prelude.cl", contents)
    }

    /// Materialise a named prelude variant from the catalogue.
    pub fn with_prelude(self, variant: PreludeVariant) -> Self {
        let Some(filename) = variant.fixture_filename() else {
            return self;
        };
        let src = workspace_root()
            .join("tests")
            .join("fixtures")
            .join("preludes")
            .join(filename);
        let contents = fs::read_to_string(&src)
            .unwrap_or_else(|e| panic!("read prelude fixture {}: {e}", src.display()));
        self.file("prelude.cl", &contents)
    }

    /// Copy `tests/fixtures/<src>` into TempDir at `<dst>`. Read-only on src.
    pub fn fixture(self, src: &str, dst: &str) -> Self {
        let from = workspace_root().join("tests").join("fixtures").join(src);
        if !from.exists() {
            panic!("fixture missing: {}", from.display());
        }
        let to = self.tmpdir.path().join(dst);
        if let Some(parent) = to.parent() {
            fs::create_dir_all(parent)
                .unwrap_or_else(|e| panic!("create_dir_all {}: {e}", parent.display()));
        }
        fs::copy(&from, &to)
            .unwrap_or_else(|e| panic!("copy {} -> {}: {e}", from.display(), to.display()));
        self
    }

    /// Recursive variant: copy `tests/fixtures/<src_dir>/` tree into `<dst_dir>/`.
    pub fn fixture_tree(self, src_dir: &str, dst_dir: &str) -> Self {
        let from = workspace_root()
            .join("tests")
            .join("fixtures")
            .join(src_dir);
        if !from.exists() {
            panic!("fixture tree missing: {}", from.display());
        }
        let to = self.tmpdir.path().join(dst_dir);
        copy_dir_recursive(&from, &to)
            .unwrap_or_else(|e| panic!("copy tree {} -> {}: {e}", from.display(), to.display()));
        self
    }

    // === TempDir introspection ==============================================

    /// Path to the per-test TempDir. Use this when a test needs to inject
    /// content into the TempDir via mechanisms outside the builder (e.g.,
    /// recursive copy from a workspace path). Read-only — the returned
    /// `PathBuf` is a snapshot; the underlying TempDir handle still lives
    /// on `self`.
    pub fn tmpdir_path(&self) -> PathBuf {
        self.tmpdir.path().to_path_buf()
    }

    // === Search-path & platform configuration ================================

    /// Add a directory under TempDir to `CRANELISP_LIB`.
    pub fn lib_dir(mut self, dir_under_tmpdir: &str) -> Self {
        self.lib_dirs
            .push(self.tmpdir.path().join(dir_under_tmpdir));
        self
    }

    /// **Gated escape hatch — only `tests/stdlib.rs` may legitimately call this.**
    /// Sets `CRANELISP_LIB` to the workspace `stdlib/` directory. Named
    /// verbosely so misuse is visible in PR review and `git grep` audits;
    /// stdlib conformance is the single named exception to the
    /// "tests must not depend on stdlib" rule (root `AGENTS.md`
    /// §"Design Principles" — Stdlib separation).
    pub fn use_workspace_stdlib_for_stdlib_conformance_only(mut self) -> Self {
        self.use_workspace_stdlib = true;
        self
    }

    /// Sets `CRANELISP_PLATFORM_PATH` to the workspace `target/debug/` so the
    /// child can `dlopen` the workspace platform DLLs (`stdio`, `test-capture`).
    pub fn use_workspace_platforms(mut self) -> Self {
        self.use_workspace_platforms = true;
        self
    }

    // === Stdin ==============================================================

    /// Pipe a literal string to the child's stdin.
    pub fn stdin(mut self, lines: &str) -> Self {
        self.stdin = lines.to_string();
        self
    }

    /// Pipe a slice of lines joined by `\n` (with a trailing newline).
    pub fn stdin_lines(mut self, lines: &[&str]) -> Self {
        let mut s = lines.join("\n");
        s.push('\n');
        self.stdin = s;
        self
    }

    // === Environment & flags ================================================

    /// Append a `(key, val)` to the child's env. Last write wins.
    pub fn env(mut self, key: &str, val: &str) -> Self {
        self.env.push((key.to_string(), val.to_string()));
        self
    }

    /// Run the linked executable with only these values, independently of link-time settings.
    pub fn linked_environment(mut self, values: &[(&str, &str)]) -> Self {
        self.linked_environment = Some(
            values
                .iter()
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .collect(),
        );
        self
    }

    /// Run the linked executable in an owned subdirectory of this case's tempdir.
    pub fn linked_directory(mut self, relative: &str) -> Self {
        let directory = self.tmpdir.path().join(relative);
        std::fs::create_dir_all(&directory).expect("linked directory");
        self.linked_directory = Some(directory);
        self
    }

    /// Remove `key` from the child's inherited environment. Use for
    /// presence-gated vars a test must pin OFF regardless of the ambient
    /// runner env (see the `env_remove` field doc).
    pub fn env_remove(mut self, key: &str) -> Self {
        self.env_remove.push(key.to_string());
        self
    }

    /// Make the embedded agent's provider genuinely UNREACHABLE regardless of
    /// the runner's ambient environment: strip every var that
    /// `src/agent/provider.rs::build_anthropic_state` reads as the reachability
    /// gate — `ANTHROPIC_API_KEY`, its `CRANELISP_AGENT_KEY` alias, and the
    /// `CRANELISP_AGENT_MODEL` model-id. A dev machine with an ambient
    /// `ANTHROPIC_API_KEY` (+ model) would otherwise make a test that FORCES the
    /// anthropic provider go live (a real network attempt), so "no provider ⇒
    /// dormant" would be false. Use for every agent test whose contract is
    /// "dormant / no provider reachable" (the `/ask` dormant notice and the pure
    /// `/context` harvest dumps). Harness hermeticity fix, S106 close.
    pub fn without_agent_provider(self) -> Self {
        self.env_remove("ANTHROPIC_API_KEY")
            .env_remove("CRANELISP_AGENT_KEY")
            .env_remove("CRANELISP_AGENT_MODEL")
    }

    /// Declare that this child is EXPECTED to exit before reading its piped
    /// stdin, so an `EPIPE` on the harness's stdin write is an outcome of the
    /// guarded behaviour rather than a harness failure.
    ///
    /// Use for children whose contract is "reject the invocation and exit
    /// immediately" — e.g. `--yes` / `-y` on a non-agent build (`repl/spec.md`
    /// §0.6.2), which exits 1 with a usage hint BEFORE the REPL reads a line.
    /// Whether the write lands first is pure scheduling: focused the write
    /// wins, under full-suite load the child's exit wins and the pipe is
    /// already closed. That is a real ordering race in the harness usage, and
    /// this opt-in removes it by making BOTH interleavings the same observation
    /// — the assertions then run against the child's real exit status and
    /// stderr either way (FIXME 0911).
    ///
    /// Deliberately NOT a blanket swallow: without this opt-in an `EPIPE`
    /// against a child that SHOULD have consumed its input stays
    /// `CrError::StdinWriteFailed`, because there it means the child died and
    /// the test's premise is void.
    pub fn expects_exit_without_reading_stdin(mut self) -> Self {
        self.stdin_unread_ok = true;
        self
    }

    /// Append a raw CLI flag passed to the cranelisp binary. Escape hatch.
    pub fn cli_flag(mut self, flag: &str) -> Self {
        self.cli_flags.push(flag.to_string());
        self
    }

    /// Bound the executing child's virtual address space in bytes (Linux only).
    /// The limit is installed with `setrlimit(RLIMIT_AS)` between fork and exec.
    /// In LinkThenRun mode only the linked executable is bounded; the linker
    /// and compiler remain unrestricted. A control must establish that startup,
    /// compilation and thread creation fit before interpreting an allocation failure.
    #[cfg(target_os = "linux")]
    pub fn address_space_limit(mut self, bytes: u64) -> Self {
        self.address_space_limit = Some(bytes);
        self
    }

    /// Refuse compiler writes beyond this size, reporting EFBIG instead of
    /// ending on SIGXFSZ. Existing files may be larger. Linked output is not run
    /// under the limit; this control observes source persistence (WS8).
    #[cfg(unix)]
    pub fn file_size_limit(mut self, bytes: u64) -> Self {
        self.file_size_limit = Some(bytes);
        self
    }

    /// Override the hard wall-clock cap (default 30s).
    /// A timeout retains stderr in `CrError::TimeoutCaptured` for ordinary output.
    pub fn timeout(mut self, dur: Duration) -> Self {
        self.timeout = dur;
        self
    }

    // === Run ================================================================

    /// Materialise the invocation, spawn the child, capture output.
    /// Panics on any `CrError` (binary missing, spawn fail, timeout, IO).
    pub fn output(self) -> CrOutput {
        match self.try_output() {
            Ok(out) => out,
            Err(e) => panic!("Cranelisp::output failed: {e}"),
        }
    }

    /// Non-panicking variant — returns the `CrError` instead.
    pub fn try_output(self) -> Result<CrOutput, CrError> {
        let invocation = self.materialise();
        invocation.spawn_and_capture()
    }

    /// Capture a REPL answer by the configured bound, then allow one second
    /// for diagnostics before stopping the child. Status is not an exit claim;
    /// absence of `answer` in stdout is the caller's timeout assertion.
    /// `elapsed` records the answer observation, or the elapsed bound if absent.
    pub fn output_until_answer(self, answer: &str) -> CrOutput {
        assert!(matches!(self.mode, Mode::Repl));
        self.materialise()
            .spawn_until_answer(answer)
            .unwrap_or_else(|e| panic!("Cranelisp::output_until_answer failed: {e}"))
    }

    /// Run the REPL through `stages`, each gated on its prompt: a `Line` is
    /// sent only after the previous turn's prompt has been printed, so a
    /// `Write` between two lines lands while the REPL is idle, after the
    /// previous turn's file-watcher poll. Stdin closes after the last stage.
    /// A `/sh` turn cannot make such a write, because its own turn polls.
    /// Leading `WriteAfterSpawn` stages land during startup, before the first
    /// prompt is awaited. Panics on any `CrError`, as [`Cranelisp::output`] does.
    pub fn staged_output(self, stages: &[Stage]) -> CrOutput {
        assert!(
            matches!(self.mode, Mode::Repl),
            "staged_output drives the REPL"
        );
        match self.materialise().spawn_staged(stages) {
            Ok(out) => out,
            Err(e) => panic!("Cranelisp::staged_output failed: {e}"),
        }
    }

    /// Materialise the invocation snapshot just before spawn.
    fn materialise(self) -> CrInvocationOwned {
        // Lane-aware resolution (FIXME 0615): honor CARGO_TARGET_DIR so the
        // isolated agent lane execs its own binary and can never clobber the
        // default `target/debug/cranelisp`.
        let binary = binary_path();

        let mut args: Vec<String> = Vec::new();
        let mode_post: Option<(PathBuf, bool)> = match &self.mode {
            Mode::Repl => None,
            Mode::Run(file) => {
                args.push("--run".to_string());
                args.push(file.clone());
                None
            }
            Mode::Test(file) => {
                args.push("--test".to_string());
                args.push(file.clone());
                None
            }
            Mode::Link(file) => {
                args.push("--link".to_string());
                args.push(file.clone());
                None
            }
            Mode::LinkThenRun(file) => {
                args.push("--link".to_string());
                args.push(file.clone());
                // repl/spec/00-cli-invocation.md §0.2.1.1: the default artifact
                // is the entry stem beside its source.
                let source = self.tmpdir.path().join(file);
                let mut name = source.file_stem().unwrap_or_default().to_os_string();
                name.push(std::env::consts::EXE_SUFFIX);
                Some((source.with_file_name(name), true))
            }
        };

        for f in &self.cli_flags {
            args.push(f.clone());
        }

        // Build env overlay.
        let mut env: Vec<(String, String)> = Vec::new();
        if !self.lib_dirs.is_empty() || self.use_workspace_stdlib {
            // Compose CRANELISP_LIB.
            let mut parts: Vec<OsString> = Vec::new();
            for d in &self.lib_dirs {
                parts.push(d.as_os_str().to_owned());
            }
            if self.use_workspace_stdlib {
                parts.push(workspace_root().join("stdlib").into_os_string());
            }
            // Use ':' as a separator; we expect single-dir use mostly.
            let joined = parts
                .iter()
                .map(|p| p.to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join(":");
            env.push(("CRANELISP_LIB".to_string(), joined));
        }
        if self.use_workspace_platforms {
            env.push((
                "CRANELISP_PLATFORM_PATH".to_string(),
                workspace_root()
                    .join("target")
                    .join("debug")
                    .to_string_lossy()
                    .into_owned(),
            ));
        }
        for (k, v) in self.env {
            env.push((k, v));
        }

        let cwd = self.tmpdir.path().to_path_buf();

        CrInvocationOwned {
            binary,
            args,
            cwd,
            env,
            env_remove: self.env_remove,
            stdin: self.stdin,
            stdin_unread_ok: self.stdin_unread_ok,
            timeout: self.timeout,
            address_space_limit: self.address_space_limit,
            file_size_limit: self.file_size_limit,
            tmpdir: self.tmpdir,
            link_then_run: mode_post,
            linked_environment: self.linked_environment,
            linked_directory: self.linked_directory,
        }
    }
}

impl Default for Cranelisp {
    fn default() -> Self {
        Self::new()
    }
}

/// One step of a prompt-gated REPL session; see [`Cranelisp::staged_output`].
#[derive(Clone, Copy)]
pub enum Stage<'a> {
    /// Send one complete input line, then wait for the REPL's next prompt.
    Line(&'a str),
    /// Repeat a prompt-gated command until its output contains the given text,
    /// bounded by the child timeout. Used to await asynchronous index results.
    LineUntilOutput(&'a str, &'a str),
    /// Write the bytes to a path under the TempDir while the REPL waits at
    /// its prompt.
    Write(&'a str, &'a [u8]),
    /// Remove a test-owned file while the REPL waits at its prompt.
    Remove(&'a str),
    /// Rename a test-owned file within the TempDir at the prompt.
    Rename(&'a str, &'a str),
    /// Observe the owned project while the child is idle at a prompt.
    /// An error terminates and reaps the child before the harness reports it.
    Observe(fn(&Path) -> Result<(), String>),
    /// Leave the REPL idle to allow filesystem events and save coalescing.
    Wait(Duration),
    /// End the REPL with this signal while it waits at its prompt. It is the
    /// last stage, and the captured status is the signal's.
    #[cfg(unix)]
    Signal(i32),
    /// Write the bytes to a path under the TempDir once the duration has
    /// passed since spawn, without waiting for a prompt. It places a save
    /// inside startup, which no prompt marks, so it may only precede every
    /// other stage. The placement is timed: a caller sizes its fixture so a
    /// missed window can only produce an outcome the cell accepts.
    WriteAfterSpawn(Duration, &'a str, &'a [u8]),
}

type Drained = (
    std::sync::Arc<std::sync::Mutex<Vec<u8>>>,
    std::thread::JoinHandle<()>,
);

/// Copy `stream` into a shared buffer on a reader thread, so the child never
/// blocks on a full pipe and the harness can inspect output before exit.
fn drain(mut stream: impl io::Read + Send + 'static) -> Drained {
    let buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let sink = buf.clone();
    let reader = std::thread::spawn(move || {
        let mut chunk = [0u8; 4096];
        while let Ok(n) = stream.read(&mut chunk) {
            if n == 0 {
                break;
            }
            sink.lock().unwrap().extend_from_slice(&chunk[..n]);
        }
    });
    (buf, reader)
}

// =============================================================================
// CrInvocation — public snapshot
// =============================================================================

/// The fully-resolved invocation snapshot. Constructed by `Cranelisp::output`
/// just before `Command::spawn`. Kept as a separate type so the spawn step
/// is testable in isolation (does the right argv get assembled?).
#[derive(Debug, Clone)]
pub struct CrInvocation {
    /// Path to `target/debug/cranelisp`.
    pub binary: PathBuf,
    /// Argv (excluding `argv[0]`).
    pub args: Vec<String>,
    /// Working directory the child sees (== project_root from its perspective).
    pub cwd: PathBuf,
    /// Environment overlay applied on top of the parent's env.
    pub env: Vec<(String, String)>,
    /// Stdin to pipe.
    pub stdin: String,
    /// Hard wall-clock cap for the child run.
    pub timeout: Duration,
}

/// Internal owned form: holds the TempDir handle until `CrOutput` takes it.
struct CrInvocationOwned {
    binary: PathBuf,
    args: Vec<String>,
    cwd: PathBuf,
    env: Vec<(String, String)>,
    env_remove: Vec<String>,
    linked_environment: Option<Vec<(String, String)>>,
    linked_directory: Option<PathBuf>,
    stdin: String,
    /// See [`Cranelisp::expects_exit_without_reading_stdin`].
    stdin_unread_ok: bool,
    timeout: Duration,
    address_space_limit: Option<u64>,
    file_size_limit: Option<u64>,
    tmpdir: tempfile::TempDir,
    /// If Some, after the child completes successfully, exec the produced
    /// binary; its absence is `CrError::LinkedExecutableMissing`.
    link_then_run: Option<(PathBuf, bool)>,
}

fn apply_address_space_limit(cmd: &mut Command, limit: Option<u64>) {
    #[cfg(target_os = "linux")]
    if let Some(bytes) = limit {
        use std::os::unix::process::CommandExt;
        // Only the async-signal-safe setrlimit call runs in the forked child.
        unsafe {
            cmd.pre_exec(move || {
                let bound = libc::rlimit {
                    rlim_cur: bytes as libc::rlim_t,
                    rlim_max: bytes as libc::rlim_t,
                };
                if libc::setrlimit(libc::RLIMIT_AS, &bound) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (cmd, limit);
}

impl CrInvocationOwned {
    fn spawn_until_answer(self, answer: &str) -> Result<CrOutput, CrError> {
        let started = Instant::now();
        let mut child = self.command().spawn().map_err(CrError::SpawnFailed)?;
        let stdout = drain(child.stdout.take().expect("piped stdout"));
        let stderr = drain(child.stderr.take().expect("piped stderr"));
        let mut stdin = child.stdin.take().expect("piped stdin");
        stdin
            .write_all(self.stdin.as_bytes())
            .map_err(CrError::StdinWriteFailed)?;
        drop(stdin);
        let mut answered_at = None;
        loop {
            if answered_at.is_none()
                && String::from_utf8_lossy(&stdout.0.lock().unwrap()).contains(answer)
            {
                answered_at = Some(Instant::now());
            }
            if child.try_wait().map_err(CrError::SpawnFailed)?.is_some()
                || answered_at.is_some_and(|at| at.elapsed() >= Duration::from_secs(1))
                || (answered_at.is_none() && started.elapsed() >= self.timeout)
            {
                break;
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        let _ = child.kill();
        let status = child.wait().map_err(CrError::SpawnFailed)?;
        let collect = |(buf, reader): Drained| {
            let _ = reader.join();
            String::from_utf8_lossy(&buf.lock().unwrap()).into_owned()
        };
        let stdout = collect(stdout);
        let stderr = collect(stderr);
        assert_no_concrete_instance_demand(&stdout, &stderr);
        Ok(CrOutput {
            status,
            stdout,
            stderr,
            elapsed: answered_at.map_or(started.elapsed(), |at| at - started),
            linked_execution_elapsed: None,
            linked_stderr: None,
            tmpdir: self.tmpdir.path().to_path_buf(),
            _td: Some(self.tmpdir),
        })
    }

    /// The child command with all three standard streams piped.
    fn command(&self) -> Command {
        let mut cmd = Command::new(&self.binary);
        cmd.current_dir(&self.cwd)
            .args(&self.args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        for k in &self.env_remove {
            cmd.env_remove(k);
        }
        for (k, v) in &self.env {
            cmd.env(k, v);
        }
        if self.link_then_run.is_none() {
            apply_address_space_limit(&mut cmd, self.address_space_limit);
        }
        #[cfg(unix)]
        if let Some(bytes) = self.file_size_limit {
            use std::os::unix::process::CommandExt;
            unsafe {
                cmd.pre_exec(move || {
                    libc::signal(libc::SIGXFSZ, libc::SIG_IGN);
                    let bound = libc::rlimit {
                        rlim_cur: bytes,
                        rlim_max: bytes,
                    };
                    if libc::setrlimit(libc::RLIMIT_FSIZE, &bound) != 0 {
                        return Err(std::io::Error::last_os_error());
                    }
                    Ok(())
                });
            }
        }
        cmd
    }

    /// Run a REPL child through `stages`, keeping its stdin open between
    /// lines; see [`Cranelisp::staged_output`].
    fn spawn_staged(self, stages: &[Stage]) -> Result<CrOutput, CrError> {
        assert!(
            self.stdin.is_empty() && self.link_then_run.is_none(),
            "staged_output drives the REPL's stdin itself: no `.stdin` and no batch mode"
        );
        let timed = stages
            .iter()
            .take_while(|stage| matches!(stage, Stage::WriteAfterSpawn(..)))
            .count();
        let (timed, stages) = stages.split_at(timed);
        assert!(
            !stages
                .iter()
                .any(|stage| matches!(stage, Stage::WriteAfterSpawn(..))),
            "Stage::WriteAfterSpawn must precede every other stage"
        );
        if !self.binary.exists() {
            return Err(CrError::BinaryNotFound(self.binary.clone()));
        }
        let started = Instant::now();
        let deadline = started + self.timeout;
        let mut child = self.command().spawn().map_err(CrError::SpawnFailed)?;
        let mut stdin = child.stdin.take().expect("piped stdin");
        let stdout = drain(child.stdout.take().expect("piped stdout"));
        let stderr = drain(child.stderr.take().expect("piped stderr"));

        // A fresh-form prompt, `<compile>+<eval>ms; <module>> `
        // (src/repl/mod.rs::prompt_string). A line that leaves a form open
        // gets a continuation prompt instead, which this does not count.
        let prompt = Regex::new(r"\d+\+\d+ms; \S+> ").expect("prompt regex");
        let mut prompts = 1;
        // Returns false once the child has exited, so no further prompt can come.
        let await_prompts = |child: &mut std::process::Child, n: usize| loop {
            let text = String::from_utf8_lossy(&stdout.0.lock().unwrap()).into_owned();
            if prompt.find_iter(&text).count() >= n {
                return Ok(true);
            }
            match child.try_wait() {
                Ok(Some(_)) => return Ok(false),
                Ok(None) if Instant::now() >= deadline => {
                    let _ = child.kill();
                    let _ = child.wait();
                    assert_no_concrete_instance_demand(
                        &String::from_utf8_lossy(&stdout.0.lock().unwrap()),
                        &String::from_utf8_lossy(&stderr.0.lock().unwrap()),
                    );
                    return Err(CrError::Timeout(self.timeout));
                }
                Ok(None) => std::thread::sleep(Duration::from_millis(10)),
                Err(e) => return Err(CrError::SpawnFailed(e)),
            }
        };

        let write = |rel: &str, bytes: &[u8]| {
            let path = self.cwd.join(rel);
            fs::write(&path, bytes)
                .unwrap_or_else(|e| panic!("staged write {}: {e}", path.display()));
        };
        for stage in timed {
            if let Stage::WriteAfterSpawn(delay, rel, bytes) = stage {
                std::thread::sleep((started + *delay).saturating_duration_since(Instant::now()));
                write(rel, bytes);
            }
        }

        let mut live = await_prompts(&mut child, prompts)?;
        for stage in stages {
            if !live {
                break;
            }
            match stage {
                Stage::Line(line) | Stage::LineUntilOutput(line, _) => loop {
                    stdin
                        .write_all(format!("{line}\n").as_bytes())
                        .and_then(|()| stdin.flush())
                        .map_err(CrError::StdinWriteFailed)?;
                    prompts += 1;
                    live = await_prompts(&mut child, prompts)?;
                    let Stage::LineUntilOutput(_, expected) = stage else {
                        break;
                    };
                    let text = String::from_utf8_lossy(&stdout.0.lock().unwrap()).into_owned();
                    if !live || text.contains(expected) || Instant::now() >= deadline {
                        break;
                    }
                },
                Stage::Write(rel, bytes) => write(rel, bytes),
                Stage::Remove(rel) => fs::remove_file(self.cwd.join(rel))
                    .unwrap_or_else(|e| panic!("staged remove {rel}: {e}")),
                Stage::Rename(from, to) => fs::rename(self.cwd.join(from), self.cwd.join(to))
                    .unwrap_or_else(|e| panic!("staged rename {from} to {to}: {e}")),
                Stage::Observe(observe) => {
                    if let Err(message) = observe(&self.cwd) {
                        let _ = child.kill();
                        let _ = child.wait();
                        return Err(CrError::SpawnFailed(io::Error::other(message)));
                    }
                }
                Stage::Wait(delay) => std::thread::sleep(*delay),
                #[cfg(unix)]
                Stage::Signal(signal) => {
                    // SAFETY: the child is not reaped, so its id is still its own.
                    let sent = unsafe { libc::kill(child.id() as libc::pid_t, *signal) };
                    assert_eq!(sent, 0, "signal {signal} reaches the REPL");
                    live = false;
                }
                Stage::WriteAfterSpawn(..) => unreachable!("timed stages precede the rest"),
            }
        }
        drop(stdin);

        let status = loop {
            match child.try_wait() {
                Ok(Some(status)) => break status,
                Ok(None) if Instant::now() >= deadline => {
                    let _ = child.kill();
                    let _ = child.wait();
                    assert_no_concrete_instance_demand(
                        &String::from_utf8_lossy(&stdout.0.lock().unwrap()),
                        &String::from_utf8_lossy(&stderr.0.lock().unwrap()),
                    );
                    return Err(CrError::Timeout(self.timeout));
                }
                Ok(None) => std::thread::sleep(Duration::from_millis(20)),
                Err(e) => return Err(CrError::SpawnFailed(e)),
            }
        };
        let elapsed = started.elapsed();
        let collect = |(buf, reader): Drained| {
            let _ = reader.join();
            let bytes = std::mem::take(&mut *buf.lock().unwrap());
            String::from_utf8_lossy(&bytes).into_owned()
        };
        let stdout = collect(stdout);
        let stderr = collect(stderr);
        assert_no_concrete_instance_demand(&stdout, &stderr);
        let tmpdir_path = self.tmpdir.path().to_path_buf();
        Ok(CrOutput {
            status,
            stdout,
            stderr,
            elapsed,
            linked_execution_elapsed: None,
            linked_stderr: None,
            tmpdir: tmpdir_path,
            _td: Some(self.tmpdir),
        })
    }

    fn spawn_and_capture(self) -> Result<CrOutput, CrError> {
        if !self.binary.exists() {
            return Err(CrError::BinaryNotFound(self.binary.clone()));
        }

        let started = Instant::now();
        let mut child = self.command().spawn().map_err(CrError::SpawnFailed)?;

        if !self.stdin.is_empty() {
            let mut stdin = child.stdin.take().expect("piped stdin");
            match stdin.write_all(self.stdin.as_bytes()) {
                Ok(()) => {}
                // The child closed the pipe before reading. Only a caller that
                // declared this outcome expected gets to continue; for everyone
                // else the child died and the test's premise is void.
                Err(e) if e.kind() == io::ErrorKind::BrokenPipe && self.stdin_unread_ok => {}
                Err(e) => return Err(CrError::StdinWriteFailed(e)),
            }
            // Drop stdin to close the pipe so the child can EOF-out of REPL.
            drop(stdin);
        } else {
            // Close stdin so REPL exits on EOF.
            drop(child.stdin.take());
        }

        // Wait with timeout. Simple polling loop — keep it minimal.
        let deadline = started + self.timeout;
        loop {
            match child.try_wait() {
                Ok(Some(_status)) => break,
                Ok(None) => {
                    if Instant::now() >= deadline {
                        let _ = child.kill();
                        let output = child.wait_with_output().map_err(CrError::SpawnFailed)?;
                        assert_no_concrete_instance_demand(
                            &String::from_utf8_lossy(&output.stdout),
                            &String::from_utf8_lossy(&output.stderr),
                        );
                        return Err(CrError::TimeoutCaptured {
                            duration: self.timeout,
                            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
                        });
                    }
                    std::thread::sleep(Duration::from_millis(20));
                }
                Err(e) => return Err(CrError::SpawnFailed(e)),
            }
        }

        let output = child.wait_with_output().map_err(CrError::SpawnFailed)?;
        let elapsed = started.elapsed();

        assert_no_concrete_instance_demand(
            &String::from_utf8_lossy(&output.stdout),
            &String::from_utf8_lossy(&output.stderr),
        );
        let mut status = output.status;
        let mut stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        let mut stderr = String::from_utf8_lossy(&output.stderr).into_owned();

        // If link_then_run is set and link succeeded, exec the produced binary.
        // `elapsed` intentionally remains the compiler-child lifecycle interval;
        // this optional interval is only for the separately spawned executable.
        let mut linked_execution_elapsed = None;
        let mut linked_stderr_capture = None;
        if let Some((produced, _)) = &self.link_then_run {
            if status.success() {
                if !produced.exists() {
                    return Err(CrError::LinkedExecutableMissing(produced.clone()));
                }
                let started2 = Instant::now();
                let mut cmd2 = Command::new(produced);
                cmd2.current_dir(&self.cwd)
                    .stdin(Stdio::null())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped());
                if let Some(values) = &self.linked_environment {
                    cmd2.env_clear().envs(values.iter().map(|(k, v)| (k, v)));
                } else {
                    for k in &self.env_remove {
                        cmd2.env_remove(k);
                    }
                    for (k, v) in &self.env {
                        cmd2.env(k, v);
                    }
                }
                if let Some(directory) = &self.linked_directory {
                    cmd2.current_dir(directory);
                }
                apply_address_space_limit(&mut cmd2, self.address_space_limit);
                let mut linked_child = cmd2.spawn().map_err(CrError::SpawnFailed)?;
                let drain = |mut pipe: Box<dyn Read + Send>| {
                    std::thread::spawn(move || {
                        let mut bytes = Vec::new();
                        pipe.read_to_end(&mut bytes).map(|_| bytes)
                    })
                };
                let linked_stdout = drain(Box::new(linked_child.stdout.take().unwrap()));
                let linked_stderr = drain(Box::new(linked_child.stderr.take().unwrap()));
                while linked_child
                    .try_wait()
                    .map_err(CrError::SpawnFailed)?
                    .is_none()
                {
                    if started2.elapsed() >= self.timeout {
                        let _ = linked_child.kill();
                        let _ = linked_child.wait();
                        let stdout = linked_stdout
                            .join()
                            .unwrap()
                            .map_err(CrError::SpawnFailed)?;
                        let stderr = linked_stderr
                            .join()
                            .unwrap()
                            .map_err(CrError::SpawnFailed)?;
                        assert_no_concrete_instance_demand(
                            &String::from_utf8_lossy(&stdout),
                            &String::from_utf8_lossy(&stderr),
                        );
                        return Err(CrError::TimeoutCaptured {
                            duration: self.timeout,
                            stderr: String::from_utf8_lossy(&stderr).into_owned(),
                        });
                    }
                    std::thread::sleep(Duration::from_millis(20));
                }
                let out2 = std::process::Output {
                    status: linked_child.wait().map_err(CrError::SpawnFailed)?,
                    stdout: linked_stdout
                        .join()
                        .unwrap()
                        .map_err(CrError::SpawnFailed)?,
                    stderr: linked_stderr
                        .join()
                        .unwrap()
                        .map_err(CrError::SpawnFailed)?,
                };
                assert_no_concrete_instance_demand(
                    &String::from_utf8_lossy(&out2.stdout),
                    &String::from_utf8_lossy(&out2.stderr),
                );
                stdout.push_str(&String::from_utf8_lossy(&out2.stdout));
                linked_stderr_capture = Some(String::from_utf8_lossy(&out2.stderr).into_owned());
                stderr.push_str(linked_stderr_capture.as_ref().unwrap());
                status = out2.status;
                linked_execution_elapsed = Some(started2.elapsed());
            }
        }

        let tmpdir_path = self.tmpdir.path().to_path_buf();
        Ok(CrOutput {
            status,
            stdout,
            stderr,
            elapsed,
            linked_execution_elapsed,
            linked_stderr: linked_stderr_capture,
            tmpdir: tmpdir_path,
            _td: Some(self.tmpdir),
        })
    }
}

// =============================================================================
// CrOutput — captured outcome
// =============================================================================

/// Captured outcome of a Cranelisp child process.
pub struct CrOutput {
    pub status: ExitStatus,
    pub stdout: String,
    pub stderr: String,
    /// Whole compiler-child lifecycle through completion. This deliberately
    /// excludes the separately spawned executable from [`Cranelisp::link_then_run`].
    pub elapsed: Duration,
    /// Duration of only the executable spawned by [`Cranelisp::link_then_run`].
    /// `None` when no produced executable was run (including failed linking).
    pub linked_execution_elapsed: Option<Duration>,
    /// Stderr of only the produced executable, excluding link-time diagnostics.
    pub linked_stderr: Option<String>,
    pub tmpdir: PathBuf,
    /// Held internally so cleanup runs on drop.
    _td: Option<tempfile::TempDir>,
}

impl CrOutput {
    /// Execute an artifact in this output's live fixture directory, capturing it
    /// with the existing timeout control and a Linux address-space limit.
    pub fn run_executable(
        &self,
        relative_path: &str,
        timeout: Duration,
        address_space_bytes: u64,
    ) -> Result<CrOutput, CrError> {
        CrInvocationOwned {
            binary: self.tmpdir.join(relative_path),
            args: Vec::new(),
            cwd: self.tmpdir.clone(),
            env: Vec::new(),
            env_remove: Vec::new(),
            linked_environment: None,
            linked_directory: None,
            stdin: String::new(),
            stdin_unread_ok: false,
            timeout,
            address_space_limit: Some(address_space_bytes),
            file_size_limit: None,
            tmpdir: tempfile::tempdir().map_err(CrError::SpawnFailed)?,
            link_then_run: None,
        }
        .spawn_and_capture()
    }

    // === Exit-code shortcuts ================================================

    /// Assert the child exited with code 0.
    pub fn assert_ok(self) -> Self {
        if !self.status.success() {
            panic!(
                "expected exit 0, got status={:?}\nstdout:\n{}\nstderr:\n{}",
                self.status, self.stdout, self.stderr
            );
        }
        self
    }

    /// Assert the child exited with a specific code.
    pub fn assert_exit(self, code: i32) -> Self {
        match self.status.code() {
            Some(c) if c == code => self,
            other => panic!(
                "expected exit {code}, got {:?}\nstdout:\n{}\nstderr:\n{}",
                other, self.stdout, self.stderr
            ),
        }
    }

    /// Assert the child terminated by signal (no exit code, e.g. SIGSEGV).
    pub fn assert_signaled(self) -> Self {
        if self.status.code().is_some() {
            panic!(
                "expected signal termination, got exit {:?}\nstdout:\n{}\nstderr:\n{}",
                self.status.code(),
                self.stdout,
                self.stderr
            );
        }
        self
    }

    // === Stdout assertions ==================================================

    /// Assert stdout equals expected exactly.
    pub fn assert_stdout_eq(self, expected: &str) -> Self {
        if self.stdout != expected {
            panic!(
                "stdout mismatch\nexpected:\n{}\nactual:\n{}",
                expected, self.stdout
            );
        }
        self
    }

    /// Assert stdout contains the literal substring.
    pub fn assert_stdout_contains(self, needle: &str) -> Self {
        if !self.stdout.contains(needle) {
            panic!(
                "stdout missing expected substring '{}'\nstdout:\n{}",
                needle, self.stdout
            );
        }
        self
    }

    /// Assert stdout contains EVERY substring in `needles`. Tightens the
    /// `out.stdout.contains(a) && out.stdout.contains(b)` pattern into a
    /// single assertion with a uniform error message that names the missing
    /// needle (vs. `assert!(... && ...)` which only reports the conjunction).
    pub fn assert_stdout_contains_all(self, needles: &[&str]) -> Self {
        for needle in needles {
            if !self.stdout.contains(needle) {
                panic!(
                    "stdout missing expected substring '{}' (of {} needles: {:?})\nstdout:\n{}",
                    needle,
                    needles.len(),
                    needles,
                    self.stdout
                );
            }
        }
        self
    }

    /// Assert stdout does NOT contain the substring. Negative-coverage
    /// counterpart to `assert_stdout_contains`.
    pub fn assert_stdout_does_not_contain(self, needle: &str) -> Self {
        if self.stdout.contains(needle) {
            panic!(
                "stdout unexpectedly contains '{}'\nstdout:\n{}",
                needle, self.stdout
            );
        }
        self
    }

    /// L-N2 — the no-internal-artifacts sweep (S102; `tests/plan/
    /// coverage-audit-s101.md` §2.4 L-N2, curing miss-pattern P6). Asserts
    /// captured stdout carries NONE of the known internal-artifact shapes
    /// that leak into diagnostics: Rust Debug reprs (`FQSymbol {`,
    /// `ModuleFullPath(`, `Symbol(`), synthetic wrapper names (`__expr`,
    /// `__macro_`), the bogus `at 0..0` span, expansion-buffer internal
    /// spans (`1000###..`), and the `'...'` placeholder. Apply to any test
    /// that captures diagnostic output; it is a class guard, not a
    /// per-defect assertion. NOT yet a harness default — flipping it default
    /// is assessed after the S102 Block-A5 fixes land (qa plan §1.4).
    pub fn assert_no_internal_artifacts(self) -> Self {
        const NEEDLES: &[&str] = &[
            "FQSymbol {",
            "ModuleFullPath(",
            "Symbol(",
            "__expr",
            "(expression)",
            "__macro_",
            "(macro ",
            "at 0..0",
            "'...'",
        ];
        for needle in NEEDLES {
            if self.stdout.contains(needle) {
                panic!(
                    "stdout leaks internal artifact '{}' (L-N2 no-internal-artifacts \
                     sweep; tests/plan/coverage-audit-s101.md §2.4)\nstdout:\n{}",
                    needle, self.stdout
                );
            }
        }
        // Expansion-buffer internal spans: `1000###..` (macro-expansion
        // offsets rebased at 1_000_000+) — first real use of the regex leg.
        let internal_span = Regex::new(r"1000\d{3,}\.\.").unwrap();
        if internal_span.is_match(&self.stdout) {
            panic!(
                "stdout leaks an internal expansion-buffer span (regex `1000\\d{{3,}}..`) \
                 (L-N2 sweep)\nstdout:\n{}",
                self.stdout
            );
        }
        self
    }

    /// Assert stdout matches the given pre-compiled regex.
    pub fn assert_stdout_matches(self, re: &Regex) -> Self {
        if !re.is_match(&self.stdout) {
            panic!(
                "stdout does not match regex {:?}\nstdout:\n{}",
                re.as_str(),
                self.stdout
            );
        }
        self
    }

    // === Stderr assertions ==================================================

    /// **Spec-correct check**: when no `CRANELISP_*_TRACE` env var is set
    /// (the harness default), stderr MUST be empty per `repl/spec.md §5.1`.
    pub fn assert_stderr_empty(self) -> Self {
        if !self.stderr.is_empty() {
            panic!(
                "expected empty stderr (spec: repl/spec.md §5.1)\nstderr:\n{}",
                self.stderr
            );
        }
        self
    }

    /// Assert stderr contains the literal substring.
    pub fn assert_stderr_contains(self, needle: &str) -> Self {
        if !self.stderr.contains(needle) {
            panic!(
                "stderr missing expected substring '{}'\nstderr:\n{}",
                needle, self.stderr
            );
        }
        self
    }

    // === Snapshot / golden ==================================================

    /// Compare against `tests/fixtures/golden/<name>.txt` exactly.
    /// Updates with `CRANELISP_TEST_UPDATE_GOLDENS=1`.
    pub fn assert_golden(self, name: &str) -> Self {
        let path = workspace_root()
            .join("tests")
            .join("fixtures")
            .join("golden")
            .join(format!("{name}.txt"));
        if std::env::var("CRANELISP_TEST_UPDATE_GOLDENS")
            .ok()
            .as_deref()
            == Some("1")
        {
            if let Some(p) = path.parent() {
                fs::create_dir_all(p).expect("create golden dir");
            }
            fs::write(&path, &self.stdout).expect("write golden");
            return self;
        }
        let expected = fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("golden missing at {}: {e}", path.display()));
        if expected != self.stdout {
            panic!(
                "golden '{name}' mismatch\nexpected:\n{}\nactual:\n{}",
                expected, self.stdout
            );
        }
        self
    }

    /// Compare against the golden after applying each regex as a mask
    /// (every match replaced with the regex's literal source string).
    /// Use for output containing pointer addresses, timing, etc.
    pub fn assert_golden_masked(self, name: &str, masks: &[&Regex]) -> Self {
        let mut masked = self.stdout.clone();
        for re in masks {
            masked = re.replace_all(&masked, re.as_str()).into_owned();
        }
        let path = workspace_root()
            .join("tests")
            .join("fixtures")
            .join("golden")
            .join(format!("{name}.txt"));
        if std::env::var("CRANELISP_TEST_UPDATE_GOLDENS")
            .ok()
            .as_deref()
            == Some("1")
        {
            if let Some(p) = path.parent() {
                fs::create_dir_all(p).expect("create golden dir");
            }
            fs::write(&path, &masked).expect("write golden");
            return self;
        }
        let expected = fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("golden missing at {}: {e}", path.display()));
        if expected != masked {
            panic!(
                "golden '{name}' (masked) mismatch\nexpected:\n{}\nactual:\n{}",
                expected, masked
            );
        }
        self
    }

    // === Tmpdir inspection ==================================================

    /// Read a file under the per-test TempDir. Panics if missing.
    pub fn read_tmp(&self, rel_path: &str) -> String {
        let full = self.tmpdir.join(rel_path);
        fs::read_to_string(&full).unwrap_or_else(|e| panic!("read_tmp {}: {e}", full.display()))
    }

    /// Test whether a path exists under the per-test TempDir.
    pub fn tmp_exists(&self, rel_path: &str) -> bool {
        self.tmpdir.join(rel_path).exists()
    }

    // === Cache-hit pattern (run binary twice in same TempDir) ==============

    /// Re-launch a fresh `Cranelisp` builder bound to the same TempDir,
    /// preserving the prior invocation's on-disk state (notably
    /// `.cranelisp-cache/`). Used to test cache-hit behaviour.
    ///
    /// The TempDir handle transfers from the consumed `CrOutput` into
    /// the new `Cranelisp`; `first.tmpdir` becomes invalid after the
    /// `run_again()` call.
    pub fn run_again(mut self) -> Cranelisp {
        let td = self
            ._td
            .take()
            .expect("run_again: TempDir already consumed");
        Cranelisp {
            tmpdir: td,
            mode: Mode::Repl,
            stdin: String::new(),
            env: Vec::new(),
            env_remove: Vec::new(),
            linked_environment: None,
            linked_directory: None,
            stdin_unread_ok: false,
            cli_flags: Vec::new(),
            lib_dirs: Vec::new(),
            use_workspace_stdlib: false,
            use_workspace_platforms: false,
            timeout: Duration::from_secs(30),
            address_space_limit: None,
            file_size_limit: None,
        }
    }
}

// =============================================================================
// Internal helpers
// =============================================================================

/// The checked-out workspace root. `pub` so sibling harness modules
/// (`helpers::marginal`) resolve fixtures and `CRANELISP_LIB` the same way.
pub fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// Resolve the compiled `cranelisp` binary, honoring `CARGO_TARGET_DIR`.
///
/// FIXME 0615 — agent-lane binary-provenance race. A `--features agent` build
/// clobbers the shared `target/debug/cranelisp` mid-suite, so a feature-OFF
/// guard (`agent_flag_errors_on_non_agent_build`) can spawn an agent-capable
/// binary and mis-assert. The cure is target-dir isolation by construction: the
/// agent lane runs under `CARGO_TARGET_DIR=target/agent`
/// (`tests/scripts/run-agent-lane.sh`), and its tests must exec THAT lane's
/// binary — never the default `target/debug/cranelisp`. Cargo/nextest propagate
/// the exported `CARGO_TARGET_DIR` into the test process env, so resolving the
/// binary root from it makes each lane exec its own binary; with the var unset
/// (the default suite) the path is `target/debug/cranelisp`, byte-identical to
/// the pre-fix behaviour.
///
/// `pub` so sibling harness modules (`helpers::marginal`) spawn the SAME lane's
/// binary rather than re-deriving the path and re-opening the 0615 race.
pub fn binary_path() -> PathBuf {
    // Baseline comparisons keep the saved compiler immutable while rebuilding tests.
    if let Some(binary) = std::env::var_os("CRANELISP_TEST_BINARY") {
        let binary = PathBuf::from(binary);
        assert!(
            binary.is_absolute(),
            "CRANELISP_TEST_BINARY must be absolute"
        );
        return binary;
    }
    let target_dir = match std::env::var_os("CARGO_TARGET_DIR") {
        Some(dir) if !dir.is_empty() => {
            let p = PathBuf::from(dir);
            if p.is_absolute() {
                p
            } else {
                workspace_root().join(p)
            }
        }
        _ => workspace_root().join("target"),
    };
    target_dir.join("debug").join("cranelisp")
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> io::Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let ty = entry.file_type()?;
        let from = entry.path();
        let to = dst.join(entry.file_name());
        if ty.is_dir() {
            copy_dir_recursive(&from, &to)?;
        } else if ty.is_file() {
            fs::copy(&from, &to)?;
        }
    }
    Ok(())
}

// =============================================================================
// Mode-equivalence helper — run one program through all six permutations
// =============================================================================
//
// Per the [current mode-canonicalisation guidance](../plan/PLAN.md#mode-canonicalisation--repl-is-the-canonical-surface-for-language-conformance) and
// `tests/plan/helpers-api.md §"Mode-equivalence helper"`. Use ONLY for the
// curated mode-equivalence subset in `tests/build_confidence.rs`. Bulk
// language-conformance tests use REPL canonical directly via the `Cranelisp`
// builder.

/// Canonical observation for one mode×cache permutation.
#[derive(Debug, Clone)]
pub struct PermutationOutcome {
    /// Mode + cache state label for diff messages.
    pub label: &'static str,
    /// Canonical Int observation. None on failure paths.
    pub observed: Option<i32>,
    /// Raw stdout.
    pub stdout: String,
    /// Raw stderr.
    pub stderr: String,
    /// Process / produced-binary exit code.
    pub exit_code: Option<i32>,
}

impl PermutationOutcome {
    fn diag(&self) -> String {
        format!(
            "[{}] observed={:?} exit={:?}\n  stdout: {}\n  stderr: {}",
            self.label,
            self.observed,
            self.exit_code,
            truncate(&self.stdout, 240),
            truncate(&self.stderr, 240),
        )
    }
}

/// All six permutations' observations.
#[derive(Debug)]
pub struct AllModesResult {
    pub repl_fresh: PermutationOutcome,
    pub repl_cached: PermutationOutcome,
    pub run_fresh: PermutationOutcome,
    pub run_cached: PermutationOutcome,
    pub link_fresh: PermutationOutcome,
    pub link_cached: PermutationOutcome,
}

impl AllModesResult {
    fn permutations(&self) -> [&PermutationOutcome; 6] {
        [
            &self.repl_fresh,
            &self.repl_cached,
            &self.run_fresh,
            &self.run_cached,
            &self.link_fresh,
            &self.link_cached,
        ]
    }

    /// Assert all six observations agree on the canonical Int. Panics
    /// with a per-permutation diff when any path diverges.
    pub fn assert_all_equivalent(self) -> Self {
        let observations: Vec<Option<i32>> =
            self.permutations().iter().map(|p| p.observed).collect();
        let baseline = observations[0];
        let all_match = observations.iter().all(|o| *o == baseline);
        if !all_match {
            let diag = self
                .permutations()
                .iter()
                .map(|p| p.diag())
                .collect::<Vec<_>>()
                .join("\n");
            panic!(
                "mode-equivalence divergence — six permutations did not agree\n{}",
                diag
            );
        }
        if baseline.is_none() {
            let diag = self
                .permutations()
                .iter()
                .map(|p| p.diag())
                .collect::<Vec<_>>()
                .join("\n");
            panic!(
                "mode-equivalence: all six permutations produced no canonical observation\n{}",
                diag
            );
        }
        self
    }

    /// Assert all six observations match the given expected Int.
    pub fn assert_all_equal(self, expected: i32) -> Self {
        let mut diverge = false;
        for p in self.permutations() {
            if p.observed != Some(expected) {
                diverge = true;
                break;
            }
        }
        if diverge {
            let diag = self
                .permutations()
                .iter()
                .map(|p| p.diag())
                .collect::<Vec<_>>()
                .join("\n");
            panic!(
                "mode-equivalence: expected all permutations to observe {expected}\n{}",
                diag
            );
        }
        self
    }
}

/// Run one program through all six mode×cache permutations.
///
/// Program shape: `(defn main [] expr-returning-Int)`. Use only for the
/// mode-equivalence subset (`tests/build_confidence.rs`). Bulk
/// language-conformance tests must NOT use this.
///
/// `prelude` selects the prelude variant; `PreludeVariant::TestStandard`
/// is the typical choice (gives operators `+`, `-`, `=`, etc.).
pub fn run_through_all_modes(program: &str, prelude: PreludeVariant) -> AllModesResult {
    let repl_fresh = run_repl_observation(program, prelude, "repl_fresh", /* fresh = */ true);
    let repl_cached =
        run_repl_observation(program, prelude, "repl_cached", /* fresh = */ false);
    let run_fresh = run_run_observation(program, prelude, "run_fresh", /* fresh = */ true);
    let run_cached = run_run_observation(program, prelude, "run_cached", /* fresh = */ false);
    let link_fresh = run_link_observation(program, prelude, "link_fresh", /* fresh = */ true);
    let link_cached =
        run_link_observation(program, prelude, "link_cached", /* fresh = */ false);

    AllModesResult {
        repl_fresh,
        repl_cached,
        run_fresh,
        run_cached,
        link_fresh,
        link_cached,
    }
}

// --- Per-mode permutation helpers -------------------------------------------

fn run_repl_observation(
    program: &str,
    prelude: PreludeVariant,
    label: &'static str,
    fresh: bool,
) -> PermutationOutcome {
    // Stdin shape: pipe the program followed by `(main)` so the REPL prints
    // `:primitives/Int N`, then EOF. The REPL auto-loads `user.cl` if present;
    // for mode-equivalence we do NOT materialise `user.cl` and instead pipe the
    // program directly so the observation is comparable to a freshly typed
    // session.
    let stdin = format!("{program}\n(main)\n");

    let cr = Cranelisp::new().repl().with_prelude(prelude).stdin(&stdin);

    let cr = if fresh {
        cr
    } else {
        // Cached path: run once first to populate the cache.
        let warm = cr.output();
        // Discard warm observation; re-spawn with the same TempDir.
        warm.run_again()
            .repl()
            .with_prelude_no_overwrite(prelude)
            .stdin(&stdin)
    };

    let out = cr.output();
    let observed = parse_repl_int(&out.stdout);
    PermutationOutcome {
        label,
        observed,
        stdout: out.stdout,
        stderr: out.stderr,
        exit_code: out.status.code(),
    }
}

fn run_run_observation(
    program: &str,
    prelude: PreludeVariant,
    label: &'static str,
    fresh: bool,
) -> PermutationOutcome {
    let cr = Cranelisp::new()
        .with_prelude(prelude)
        .run("user.cl")
        .user(program);

    let cr = if fresh {
        cr
    } else {
        let warm = cr.output();
        warm.run_again()
            .with_prelude_no_overwrite(prelude)
            .run("user.cl")
        // user.cl was already materialised by the warm builder; no need to re-write.
    };

    let out = cr.output();
    let observed = out.status.code();
    PermutationOutcome {
        label,
        observed,
        stdout: out.stdout,
        stderr: out.stderr,
        exit_code: out.status.code(),
    }
}

fn run_link_observation(
    program: &str,
    prelude: PreludeVariant,
    label: &'static str,
    fresh: bool,
) -> PermutationOutcome {
    let cr = Cranelisp::new()
        .with_prelude(prelude)
        .link_then_run("user.cl")
        .user(program);

    let cr = if fresh {
        cr
    } else {
        let warm = cr.output();
        warm.run_again()
            .with_prelude_no_overwrite(prelude)
            .link_then_run("user.cl")
    };

    let out = cr.output();
    let observed = out.status.code();
    PermutationOutcome {
        label,
        observed,
        stdout: out.stdout,
        stderr: out.stderr,
        exit_code: out.status.code(),
    }
}

// =============================================================================
// Output-equivalence harness — run one program through all run modes and assert
// byte-equivalent program STDOUT (not just the canonical Int).
// =============================================================================
//
// spec: spec/10-io.md §10.6.3 — Mode-Output Equivalence. A program's observable
// output (the stream of `print` effects) MUST be byte-for-byte identical across
// `--run` (JIT), a `--link`-produced standalone binary, and the REPL. This
// harness is the output-floor counterpart to `run_through_all_modes` (which
// compares only the canonical Int exit observation). Where that helper asks
// "do all modes agree on the value?", this one asks "do all modes emit the same
// observable bytes?".
//
// Program shape: a self-contained `main` that performs `print` effects and
// returns `IO _` (spec-conformant per §10.6 / 0318). The program's stdout under
// `--run` and `--link` is exactly the concatenation of its `print` outputs (no
// chrome). Under the REPL, the same effects interleave with the banner, the
// `N+Mms; user> ` prompts, and the `:Type value` value-echo; the harness strips
// that REPL chrome and compares the residual program output.

/// Canonical program-output observation for one mode×cache permutation.
#[derive(Debug, Clone)]
pub struct OutputPermutation {
    /// Mode + cache state label for diff messages.
    pub label: &'static str,
    /// The program's observable stdout (REPL chrome stripped for REPL modes).
    pub program_stdout: String,
    /// Raw stdout (pre-canonicalisation) for diagnostics.
    pub raw_stdout: String,
    /// Raw stderr.
    pub stderr: String,
    /// Process / produced-binary exit code.
    pub exit_code: Option<i32>,
}

impl OutputPermutation {
    fn diag(&self) -> String {
        format!(
            "[{}] program_stdout={:?} exit={:?}\n  raw_stdout: {}\n  stderr: {}",
            self.label,
            truncate(&self.program_stdout, 240),
            self.exit_code,
            truncate(&self.raw_stdout, 240),
            truncate(&self.stderr, 240),
        )
    }
}

/// All six permutations' program-output observations.
#[derive(Debug)]
pub struct AllModesOutput {
    pub repl_fresh: OutputPermutation,
    pub repl_cached: OutputPermutation,
    pub run_fresh: OutputPermutation,
    pub run_cached: OutputPermutation,
    pub link_fresh: OutputPermutation,
    pub link_cached: OutputPermutation,
}

impl AllModesOutput {
    fn permutations(&self) -> [&OutputPermutation; 6] {
        [
            &self.repl_fresh,
            &self.repl_cached,
            &self.run_fresh,
            &self.run_cached,
            &self.link_fresh,
            &self.link_cached,
        ]
    }

    /// Assert all six permutations emit byte-identical program stdout. Panics
    /// with a per-permutation diff when any mode diverges. This is the
    /// §10.6.3 Mode-Output Equivalence assertion.
    pub fn assert_output_equivalent(self) -> Self {
        let baseline = &self.run_fresh.program_stdout;
        let mut diverged = Vec::new();
        for p in self.permutations() {
            if &p.program_stdout != baseline {
                diverged.push(p.diag());
            }
        }
        if !diverged.is_empty() {
            panic!(
                "mode-output-equivalence divergence (spec/10-io.md §10.6.3) — \
                 program stdout was not byte-identical across all six \
                 mode×cache permutations.\nbaseline (run_fresh): {:?}\ndiverged:\n{}",
                truncate(baseline, 240),
                diverged.join("\n")
            );
        }
        self
    }

    /// Assert all six permutations emit exactly `expected` as the program's
    /// observable stdout.
    pub fn assert_output_eq(self, expected: &str) -> Self {
        let mut diverged = Vec::new();
        for p in self.permutations() {
            if p.program_stdout != expected {
                diverged.push(p.diag());
            }
        }
        if !diverged.is_empty() {
            panic!(
                "mode-output-equivalence: expected every permutation to emit {:?} \
                 (spec/10-io.md §10.6.3)\n{}",
                expected,
                diverged.join("\n")
            );
        }
        self
    }
}

/// Run one IO program through all six mode×cache permutations and capture each
/// mode's observable program stdout (REPL chrome stripped).
///
/// Program shape: `(defn main [] <io-expr>)` performing `print` effects and
/// returning `IO _`. The program is responsible for declaring whatever platform
/// it prints through; pass the platform via `use_workspace_platforms` semantics
/// (the harness always sets `CRANELISP_PLATFORM_PATH` to the workspace
/// `target/debug/`, since output-floor programs print through a workspace
/// platform DLL).
///
/// `prelude` selects the prelude variant.
pub fn run_through_all_modes_output(program: &str, prelude: PreludeVariant) -> AllModesOutput {
    let repl_fresh = run_repl_output(program, prelude, "repl_fresh", true);
    let repl_cached = run_repl_output(program, prelude, "repl_cached", false);
    let run_fresh = run_run_output(program, prelude, "run_fresh", true);
    let run_cached = run_run_output(program, prelude, "run_cached", false);
    let link_fresh = run_link_output(program, prelude, "link_fresh", true);
    let link_cached = run_link_output(program, prelude, "link_cached", false);

    AllModesOutput {
        repl_fresh,
        repl_cached,
        run_fresh,
        run_cached,
        link_fresh,
        link_cached,
    }
}

/// The line the REPL prints before it executes an `IO` expression
/// (repl/spec/01-display-format.md §1.2.1). U+2026, no `; ` prefix.
pub const REPL_IO_NOTICE: &str = "Executing IO…";

/// REPL stdout split into lines with every inline `N+Mms; <module>> ` prompt
/// fragment removed. The prompt is not newline-terminated, so the output that
/// follows it shares its line.
pub fn repl_output_lines(stdout: &str) -> Vec<String> {
    let prompt_re = Regex::new(r"\d+\+\d+ms; \w+> ").unwrap();
    prompt_re
        .replace_all(stdout, "")
        .lines()
        .map(str::to_string)
        .collect()
}

/// Strip REPL chrome (banner, prompts, the `Executing IO…` notice and
/// `:Type value` value-echo lines) from REPL stdout, leaving only the
/// program's `print` output.
fn strip_repl_chrome(stdout: &str) -> String {
    let mut out = String::new();
    let state_word = Regex::new(r"\b(active|dormant|off|not built in)\b").unwrap();
    let mut after_banner = false;
    for line in repl_output_lines(stdout) {
        // Only the line immediately after the startup banner is state chrome;
        // a program may print these same words later.
        if std::mem::take(&mut after_banner) && state_word.is_match(&line) {
            continue;
        }
        // Drop the startup banner.
        if line.starts_with("cranelisp REPL") {
            after_banner = true;
            continue;
        }
        // The notice is REPL presentation, not program output (§1.2.1). Exact
        // equality keeps a program line that merely contains it.
        if line == REPL_IO_NOTICE {
            continue;
        }
        // Drop the `:Type value` value-echo lines (REPL result display).
        if line.trim_start().starts_with(':') {
            continue;
        }
        out.push_str(&line);
        out.push('\n');
    }
    // Trim ALL trailing newlines: the line-join above plus the prompt-only
    // residual lines (a bare `N+Mms; user> ` prompt becomes an empty line) add
    // trailing blanks. Both `--run`/`--link` (via `trim_trailing_newline`) and
    // this path normalise trailing newlines identically, so internal effect
    // ordering is preserved while trailing chrome is dropped.
    while out.ends_with('\n') {
        out.pop();
    }
    out
}

fn run_repl_output(
    program: &str,
    prelude: PreludeVariant,
    label: &'static str,
    fresh: bool,
) -> OutputPermutation {
    let stdin = format!("{program}\n(main)\n");
    let cr = Cranelisp::new()
        .repl()
        .use_workspace_platforms()
        .with_prelude(prelude)
        .stdin(&stdin);
    let cr = if fresh {
        cr
    } else {
        let warm = cr.output();
        warm.run_again()
            .repl()
            .use_workspace_platforms()
            .with_prelude_no_overwrite(prelude)
            .stdin(&stdin)
    };
    let out = cr.output();
    OutputPermutation {
        label,
        program_stdout: strip_repl_chrome(&out.stdout),
        raw_stdout: out.stdout,
        stderr: out.stderr,
        exit_code: out.status.code(),
    }
}

fn run_run_output(
    program: &str,
    prelude: PreludeVariant,
    label: &'static str,
    fresh: bool,
) -> OutputPermutation {
    let cr = Cranelisp::new()
        .use_workspace_platforms()
        .with_prelude(prelude)
        .run("user.cl")
        .user(program);
    let cr = if fresh {
        cr
    } else {
        let warm = cr.output();
        warm.run_again()
            .use_workspace_platforms()
            .with_prelude_no_overwrite(prelude)
            .run("user.cl")
    };
    let out = cr.output();
    OutputPermutation {
        label,
        program_stdout: trim_trailing_newline(&out.stdout),
        raw_stdout: out.stdout,
        stderr: out.stderr,
        exit_code: out.status.code(),
    }
}

fn run_link_output(
    program: &str,
    prelude: PreludeVariant,
    label: &'static str,
    fresh: bool,
) -> OutputPermutation {
    let cr = Cranelisp::new()
        .use_workspace_platforms()
        .with_prelude(prelude)
        .link_then_run("user.cl")
        .user(program);
    let cr = if fresh {
        cr
    } else {
        let warm = cr.output();
        warm.run_again()
            .use_workspace_platforms()
            .with_prelude_no_overwrite(prelude)
            .link_then_run("user.cl")
    };
    let out = cr.output();
    OutputPermutation {
        label,
        program_stdout: trim_trailing_newline(&out.stdout),
        raw_stdout: out.stdout,
        stderr: out.stderr,
        exit_code: out.status.code(),
    }
}

/// Trim ALL trailing `\n` so `--run`/`--link` raw stdout (which carries the
/// `print` effect's trailing newline) compares equal to the REPL residual
/// (where trailing prompt-only lines and the line-join add trailing blanks,
/// stripped identically by `strip_repl_chrome`).
fn trim_trailing_newline(s: &str) -> String {
    s.trim_end_matches('\n').to_string()
}

// --- Internal parse + truncate helpers --------------------------------------

/// Extract the last `:primitives/Int N` value from REPL stdout.
fn parse_repl_int(stdout: &str) -> Option<i32> {
    let mut last: Option<i32> = None;
    for line in stdout.lines() {
        if let Some(rest) = line.split(":primitives/Int ").nth(1) {
            // Trim trailing prompt or whitespace.
            let candidate = rest
                .trim()
                .split(|c: char| !c.is_ascii_digit() && c != '-')
                .next()
                .unwrap_or("");
            if let Ok(n) = candidate.parse::<i32>() {
                last = Some(n);
            }
        }
    }
    last
}

fn truncate(s: &str, max: usize) -> String {
    if s.len() <= max {
        s.to_string()
    } else {
        format!("{}...<{} bytes truncated>", &s[..max], s.len() - max)
    }
}

// --- Cranelisp builder extension for cached permutations --------------------

impl Cranelisp {
    /// Like `with_prelude` but treats an existing `prelude.cl` in the cwd
    /// as authoritative — does not overwrite. Used by cached permutations
    /// where the warm run already materialised the prelude file.
    pub fn with_prelude_no_overwrite(self, variant: PreludeVariant) -> Self {
        if variant.fixture_filename().is_none() {
            return self;
        }
        let target = self.tmpdir.path().join("prelude.cl");
        if target.exists() {
            return self;
        }
        self.with_prelude(variant)
    }
}

// --- Test-authoring shortcuts for piped-REPL captures ----------------------
//
// These collapse the recurring `Cranelisp::new().repl().stdin(lines).output()`
// chain into a single call. Used by `tests/repl_*.rs` (introspection,
// lifecycle, negative) where the file's tests overwhelmingly want one of two
// shapes: bare REPL or REPL with PrimitivesOnly auto-prelude.

impl Cranelisp {
    /// Pipe `lines` to a fresh REPL (no prelude) and return the captured
    /// output. Equivalent to `Cranelisp::new().repl().stdin(lines).output()`.
    pub fn repl_capture(lines: &str) -> CrOutput {
        Cranelisp::new().repl().stdin(lines).output()
    }

    /// Pipe `lines` to a fresh REPL with the `PrimitivesOnly` prelude variant
    /// and return the captured output.
    pub fn repl_prims_capture(lines: &str) -> CrOutput {
        Cranelisp::new()
            .repl()
            .with_prelude(PreludeVariant::PrimitivesOnly)
            .stdin(lines)
            .output()
    }
}

// =============================================================================
// Safety-matrix combinator (MS-P1, tests/plan/memory-safety-coverage.md §1).
//
// One PROGRAM (a `user.cl` body plus optional sibling modules) is exercised
// through the memory-safety DIFFERENTIAL-ORACLE matrix. The frame: every
// optimization the ownership analysis performs is a NARROWING that elides a
// safety op (protect/inc, distinct drop glue, atomic RC) on a static judgment
// (`safety-invariants.md` §2). The conservative all-Owned lowering
// (`CRANELISP_NO_OWNERSHIP=1`) is the reference semantics (R7). A memory-safety
// defect trips at least one face:
//
//   1. Differential oracle — `--run` with ownership ON vs OFF MUST agree on exit
//      AND stdout, and both MUST equal the expected clean result. (A false-elision
//      makes ON diverge from the conservative fallback: garbage value, SIGABRT.)
//   2. `--link` face — the linked binary MUST also produce the expected result
//      (link-then-RUN, not link-success-only; tests/AGENTS.md §Diagnostic).
//   3. RC balance — the alloc/dealloc imbalance under `CRANELISP_RC_STATS=1` MUST
//      be IDENTICAL ON vs OFF (the elision introduces no leak/double-free relative
//      to the conservative oracle; differential, so a benign baseline teardown
//      imbalance is not a false RED).
//   4. RC_DEC_CHECK zero — under `CRANELISP_RC_DEC_CHECK=1` the ON path MUST NOT
//      trip an RC-underflow abort (exit stays at the expected code).
//
// RC-reading runs are per-subprocess (RC_STATS/RC_DEC_CHECK affect only the
// spawned child), so the matrix is safe under nextest process isolation.

/// A memory-safety probe run through the differential-oracle matrix.
pub struct SafetyMatrix {
    program: String,
    files: Vec<(String, String)>,
    prelude: PreludeVariant,
    expect_exit: i32,
    check_rc_balance: bool,
}

impl SafetyMatrix {
    /// A probe over `program` (written as `user.cl`). Defaults: no prelude,
    /// expected exit 0, RC-balance face ON.
    pub fn new(program: &str) -> Self {
        SafetyMatrix {
            program: program.to_string(),
            files: Vec::new(),
            prelude: PreludeVariant::None,
            expect_exit: 0,
            check_rc_balance: true,
        }
    }

    pub fn prelude(mut self, p: PreludeVariant) -> Self {
        self.prelude = p;
        self
    }

    /// Add a sibling module compiled alongside `user.cl`.
    pub fn with_file(mut self, rel: &str, contents: &str) -> Self {
        self.files.push((rel.to_string(), contents.to_string()));
        self
    }

    pub fn expect_exit(mut self, n: i32) -> Self {
        self.expect_exit = n;
        self
    }

    /// Disable the RC-balance face (for probes whose correct behaviour has a
    /// mode-dependent baseline imbalance the differential can't neutralise).
    pub fn without_rc_balance(mut self) -> Self {
        self.check_rc_balance = false;
        self
    }

    fn base(&self) -> Cranelisp {
        let mut b = Cranelisp::new().with_prelude(self.prelude);
        for (rel, contents) in &self.files {
            b = b.file(rel, contents);
        }
        b.user(&self.program)
    }

    /// Run the full matrix, panicking with a per-face diagnostic on divergence.
    pub fn assert(self) {
        let expect = self.expect_exit;

        // Face 1 — differential oracle (--run, ownership ON vs OFF).
        let on = self.base().run("user.cl").output();
        let off = self
            .base()
            .run("user.cl")
            .env("CRANELISP_NO_OWNERSHIP", "1")
            .output();
        assert_eq!(
            on.status.code(),
            Some(expect),
            "[safety-matrix] ownership-ON `--run` exit MUST be {expect} (the clean \
             result); got {:?}:\n{}{}",
            on.status.code(),
            on.stdout,
            on.stderr
        );
        assert_eq!(
            off.status.code(),
            on.status.code(),
            "[safety-matrix] DIFFERENTIAL-ORACLE divergence: ownership-ON exit {:?} \
             != ownership-OFF (conservative) exit {:?} — the elision produced a \
             different result than the all-Owned fallback (a false-elision defect).\n\
             ON: {}{}\nOFF: {}{}",
            on.status.code(),
            off.status.code(),
            on.stdout,
            on.stderr,
            off.stdout,
            off.stderr
        );
        assert_eq!(
            on.stdout, off.stdout,
            "[safety-matrix] DIFFERENTIAL-ORACLE stdout divergence ON vs OFF — the \
             elided path observed a different value than the conservative fallback.\n\
             ON stdout: {:?}\nOFF stdout: {:?}",
            on.stdout, off.stdout
        );

        // Face 2 — --link face (link-then-RUN).
        let link = self.base().link_then_run("user.cl").output();
        assert_eq!(
            link.status.code(),
            Some(expect),
            "[safety-matrix] `--link` face: linked binary exit MUST be {expect}; \
             got {:?}:\n{}{}",
            link.status.code(),
            link.stdout,
            link.stderr
        );

        // Face 3 — RC balance (differential: same imbalance ON vs OFF).
        if self.check_rc_balance {
            let rc_on = self
                .base()
                .run("user.cl")
                .env("CRANELISP_RC_STATS", "1")
                .output();
            let rc_off = self
                .base()
                .run("user.cl")
                .env("CRANELISP_RC_STATS", "1")
                .env("CRANELISP_NO_OWNERSHIP", "1")
                .output();
            let imbalance = |out: &CrOutput| -> Option<i64> {
                let line = out.stderr.lines().find(|l| l.contains("[RC_STATS]"))?;
                let field = |k: &str| -> Option<i64> {
                    line.split_whitespace()
                        .find_map(|tok| tok.strip_prefix(k).and_then(|v| v.parse().ok()))
                };
                Some(field("allocs=")? - field("deallocs=")?)
            };
            if let (Some(a), Some(b)) = (imbalance(&rc_on), imbalance(&rc_off)) {
                assert_eq!(
                    a, b,
                    "[safety-matrix] RC-balance differential: ownership-ON alloc \
                     imbalance {a} != ownership-OFF {b} — the elision introduced a \
                     leak or double-free relative to the conservative oracle.\n\
                     ON RC_STATS stderr:\n{}\nOFF RC_STATS stderr:\n{}",
                    rc_on.stderr, rc_off.stderr
                );
            }
        }

        // Face 4 — RC_DEC_CHECK zero (ON path must not trip an underflow abort).
        let dc = self
            .base()
            .run("user.cl")
            .env("CRANELISP_RC_DEC_CHECK", "1")
            .output();
        assert_eq!(
            dc.status.code(),
            Some(expect),
            "[safety-matrix] RC_DEC_CHECK face: the ownership-ON path tripped an \
             RC-underflow check (exit {:?} != {expect}) — a premature-free elision.\n{}{}",
            dc.status.code(),
            dc.stdout,
            dc.stderr
        );
    }
}

/// Convenience: run `program` through the full safety matrix (MS-P1).
pub fn assert_safety_matrix(program: &str, prelude: PreludeVariant, expect_exit: i32) {
    SafetyMatrix::new(program)
        .prelude(prelude)
        .expect_exit(expect_exit)
        .assert();
}

/// S123 §12.7: an exiting panic has one stderr report and cannot resume a REPL.
/// `repl_prompts` counts the input forms through the panicking form.
pub fn panic_exit_problems(
    out: &CrOutput,
    message: &str,
    repl_prompts: Option<usize>,
    linked: bool,
) -> Vec<String> {
    let mut problems = Vec::new();
    if !matches!(out.status.code(), Some(code) if code != 0) {
        problems.push(format!(
            "expected non-zero, non-signal exit; got {:?}",
            out.status
        ));
    }
    if linked && out.linked_execution_elapsed.is_none() {
        problems.push("linked executable did not run".into());
    }
    let pattern = format!(
        r"^error: runtime panic: (?:.+:[0-9]+: )?{}$",
        regex::escape(message)
    );
    let report = regex::Regex::new(&pattern).unwrap();
    let lines: Vec<_> = out
        .stderr
        .lines()
        .filter(|line| !line.starts_with("; Linking:"))
        .collect();
    if lines.len() != 1 || !report.is_match(lines.first().copied().unwrap_or("")) {
        problems.push(format!(
            "expected exactly one stderr line matching {pattern:?}"
        ));
    }
    if out.stdout.contains(message) || out.stdout.contains("runtime panic:") {
        problems.push("panic report appeared on stdout".into());
    }
    if let Some(expected) = repl_prompts {
        if out.stdout.contains(":primitives/Int 813") {
            problems.push("REPL evaluated the post-panic marker".into());
        }
        let prompts = out.stdout.matches("user> ").count();
        if prompts != expected {
            problems.push(format!(
                "expected {expected} prompts through panic, got {prompts}"
            ));
        }
    }
    problems
}

pub fn assert_panic_exit(out: &CrOutput, message: &str, prompts: Option<usize>, linked: bool) {
    let problems = panic_exit_problems(out, message, prompts, linked);
    assert!(
        problems.is_empty(),
        "panic exit contract: {problems:?}\nstatus: {:?}\nstdout:\n{}\nstderr:\n{}",
        out.status,
        out.stdout,
        out.stderr
    );
}

/// Assert that a non-panicking spark twin reached the parallel runtime arm.
pub fn assert_spark_spawns(out: &CrOutput, minimum: u64) {
    let spawns = out
        .stderr
        .lines()
        .find(|l| l.starts_with("[SPARK_STATS]"))
        .and_then(|l| {
            l.split_whitespace()
                .find_map(|t| t.strip_prefix("spawns=")?.parse::<u64>().ok())
        });
    println!("spark twin: spawns={spawns:?}, minimum={minimum}");
    assert!(
        spawns.is_some_and(|n| n >= minimum),
        "expected at least {minimum} sparks: {spawns:?}\n{}",
        out.stderr
    );
}

/// Binary design §26: no source program can demand an instance of a concrete clause.
pub fn assert_no_concrete_instance_demand(stdout: &str, stderr: &str) {
    const IMPOSSIBLE: &str = "internal: the demand for instance";
    assert!(
        !stdout.contains(IMPOSSIBLE) && !stderr.contains(IMPOSSIBLE),
        "source program reached the concrete-instance refusal\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
}

/// Successful execution may return any Int, including the compiler's refusal
/// status 1. The diagnostic channel distinguishes those outcomes.
pub fn assert_no_compiler_refusal(stderr: &str) {
    assert!(
        !stderr.contains("error:"),
        "error diagnostic: program did not complete\n{stderr}"
    );
}

/// Batch stdout belongs to the program. REPL stdout also carries diagnostics;
/// callers declare printed diagnostic-like lines, each backed by a typed result
/// in the same turn.
#[derive(Clone, Copy)]
pub enum OutputContract<'a> {
    Batch,
    Repl { printed_error_lines: &'a [&'a str] },
}

pub fn assert_completed_output(stderr: &str, stdout: &str, contract: OutputContract<'_>) {
    assert_no_compiler_refusal(stderr);
    if let OutputContract::Repl {
        printed_error_lines,
    } = contract
    {
        assert_no_repl_error(stdout, printed_error_lines);
    }
}

/// Every turn must succeed. A declared print is exempt only when its own turn
/// also reports a typed result; a later turn cannot establish that completion.
pub fn assert_no_repl_error(stdout: &str, printed_error_lines: &[&str]) {
    let prompt = Regex::new(r"\d+\+\d+ms; \w+> ").unwrap();
    let continuation = Regex::new(r"^(?:\s*\.\.\.)+").unwrap();
    let mut lines = Vec::new();
    for turn in prompt.split(stdout) {
        let turn_lines: Vec<String> = turn
            .lines()
            .map(|line| continuation.replace(line, "").into_owned())
            .collect();
        let completed = turn_lines
            .iter()
            .rfind(|line| !line.trim().is_empty())
            .is_some_and(|line| line.starts_with(':'));
        lines.extend(turn_lines.into_iter().map(|line| (line, completed)));
    }
    for expected in printed_error_lines {
        let index = lines
            .iter()
            .position(|(line, _)| line == expected)
            .unwrap_or_else(|| panic!("missing declared program output {expected:?}\n{stdout}"));
        assert!(
            lines[index].1,
            "error diagnostic: no same-turn completion evidence for declared program output {expected:?}\n{stdout}"
        );
        lines.remove(index);
    }
    assert!(
        !lines.iter().any(|(line, _)| line.starts_with("Error:")),
        "error diagnostic: REPL turn did not complete\n{stdout}"
    );
}
