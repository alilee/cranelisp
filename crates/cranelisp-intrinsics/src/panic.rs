//! Process-ending faults: the one terminator and the program driver.
//!
//! A fault can be detected beneath frames of emitted code, which have no unwind
//! tables, so control cannot return to a host without resuming that code on
//! broken state. The runtime therefore ends the process where the fault is
//! detected
//! (`design/intrinsics/process-lifecycle.md` §1). Every fault kind enters one
//! crate-private terminator, which claims termination once per process, flushes buffered
//! standard output, writes one report to stderr and exits.

use std::io::Write;
use std::sync::atomic::{AtomicBool, Ordering};

/// The exit status of every fault kind but the backstop. Shared by several
/// kinds, so a supervisor cannot classify an ending by status alone.
pub(crate) const FAULT_EXIT_STATUS: i32 = 1;

/// The exit status of the reactor backstop (`reactor.md` §8.2), distinct so a
/// program it ended is distinguishable from a program error at the shell.
const BACKSTOP_EXIT_STATUS: i32 = 70;

/// Why the process is ending. Each kind fixes its report and exit status.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Fault<'a> {
    /// A platform `Effect` thunk faulted: a panic in the platform DLL, or a
    /// hardware trap.
    Dispatch { fn_name: &'a str, cause: &'a str },
    /// A Rust panic inside runtime code, caught at the supervised-strand
    /// boundary. Carries the panic payload.
    RuntimeDefect(&'a str),
    /// The opt-in reactor backstop expired; carries the backstop diagnostic.
    BackstopExpired(&'a str),
    /// The runtime's configuration was supplied wrongly, at `site`.
    Configuration { site: &'a str, detail: &'a str },
    /// A platform released a block under a schema key with no registered
    /// release (`platform-host.md` §6). Carries the key.
    UnknownReleaseKey(&'a str),
}

impl Fault<'_> {
    /// The complete report: one line, including its terminator.
    pub(crate) fn report(&self) -> String {
        match self {
            Fault::Dispatch { fn_name, cause } => format!(
                "platform fn `{}` dispatch failed: {}\n",
                OneLine(fn_name),
                OneLine(cause)
            ),
            Fault::RuntimeDefect(payload) => {
                format!("error: runtime defect: {}\n", OneLine(payload))
            }
            Fault::BackstopExpired(diagnostic) => format!("{}\n", OneLine(diagnostic)),
            Fault::Configuration { site, detail } => format!(
                "error: runtime configuration: {}: {}\n",
                OneLine(site),
                OneLine(detail)
            ),
            Fault::UnknownReleaseKey(key) => format!(
                "error: platform release: no release is registered for `{}`\n",
                OneLine(key)
            ),
        }
    }

    pub(crate) fn exit_status(&self) -> i32 {
        match self {
            Fault::Dispatch { .. }
            | Fault::RuntimeDefect(_)
            | Fault::Configuration { .. }
            | Fault::UnknownReleaseKey(_) => FAULT_EXIT_STATUS,
            Fault::BackstopExpired(_) => BACKSTOP_EXIT_STATUS,
        }
    }
}

/// Report text that cannot break the report's line: control characters and the
/// Unicode line and paragraph separators are written as Rust-style escapes
/// (`\n`, `\u{1b}`). Everything else, a backslash included, passes unchanged.
struct OneLine<'a>(&'a str);

impl std::fmt::Display for OneLine<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use std::fmt::Write as _;
        for c in self.0.chars() {
            if c.is_control() || matches!(c, '\u{2028}' | '\u{2029}') {
                write!(f, "{}", c.escape_default())?;
            } else {
                f.write_char(c)?;
            }
        }
        Ok(())
    }
}

static TERMINATION_CLAIMED: AtomicBool = AtomicBool::new(false);

/// The outcome of one attempt to claim termination.
#[derive(Debug, PartialEq, Eq)]
enum Claim {
    /// This caller reports and exits.
    Won,
    /// Another caller already ended the process; this one must never return.
    Lost,
}

fn claim(flag: &AtomicBool) -> Claim {
    if flag.swap(true, Ordering::AcqRel) {
        Claim::Lost
    } else {
        Claim::Won
    }
}

/// Whether some thread has begun ending the process because of a fault. The
/// exit-time parity check reads it to stand down (`diagnostic-modes.md` §3).
pub(crate) fn termination_claimed() -> bool {
    TERMINATION_CLAIMED.load(Ordering::Acquire)
}

/// End the process because of `fault`. Never returns.
///
/// Only the first caller in the process reports and exits. Every later caller,
/// on any thread, parks until the exit reclaims it: returning would resume user
/// code, and concurrent `exit` calls are unsound.
pub(crate) fn terminate(fault: Fault<'_>) -> ! {
    if claim(&TERMINATION_CLAIMED) == Claim::Lost {
        loop {
            std::thread::park();
        }
    }
    let _ = std::io::stdout().flush();
    // One buffer, one write, so another thread's stderr output cannot split it.
    let _ = std::io::stderr()
        .lock()
        .write_all(fault.report().as_bytes());
    std::process::exit(fault.exit_status())
}

/// The stack-exhaustion report (`process-lifecycle.md` §1.9). It carries no
/// data, so the signal-context ending writes it without formatting.
const STACK_EXHAUSTED_REPORT: &str = "error: stack exhausted\n";

/// The signal-context ending's report: claim termination, then write the one
/// line with one `write(2)`. A thread that loses the claim waits in `pause`
/// for ever. Async-signal-safe: it allocates, locks and flushes nothing. The
/// caller then dies on its signal; no exit handler runs.
pub(crate) fn report_stack_exhaustion() {
    if claim(&TERMINATION_CLAIMED) == Claim::Lost {
        loop {
            // SAFETY: `pause` is async-signal-safe and only waits.
            unsafe { libc::pause() };
        }
    }
    // SAFETY: the pointer and length describe a static string; `write` is
    // async-signal-safe.
    unsafe {
        libc::write(
            libc::STDERR_FILENO,
            STACK_EXHAUSTED_REPORT.as_ptr().cast(),
            STACK_EXHAUSTED_REPORT.len(),
        )
    };
}

/// Install the runtime's trap handler for this process. Idempotent.
///
/// Call it first in a process's `main`, before any thread exists, so the
/// handler is in place before the first language frame: it reports stack
/// exhaustion on any thread with one stderr line, `error: stack exhausted`,
/// and the process then dies on the trapping signal. It reads no runtime
/// switch. A linked executable needs no call:
/// [`cranelisp_install_runtime_switches`](crate::runtime_switches::cranelisp_install_runtime_switches)
/// performs the same install.
pub fn install_trap_handlers() {
    crate::io_guard::install();
}

/// Run a program's `main` and, when it returns IO, force its task tree. Returns
/// the program's reduced result word: the inner IO value, or `main`'s own
/// result.
///
/// Every mode calls this one driver: the REPL and `--run` hosts and the
/// `--link` startup stub. A fault during the run ends the process, so a return
/// is always a completed run.
///
/// The caller has two obligations. First, it must be a host thread, never a
/// spark task or a `rayon` worker; called from either, the return waits on that
/// caller's own task or on the worker it occupies, and does not come. Second,
/// while the call runs, no other host thread may run compiled code. The driver
/// can neither see nor prevent another thread's compiled code, so this
/// obligation is the caller's. If it is broken, the return waits until that
/// code stops sparking, and a task that code sparks late can still be live
/// when the call returns.
///
/// When the caller meets both obligations, no spark task is live anywhere in
/// the process on return: every task, this run's and any started earlier, has
/// ended and made all its releases. The allocation counters are settled and no
/// code from the run's compiled batch is still executing on another thread.
///
/// # Safety
///
/// `main_ptr` must be a valid non-null pointer to a finalized zero-arg
/// `extern "C" fn() -> i64` (the compiled entry `main`). When `main_returns_io`
/// is true, `main`'s returned `i64` must be a valid IO-tree base pointer
/// (rc > 0), whose ownership transfers to this driver.
#[unsafe(export_name = "cranelisp_run_program")]
#[allow(clippy::not_unsafe_ptr_arg_deref)] // Called from the JIT host / link stub.
pub extern "C" fn cranelisp_run_program(main_ptr: *const u8, main_returns_io: bool) -> i64 {
    // SAFETY: caller guarantees `main_ptr` is a valid finalized zero-arg
    // `extern "C" fn() -> i64` (the contract of this fn's `# Safety`).
    let func: extern "C" fn() -> i64 = unsafe { std::mem::transmute(main_ptr) };
    let main_result = func();
    let result = if main_returns_io {
        let inner = crate::io::drive_io(main_result);
        // Decision 24: the trampoline does not consume its input; release it here.
        // SAFETY: an IO-valued main result transfers its tree owner to this driver.
        crate::drop::consume_io_tree(unsafe { crate::handle::Owned::from_abi(main_result) });
        inner
    } else {
        main_result
    };
    crate::ivar::await_no_live_spark_tasks();
    result
}

#[cfg(test)]
mod tests;
