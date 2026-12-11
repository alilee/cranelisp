//! The one step every path that runs compiled code through the program
//! driver takes first: the REPL turn, `--run` and the test child
//! (`design/int/io-integration.md` §2.7, *One readiness step*).
//!
//! The step waits until no load is in flight, then registers every owed
//! platform release. The driver is reached only through [`ExecutionReady`],
//! so a path that skipped the settle does not compile.

use cranelisp_types::CranelispError;

use crate::scheduler::ExecutionReadiness;
use crate::session_v4::SharedState;

/// Proof that, when the eval thread last waited, no load was in flight that
/// could run compiled code (`design/int/int.md` §7.1, *No load in flight*),
/// and that every loaded platform's releases were then registered.
#[derive(Debug)]
pub(crate) struct ExecutionReady {
    _scheduler: ExecutionReadiness,
}

impl SharedState {
    /// Wait until no load is in flight, then settle the owed platform
    /// releases. A refused release is the run's error, located at its
    /// platform's form. The caller holds no symbol-table guard or REPL
    /// check-state lock, and calls the driver on this thread.
    pub(crate) fn ready_to_execute(&self) -> Result<ExecutionReady, CranelispError> {
        let scheduler = self.scheduler.wait_execution_ready()?;
        crate::platform::releases::settle(&self.owed_platform_releases, &self.symbol_tables)?;
        Ok(ExecutionReady {
            _scheduler: scheduler,
        })
    }
}

impl ExecutionReady {
    /// The readiness of a fresh scheduler with no load in flight and no
    /// platform loaded: for module cells that run compiled code outside a
    /// session.
    #[cfg(test)]
    pub(crate) fn of_idle_scheduler() -> Self {
        let scheduler = crate::scheduler::CompileScheduler::new()
            .wait_execution_ready()
            .unwrap_or_else(|e| unreachable!("invariant: an idle scheduler is ready: {e}"));
        ExecutionReady {
            _scheduler: scheduler,
        }
    }

    /// Run `code` through the program driver, which forces an `IO` result
    /// when `returns_io`, and return the result word. A fault ends the
    /// process inside the call (`design/int/io-integration.md` §1.2).
    ///
    /// `code` is a non-null finalised zero-argument `extern "C" fn() -> i64`,
    /// kept mapped by its owner for the call.
    pub(crate) fn run_program(&self, code: *const u8, returns_io: bool) -> i64 {
        cranelisp_intrinsics::panic::cranelisp_run_program(code, returns_io)
    }
}
