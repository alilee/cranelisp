//! The REPL execution point waits for every load in flight
//! (`design/int/int.md` §7.1, *No load in flight*, Evidence S1).

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use cranelisp_types::{CodegenBehaviour, ModuleFullPath};

use crate::session_v4::{CompilerSession, EvalResult, RunMode, SessionSettings};

/// How long a held module stays held after it starts, so a turn that does not
/// wait for it reaches the execution point inside the hold.
const HOLD: Duration = Duration::from_millis(300);
/// The bound on every wait in the row; nothing is held past it.
const BOUND: Duration = Duration::from_secs(10);

fn spin_until(done: impl Fn() -> bool) -> bool {
    let deadline = Instant::now() + BOUND;
    while !done() {
        if Instant::now() >= deadline {
            return false;
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    true
}

/// What the execution point observed of the held module.
#[derive(Debug, Clone, PartialEq, Eq)]
struct AtExecution {
    released: bool,
    pool: Option<crate::scheduler::ModulePool>,
}

/// Holds `module`'s typecheck on its priority worker until released, and
/// clears the hook however the row ends.
struct HeldModule {
    started: Arc<AtomicBool>,
    released: Arc<AtomicBool>,
}

impl HeldModule {
    fn install(module: ModuleFullPath) -> Self {
        let started = Arc::new(AtomicBool::new(false));
        let released = Arc::new(AtomicBool::new(false));
        let (hook_started, hook_released) = (Arc::clone(&started), Arc::clone(&released));
        *crate::worker::BEFORE_TYPECHECK_WORK
            .lock()
            .unwrap_or_else(|e| e.into_inner()) = Some(Arc::new(move |m: &ModuleFullPath| {
            if *m == module {
                hook_started.store(true, Ordering::SeqCst);
                spin_until(|| hook_released.load(Ordering::SeqCst));
            }
        }));
        HeldModule { started, released }
    }

    /// Release the hold `HOLD` after the held module starts, or at the bound
    /// if it never starts.
    fn release_after_hold(&self) -> std::thread::JoinHandle<bool> {
        let (started, released) = (Arc::clone(&self.started), Arc::clone(&self.released));
        std::thread::spawn(move || {
            let reached = spin_until(|| started.load(Ordering::SeqCst));
            std::thread::sleep(HOLD);
            released.store(true, Ordering::SeqCst);
            reached
        })
    }
}

impl Drop for HeldModule {
    fn drop(&mut self) {
        self.released.store(true, Ordering::SeqCst);
        *crate::worker::BEFORE_TYPECHECK_WORK
            .lock()
            .unwrap_or_else(|e| e.into_inner()) = None;
    }
}

/// What the turn returned, read on the eval thread before its result is
/// released.
type TurnValue = Result<i64, String>;

/// Run `input` as one turn on its own eval thread, with `observe` installed at
/// the execution point, and wait at most `BOUND` for it. At the bound the row
/// fails rather than hangs, and the scheduler is shut down, which ends an
/// execution wait stranded by a lost wakeup.
fn bounded_turn(
    mut s: CompilerSession,
    input: &'static str,
    observe: Box<dyn FnMut(&crate::session_v4::SharedState) + Send>,
) -> TurnValue {
    let shared = Arc::clone(&s.shared);
    let (tx, turned) = std::sync::mpsc::channel();
    let eval_thread = std::thread::spawn(move || {
        crate::pipeline::AT_EXECUTION.with(|hook| *hook.borrow_mut() = Some(observe));
        let value = match s.eval(input) {
            Ok(Some(mut result)) => {
                let value = match &result {
                    EvalResult::Val { result: value, .. } => Ok(value.observed_value()),
                    _ => Err("a turn result that is not a value".to_string()),
                };
                result.release_program_result();
                value
            }
            Ok(None) => Err("no result".to_string()),
            Err(error) => Err(format!("{error:?}")),
        };
        crate::pipeline::AT_EXECUTION.with(|hook| hook.borrow_mut().take());
        s.shutdown();
        let _ = tx.send(value);
    });
    match turned.recv_timeout(BOUND) {
        Ok(value) => {
            eval_thread.join().expect("the eval thread ends");
            value
        }
        Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => match eval_thread.join() {
            Err(panic) => std::panic::resume_unwind(panic),
            Ok(()) => unreachable!("invariant: the eval thread sends before it ends"),
        },
        Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
            // Off this thread: a turn stuck inside the scheduler lock would
            // block the shutdown, and the row must still fail.
            std::thread::spawn(move || shared.scheduler.shutdown());
            panic!("the turn did not return within {BOUND:?}");
        }
    }
}

// spec: design/int/int.md §7.1 No load in flight, Evidence S1 — a turn that
// names only an unloaded `p`, whose declared child `c` is held in flight,
// does not reach the execution point until `c` is terminal, and its value is
// correct after the release.
#[test]
fn a_turn_naming_a_parent_executes_only_after_its_declared_child_settles() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("p.cl"), "(mod c)\n(defn x [] 41)\n").unwrap();
    std::fs::create_dir(root.path().join("p")).unwrap();
    std::fs::write(root.path().join("p/c.cl"), "(defn y [] 7)\n").unwrap();
    let settings = SessionSettings {
        no_color: true,
        no_cache: true,
        codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
        priority_workers: 2,
        nice_workers: 0,
        run_mode: RunMode::Repl,
    };
    let mut s = CompilerSession::new(settings, root.path().to_path_buf(), "user").unwrap();
    s.set_lib_dirs(Vec::new());

    let child = ModuleFullPath::from("p.c");
    let held = HeldModule::install(child.clone());
    let observed = Arc::new(Mutex::new(Vec::new()));
    let sink = Arc::clone(&observed);
    let (released, observed_child) = (Arc::clone(&held.released), child.clone());
    let observe = Box::new(move |shared: &crate::session_v4::SharedState| {
        sink.lock().unwrap().push(AtExecution {
            released: released.load(Ordering::SeqCst),
            pool: shared.scheduler.module_pool(&observed_child),
        });
    });
    let releaser = held.release_after_hold();

    let turn = bounded_turn(s, "(p/x)", observe);
    let reached = releaser.join().expect("the releaser ends");
    drop(held);

    assert!(reached, "precondition: `p.c` was compiled and held");
    let observed = observed.lock().unwrap().clone();
    assert_eq!(
        observed,
        [AtExecution {
            released: true,
            pool: Some(crate::scheduler::ModulePool::TypecheckDone),
        }],
        "the turn reaches the execution point once, after `p.c` is released and terminal"
    );
    assert_eq!(turn, Ok(41), "the turn's value");
}
