//! A refused load waits for every load in flight before it resets and
//! discards (`design/int/s130-src-defects.md` §40, rows DL1 to DL3 and DL6).
//!
//! DL1 to DL3 hold one worker at the start of a module's pass while its parent
//! fails, and releases it once the parent was reset or, when the refusal
//! waits as it should, after [`STAYS`]. A turn that does not answer within
//! [`ANSWERS`] ends the test with a message that says so.

use std::collections::HashSet;
use std::io::Write;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc;
use std::time::{Duration, Instant};

use super::*;
use crate::scheduler::ModulePool;
use cranelisp_types::ModuleFullPath;

/// How long a held pass waits for a reset that must not come.
const STAYS: Duration = Duration::from_millis(300);
/// Longer than any step a held pass waits for.
const STEP: Duration = Duration::from_secs(2);
/// Longer than any held pass, and shorter than the test's own limit.
const ANSWERS: Duration = Duration::from_secs(5);

fn m(path: &str) -> ModuleFullPath {
    ModuleFullPath::from(path)
}

fn write(root: &Path, files: &[(&str, &str)]) {
    for (file, text) in files {
        let path = root.join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
}

/// A prompt on an empty `user`, with four workers.
fn prompt(root: &Path) -> CompilerSession {
    write(root, &[("user.cl", "")]);
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 4,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        "user",
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s.register_module("user").unwrap();
    s.wait_inmem_complete().unwrap();
    s.mark_entry_eval_owned();
    s
}

fn within(bound: Duration, holds: impl Fn() -> bool) -> bool {
    let deadline = Instant::now() + bound;
    while !holds() {
        if Instant::now() >= deadline {
            return false;
        }
        std::thread::sleep(Duration::from_millis(1));
    }
    true
}

/// Hold the first pass of `p.ii` until `p` failed and, past that, until `p`
/// was reset or [`STAYS`] has passed. `p` cannot fail before that pass starts:
/// it needs `p.ii.jj`, whose pass waits for it. The flag answers whether `p.ii` was
/// held while `p` failed.
fn hold_the_child(s: &CompilerSession) -> Arc<AtomicBool> {
    let shared = Arc::clone(&s.shared);
    let (entered, was_held) = (AtomicBool::new(false), Arc::new(AtomicBool::new(false)));
    let answer = Arc::clone(&was_held);
    *crate::worker::BEFORE_TYPECHECK_WORK.lock().unwrap() =
        Some(Arc::new(move |module: &ModuleFullPath| {
            if *module == m("p.ii.jj") {
                within(STEP, || entered.load(Ordering::SeqCst));
            }
            if *module != m("p.ii") || entered.swap(true, Ordering::SeqCst) {
                return;
            }
            let pool = || shared.scheduler.module_pool(&m("p"));
            // `p` registered its child, so no entry means that it failed and
            // was reset.
            let failed = within(STEP, || {
                pool().is_none_or(|pool| pool == ModulePool::Failed)
            });
            answer.store(failed, Ordering::SeqCst);
            if within(STAYS, || pool() != Some(ModulePool::Failed)) {
                // The refusal did not wait: let it read what it discards.
                std::thread::sleep(Duration::from_millis(50));
            }
        }));
    was_held
}

/// Run `turn`, ending the process with a message when it does not answer.
fn answered<R>(what: &str, turn: impl FnOnce() -> R) -> R {
    let (done, waits) = mpsc::channel::<()>();
    let what = what.to_string();
    let watch = std::thread::spawn(move || {
        if waits.recv_timeout(ANSWERS) == Err(mpsc::RecvTimeoutError::Timeout) {
            let _ = writeln!(
                std::io::stderr(),
                "HUNG: {what} did not answer within {ANSWERS:?}"
            );
            std::process::exit(101);
        }
    });
    let result = turn();
    drop(done);
    watch.join().unwrap();
    result
}

/// What the session still holds of `p` and its children: tables, watched
/// files and scheduler entries.
fn kept(s: &CompilerSession, modules: &[&str]) -> HashSet<String> {
    let loaded = s.loaded_modules();
    modules
        .iter()
        .filter(|name| loaded.contains(&m(name)) || s.shared.scheduler.is_registered(&m(name)))
        .map(|name| name.to_string())
        .collect()
}

fn eval_int(s: &mut CompilerSession, source: &str) -> i64 {
    let mut result = s
        .eval(source)
        .unwrap_or_else(|e| panic!("{source}: {e}"))
        .expect("the expression has a value");
    let value = result.value();
    result.release_program_result();
    value
}

/// `p` reaches `p.ii.jj` and so loads `p.ii`, for which it does not wait.
const FAILING: &str = "(mod ii)\n(defn f [] (p.ii.jj/missing))\n";
const MENDED: &str = "(mod ii)\n(defn f [] (p.ii.jj/h))\n";
const JJ: &str = "(defn h [] 7)\n";
/// `p.ii` with a further child, which only its own pass reaches.
const LOADS_KK: &str = "(mod jj)\n(mod kk)\n(defn g [] (p.ii.kk/k))\n";
const KK: &str = "(defn k [] 7)\n";
const MODULES: [&str; 4] = ["p", "p.ii", "p.ii.jj", "p.ii.kk"];

/// Refuse `(import [p [f]])` while `p.ii` is held, then mend `p` and the
/// `mend` files and enter it again: `(p.ii/g)` answers 7.
fn refuse_then_mend(children: &[(&str, &str)], mend: &[(&str, &str)]) {
    let root = tempfile::tempdir().unwrap();
    write(root.path(), &[("p.cl", FAILING), ("p/ii/jj.cl", JJ)]);
    write(root.path(), children);
    let mut s = prompt(root.path());
    let held = hold_the_child(&s);
    let refusal = answered("the refused turn", || s.eval("(import [p [f]])"))
        .err()
        .expect("`p` does not compile")
        .to_string();
    assert!(
        held.load(Ordering::SeqCst),
        "precondition: `p.ii` was held while `p` failed"
    );
    assert!(
        refusal.contains("module 'p' failed") && refusal.contains("missing"),
        "the first failure is the one shown: {refusal}"
    );
    assert_eq!(kept(&s, &MODULES), HashSet::new(), "kept after the refusal");

    write(root.path(), &[("p.cl", MENDED)]);
    write(root.path(), mend);
    answered("the mended turn", || s.eval("(import [p [f]])")).expect("the mended input");
    assert_eq!(eval_int(&mut s, "(f)"), 7);
    assert_eq!(eval_int(&mut s, "(p.ii/g)"), 7);
    s.shutdown();
}

// spec: spec/08-modules.md §8.5.4; repl/spec/05-error-recovery.md §5.5 — DL1:
// a child's pass that runs past its parent's failure, and reaches the parent
// again, leaves nothing of the refused turn.
#[test]
fn a_refused_turn_waits_for_a_child_still_compiling() {
    refuse_then_mend(&[("p/ii.cl", "(mod jj)\n(defn g [] (p/f))\n")], &[]);
}

// spec: spec/08-modules.md §8.5.4; repl/spec/05-error-recovery.md §5.5 — DL2:
// the held child waits, once released, for a module that fails.
#[test]
fn a_refused_turn_waits_for_a_child_that_waits_for_a_failing_module() {
    refuse_then_mend(
        &[
            ("p/ii.cl", LOADS_KK),
            ("p/ii/kk.cl", "(defn k [] absent)\n"),
        ],
        &[("p/ii/kk.cl", KK)],
    );
}

// spec: spec/08-modules.md §8.5.4; repl/spec/05-error-recovery.md §5.5 — DL2:
// the held child loads a further module once released.
#[test]
fn a_refused_turn_discards_what_a_late_pass_loads() {
    refuse_then_mend(&[("p/ii.cl", LOADS_KK), ("p/ii/kk.cl", KK)], &[]);
}

// spec: repl/spec/03-slash-commands.md §3.4; repl/spec/14-file-watching.md
// §14.5 — DL3: `/mod` to a module that fails while its child compiles
// answers, keeps nothing of the child, and a save that mends the module
// releases the session.
#[test]
fn a_failed_mod_waits_for_a_child_still_compiling() {
    let root = tempfile::tempdir().unwrap();
    write(
        root.path(),
        &[
            ("p.cl", FAILING),
            ("p/ii.cl", LOADS_KK),
            ("p/ii/jj.cl", JJ),
            ("p/ii/kk.cl", KK),
        ],
    );
    let mut s = prompt(root.path());
    let held = hold_the_child(&s);
    let report = answered("`/mod p`", || s.handle_mod("p"));
    assert!(
        held.load(Ordering::SeqCst),
        "precondition: `p.ii` was held while `p` failed"
    );
    assert!(report.is_some(), "`p` does not compile");
    assert_eq!(
        kept(&s, &MODULES[1..]),
        HashSet::new(),
        "kept of the failed module's children"
    );
    assert!(s.is_locked());

    write(root.path(), &[("p.cl", MENDED)]);
    answered("the mending save", || {
        s.run_reload_plan(vec![(m("p"), root.path().join("p.cl"))])
    });
    assert!(!s.is_locked());
    assert_eq!(eval_int(&mut s, "(p/f)"), 7);
    assert_eq!(eval_int(&mut s, "(p.ii/g)"), 7);
    s.shutdown();
}

/// Refuse `(p.ii.zz/c)`, whose `p.ii` declares no `zz`, with `p.cl` as `p`.
/// `p`'s pass ends only once the refusal waits and `p.ii` has published.
fn refused_by_an_undeclared_child(root: &Path, p: &str) -> CompilerSession {
    write(
        root,
        &[
            ("p.cl", p),
            ("p/ii.cl", "(defn one [] 1)\n"),
            ("p/ii/zz.cl", "(defn c [] 5)\n"),
        ],
    );
    let mut s = prompt(root);
    let waits = Arc::new(AtomicBool::new(false));
    let reached = Arc::clone(&waits);
    super::nice_worker::hooks::arm(&super::nice_worker::hooks::FAILED_LOAD_WAITS, move |_| {
        reached.store(true, Ordering::SeqCst)
    });
    let shared = Arc::clone(&s.shared);
    let in_order = Arc::new(AtomicBool::new(false));
    let ordered = Arc::clone(&in_order);
    *crate::worker::BEFORE_TYPECHECK_WORK.lock().unwrap() =
        Some(Arc::new(move |module: &ModuleFullPath| {
            if *module == m("p") {
                let held = within(STEP, || {
                    waits.load(Ordering::SeqCst)
                        && shared.scheduler.is_ready_for_declaration(&m("p.ii"))
                });
                ordered.store(held, Ordering::SeqCst);
            }
        }));
    let refusal = answered("the refused turn", || s.eval("(p.ii.zz/c)"))
        .err()
        .expect("`p.ii` declares no `zz`")
        .to_string();
    assert!(
        in_order.load(Ordering::SeqCst),
        "precondition: `p` ran while the refusal waited, after `p.ii`"
    );
    assert!(
        refusal.contains("'p.ii' does not declare `(mod zz)`") && !refusal.contains("nope"),
        "the turn's own error: {refusal}"
    );
    *crate::worker::BEFORE_TYPECHECK_WORK.lock().unwrap() = None;
    s
}

// spec: spec/08-modules.md §8.5.4; repl/spec/05-error-recovery.md §5.5 — DL6:
// a module that fails only while the refusal waits has the turn's modules
// discarded, and the turn's own error is shown.
#[test]
fn a_refused_turn_discards_when_a_module_fails_during_the_wait() {
    let root = tempfile::tempdir().unwrap();
    let mut s = refused_by_an_undeclared_child(root.path(), "(mod ii)\n(defn bad [] (nope))\n");
    let modules = ["p", "p.ii", "p.ii.zz"];
    assert_eq!(kept(&s, &modules), HashSet::new(), "kept after the refusal");
    for module in modules {
        assert!(!s.failed_modules.contains_key(&m(module)), "{module}");
    }
    write(root.path(), &[("p.cl", "(mod ii)\n(defn bad [] 2)\n")]);
    assert_eq!(eval_int(&mut s, "(p.ii/one)"), 1);
    s.shutdown();
}

// spec: spec/08-modules.md §8.5.4 — DL6's control: when no module failed, the
// modules the refused turn loaded stay.
#[test]
fn a_refused_turn_keeps_sound_modules_when_none_failed() {
    let root = tempfile::tempdir().unwrap();
    let mut s = refused_by_an_undeclared_child(root.path(), "(mod ii)\n");
    let expected: HashSet<String> = ["p", "p.ii"].map(String::from).into();
    assert_eq!(kept(&s, &["p", "p.ii"]), expected);
    assert_eq!(eval_int(&mut s, "(p.ii/one)"), 1);
    s.shutdown();
}
