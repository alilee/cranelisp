//! No table stands without a load: the entry's claim, a failed load's reset
//! and an emptied module (`design/int/s130-src-defects.md` §20.6, rows 7, 8, 9,
//! 11 and 12; row 10 is in `process_form/platform_member_tests.rs`), and the
//! prompt's check that none does (§20.7, row 15).
//!
//! Each row fixes its order with a hook. Every wait in a hook is bounded.

use std::path::Path;
use std::sync::{Arc, Mutex, mpsc};
use std::time::{Duration, Instant};

use super::nice_worker::hooks;
use super::*;
use crate::scheduler::{LoadClaimAnswer, LoadRoute, ModulePool};
use cranelisp_types::{CranelispError, ModuleFullPath, Span, Symbol};

/// Longer than any step a hook waits for, and shorter than a test's limit.
const STEP: Duration = Duration::from_secs(3);
/// How long a state that must not arrive is watched for.
const STAYS: Duration = Duration::from_millis(200);

fn m(path: &str) -> ModuleFullPath {
    ModuleFullPath::from(path)
}

fn session(root: &Path, entry: &str, no_cache: bool) -> CompilerSession {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: usize::from(!no_cache),
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        entry,
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s
}

fn write(root: &Path, files: &[(&str, &str)]) {
    for (file, text) in files {
        let path = root.join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
}

/// Whether `holds` came to hold within `bound`.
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

fn eval_int(s: &mut CompilerSession, source: &str) -> i64 {
    let mut result = s
        .eval(source)
        .unwrap_or_else(|e| panic!("{source}: {e}"))
        .expect("the expression has a value");
    let value = result.value();
    result.release_program_result();
    value
}

/// Load the entry as `main.rs` does; its error.
fn load(s: &mut CompilerSession, entry: &str) -> Option<CranelispError> {
    s.register_module(entry)
        .and_then(|_| s.wait_inmem_complete().map_err(CranelispError::from))
        .err()
}

/// Start the session on its entry as `main.rs` does; the startup report.
fn start(s: &mut CompilerSession, entry: &str) -> Option<String> {
    let report = load(s, entry).map(|error| {
        s.recover_startup_failure(entry, &error)
            .report()
            .unwrap_or_default()
            .to_string()
    });
    s.mark_entry_eval_owned();
    report
}

/// Save `module`'s file and reload it as a watcher poll does; the notices.
fn save(s: &mut CompilerSession, root: &Path, module: &str, file: &str, text: &str) -> String {
    write(root, &[(file, text)]);
    let mut roots = vec![(m(module), root.join(file))];
    let retired = s.retire_undeclared_children(&mut roots);
    let mut notices: String = s
        .run_reload_plan(roots)
        .iter()
        .filter_map(|outcome| outcome.notice())
        .collect();
    notices.extend(s.leave_retired_module(&retired));
    notices
}

const ENTRY: &str = "(deftype Token (Token [:primitives/Int n]))\n(defn f [] 7)\n";

/// What `a` holds of its child, the entry `a.b`; each answers 7 from its `g`.
const ANCESTORS: [(&str, &str); 3] = [
    ("qualified", "(mod b)\n(defn g [] (a.b/f))\n"),
    ("import", "(mod b)\n(import [a.b [f]])\n(defn g [] (f))\n"),
    (
        "type",
        "(mod b)\n(defn take [:a.b/Token x] (match x [(a.b/Token n) n]))\n\
         (defn g [] (take (a.b/Token 7)))\n",
    ),
];

// spec: spec/08-modules.md §8.1.1, §8.5.4 — row 7, ancestor first: a dotted
// entry's ancestor reaches the entry before the entry's typecheck is queued,
// and waits for it.
#[test]
fn an_ancestor_that_reaches_the_entry_first_waits_for_it() {
    let mut failures = Vec::new();
    for (leg, ancestor) in ANCESTORS {
        let root = tempfile::tempdir().unwrap();
        write(root.path(), &[("a.cl", ancestor), ("a/b.cl", ENTRY)]);
        let mut s = session(root.path(), "a.b", true);
        let shared = Arc::clone(&s.shared);
        let (seen, pool_of_a) = mpsc::channel();
        hooks::arm(&hooks::ENTRY_ANCESTORS_ESTABLISHED, move |_| {
            let pool = || shared.scheduler.module_pool(&m("a"));
            within(STEP, || {
                matches!(
                    pool(),
                    Some(ModulePool::TypecheckBlocked | ModulePool::Failed)
                )
            });
            seen.send(pool()).unwrap();
        });
        let started = start(&mut s, "a.b");
        let pool = pool_of_a.try_recv().expect("the hook ran");
        if pool != Some(ModulePool::TypecheckBlocked) || started.is_some() {
            failures.push(format!("{leg}: {pool:?}, {started:?}"));
        } else {
            s.set_current_module(m("a"));
            assert_eq!(eval_int(&mut s, "(g)"), 7, "{leg}");
        }
        s.shutdown();
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

// spec: spec/08-modules.md §8.1.1, §8.5.4 — row 7, entry first: the ancestor's
// pass starts only once the entry's typecheck is queued.
#[test]
fn an_ancestor_that_runs_after_the_entry_is_queued_answers() {
    for (leg, ancestor) in ANCESTORS {
        let root = tempfile::tempdir().unwrap();
        write(root.path(), &[("a.cl", ancestor), ("a/b.cl", ENTRY)]);
        let mut s = session(root.path(), "a.b", true);
        let shared = Arc::clone(&s.shared);
        let held: Arc<Mutex<Option<bool>>> = Arc::default();
        let queued = Arc::clone(&held);
        *crate::worker::BEFORE_TYPECHECK_WORK.lock().unwrap() =
            Some(Arc::new(move |module: &ModuleFullPath| {
                let mut queued = queued.lock().unwrap();
                if *module == m("a") && queued.is_none() {
                    *queued = Some(within(STEP, || shared.scheduler.is_queued(&m("a.b"))));
                }
            }));
        let started = start(&mut s, "a.b");
        *crate::worker::BEFORE_TYPECHECK_WORK.lock().unwrap() = None;
        assert_eq!(*held.lock().unwrap(), Some(true), "{leg}: precondition");
        assert_eq!(started, None, "{leg}");
        s.set_current_module(m("a"));
        assert_eq!(eval_int(&mut s, "(g)"), 7, "{leg}");
        s.shutdown();
    }
}

// spec: spec/08-modules.md §8.1.1; design/int/int.md §6.11 — row 8: at a start
// with the cache the entry's ancestor, which only declares the entry, is
// restored and so published before the entry is queued. It is not complete
// then: it completes after the entry, and answers.
#[test]
fn a_cached_starts_ancestor_completes_after_the_entry() {
    let root = tempfile::tempdir().unwrap();
    write(
        root.path(),
        &[("a.cl", "(mod b)\n(defn h [] 3)\n"), ("a/b.cl", ENTRY)],
    );
    let mut cold = session(root.path(), "a.b", false);
    assert_eq!(start(&mut cold, "a.b"), None);
    cold.wait_object_complete().unwrap();
    cold.shutdown();

    let mut warm = session(root.path(), "a.b", false);
    let shared = Arc::clone(&warm.shared);
    let (seen, at_the_hook) = mpsc::channel();
    hooks::arm(&hooks::ENTRY_ANCESTORS_ESTABLISHED, move |_| {
        let a = m("a");
        let restored = shared.scheduler.is_cached_module(&a);
        let published = shared.scheduler.is_ready_for_declaration(&a);
        let completed = within(STAYS, || {
            shared.scheduler.module_pool(&a) == Some(ModulePool::Complete)
        });
        seen.send((restored, published, completed)).unwrap();
    });
    assert_eq!(start(&mut warm, "a.b"), None);
    assert_eq!(
        at_the_hook.try_recv().expect("the hook ran"),
        (true, true, false),
        "(restored, published, complete) before the entry is queued"
    );
    assert!(
        within(STEP, || {
            warm.shared.scheduler.module_pool(&m("a")) == Some(ModulePool::Complete)
        }),
        "`a` completes after the entry"
    );
    warm.set_current_module(m("a"));
    assert_eq!(eval_int(&mut warm, "(h)"), 3);
    warm.shutdown();
}

// spec: spec/08-modules.md §8.1.1; repl/spec/14-file-watching.md §14.5;
// repl/spec/15-session-persistence.md §15.2.3 — row 9: an entry its ancestors
// refuse stands failed with nothing left waiting, and the prompt opens locked,
// its report naming the one file to repair: the ancestor's when that does not
// parse or does not declare the entry, else the entry's.
#[test]
fn a_refused_entry_fails_and_the_prompt_names_the_file_to_repair() {
    for (leg, ancestor, named, unnamed) in [
        ("undeclared", Some("(defn h [] 1)\n"), "a.cl", Some("b.cl")),
        ("no source", None, "b.cl", None),
        ("unparsed", Some("(mod b)\n("), "a.cl", Some("b.cl")),
    ] {
        let root = tempfile::tempdir().unwrap();
        write(root.path(), &[("a/b.cl", ENTRY)]);
        if let Some(ancestor) = ancestor {
            write(root.path(), &[("a.cl", ancestor)]);
        }
        let mut s = session(root.path(), "a.b", true);
        let error = load(&mut s, "a.b").expect("the entry is refused");
        assert!(
            s.shared.scheduler.is_failed(&m("a.b")),
            "{leg}: the entry stands failed in the scheduler"
        );
        s.shared.scheduler.wait_no_load_in_flight();
        let recovery = s.recover_startup_failure("a.b", &error);
        let report = recovery.report().unwrap_or_default().to_string();
        assert_eq!(
            report.matches(&format!("[errors: {named}]")).count(),
            1,
            "{leg}: {report}"
        );
        if let Some(unnamed) = unnamed {
            assert!(!report.contains(unnamed), "{leg}: {report}");
        }
        assert!(s.is_locked(), "{leg}");
        assert!(
            s.shared.scheduler.is_typechecked(&m("a.b"))
                && s.shared.scheduler.is_registered(&m("a.b")),
            "{leg}: the emptied entry is registered and terminal"
        );
        s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — row 9, the repair: a save of the
// ancestor that parses builds it and the entry, leaves nothing waiting, and
// unlocks the session.
#[test]
fn a_save_of_the_unparsed_ancestor_builds_the_entry() {
    let root = tempfile::tempdir().unwrap();
    write(root.path(), &[("a.cl", "(mod b)\n("), ("a/b.cl", ENTRY)]);
    let mut s = session(root.path(), "a.b", true);
    assert!(start(&mut s, "a.b").is_some(), "precondition");
    let notice = save(&mut s, root.path(), "a", "a.cl", "(mod b)\n");
    assert!(!s.is_locked(), "{notice}");
    s.shared.scheduler.wait_no_load_in_flight();
    assert_eq!(eval_int(&mut s, "(f)"), 7);
    s.shutdown();
}

// spec: design/int/repl-lifecycle.md §1.3.1, A failed load's record — row 11:
// while a failed load is reset, a module that reaches the failed one is
// refused by its failure and starts no load; after it, a new load of that
// module keeps its table.
#[test]
fn a_failed_load_is_refused_until_its_reset_ends() {
    let root = tempfile::tempdir().unwrap();
    write(root.path(), &[("bad.cl", "(defn x [] missing)\n")]);
    let file = root.path().join("bad.cl");
    let mut s = session(root.path(), "user", true);
    assert_eq!(start(&mut s, "user"), None);
    let shared = Arc::clone(&s.shared);
    let (seen, reader) = mpsc::channel();
    let bad_file = file.clone();
    hooks::arm(&hooks::RESET_TABLE_DROPPED, move |failed| {
        let asker = m("asker");
        let LoadClaimAnswer::Won(_claim) =
            shared.scheduler.claim_module_load(&asker, LoadRoute::Fresh)
        else {
            panic!("precondition: `asker` is unregistered");
        };
        let refusal = crate::process_form::admit_declared_child(&shared, &asker, failed, &bad_file)
            .and_then(|()| {
                shared.scheduler.block_for_typecheck(
                    &asker,
                    failed,
                    &Symbol::from("*"),
                    Span::new(1, 2),
                )
            });
        seen.send(refusal.map_err(|e| e.to_string())).unwrap();
        shared.scheduler.forget_module(&asker);
    });
    assert!(s.eval("(import [bad [x]])").is_err());
    let refusal = reader.try_recv().expect("the hook ran");
    let refusal = refusal.expect_err("the failed module refuses its reader");
    assert!(refusal.contains("module 'bad' failed"), "{refusal}");
    assert!(
        !s.shared.symbol_tables.contains_key(&m("bad"))
            && !s.shared.scheduler.is_registered(&m("bad")),
        "the reset leaves neither table nor registration"
    );

    write(root.path(), &[("bad.cl", "(defn x [] 4)\n")]);
    s.eval("(import [bad [x]])")
        .expect("the repaired module loads");
    assert!(s.shared.symbol_tables.contains_key(&m("bad")));
    assert_eq!(eval_int(&mut s, "(x)"), 4);
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.5; design/int/repl-lifecycle.md
// §1.3.1 — row 12: when the entry is retired and `user.cl` does not compile,
// `user` is registered, terminal and empty, the session is locked, and a save
// of `user.cl` that compiles releases it.
#[test]
fn a_retirement_to_a_failing_user_leaves_it_registered_and_empty() {
    let root = tempfile::tempdir().unwrap();
    write(
        root.path(),
        &[
            ("a.cl", "(mod b)\n"),
            ("a/b.cl", ENTRY),
            ("user.cl", "(defn x [] missing)\n"),
        ],
    );
    let mut s = session(root.path(), "a.b", true);
    assert_eq!(start(&mut s, "a.b"), None);
    let notice = save(&mut s, root.path(), "a", "a.cl", "(defn h [] 1)\n");
    let user = m("user");
    assert_eq!(s.current_module_path(), user, "{notice}");
    assert!(
        s.shared.scheduler.is_registered(&user) && s.shared.scheduler.is_typechecked(&user),
        "{notice}: `user` is registered and terminal"
    );
    assert!(
        s.shared
            .symbol_tables
            .get(&user)
            .expect("`user` has a table")
            .get("x")
            .is_none(),
        "`user` is empty"
    );
    assert!(s.is_locked(), "{notice}");
    let repaired = save(&mut s, root.path(), "user", "user.cl", "(defn x [] 4)\n");
    assert!(!s.is_locked(), "{repaired}");
    assert_eq!(eval_int(&mut s, "(x)"), 4);
    s.shutdown();
}

// spec: spec/08-modules.md §8.5.4 — design/int/s130-src-defects.md §20.7 row
// 15: after startup every table is of a tracked module, construction's and the
// special forms' included, and so it is after a module loads; a table nothing
// tracks is named, and no other.
#[test]
fn the_prompts_check_names_only_a_table_nothing_tracks() {
    let root = tempfile::tempdir().unwrap();
    write(
        root.path(),
        &[
            ("user.cl", "(defn x [] 1)\n"),
            ("lib.cl", "(defn y [] 2)\n"),
        ],
    );
    let mut s = session(root.path(), "user", true);
    assert_eq!(
        s.untracked_tables(),
        ["user"],
        "only the entry awaits its load"
    );
    assert_eq!(start(&mut s, "user"), None);
    assert_eq!(s.untracked_tables(), [""; 0], "after startup");
    assert_eq!(eval_int(&mut s, "(lib/y)"), 2);
    assert_eq!(s.untracked_tables(), [""; 0], "after a load");
    cranelisp_types::ensure_module_exists(&s.shared.symbol_tables, &m("ghost"));
    assert_eq!(s.untracked_tables(), ["ghost"]);
    s.shutdown();
}
