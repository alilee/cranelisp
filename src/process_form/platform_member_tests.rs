//! A reference to a member a loaded platform lacks is refused on its first
//! attempt (`design/int/s130-src-defects.md` §20.4, rows 1, 2, 4 and 5).
//!
//! Each row counts the gaps decided on the module it names and stops the
//! scheduler past [`GAP_LIMIT`], so a regression fails and does not hang.

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use super::dependency::{GapVerdict, gap_verdict};
use super::gap_hooks::GAP_DECIDED;
use crate::session_v4::{CommandResult, CompilerSession, RunMode, SessionSettings};
use cranelisp_types::{CodegenBehaviour, CranelispError, ModuleFullPath};

const STDIO: &str = "platform.stdio";

/// More gaps on one module than any legal attempt here decides.
const GAP_LIMIT: usize = 8;

fn target_debug() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("target/debug")
}

fn stdio_is_built() -> bool {
    let target = target_debug();
    let built =
        crate::platform::resolve_platform_path("stdio", &target, &[], &[target.clone()]).is_some();
    if !built {
        eprintln!("skipping test: stdio platform DLL not built");
    }
    built
}

fn session(root: &Path) -> CompilerSession {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        "user",
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s.set_platform_dirs(vec![target_debug()]);
    s
}

fn user() -> ModuleFullPath {
    ModuleFullPath::from("user")
}

/// Count the gaps decided on `module`, stopping the scheduler past the limit.
fn count_gaps(s: &CompilerSession, module: &str) -> Arc<AtomicUsize> {
    let decided = Arc::new(AtomicUsize::new(0));
    let (count, shared) = (Arc::clone(&decided), Arc::clone(&s.shared));
    let module = ModuleFullPath::from(module);
    *GAP_DECIDED.lock().unwrap_or_else(|e| e.into_inner()) = Some(Box::new(move |dep| {
        if *dep == module && count.fetch_add(1, Ordering::SeqCst) >= GAP_LIMIT {
            shared.scheduler.shutdown();
        }
    }));
    decided
}

/// Run `action`, answering its result and the gaps it decided on `module`.
fn counted<T>(
    s: &mut CompilerSession,
    module: &str,
    action: impl FnOnce(&mut CompilerSession) -> T,
) -> (T, usize) {
    let decided = count_gaps(s, module);
    let answer = action(s);
    *GAP_DECIDED.lock().unwrap_or_else(|e| e.into_inner()) = None;
    (answer, decided.load(Ordering::SeqCst))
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

fn verdict(
    s: &CompilerSession,
    observed: &crate::scheduler::ReadinessObservation,
    module: &str,
) -> GapVerdict {
    s.with_eval_compiler(&user(), |ctx| {
        gap_verdict(ctx, observed, &ModuleFullPath::from(module))
    })
}

// spec: spec/08-modules.md §8.5.4, §8.9.3 — row 1: a platform retained before
// the observation lacks the member; one retained after it is retried once; a
// table no one recorded as loaded is not loaded.
#[test]
fn a_platform_is_loaded_once_its_table_is_published() {
    if !stdio_is_built() {
        return;
    }
    let root = tempfile::tempdir().unwrap();
    let mut s = session(root.path());
    let before = s.shared.scheduler.readiness_observation();
    s.eval("(platform stdio)").expect("the platform loads");
    assert_eq!(verdict(&s, &before, STDIO), GapVerdict::Load);
    let after = s.shared.scheduler.readiness_observation();
    assert_eq!(verdict(&s, &after, STDIO), GapVerdict::Absent);

    let unrecorded = ModuleFullPath::from("platform.unrecorded");
    s.shared.symbol_tables.insert(
        unrecorded.clone(),
        crate::code::SessionSymbolTable::new_with_params(unrecorded),
    );
    let now = s.shared.scheduler.readiness_observation();
    assert_eq!(verdict(&s, &now, "platform.unrecorded"), GapVerdict::Load);
    s.shutdown();
}

/// Import `m`, whose source is `source`, into a session that holds the
/// platform and the ordinary module `d`: the import's answer, and the gaps
/// decided on `module`.
fn import_m(source: &str, module: &str) -> (Result<(), CranelispError>, usize) {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(
        root.path().join("d.cl"),
        "(deftype T [:primitives/Int v])\n(defn f [] 1)\n",
    )
    .unwrap();
    std::fs::write(root.path().join("m.cl"), source).unwrap();
    let mut s = session(root.path());
    s.eval("(platform stdio)").expect("the platform loads");
    s.eval("(import [d [f]])").expect("`d` loads");
    let answer = counted(&mut s, module, |s| s.eval("(import [m [g]])").map(drop));
    s.shutdown();
    answer
}

// spec: spec/08-modules.md §8.5.4, §8.9.3 — row 2: a pool module that names an
// absent member of a platform, as a value, a type or in a macro body, is
// refused on its first attempt, at the reference and in the words an ordinary
// module's absent member gets.
#[test]
fn a_module_naming_an_absent_platform_member_is_refused_at_once() {
    if !stdio_is_built() {
        return;
    }
    for (body, refusal) in [
        ("(defn g [] (MOD/zz))", "has no member 'zz'"),
        ("(defn g [:MOD/Zz x] 0)", "has no member 'Zz'"),
        (
            "(defmacro bad [] (MOD/zz))\n(defn g [] (bad))",
            "unresolved cross-module reference: MOD/zz",
        ),
    ] {
        let [platform, ordinary] = [STDIO, "d"].map(|module| {
            let source = format!("(defn a [] 1)\n{}\n", body.replace("MOD", module));
            let (answer, decided) = import_m(&source, module);
            let error = answer.expect_err("the member is absent");
            let text = error.to_string();
            assert!(text.contains(&refusal.replace("MOD", module)), "{text}");
            assert_eq!(decided, 1, "refused on the first attempt: {text}");
            assert!(error.location().file().unwrap().ends_with("m.cl"), "{text}");
            let span = error.span();
            let at = &source[span.start as usize..span.end as usize];
            assert!(at.to_lowercase().contains("zz"), "{text}: at {at:?}");
            at.replace(&format!("{module}/"), "MOD/")
        });
        assert_eq!(platform, ordinary, "located as the ordinary module's is");
    }
}

// spec: spec/08-modules.md §8.5.4, §8.9.3 — row 2, control: a member that
// exists compiles, as a value and in a macro body from the platform, and as a
// type from an ordinary module, since a platform exports none.
#[test]
fn a_module_naming_a_present_member_compiles() {
    if !stdio_is_built() {
        return;
    }
    for (source, module) in [
        ("(defn g [] (platform.stdio/print \"a\"))\n", STDIO),
        (
            "(defmacro ok [] (let [p platform.stdio/print] (macros/SexpInt 2)))\n\
             (defn g [] (ok))\n",
            STDIO,
        ),
        ("(defn g [:d/T x] 0)\n", "d"),
    ] {
        let (answer, _) = import_m(source, module);
        answer.unwrap_or_else(|e| panic!("{source}: {e}"));
    }
}

// spec: spec/08-modules.md §8.5.4; repl/spec/05-error-presentation.md — row 4:
// a turn, a `begin` and `/type` each say the platform lacks the member, and
// the next turn answers.
#[test]
fn a_prompt_naming_an_absent_platform_member_is_refused() {
    if !stdio_is_built() {
        return;
    }
    let root = tempfile::tempdir().unwrap();
    let mut s = session(root.path());
    s.eval("(platform stdio)").expect("the platform loads");
    let refusal = "module 'platform.stdio' has no member 'zz'";
    for input in ["(platform.stdio/zz)", "(begin (platform.stdio/zz) 5)"] {
        let (answer, decided) = counted(&mut s, STDIO, |s| s.eval(input).map(drop));
        let text = answer.expect_err("the member is absent").to_string();
        assert!(text.contains(refusal), "{input}: {text}");
        assert_eq!(decided, 1, "{input}: {text}");
        assert_eq!(eval_int(&mut s, "7"), 7);
    }
    let shown = s.handle_type("(platform.stdio/zz)");
    assert!(shown.contains(refusal), "{shown}");
    assert_eq!(eval_int(&mut s, "7"), 7);
    s.shutdown();
}

// spec: spec/08-modules.md §8.5.4; repl/spec/14-file-watching.md §14.5 — row
// 4: a save that names an absent member fails the module's reload on its first
// attempt and locks the session, for a platform as for an ordinary module, and
// a repaired save unlocks it.
#[test]
fn a_save_naming_an_absent_member_locks_until_it_is_repaired() {
    if !stdio_is_built() {
        return;
    }
    for module in [STDIO, "d"] {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("d.cl"), "(defn f [] 1)\n").unwrap();
        let file = root.path().join("m.cl");
        std::fs::write(&file, "(defn g [] 3)\n").unwrap();
        let mut s = session(root.path());
        s.eval("(platform stdio)").expect("the platform loads");
        s.eval("(import [d [f]])").expect("`d` loads");
        s.eval("(import [m [g]])").expect("`m` loads");
        let save = |s: &mut CompilerSession, source: &str| {
            std::fs::write(&file, source).unwrap();
            let outcomes = s.run_reload_plan(vec![(ModuleFullPath::from("m"), file.clone())]);
            outcomes
                .iter()
                .filter_map(|outcome| outcome.notice())
                .collect::<String>()
        };

        let source = format!("(defn g [] ({module}/zz))\n");
        let (notice, decided) = counted(&mut s, module, |s| save(s, &source));
        assert!(
            notice.contains(&format!("module '{module}' has no member 'zz'")),
            "{notice}"
        );
        assert_eq!(decided, 1, "{notice}");
        assert!(s.is_locked(), "{module}: the save locks the session");
        let CommandResult::Final(refused) = s.process_commands("(g)", &mut Vec::new()) else {
            panic!("{module}: the next turn is refused");
        };
        assert!(refused.contains("m.cl"), "{refused}");

        save(&mut s, "(defn g [] 5)\n");
        assert!(!s.is_locked(), "{module}: the repaired save unlocks it");
        assert_eq!(eval_int(&mut s, "(g)"), 5);
        s.shutdown();
    }
}

// spec: spec/08-modules.md §8.5.4 — row 5: a new session holds its seeded
// modules as loaded, so a member one lacks is refused on the first attempt.
#[test]
fn the_seeded_modules_are_loaded_from_the_start() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(root.path());
    let observed = s.shared.scheduler.readiness_observation();
    for module in ["primitives", "macros"] {
        assert!(
            s.shared.scheduler.has_loaded(&ModuleFullPath::from(module)),
            "{module}"
        );
        assert_eq!(verdict(&s, &observed, module), GapVerdict::Absent);
    }
    let (answer, decided) = counted(&mut s, "macros", |s| s.eval("(macros/zz)").map(drop));
    let text = answer.expect_err("the member is absent").to_string();
    assert!(text.contains("has no member 'zz'"), "{text}");
    assert_eq!(decided, 1, "{text}");
    s.shutdown();
}

// spec: spec/08-modules.md §8.5.4, §8.9.3 — §20.6 row 10: a module that
// imports from a platform, or names an absent member of it, while it is being
// installed waits for it, and then answers, or is refused because the member
// is absent. A qualified reference to an existing member needs no wait: the
// table arrives whole.
#[test]
fn a_reader_waits_for_a_platform_being_installed() {
    use crate::scheduler::ModulePool;
    use crate::session_v4::nice_worker::hooks;
    if !stdio_is_built() {
        return;
    }
    let m = ModuleFullPath::from("m");
    for (source, refusal) in [
        (
            "(import [platform.stdio [print]])\n(defn g [] (print \"a\"))\n",
            None,
        ),
        (
            "(defn g [] (platform.stdio/zz))\n",
            Some("has no member 'zz'"),
        ),
    ] {
        let root = tempfile::tempdir().unwrap();
        let file = root.path().join("m.cl");
        std::fs::write(&file, source).unwrap();
        let mut s = session(root.path());
        let (shared, reader) = (Arc::clone(&s.shared), m.clone());
        let (seen, pool_of_m) = std::sync::mpsc::channel();
        hooks::arm(&hooks::PLATFORM_INSERTED, move |_| {
            super::admit_declared_child(&shared, &user(), &reader, &file).expect("`m` is queued");
            let pool = || shared.scheduler.module_pool(&reader);
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(3);
            while !matches!(
                pool(),
                Some(ModulePool::TypecheckBlocked | ModulePool::Failed)
            ) && std::time::Instant::now() < deadline
            {
                std::thread::sleep(std::time::Duration::from_millis(1));
            }
            seen.send(pool()).unwrap();
        });
        s.eval("(platform stdio)").expect("the platform loads");
        assert_eq!(
            pool_of_m.try_recv().expect("the hook ran"),
            Some(ModulePool::TypecheckBlocked),
            "{source}: the reader waits"
        );
        let answer = s.shared.scheduler.wait_module_inmem_complete_blocking(&m);
        match refusal {
            None => answer.unwrap_or_else(|e| panic!("{source}: {e}")),
            Some(refusal) => {
                let error = answer.expect_err("the member is absent").to_string();
                assert!(error.contains(refusal), "{error}");
            }
        }
        s.shutdown();
    }
}
