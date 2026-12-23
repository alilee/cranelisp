//! The rows of `design/int/s130-src-defects.md` §29: a start with the cache
//! holds the definitions its file gives and no other, as one without it.

use std::path::Path;

use super::*;
use cranelisp_backend::cache::manifest::{read_manifest, write_manifest};
use cranelisp_types::CodegenBehaviour;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Cache {
    On,
    Off,
}

pub(crate) fn session(root: &Path, run_mode: RunMode, cache: Cache) -> CompilerSession {
    session_with_workers(root, run_mode, cache, 1)
}

/// [`session`] with `workers` priority workers.
pub(crate) fn session_with_workers(
    root: &Path,
    run_mode: RunMode,
    cache: Cache,
    workers: usize,
) -> CompilerSession {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: cache == Cache::Off,
            codegen_behaviour: match run_mode {
                RunMode::Link => CodegenBehaviour::ObjectOnly,
                _ => CodegenBehaviour::InMemoryAndObject,
            },
            priority_workers: workers,
            nice_workers: 1,
            run_mode,
        },
        root.to_path_buf(),
        "user",
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s
}

/// A prompt over `root`, started as `main.rs` starts it.
pub(crate) fn prompt(root: &Path, cache: Cache) -> CompilerSession {
    let mut s = session(root, RunMode::Repl, cache);
    s.register_module("user").unwrap();
    s.wait_inmem_complete().unwrap();
    s.mark_entry_eval_owned();
    s
}

pub(crate) fn close(mut s: CompilerSession) {
    s.wait_object_complete().unwrap();
    s.shutdown();
}

pub(crate) fn answer(s: &mut CompilerSession, source: &str) -> Result<i64, String> {
    match s.eval(source) {
        Ok(Some(mut result)) => {
            let value = result.value();
            result.release_program_result();
            Ok(value)
        }
        Ok(None) => Ok(0),
        Err(error) => Err(error.to_string()),
    }
}

/// Whether the stored entry of `user` holds the key of a file the session
/// wrote itself.
fn stored_as_written(root: &Path) -> bool {
    let manifest = read_manifest(&root.join(".cranelisp-cache")).expect("a manifest");
    let entry = manifest
        .get_module(&ModuleFullPath::from("user"))
        .expect("an entry for user");
    entry.source_hash.starts_with("regenerated:")
}

/// A session that enters `turns` and closes; its file is the one it wrote.
fn written_by_a_session(root: &Path, turns: &[&str]) {
    let mut s = prompt(root, Cache::On);
    for turn in turns {
        s.eval(turn).unwrap_or_else(|e| panic!("{turn}: {e}"));
    }
    close(s);
    assert!(
        stored_as_written(root),
        "precondition: the session wrote it"
    );
}

/// Names `foo` with one macro call, then makes the same call name `bar`.
const MACRO_CHANGED: &[&str] = &[
    "(defmacro mk [] `(defn foo [] 7))",
    "(mk)",
    "(defn kept [] 5)",
    "(defmacro mk [] `(defn bar [] 8))",
];
/// The same through a function the macro calls.
const HELPER_CHANGED: &[&str] = &[
    "(defn nm [] (macros/SexpSym \"foo\"))",
    "(defmacro mk [] `(defn ~(nm) [] 7))",
    "(mk)",
    "(defn kept [] 5)",
    "(defn nm [] (macros/SexpSym \"bar\"))",
];

// spec: repl/spec/15-session-persistence.md §15.4; repl/spec/18-redefinition.md
// §18.8 — row 1: a saved macro call expands again at a start, so a name it no
// longer gives is undefined, with the cache and without, at the first start and
// the next.
#[test]
fn a_start_with_the_cache_holds_only_what_its_file_gives() {
    let root = tempfile::tempdir().unwrap();
    written_by_a_session(root.path(), MACRO_CHANGED);
    for cache in [Cache::Off, Cache::On, Cache::On] {
        let mut s = prompt(root.path(), cache);
        assert_eq!(answer(&mut s, "(kept)"), Ok(5), "{cache:?}");
        assert_eq!(answer(&mut s, "(bar)"), Ok(8), "{cache:?}");
        let error = answer(&mut s, "(foo)").unwrap_err();
        assert!(
            error.contains("undefined variable: foo"),
            "{cache:?}: {error}"
        );
        close(s);
    }
}

// spec: spec/01-lexical.md §1.4.9 — row 2: a macro call that would define
// `q$r`, a name source cannot spell, is refused at the prompt, keeps nothing
// and leaves the file as it was; a file that holds the call is refused at a
// start.
#[test]
fn a_macro_call_cannot_define_a_name_source_cannot_spell() {
    const REFUSAL: &str = "`q$r` is not a valid name for a definition";
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("user.cl");
    let mut s = prompt(root.path(), Cache::On);
    for turn in [
        "(defmacro mq [] `(defn ~(macros/SexpSym \"q$r\") [] 7))",
        "(defmacro cq [] `(~(macros/SexpSym \"q$r\")))",
        "(defn kept [] 5)",
    ] {
        answer(&mut s, turn).unwrap();
    }
    let file = std::fs::read_to_string(&path).unwrap();
    let error = answer(&mut s, "(mq)").unwrap_err();
    assert!(error.contains(REFUSAL), "{error}");
    assert_eq!(std::fs::read_to_string(&path).unwrap(), file);
    close(s);
    for cache in [Cache::Off, Cache::On, Cache::On] {
        let mut s = prompt(root.path(), cache);
        assert_eq!(answer(&mut s, "(kept)"), Ok(5), "{cache:?}");
        let error = answer(&mut s, "(cq)").unwrap_err();
        assert!(
            error.contains("undefined variable: q$r"),
            "{cache:?}: {error}"
        );
        close(s);
    }

    std::fs::write(&path, format!("{file}(mq)\n")).unwrap();
    for cache in [Cache::Off, Cache::On] {
        let mut s = session(root.path(), RunMode::Repl, cache);
        let error = s.register_module("user").unwrap_err().to_string();
        assert!(error.contains(REFUSAL), "{cache:?}: {error}");
        s.shutdown();
    }
}

/// How a start of `user` in `mode` over a file written by `turns` is refused.
fn refused_start(turns: &[&str], mode: RunMode, cache: Cache) -> String {
    let root = tempfile::tempdir().unwrap();
    written_by_a_session(root.path(), turns);
    let mut s = session(root.path(), mode, cache);
    let Err(error) = s.register_module("user") else {
        panic!("{mode:?}, cache {cache:?}: the start is accepted");
    };
    s.shutdown();
    error
        .to_string()
        .replace(&root.path().display().to_string(), "")
}

// spec: repl/spec/18-redefinition.md §18.8 — row 1 under `--run` and `--link`:
// a `main` that calls the name is refused in both, with the cache and without.
#[test]
fn a_batch_start_with_the_cache_refuses_a_name_its_file_no_longer_gives() {
    let mut turns = MACRO_CHANGED.to_vec();
    turns.insert(turns.len() - 1, "(defn main [] (primitives/pure (foo)))");
    for mode in [RunMode::Run, RunMode::Link] {
        for cache in [Cache::Off, Cache::On] {
            let error = refused_start(&turns, mode, cache);
            assert!(
                error.contains("undefined variable: foo"),
                "{mode:?}, cache {cache:?}: {error}"
            );
        }
    }
}

// spec: spec/09-macros.md §9.3 — row 1 with the name from a function of the
// macro's own module: the prompt refuses such a macro at its `defmacro`
// (`design/int/s130-src-defects.md` §34), so the file is one an older session
// saved; reading it is refused, and a start with the cache says the same words
// in every mode.
#[test]
fn a_start_with_the_cache_refuses_the_file_a_start_without_it_refuses() {
    let saved: String = HELPER_CHANGED
        .iter()
        .map(|form| format!("{form}\n"))
        .collect();
    let refused = |mode: RunMode, cache: Cache| {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("user.cl"), &saved).unwrap();
        let mut s = session(root.path(), mode, cache);
        let error = s
            .register_module("user")
            .expect_err("the file does not compile");
        s.shutdown();
        error
            .to_string()
            .replace(&root.path().display().to_string(), "")
    };
    for mode in [RunMode::Repl, RunMode::Run, RunMode::Link] {
        let without = refused(mode, Cache::Off);
        assert!(without.contains("undefined variable: nm"), "{without}");
        assert_eq!(refused(mode, Cache::On), without);
    }
    let root = tempfile::tempdir().unwrap();
    let mut s = prompt(root.path(), Cache::On);
    let refusal = answer(&mut s, HELPER_CHANGED[0]).and_then(|_| answer(&mut s, HELPER_CHANGED[1]));
    assert!(refusal.is_err_and(|e| e.contains("macro `mk`: undefined variable: nm")));
    s.shutdown();
}

fn is_cached(s: &CompilerSession, module: &str) -> bool {
    s.shared
        .scheduler
        .is_cached_module(&ModuleFullPath::from(module))
}

// spec: spec/08-modules.md §8.5; spec/05-definitions.md §5.4 — §30 row 1: two
// imported clauses of one name are selected, and two that overlap are refused,
// in the same words at each of four starts over one cache, in every mode, by
// name and by wildcard. A module an import form names is loaded by that form,
// so the entry must not hold its names before.
#[test]
fn each_cached_start_takes_the_entrys_imports_as_the_first_did() {
    for names in ["[x]", "[*]"] {
        for (b, overlaps) in [("String", false), ("Int", true)] {
            for mode in [RunMode::Repl, RunMode::Run, RunMode::Link] {
                let root = tempfile::tempdir().unwrap();
                for (file, text) in [
                    ("a.cl", "(defn x [:primitives/Int p] 1)\n".to_string()),
                    ("b.cl", format!("(defn x [:primitives/{b} p] 2)\n")),
                    (
                        "user.cl",
                        format!(
                            "(import [a {names}])\n(import [b {names}])\n\
                             (defn k [] (x 2))\n(defn main [] (primitives/pure (k)))\n"
                        ),
                    ),
                ] {
                    std::fs::write(root.path().join(file), text).unwrap();
                }
                let mut first = None;
                for start in 0..4 {
                    let leg = format!("{names} {b} {mode:?}, start {start}");
                    let mut s = session(root.path(), mode, Cache::On);
                    let started = s.register_module("user").map_err(|e| e.to_string());
                    let loaded = is_cached(&s, "a") && is_cached(&s, "b");
                    let answer = match started {
                        Err(error) => {
                            s.shutdown();
                            assert!(error.contains("overlap"), "{leg}: {error}");
                            assert!(!error.contains("internal"), "{leg}: {error}");
                            error
                        }
                        Ok(_) => {
                            if mode == RunMode::Repl {
                                s.wait_inmem_complete().unwrap();
                                s.mark_entry_eval_owned();
                                assert_eq!(answer(&mut s, "(k)"), Ok(1), "{leg}");
                            }
                            close(s);
                            assert_eq!(loaded, start > 0, "{leg}: a and b from the cache");
                            "started".to_string()
                        }
                    };
                    assert_eq!(answer != "started", overlaps, "{leg}");
                    assert_eq!(*first.get_or_insert(answer.clone()), answer, "{leg}");
                }
            }
        }
    }
}

// spec: design/int/int.md §7.6.3 — *The preload goes*, row 3: the entry compiled
// again from the same text gives the same slots, so a module that imports it is
// restored at every later start. With its record of the entry altered it is
// compiled again, and answers.
#[test]
fn a_module_that_imports_the_entry_is_restored_at_later_starts() {
    let root = tempfile::tempdir().unwrap();
    for (file, text) in [
        (
            "user.cl",
            "(defn id [x] x)\n(defn one [] (id 1))\n(defn two [] (id 2))\n",
        ),
        (
            "w.cl",
            "(import [user [one two]])\n(defn sum [] (primitives/add-i64 (one) (two)))\n",
        ),
        ("aside.cl", "(defn a [] 1)\n"),
    ] {
        std::fs::write(root.path().join(file), text).unwrap();
    }
    let restored = |start: &str| {
        let mut s = prompt(root.path(), Cache::On);
        // Named from a module the entry does not reach; `/mod w` would compile
        // `w` again.
        assert_eq!(s.handle_mod("aside"), None, "{start}");
        assert_eq!(answer(&mut s, "(w/sum)"), Ok(3), "{start}");
        let restored = matches!(
            s.shared.cache.loaded_source(&ModuleFullPath::from("w")),
            Some(crate::cache::dependency_record::LoadedSource::Restored { .. })
        );
        close(s);
        restored
    };
    let starts = ["first", "second", "third"].map(restored);
    assert_eq!(starts, [false, true, true]);

    let cache = root.path().join(".cranelisp-cache");
    let mut manifest = read_manifest(&cache).unwrap();
    let recorded = &mut manifest.modules.get_mut("w").unwrap().dependency_hashes;
    recorded.get_mut("user").unwrap().push('0');
    write_manifest(&cache, &manifest).unwrap();
    assert!(!restored("altered"));
    assert!(restored("after"));
}

// spec: design/int/s130-src-defects.md §29 — row 4: an entry's table that holds a
// body its file does not give ends the start with that name, in a debug build.
// No start puts a table in place, so the test puts another session's. Every other row of this crate is its silent half.
#[test]
fn a_start_that_leaves_a_body_with_no_code_is_stopped_by_name() {
    let other = tempfile::tempdir().unwrap();
    written_by_a_session(other.path(), &["(defn foo [] 7)"]);
    let user = ModuleFullPath::from("user");
    let cache = other.path().join(".cranelisp-cache");
    let stored = cranelisp_backend::cache::try_load_cached_module(&cache, &user)
        .unwrap()
        .expect("user is stored");

    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("user.cl"), "(defn bar [] 8)\n").unwrap();
    let mut s = session(root.path(), RunMode::Repl, Cache::On);
    let table = stored.symbol_table.into_concrete::<crate::code::Code, ()>();
    cranelisp_types::install_module(&s.shared.symbol_tables, user, table);
    let stopped =
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| s.register_module("user")));
    let panic = stopped.expect_err("the start is stopped");
    let message = panic.downcast_ref::<String>().expect("a message");
    assert!(
        message.contains("the start of `user` left a body with no code: foo"),
        "{message}"
    );
    s.shutdown();
}
