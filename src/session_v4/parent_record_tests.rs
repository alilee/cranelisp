//! The rows D1 to D4 of `design/int/s130-src-defects.md` §29, *A dotted
//! entry's parent*: a module's record holds a child by its uses of it, and not
//! by its declaration alone.

use std::path::Path;

use super::cached_start_tests::{Cache, answer, close};
use super::*;
use cranelisp_types::{CodegenBehaviour, CranelispError};

fn write(root: &Path, files: &[(&str, &str)]) {
    for (file, text) in files {
        let path = root.join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
}

/// A session started on `entry` as `main.rs` starts it, or its start's error.
fn start(
    root: &Path,
    entry: &str,
    run_mode: RunMode,
    cache: Cache,
) -> Result<CompilerSession, String> {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: cache == Cache::Off,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 1,
            run_mode,
        },
        root.to_path_buf(),
        entry,
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    let loaded = s
        .register_module(entry)
        .and_then(|_| s.wait_inmem_complete().map_err(CranelispError::from));
    if let Err(error) = loaded {
        s.shutdown();
        return Err(error.to_string());
    }
    s.mark_entry_eval_owned();
    Ok(s)
}

fn prompt(root: &Path, entry: &str, cache: Cache) -> CompilerSession {
    start(root, entry, RunMode::Repl, cache).unwrap()
}

fn restored(s: &CompilerSession, module: &str) -> bool {
    s.shared
        .scheduler
        .is_cached_module(&ModuleFullPath::from(module))
}

const CHILD: &str = "(deftype Token (Token [:primitives/Int n]))\n(defn f [] 7)\n";
const ONLY_DECLARES: &str = "(mod b)\n(defn h [] 3)\n";

// spec: spec/08-modules.md §8.1.1 — row D1: a start on `a.b`, whose parent only
// declares it, restores the parent from the second start on.
#[test]
fn a_parent_that_only_declares_the_entry_is_restored() {
    for mode in [RunMode::Run, RunMode::Repl] {
        let root = tempfile::tempdir().unwrap();
        let child = format!("{CHILD}(defn main [] (primitives/pure (f)))\n");
        write(
            root.path(),
            &[("a.cl", ONLY_DECLARES), ("a/b.cl", child.as_str())],
        );
        let starts: Vec<_> = (0..3)
            .map(|_| {
                let mut s = start(root.path(), "a.b", mode, Cache::On).unwrap();
                let seen = (restored(&s, "a"), answer(&mut s, "(f)"), {
                    s.set_current_module(ModuleFullPath::from("a"));
                    answer(&mut s, "(h)")
                });
                close(s);
                seen
            })
            .collect();
        let of = |restored| (restored, Ok(7), Ok(3));
        assert_eq!(starts, [of(false), of(true), of(true)], "{mode:?}");
    }
}

const TRAIT: &str = "(deftrait Z (zz [self] primitives/Int))\n";

// spec: spec/08-modules.md §8.1.1 — row D2: a parent that uses the entry in any
// way is compiled at each start on it, and answers, also once `f` has moved to
// another slot. The last parent imports nothing from its child and writes no
// name of it: its one use is the implementation it calls.
#[test]
fn a_parent_that_uses_the_entry_is_compiled_and_answers() {
    let implementation = "(import [t [Z zz]])\n(impl Z primitives/Int (defn zz [x] (f)))\n";
    for (leg, parent) in [
        ("call", "(mod b)\n(defn g [] (a.b/f))\n"),
        ("import", "(mod b)\n(import [a.b [f]])\n(defn g [] (f))\n"),
        (
            "type",
            "(mod b)\n(defn take [:a.b/Token x] (match x [(a.b/Token n) n]))\n\
             (defn g [] (take (a.b/Token 7)))\n",
        ),
        (
            "implementation",
            "(mod b)\n(import [m [mm] t [zz]])\n(defn g [] (zz 1))\n",
        ),
    ] {
        let root = tempfile::tempdir().unwrap();
        let child = format!("{implementation}{CHILD}");
        write(
            root.path(),
            &[
                ("t.cl", TRAIT),
                ("m.cl", "(import [a.b [f]])\n(defn mm [] (f))\n"),
                ("a.cl", parent),
                ("a/b.cl", child.as_str()),
            ],
        );
        for step in ["fresh", "cached", "moved", "moved again"] {
            if step == "moved" {
                let child = format!("(defn p [] 1)\n(defn q [] 2)\n{child}");
                write(root.path(), &[("a/b.cl", child.as_str())]);
            }
            let mut s = prompt(root.path(), "a.b", Cache::On);
            assert!(!restored(&s, "a"), "{leg}, {step}");
            s.set_current_module(ModuleFullPath::from("a"));
            assert_eq!(answer(&mut s, "(g)"), Ok(7), "{leg}, {step}");
            close(s);
        }
    }
}

/// What `call` answers at a start on `user`, with the modules restored.
fn called(root: &Path, call: &str, cache: Cache) -> (Result<i64, String>, [bool; 2]) {
    let mut s = prompt(root, "user", cache);
    let answered = answer(&mut s, call);
    let seen = [restored(&s, "a"), restored(&s, "w")];
    close(s);
    (answered, seen)
}

// spec: spec/07-traits.md §7.4; spec/08-modules.md §8.1.1 — row D3: a module
// that calls, through a trait, an implementation in a child of a module it
// imports follows the implementation, and not its declaration: a new body gives
// the new answer, and a removed file gives the error of a start without the
// cache.
#[test]
fn an_implementation_in_a_child_is_followed_by_its_uses() {
    let root = tempfile::tempdir().unwrap();
    let implementation = |value: i64| {
        format!("(import [t [Z zz]])\n(impl Z primitives/Int (defn zz [x] {value}))\n")
    };
    write(
        root.path(),
        &[
            ("t.cl", TRAIT),
            ("a.cl", "(mod c)\n(defn h [] 3)\n"),
            ("a/c.cl", implementation(7).as_str()),
            (
                "w.cl",
                "(import [a [h] t [zz]])\n(defn u [] (primitives/add-i64 (zz 1) (h)))\n",
            ),
        ],
    );
    let call = |cache| called(root.path(), "(w/u)", cache);
    assert_eq!(call(Cache::On), (Ok(10), [false, false]), "fresh");
    assert_eq!(call(Cache::On), (Ok(10), [true, true]), "cached");
    write(root.path(), &[("a/c.cl", implementation(8).as_str())]);
    assert_eq!(call(Cache::On), (Ok(11), [true, false]), "the body changed");
    std::fs::remove_file(root.path().join("a/c.cl")).unwrap();
    let removed = call(Cache::On).0.unwrap_err();
    assert!(removed.contains("a.c"), "{removed}");
    assert_eq!(removed, call(Cache::Off).0.unwrap_err(), "the file removed");
}

// spec: spec/08-modules.md §8.1.1, §8.5.4 — row D4: a child's file is changed
// and its parent, which only declares it, is restored; the child gives its new
// answer. Its file broken, then removed, gives the error of a start without
// the cache, for the child and for the parent.
#[test]
fn a_changed_child_leaves_the_parent_that_only_declares_it() {
    let root = tempfile::tempdir().unwrap();
    write(root.path(), &[("a.cl", ONLY_DECLARES), ("a/b.cl", CHILD)]);
    let call = |call: &str, cache| {
        let (answered, [a, _]) = called(root.path(), call, cache);
        (answered, a)
    };
    const SUM: &str = "(primitives/add-i64 (a/h) (a.b/f))";
    assert_eq!(call(SUM, Cache::On), (Ok(10), false), "fresh");
    assert_eq!(call(SUM, Cache::On), (Ok(10), true), "cached");
    write(root.path(), &[("a/b.cl", "(defn f [] 8)\n")]);
    assert_eq!(call(SUM, Cache::On), (Ok(11), true), "the child changed");
    for (leg, text) in [
        ("broken", Some("(defn f [] (nothing))\n")),
        ("removed", None),
    ] {
        match text {
            Some(text) => write(root.path(), &[("a/b.cl", text)]),
            None => std::fs::remove_file(root.path().join("a/b.cl")).unwrap(),
        }
        for asked in ["(a.b/f)", "(a/h)"] {
            let cached = call(asked, Cache::On).0;
            assert!(cached.is_err(), "{leg}, {asked}: {cached:?}");
            let fresh = call(asked, Cache::Off).0;
            if (leg, asked) == ("broken", "(a/h)") {
                // The wait for `a` reports whichever of the two modules it
                // finds failed first, with the cache and without.
                for error in [cached, fresh] {
                    let error = error.unwrap_err();
                    assert!(
                        error.ends_with("failed: type error: undefined variable: nothing"),
                        "{error}"
                    );
                }
            } else {
                assert_eq!(cached, fresh, "{leg}, {asked}");
            }
        }
    }
}
