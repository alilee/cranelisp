//! The rows of `design/int/s130-src-defects.md` §35 for a file that is read: an
//! inline `mod` in it is in the child's own file before anything is compiled.

use std::path::{Path, PathBuf};

use super::cached_start_tests::{Cache, answer, close, prompt};
use super::*;
use cranelisp_types::{CodegenBehaviour, CranelispError};

/// Every mode and the cache, on and off.
const STARTS: [(RunMode, Cache); 6] = [
    (RunMode::Run, Cache::On),
    (RunMode::Run, Cache::Off),
    (RunMode::Link, Cache::On),
    (RunMode::Link, Cache::Off),
    (RunMode::Repl, Cache::On),
    (RunMode::Repl, Cache::Off),
];

pub(crate) struct Project {
    root: PathBuf,
    _made: Option<tempfile::TempDir>,
}

impl Project {
    pub(crate) fn new(files: &[(&str, &str)]) -> Self {
        let made = tempfile::tempdir().unwrap();
        let project = Project {
            root: made.path().to_path_buf(),
            _made: Some(made),
        };
        for (file, text) in files {
            project.write(file, text);
        }
        project
    }

    /// A project another one keeps.
    pub(crate) fn at(root: &Path) -> Self {
        Project {
            root: root.to_path_buf(),
            _made: None,
        }
    }

    pub(crate) fn root(&self) -> &Path {
        &self.root
    }

    pub(crate) fn file(&self, name: &str) -> PathBuf {
        self.root().join(name)
    }

    pub(crate) fn write(&self, name: &str, text: &str) {
        let path = self.file(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    pub(crate) fn read(&self, name: &str) -> Option<String> {
        std::fs::read_to_string(self.file(name)).ok()
    }

    /// Load `user.cl` in `run_mode` with `workers`. A run and a prompt answer
    /// `(main)`; a link, which compiles no code in memory, answers nothing.
    pub(crate) fn start(
        &self,
        run_mode: RunMode,
        cache: Cache,
        workers: usize,
    ) -> Result<Option<i64>, String> {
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
            self.root().to_path_buf(),
            "user",
        )
        .expect("test session bootstrap");
        s.set_lib_dirs(Vec::new());
        let loaded = s
            .register_module("user")
            .and_then(|()| s.wait_inmem_complete().map_err(CranelispError::from));
        let outcome = match (loaded, run_mode) {
            (Err(error), _) => Err(error.to_string()),
            (Ok(()), RunMode::Link) => Ok(None),
            (Ok(()), RunMode::Repl) => {
                s.mark_entry_eval_owned();
                answer(&mut s, "(user/main)").map(Some)
            }
            (Ok(()), RunMode::Run) => match s.trampoline("user") {
                Ok(result) => {
                    let value = result.exit_code();
                    result.release();
                    Ok(Some(i64::from(value)))
                }
                Err(error) => Err(format!("{error:?}")),
            },
        };
        if outcome.is_ok() {
            s.wait_object_complete().unwrap();
        }
        s.shutdown();
        outcome
    }
}

fn is(value: i64, run_mode: RunMode) -> Result<Option<i64>, String> {
    Ok((!matches!(run_mode, RunMode::Link)).then_some(value))
}

// spec: spec/08-modules.md §8.2.2, §8.2.3 — rows 1, 2 and 3, in every mode, with
// the cache and without: the body answers over a child's file with other text,
// a comment or layout the user added included, and the file holds the body as
// written; the parent keeps its other bytes and its `mod-`, and the next start
// agrees and leaves the files.
#[test]
fn a_body_in_a_file_answers_over_the_childs_file_in_every_mode() {
    let commented = ";; mine\n(defn c [] 4)\n";
    for (run_mode, cache) in STARTS {
        for held in [None, Some("(defn c [] 3)\n"), Some(commented)] {
            for head in ["mod", "mod-"] {
                let leg = format!("{run_mode:?} {cache:?} {head} {held:?}");
                let rest = " ; tail\n(defn main [] (primitives/pure (user.jj/c)))\n";
                let body = "\n  ;; c\n  (defn c [] 4)\n";
                let source = format!(";; head\n({head} jj{body}){rest}");
                let p = Project::new(&[("user.cl", &source)]);
                if let Some(held) = held {
                    p.write("user/jj.cl", held);
                }
                for start in ["first", "second"] {
                    assert_eq!(
                        p.start(run_mode, cache, 1),
                        is(4, run_mode),
                        "{leg} {start}"
                    );
                    let parent = format!(";; head\n({head} jj){rest}");
                    assert_eq!(p.read("user.cl"), Some(parent), "{leg} {start}");
                    assert_eq!(p.read("user/jj.cl").as_deref(), Some(body), "{leg} {start}");
                }
            }
        }
    }
}

// spec: spec/08-modules.md §8.2.5 — row 4 (MI4): `p`, whose body reaches its
// innermost module at each depth, loads the first time and again, however the
// driver reaches it, with one worker and with four. Control: each level in its
// own file already.
#[test]
fn an_imported_nested_body_is_found_at_the_first_load() {
    for depth in 1..=4 {
        let names = &["ii", "jj", "kk", "ll"][..depth];
        let path = format!("p.{}", names.join("."));
        let inline = names
            .iter()
            .rev()
            .fold("(defn c [] 4)".to_string(), |body, name| {
                format!("(mod {name} {body})")
            });
        let by_path = format!("(defn k [] ({path}/c))\n");
        let by_name = format!("(import [{path} [c]])\n(defn k [] (c))\n");
        let imports_p = "(import [p [k]])\n(defn main [] (primitives/pure (k)))\n".to_string();
        let calls_path = format!("(defn main [] (primitives/pure ({path}/c)))\n");
        for (p_holds, driver) in [
            (&by_path, &imports_p),
            (&by_name, &imports_p),
            (&by_path, &calls_path),
        ] {
            for extracted in [false, true] {
                for run_mode in [RunMode::Run, RunMode::Link, RunMode::Repl] {
                    for workers in [1, 4] {
                        let leg = format!("{path} {run_mode:?} {workers} {extracted} {p_holds}");
                        let p = Project::new(&[("user.cl", driver)]);
                        if extracted {
                            p.write("p.cl", &format!("(mod ii)\n{p_holds}"));
                            for level in 1..depth {
                                let file = format!("p/{}.cl", names[..level].join("/"));
                                p.write(&file, &format!("(mod {})", names[level]));
                            }
                            p.write(&format!("p/{}.cl", names.join("/")), "(defn c [] 4)");
                        } else {
                            p.write("p.cl", &format!("{inline}\n{p_holds}"));
                        }
                        for start in ["first", "second"] {
                            let outcome = p.start(run_mode, Cache::On, workers);
                            assert_eq!(outcome, is(4, run_mode), "{leg} {start}");
                        }
                        assert_eq!(
                            p.read("p.cl"),
                            Some(format!("(mod ii)\n{p_holds}")),
                            "{leg}"
                        );
                        let innermost = p.read(&format!("p/{}.cl", names.join("/")));
                        assert_eq!(innermost.as_deref(), Some("(defn c [] 4)"), "{leg}");
                    }
                }
            }
        }
    }
}

// spec: spec/08-modules.md §8.2.2 — rows 1 and 4: a body entered again in a file
// answers although the child and what calls it are in the cache, also where the
// driver names the child alone and not the file that holds the body.
#[test]
fn a_body_entered_again_answers_over_a_cached_child() {
    for driver in [
        "(import [p [k]])\n(defn main [] (primitives/pure (k)))\n",
        "(defn main [] (primitives/pure (p.ii.jj/c)))\n",
    ] {
        for run_mode in [RunMode::Run, RunMode::Repl] {
            let p = Project::new(&[("user.cl", driver)]);
            for value in [4, 5, 4] {
                let source =
                    format!("(mod ii (mod jj (defn c [] {value})))\n(defn k [] (p.ii.jj/c))\n");
                p.write("p.cl", &source);
                for start in ["first", "second"] {
                    let outcome = p.start(run_mode, Cache::On, 1);
                    assert_eq!(outcome, is(value, run_mode), "{driver} {value} {start}");
                }
                assert_eq!(p.read("p/ii.cl").as_deref(), Some("(mod jj)"));
            }
        }
    }
}

/// Every source the session has read or written is as it last saw it, so no
/// poll takes one for a save.
fn nothing_to_poll(s: &CompilerSession) {
    for entry in s.shared.recorded_sources.iter() {
        let now = crate::watch::FileState::of_read(&std::fs::read_to_string(entry.key()));
        assert_eq!(now.as_ref(), Some(entry.value()), "{:?}", entry.key());
    }
}

/// What a poll that finds `files` changed does; its notices.
fn poll(s: &mut CompilerSession, p: &Project, files: &[(&str, &str)]) -> Vec<String> {
    let mut roots: Vec<(ModuleFullPath, PathBuf)> = files
        .iter()
        .map(|(module, file)| (ModuleFullPath::from(*module), p.file(file)))
        .collect();
    let retired = s.retire_undeclared_children(&mut roots);
    assert!(retired.is_empty(), "{retired:?}");
    s.run_reload_plan(roots)
        .iter()
        .filter_map(|outcome| outcome.notice())
        .collect()
}

// spec: repl/spec/14-file-watching.md §14.2; spec/08-modules.md §8.2.2 — row 9b:
// a parent saved with a body answers it under a loaded child, also when the
// child's own file was saved at the same moment, or one poll before. The poll
// names the child's file first, as a directory may.
#[test]
fn a_saved_body_answers_over_a_loaded_childs_own_save() {
    const CHILD: &str = ";; theirs\n(defn c [] 8)\n";
    const CALLER: &str = "(defn k [] (p.jj/c))\n";
    for (both, earlier) in [(true, false), (false, true), (false, false)] {
        let leg = format!("both={both} earlier={earlier}");
        let p = Project::new(&[
            ("user.cl", ""),
            ("p.cl", &format!("(mod jj)\n{CALLER}")),
            ("p/jj.cl", "(defn c [] 3)\n"),
        ]);
        let mut s = prompt(p.root(), Cache::On);
        s.eval("(import [p [k]])").unwrap();
        assert_eq!(answer(&mut s, "(k)"), Ok(3), "{leg}");
        if earlier {
            p.write("p/jj.cl", CHILD);
            poll(&mut s, &p, &[("p.jj", "p/jj.cl")]);
            assert_eq!(answer(&mut s, "(k)"), Ok(8), "{leg}");
        }
        p.write("p.cl", &format!("(mod jj (defn c [] 4))\n{CALLER}"));
        let mut changed = vec![("p", "p.cl")];
        if both {
            p.write("p/jj.cl", CHILD);
            changed.insert(0, ("p.jj", "p/jj.cl"));
        }
        let notices = poll(&mut s, &p, &changed);
        assert!(
            notices.contains(&"[updated: jj.cl]".to_string()),
            "{leg}: {notices:?}"
        );
        assert!(!s.is_locked(), "{leg}");
        assert_eq!(answer(&mut s, "(k)"), Ok(4), "{leg}");
        assert_eq!(p.read("p/jj.cl").as_deref(), Some("(defn c [] 4)"), "{leg}");
        assert_eq!(p.read("p.cl"), Some(format!("(mod jj)\n{CALLER}")), "{leg}");
        nothing_to_poll(&s);
        close(s);
        for cache in [Cache::On, Cache::Off] {
            let mut s = prompt(p.root(), cache);
            assert_eq!(answer(&mut s, "(k)"), Ok(4), "{leg} {cache:?}");
            close(s);
        }
    }
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.1 —
// row 11: a start at the prompt cuts the parent, so what the child is given
// afterwards, here at the prompt in the child, is there after a restart.
#[test]
fn a_child_changed_after_a_prompt_start_keeps_its_change() {
    let p = Project::new(&[(
        "user.cl",
        "(mod ii (defn c [] 4))\n(defn k [] (user.ii/c))\n",
    )]);
    let mut s = prompt(p.root(), Cache::On);
    assert_eq!(
        p.read("user.cl").unwrap(),
        "(mod ii)\n(defn k [] (user.ii/c))\n"
    );
    nothing_to_poll(&s);
    assert_eq!(s.handle_mod("user.ii"), None);
    s.eval("(defn c [] 6)").unwrap();
    assert_eq!(s.take_save_error(), None);
    // The cut wrote the body as typed, with no final line break, and the save
    // keeps the file's layout (§22.3).
    assert_eq!(p.read("user/ii.cl").as_deref(), Some("(defn c [] 6)"));
    assert_eq!(s.handle_mod("user"), None);
    s.eval("(defn next [] 7)").unwrap();
    assert_eq!(
        s.take_save_error(),
        None,
        "the parent is saved as any file is"
    );
    close(s);
    for cache in [Cache::On, Cache::Off] {
        let mut s = prompt(p.root(), cache);
        for (call, value) in [("(k)", 6), ("(next)", 7)] {
            assert_eq!(answer(&mut s, call), Ok(value), "{cache:?}");
        }
        close(s);
    }
}

// spec: spec/08-modules.md §8.2.2 — row 12, rule 6 of Q-0087: a file read in a
// refused turn keeps its cut: the parent names the child, whose file has the
// body that does not compile. Mended there, the turn is accepted.
#[test]
fn a_body_that_does_not_compile_still_moves() {
    let p = Project::new(&[
        ("user.cl", ""),
        (
            "p.cl",
            "(mod ii (defn c [] (nope)))\n(defn k [] (p.ii/c))\n",
        ),
    ]);
    let mut s = prompt(p.root(), Cache::On);
    let refusal = answer(&mut s, "(import [p [k]])").unwrap_err();
    assert!(refusal.contains("nope"), "{refusal}");
    assert_eq!(p.read("p/ii.cl").as_deref(), Some("(defn c [] (nope))"));
    assert_eq!(p.read("p.cl").unwrap(), "(mod ii)\n(defn k [] (p.ii/c))\n");
    assert!(!s.is_locked());
    p.write("p/ii.cl", "(defn c [] 4)\n");
    s.eval("(import [p [k]])").unwrap();
    assert_eq!(answer(&mut s, "(k)"), Ok(4));
    close(s);
}
