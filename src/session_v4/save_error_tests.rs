//! The rows of `design/int/s130-src-defects.md` §28: a turn whose save fails
//! owes an error that names the file, the reason and what is not saved.

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};

use super::*;
use cranelisp_types::{CodegenBehaviour, Symbol};

const DENIED: &str = "Permission denied (os error 13)";

struct World {
    root: tempfile::TempDir,
    s: CompilerSession,
}

impl World {
    /// A prompt over `user.cl` and the modules `m` and `n`.
    fn new(user: &str) -> Self {
        let root = tempfile::tempdir().unwrap();
        for (name, text) in [
            ("user.cl", user),
            ("m.cl", "(defn h [] 2)\n"),
            ("n.cl", "(defn q [] 3)\n"),
        ] {
            std::fs::write(root.path().join(name), text).unwrap();
        }
        let mut s = CompilerSession::new(
            SessionSettings {
                no_color: true,
                no_cache: true,
                codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
                priority_workers: 1,
                nice_workers: 0,
                run_mode: RunMode::Repl,
            },
            root.path().to_path_buf(),
            "user",
        )
        .expect("test session bootstrap");
        s.set_lib_dirs(Vec::new());
        s.register_module("user").unwrap();
        s.wait_inmem_complete().unwrap();
        s.mark_entry_eval_owned();
        World { root, s }
    }

    fn file(&self) -> PathBuf {
        self.root.path().join("user.cl")
    }

    fn saved(&self) -> String {
        std::fs::read_to_string(self.file()).unwrap()
    }

    /// Whether the directory, so a save, can be written.
    fn writable(&self, writable: bool) {
        mode(self.root.path(), if writable { 0o755 } else { 0o555 });
    }

    fn answer(&mut self, source: &str) -> Result<Option<i64>, String> {
        match self.s.eval(source) {
            Ok(Some(mut result)) => {
                let value = matches!(result, EvalResult::Val { .. }).then(|| result.value());
                result.release_program_result();
                Ok(value)
            }
            Ok(None) => Ok(None),
            Err(error) => Err(error.to_string()),
        }
    }

    fn error(&self, reason: &str, unsaved: &str, pronoun: &str) -> Option<String> {
        Some(format!(
            "failed to save {}: {reason}; {unsaved}; until saved, a reload from an existing \
             backing file or a restart loses {pronoun}.",
            self.file().display()
        ))
    }
}

impl Drop for World {
    fn drop(&mut self) {
        self.writable(true);
        self.s.shutdown();
    }
}

fn mode(path: &Path, mode: u32) {
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode)).unwrap();
}

// spec: repl/spec/15-session-persistence.md §15.1 — row 1: the write fails. The
// turn's forms stay accepted, the error is whole, the next turn owes nothing,
// and a later save that works writes them.
#[test]
fn a_write_that_fails_names_what_the_turn_installed() {
    let definition = ("the definition is not saved", "it");
    let declaration = ("the declaration is not saved", "it");
    let definitions = ("the definitions are not saved", "them");
    let declarations = ("the declarations are not saved", "them");
    let both = ("the definitions and declarations are not saved", "them");
    for (turn, (unsaved, pronoun), call, value) in [
        ("(defn k [] 7)", definition, "(k)", 7),
        ("(defn old [] 9)", definition, "(old)", 9),
        ("(import [m [h]])", declaration, "(h)", 2),
        ("(import [m [h] n [q]])", declaration, "(q)", 3),
        ("(begin (defn k [] 7) (defn j [] 8))", definitions, "(j)", 8),
        ("(import [m [h]]) (import [n [q]])", declarations, "(q)", 3),
        ("(import [m [h]]) (defn k [] (h))", both, "(k)", 2),
    ] {
        let mut w = World::new("(defn old [] 1)\n");
        w.writable(false);
        w.answer(turn).unwrap();
        assert_eq!(
            w.s.take_save_error(),
            w.error(DENIED, unsaved, pronoun),
            "{turn}"
        );
        assert_eq!(w.saved(), "(defn old [] 1)\n", "{turn}");
        // Every turn tries what is owed, and counts it (§32, row 1).
        assert_eq!(w.answer(call), Ok(Some(value)), "{turn}");
        assert_eq!(
            w.s.take_save_error(),
            w.error(DENIED, unsaved, pronoun),
            "{turn}"
        );
        w.writable(true);
        w.answer("(defn later [] 5)").unwrap();
        assert_eq!(w.s.take_save_error(), None, "{turn}");
        let saved = w.saved();
        let kept =
            w.s.shared
                .symbol_tables
                .get(&ModuleFullPath::from("user"))
                .unwrap()
                .clone();
        for name in ["k", "j"].iter().filter(|name| kept.get(name).is_some()) {
            assert!(saved.contains(&format!("(defn {name} ")), "{turn}: {saved}");
        }
        assert_eq!(
            saved.matches("(import").count(),
            kept.imports.len(),
            "{turn}: {saved}"
        );
        assert!(saved.contains("(defn later"), "{turn}: {saved}");
    }
}

// spec: repl/spec/15-session-persistence.md §15.1 — row 1, a `mod` that names a
// child with a file: recorded on sight and handled, it is one declaration.
#[test]
fn a_mod_whose_save_fails_is_one_declaration() {
    let mut w = World::new("(defn old [] 1)\n");
    std::fs::create_dir(w.root.path().join("user")).unwrap();
    std::fs::write(w.root.path().join("user/ii.cl"), "(defn i [] 4)\n").unwrap();
    w.writable(false);
    w.answer("(mod ii)").unwrap();
    assert_eq!(
        w.s.take_save_error(),
        w.error(DENIED, "the declaration is not saved", "it")
    );
    assert_eq!(w.answer("(user.ii/i)"), Ok(Some(4)));
}

// spec: repl/spec/15-session-persistence.md §15.1 — row 2: each other reason.
#[test]
fn a_save_that_is_refused_gives_its_reason() {
    let one = ("the definition is not saved", "it");
    let user = ModuleFullPath::from("user");

    let mut w = World::new("(defn old [] 1)\n");
    w.answer("(defn k [] 7)").unwrap();
    w.s.shared
        .introspection
        .as_ref()
        .unwrap()
        .remove(&FQSymbol {
            module: user.clone(),
            symbol: Symbol::from("k"),
        });
    std::fs::write(w.file(), "(defn old [] 1)\n").unwrap();
    w.s.shared.record_source(
        &w.file(),
        crate::watch::FileState::of_source("(defn old [] 1)\n"),
    );
    w.answer("(defn j [] 8)").unwrap();
    assert_eq!(
        w.s.take_save_error(),
        w.error("no recorded source for `k`", one.0, one.1)
    );

    let mut w = World::new("(defn old [] 1)\n");
    std::fs::write(w.file(), "(defn old [] 11)\n").unwrap();
    w.answer("(defn k [] 7)").unwrap();
    let changed = "it changed on disk since the session last read it, and will be reloaded";
    assert_eq!(w.s.take_save_error(), w.error(changed, one.0, one.1));
    assert_eq!(w.saved(), "(defn old [] 11)\n");

    // The lock does not stop a save: the file of the module that failed is
    // protected by its own record (§32, *The step*). The lock is set by hand.
    let mut w = World::new("(defn old [] 1)\n");
    let file = w.root.path().join("m.cl");
    let m = ModuleFullPath::from("m");
    w.s.stand_failed(&m, &file, FailureCause::FailedSource);
    w.answer("(defn k [] 7)").unwrap();
    assert_eq!(w.s.take_save_error(), None);
    assert_eq!(w.saved(), "(defn old [] 1)\n\n(defn k [] 7)\n");
}

// spec: repl/spec/15-session-persistence.md §15.1 — row 3: a `begin` that stops
// after a form it installed owes the save error as well as its own.
#[test]
fn a_begin_that_stops_owes_the_save_of_what_it_installed() {
    let mut w = World::new("(defn old [] 1)\n");
    w.writable(false);
    let error = w
        .answer("(begin (defn k [] 7) (missing))")
        .expect_err("the begin stops");
    assert!(error.contains("missing"), "{error}");
    assert_eq!(
        w.s.take_save_error(),
        w.error(DENIED, "the definition is not saved", "it")
    );
    assert_eq!(w.answer("(k)"), Ok(Some(7)));
}

// spec: spec/08-modules.md §8.2.2 — row 5: the child's own file cannot be
// written, so the turn is refused, nothing is declared and no part of a file is
// left: the directory takes no file, or the disk is full.
#[test]
fn a_child_file_that_cannot_be_written_refuses_the_turn() {
    for full in [false, true] {
        let mut w = World::new("(defn old [] 1)\n");
        let dir = w.root.path().join("user");
        std::fs::create_dir(&dir).unwrap();
        if full {
            crate::source_file::hook::fail_writes_of("ii.cl");
        } else {
            mode(&dir, 0o555);
        }
        let refused = w.answer("(mod ii (defn i [] 4))");
        crate::source_file::hook::clear();
        mode(&dir, 0o755);
        let error = refused.expect_err("the turn is refused");
        let reason = if full {
            "No space left on device"
        } else {
            DENIED
        };
        assert!(error.contains("ii.cl") && error.contains(reason), "{error}");
        assert!(!dir.join("ii.cl").exists());
        let user = ModuleFullPath::from("user");
        let table = w.s.shared.symbol_tables.get(&user).unwrap();
        let declared = table.submodules.len();
        drop(table);
        assert_eq!((declared, w.s.take_save_error()), (0, None));
        assert_eq!(w.saved(), "(defn old [] 1)\n");
    }
}

// spec: repl/spec/15-session-persistence.md §15.1 — row 6, controls: a save
// that works, an expression and a comment owe nothing.
#[test]
fn a_turn_whose_save_does_not_fail_owes_nothing() {
    let mut w = World::new("(defn old [] 1)\n");
    for turn in ["(defn k [] 7)", "(k)", "; nothing", ""] {
        w.answer(turn).unwrap();
        assert_eq!(w.s.take_save_error(), None, "{turn:?}");
    }
    // Expressions leave nothing to write, so a file that cannot be written
    // is not missed.
    w.writable(false);
    w.answer("(k)").unwrap();
    assert_eq!(w.s.take_save_error(), None);

    // An empty text: the table's one definition is gone and no file holds it.
    let mut w = World::new("");
    w.s.regenerate_backing_file();
    assert_eq!(w.s.take_save_error(), None);
    assert_eq!(w.saved(), "");
}
