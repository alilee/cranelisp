//! The rows of `design/int/s130-src-defects.md` §23.8: a reload rebuilds a
//! dependent that has no file from the text its save would have written, so
//! none of its compiled code calls a slot of a replaced module's old type. And
//! the rows of §23.9 change-set 1: the same for a module whose file was deleted
//! since it was loaded, and for one that declares an inline `mod`.

use super::*;
use cranelisp_types::{CodegenBehaviour, Symbol};
use std::path::Path;

const INT: &str = "(defn h [] 1)\n(defn g [x] (primitives/add-i64 (h) 5))\n";
const STRING: &str =
    "(defn h [] \"four\")\n(defn g [x] (primitives/add-i64 (primitives/str-len (h)) 5))\n";
/// Each type change with the answers of `(m/g 4)` before it and after it.
const TYPE_CHANGES: [(&str, i64, &str, i64); 2] = [(INT, 6, STRING, 9), (STRING, 9, INT, 6)];

/// How `user` comes to hold a definition and no file.
#[derive(Debug, Clone, Copy, PartialEq)]
enum NoFile {
    FailedSave,
    Deleted,
}
const NO_FILE: [NoFile; 2] = [NoFile::FailedSave, NoFile::Deleted];

struct World {
    root: tempfile::TempDir,
    s: CompilerSession,
}

fn open(root: &Path) -> CompilerSession {
    open_with_cache(root, false)
}

fn open_with_cache(root: &Path, cache: bool) -> CompilerSession {
    let mut s = unstarted(root, cache);
    s.register_module("user").unwrap();
    s.mark_entry_eval_owned();
    s
}

fn unstarted(root: &Path, cache: bool) -> CompilerSession {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: !cache,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: usize::from(cache),
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        "user",
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s
}

impl World {
    /// A session over `files`, each loaded, at the prompt of `user`.
    fn new(files: &[(&str, &str)]) -> Self {
        let root = tempfile::tempdir().unwrap();
        for (module, source) in files {
            std::fs::write(root.path().join(format!("{module}.cl")), source).unwrap();
        }
        let mut s = open(root.path());
        for (module, _) in files.iter().filter(|(module, _)| *module != "user") {
            assert_eq!(s.handle_mod(module), None, "{module} loads");
        }
        assert_eq!(s.handle_mod("user"), None);
        World { root, s }
    }

    /// A session over `files` with `call` answered, restored from the cache of
    /// an earlier one if `cached`.
    fn called(files: &[(&str, &str)], call: &str, cached: bool) -> Self {
        let root = tempfile::tempdir().unwrap();
        for (module, source) in files {
            std::fs::write(root.path().join(format!("{module}.cl")), source).unwrap();
        }
        if cached {
            let mut warm = World {
                s: open_with_cache(root.path(), true),
                root,
            };
            warm.answer(call).unwrap();
            warm.s.wait_object_complete().unwrap();
            warm.s.shutdown();
            warm.s = open_with_cache(warm.root.path(), true);
            warm.answer(call).unwrap();
            return warm;
        }
        let mut w = World {
            s: open(root.path()),
            root,
        };
        w.answer(call).unwrap();
        w
    }

    fn saved(&self, module: &str) -> String {
        std::fs::read_to_string(self.file(module)).expect("the file is written")
    }

    fn file(&self, module: &str) -> PathBuf {
        self.root.path().join(format!("{module}.cl"))
    }

    fn has_no_file(&self) -> bool {
        !self.file("user").exists()
    }

    /// An editor's save of `module`, reloaded: the notices it prints.
    fn save(&mut self, module: &str, source: &str) -> Vec<String> {
        let file = self.file(module);
        std::fs::write(&file, source).unwrap();
        self.s
            .run_reload_plan(vec![(ModuleFullPath::from(module), file)])
            .iter()
            .filter_map(|outcome| outcome.notice())
            .collect()
    }

    fn answer(&mut self, source: &str) -> Result<i64, String> {
        if let Some(refusal) = self.s.session_lock_refusal() {
            return Err(refusal);
        }
        match self.s.eval(source) {
            Ok(Some(mut result)) => {
                let value = result.value();
                result.release_program_result();
                Ok(value)
            }
            Ok(None) => Err(format!("{source}: no result")),
            Err(error) => Err(error.to_string()),
        }
    }

    /// Enter `definition` in `user` so that it stays without a file.
    fn define(&mut self, how: NoFile, definition: &str) {
        self.unwritable(how == NoFile::FailedSave);
        self.s.eval(definition).unwrap();
        let owed = self.s.take_save_error().is_some();
        assert_eq!(owed, how == NoFile::FailedSave, "{how:?}: precondition");
        self.unwritable(false);
        if how == NoFile::Deleted {
            std::fs::remove_file(self.file("user")).unwrap();
        }
        assert!(self.has_no_file(), "{how:?}: precondition");
    }

    /// `define`, with the definition kept unsaved: its directory stays
    /// unwritable, so every turn's write of it fails (§32).
    fn define_unsaved(&mut self, how: NoFile, definition: &str) {
        self.define(how, definition);
        self.unwritable(true);
    }

    /// A turn whose save may fail, its error taken.
    fn unsaved_answer(&mut self, source: &str) -> Result<i64, String> {
        let answer = self.answer(source);
        let _ = self.s.take_save_error();
        answer
    }

    fn unwritable(&self, unwritable: bool) {
        use std::os::unix::fs::PermissionsExt;
        let mode = if unwritable { 0o500 } else { 0o700 };
        std::fs::set_permissions(self.root.path(), std::fs::Permissions::from_mode(mode)).unwrap();
    }
}

// spec: repl/spec/14-file-watching.md §14.2 — row 1: `user` holds one instance
// of `m`'s generic and no file. After a save that changes the type the
// instance uses, the same call answers from the new source.
#[test]
fn a_holder_of_an_instance_with_no_file_is_rebuilt() {
    for (old, before, new, after) in TYPE_CHANGES {
        let mut w = World::new(&[("m", old)]);
        assert_eq!(w.answer("(m/g 4)"), Ok(before));
        assert!(w.has_no_file());
        w.save("m", new);
        assert_eq!(w.answer("(m/g 4)"), Ok(after), "{new}");
        assert_eq!(w.answer("(m/g \"s\")"), Ok(after), "{new}");
        w.s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.2 — row 2: the same for a chain of
// two instances, from two modules.
#[test]
fn a_holder_of_a_chain_of_instances_with_no_file_is_rebuilt() {
    for (old, before, new, after) in TYPE_CHANGES {
        let mut w = World::new(&[("m", old), ("n", "(defn w [x] (m/g x))\n")]);
        assert_eq!(w.answer("(n/w 4)"), Ok(before));
        assert!(w.has_no_file());
        w.save("m", new);
        assert_eq!(w.answer("(n/w 4)"), Ok(after), "{new}");
        w.s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.2 — row 3: a definition no file
// holds is kept by a change that fits it, and answers from the new source.
#[test]
fn an_unsaved_definition_is_kept_by_a_change_that_fits() {
    for how in NO_FILE {
        for (old, before, new, after) in TYPE_CHANGES {
            let mut w = World::new(&[("m", old)]);
            w.define(how, "(defn k [] (m/g 4))");
            assert_eq!(w.answer("(k)"), Ok(before), "{how:?}");
            w.save("m", new);
            assert_eq!(w.answer("(k)"), Ok(after), "{how:?}: {new}");
            w.s.shutdown();
        }
        let mut w = World::new(&[("m", "(defn h [] 1)\n")]);
        w.define(how, "(defn k [] (primitives/add-i64 (m/h) 1))");
        assert_eq!(w.answer("(k)"), Ok(2), "{how:?}");
        w.save("m", "(defn h [] 2)\n");
        assert_eq!(w.answer("(k)"), Ok(3), "{how:?}");
        w.s.shutdown();
    }
}

const LOCK: &str = "Cannot evaluate: the session is locked while these files have errors:
  user (not saved to a file) — does not compile against the saved m.cl; save m.cl so that it does, or restart, which discards what was not saved";

// spec: repl/spec/14-file-watching.md §14.5 — row 4: a change that does not fit
// an unsaved definition locks the session. The notice and the refusal name no
// file that does not exist, and both ways out work: a save that fits brings
// the definition back, and a restart starts without it.
#[test]
fn an_unsaved_definition_that_no_longer_fits_locks_the_session() {
    for how in NO_FILE {
        for (old, body, new) in [
            (
                "(defn h [] 1)\n",
                "(primitives/add-i64 (m/h) 1)",
                "(defn h [] \"four\")\n",
            ),
            (
                "(defn h [] \"f\")\n",
                "(primitives/add-i64 (primitives/str-len (m/h)) 1)",
                "(defn h [] 1)\n",
            ),
        ] {
            let mut w = World::new(&[("m", old)]);
            w.define_unsaved(how, &format!("(defn k [] {body})"));
            assert_eq!(w.unsaved_answer("(k)"), Ok(2), "{how:?}");
            let notices = w.save("m", new);
            let [updated, errors] = notices.as_slice() else {
                panic!("{how:?}: {notices:?}");
            };
            assert_eq!(updated, "[updated: m.cl]", "{how:?}");
            assert!(
                errors.starts_with("[errors: user]\n")
                    && errors.contains("mismatch")
                    && !errors.contains("user.cl"),
                "{how:?}: {errors}"
            );
            assert_eq!(w.unsaved_answer("(k)"), Err(LOCK.to_string()), "{how:?}");
            // A save that does not fit either leaves the same lock.
            w.save("m", &format!("{new}(defn other [] 3)\n"));
            assert_eq!(w.unsaved_answer("(k)"), Err(LOCK.to_string()), "{how:?}");
            w.save("m", old);
            assert_eq!(w.unsaved_answer("(k)"), Ok(2), "{how:?}: the saved fit");

            w.save("m", new);
            assert!(w.s.is_locked(), "{how:?}");
            w.s.shutdown();
            w.unwritable(false);
            w.s = open(w.root.path());
            let undefined = w.unsaved_answer("(k)").unwrap_err();
            assert!(undefined.contains("undefined"), "{how:?}: {undefined}");
            w.s.shutdown();
        }
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — row 4: the refusal names every
// save that left the definition not fitting, until one brings it back.
#[test]
fn the_lock_names_each_save_since_the_unsaved_definition_last_compiled() {
    let mut w = World::new(&[("m", "(defn h [] 1)\n"), ("n", "(defn j [] 1)\n")]);
    w.define(
        NoFile::FailedSave,
        "(defn k [] (primitives/add-i64 (m/h) (n/j)))",
    );
    w.save("m", "(defn h [] \"four\")\n");
    w.save("n", "(defn j [] 2)\n");
    let refusal = w.s.session_lock_refusal().unwrap();
    assert!(
        refusal.contains("the saved m.cl and n.cl; save m.cl and n.cl so that it does"),
        "{refusal}"
    );
    w.save("m", "(defn h [] 5)\n");
    assert_eq!(w.unsaved_answer("(k)"), Ok(7));
    assert!(w.s.unsaved_texts.is_empty(), "the kept text is dropped");
    w.s.shutdown();
}

const UNAVAILABLE: &str = "Cannot evaluate: the session is locked while these files have errors:
  user (not saved to a file) — its source is not available (no recorded source for `k`), so no save can bring it back; restart, which discards what was not saved";

// spec: repl/spec/14-file-watching.md §14.5 — row 4: a definition with no
// recorded source locks the session with a text of its own. No later save
// changes it, one that the definition would fit included; a restart and a
// created file each clear it.
#[test]
fn an_unsaved_definition_with_no_recorded_source_locks_until_a_restart_or_a_file() {
    for way_out in ["restart", "file"] {
        let mut w = World::new(&[("m", INT)]);
        w.define(NoFile::FailedSave, "(defn k [] (m/g 4))");
        let k = FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: Symbol::from("k"),
        };
        let records = w.s.shared.introspection.as_ref().unwrap();
        assert!(records.remove(&k).is_some(), "precondition");
        for saved in [STRING, INT] {
            let notices = w.save("m", saved);
            assert_eq!(notices.len(), 2, "{notices:?}");
            assert!(
                notices[1].starts_with("[errors: user]\n")
                    && notices[1].contains("no recorded source for `k`")
                    && !notices[1].contains("user.cl"),
                "{notices:?}"
            );
            assert_eq!(
                w.unsaved_answer("(k)"),
                Err(UNAVAILABLE.to_string()),
                "{saved}"
            );
        }
        if way_out == "restart" {
            w.s.shutdown();
            w.unwritable(false);
            w.s = open(w.root.path());
            assert_eq!(w.unsaved_answer("(m/g 4)"), Ok(6));
        } else {
            assert_eq!(
                w.save("user", "(defn k [] (m/g 4))\n"),
                ["[updated: user.cl]"]
            );
            assert_eq!(w.unsaved_answer("(k)"), Ok(6));
        }
        w.s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — row 4: a failing ancestor of a
// module that an unsaved definition reaches refuses turns, names no file that
// does not exist, and lets the definition answer once it compiles.
#[test]
fn an_unsaved_definition_held_by_a_failing_ancestor_names_no_absent_file() {
    let mut w = World::new(&[("m", "(defmacro mm [] `1)\n")]);
    std::fs::create_dir(w.root.path().join("p")).unwrap();
    std::fs::write(w.root.path().join("p/d.cl"), "(defn g [] 2)\n").unwrap();
    std::fs::write(w.file("p"), "(mod d)\n(defn bad [] (no-such-p))\n").unwrap();
    w.define_unsaved(NoFile::FailedSave, "(defn k [] (m/mm))");
    assert_eq!(w.unsaved_answer("(k)"), Ok(1));
    let notices = w.save("m", "(defmacro mm [] `(p.d/g))\n");
    assert!(!w.s.is_locked(), "precondition: {notices:?}");
    assert!(
        notices.iter().all(|notice| !notice.contains("user.cl")),
        "{notices:?}"
    );
    let remedy = "\n  user (not saved to a file) — p.cl does not compile; save a version of p.cl \
                  that compiles, or restart, which discards what was not saved";
    let refusal = w.s.ancestor_held_refusal().expect("user is held");
    assert!(refusal.ends_with(remedy), "{refusal}");
    let held =
        w.s.shared
            .scheduler
            .module_failure(&ModuleFullPath::from("user"))
            .expect("user holds an error")
            .to_string();
    assert!(
        held.contains("user is refused until its ancestor 'p'"),
        "{held}"
    );
    w.save("p", "(mod d)\n");
    assert_eq!(w.s.ancestor_held_refusal(), None);
    assert_eq!(w.unsaved_answer("(k)"), Ok(2));
    w.s.shutdown();
    w.unwritable(false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.6 — row 5: a save that does
// not compile comes in between. The holder waits, and the next good save
// brings back its instance and its definition.
#[test]
fn a_holder_with_no_file_waits_out_a_broken_save() {
    for how in NO_FILE {
        for (old, before, new, after) in TYPE_CHANGES {
            let mut w = World::new(&[("m", old)]);
            w.define(how, "(defn k [] (m/g 4))");
            assert_eq!(w.answer("(m/g true)"), Ok(before));
            for broken in ["(defn h [] (nothing))\n", "(defn h [\n"] {
                let notices = w.save("m", broken);
                assert_eq!(notices.len(), 1, "{how:?}: only m's error: {notices:?}");
                assert!(notices[0].starts_with("[errors: m.cl]"), "{notices:?}");
                assert!(w.s.is_locked());
            }
            w.save("m", new);
            assert_eq!(w.answer("(k)"), Ok(after), "{how:?}: {new}");
            assert_eq!(w.answer("(m/g true)"), Ok(after), "{how:?}: {new}");
            w.s.shutdown();
        }
    }
}

// spec: repl/spec/15-session-persistence.md §15.1; spec/08-modules.md §8.2.2 —
// row 6, and §23.9 row 4: an inline `mod` in a session with no file writes the
// file, with the child declared by name since its own file holds its body. The
// definitions after it are saved with it, and a reload and a restart keep all.
#[test]
fn an_inline_module_and_its_parents_definitions_are_saved() {
    let mut w = World::new(&[("m", INT)]);
    w.s.eval("(mod ii (defn q [] 9))").unwrap();
    assert_eq!(w.saved("user").trim(), "(mod ii)");
    w.s.eval("(defn k [] (m/g 4))").unwrap();
    assert!(w.saved("user").contains("(defn k [] (m/g 4))"));
    w.save("m", STRING);
    assert_eq!(w.answer("(k)"), Ok(9));
    assert_eq!(w.answer("(user.ii/q)"), Ok(9));
    w.s.eval("(defn next [] 5)").unwrap();
    let saved = w.saved("user");
    for form in ["(mod ii)", "(defn k [] (m/g 4))", "(defn next [] 5)"] {
        assert!(saved.contains(form), "{form} in {saved}");
    }
    w.s.shutdown();
    w.s = open(w.root.path());
    for (source, value) in [("(k)", 9), ("(next)", 5), ("(user.ii/q)", 9)] {
        assert_eq!(w.answer(source), Ok(value), "after a restart: {source}");
    }
    w.s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.2; design/int/repl-lifecycle.md §1.2
// (Settling a cycle by a fresh load) — row 7: a save closes a cycle that `user`
// reaches, and the reload loads its members again. The refused member locks
// the session and `user` waits; the save that opens the cycle brings back its
// definition, right for the type that save gives.
#[test]
fn a_holder_with_no_file_is_rebuilt_after_a_cycle_settles() {
    for (old, before, new, after) in TYPE_CHANGES {
        let opted_out = |source: &str| format!("(import [prelude []])\n{source}");
        let mut w = World::new(&[("x", &opted_out(old)), ("prelude", "(defn two [] (x/h))\n")]);
        w.define(NoFile::FailedSave, "(defn k [] (x/g 4))");
        assert_eq!(w.answer("(k)"), Ok(before));
        let file = w.file("x");
        std::fs::write(&file, new).unwrap();
        let run =
            w.s.run_reload_passes(vec![(ModuleFullPath::from("x"), file)]);
        assert_eq!(run.settled_cycles.len(), 1, "{:?}", run.notices());
        let refusal = w.s.session_lock_refusal().expect("the cycle locks");
        assert!(!refusal.contains("user"), "{refusal}");
        let notices = run.notices();
        assert!(
            notices.len() == 1
                && notices[0].starts_with("[errors: x.cl]")
                && notices[0].ends_with("circular dependency detected: x -> prelude -> x"),
            "`x` is refused once, and the prelude and `user` wait: {notices:?}"
        );
        w.save("x", &opted_out(new));
        assert_eq!(w.answer("(k)"), Ok(after), "{new}");
        w.s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.5; design/int/repl-lifecycle.md §1.2
// (Settling a cycle by a fresh load) — row 7, with only expressions: `user`'s
// kept text is empty, so its rebuild loads nothing, and the member whose save
// closes the cycle is rebuilt after it. The cycle is reported once and locks the
// session, naming that member's file.
#[test]
fn a_cycle_reached_by_expressions_alone_is_reported_once_and_locks() {
    const X: &str = "(import [y [yy]])\n(defn g [a] (yy))\n";
    const Y: &str = "(defn yy [] 2)\n";
    const CLOSING_Y: &str = "(import [x [g]])\n(defn yy [] 2)\n";
    const APART_X: &str = "(defn g [a] 2)\n";
    let mut faults = Vec::new();
    for (x, y, saves) in [
        (X, Y, vec![("y", CLOSING_Y)]),
        (APART_X, CLOSING_Y, vec![("x", X)]),
        (APART_X, Y, vec![("x", X), ("y", CLOSING_Y)]),
        (APART_X, Y, vec![("y", CLOSING_Y), ("x", X)]),
    ] {
        let mut w = World::new(&[("x", x), ("y", y)]);
        assert_eq!(w.answer("(x/g 4)"), Ok(2));
        assert!(w.has_no_file());
        let roots = saves
            .iter()
            .map(|(module, source)| {
                let file = w.file(module);
                std::fs::write(&file, source).unwrap();
                (ModuleFullPath::from(*module), file)
            })
            .collect();
        let notices = w.s.run_reload_passes(roots).notices();
        let reports = notices
            .iter()
            .filter(|notice| notice.contains("circular dependency"))
            .count();
        let named = saves.iter().any(|(saved, _)| {
            notices
                .iter()
                .any(|n| n.starts_with(&format!("[errors: {saved}.cl]")))
        });
        if reports != 1 || !named || !w.s.is_locked() {
            faults.push(format!("{saves:?}: {notices:?}"));
        }
        w.save("y", Y);
        assert_eq!(w.answer("(x/g 4)"), Ok(2), "{saves:?}");
        w.s.shutdown();
    }
    assert!(faults.is_empty(), "{faults:#?}");
}

// spec: repl/spec/14-file-watching.md §14.2, §14.5 — §25.1 rows 1 and 2: a save
// closes a cycle that `user`'s file does not load, or does. It is reported once
// and locks the session, and the save that opens the cycle releases it. Where no
// other module meets the cycle, the report names the saved file.
#[test]
fn a_save_that_closes_a_cycle_is_reported_once_whatever_the_entrys_file_loads() {
    const X: &str = "(import [y [yy]])\n(defn g [a] (yy))\n";
    const Y: &str = "(defn yy [] 2)\n";
    const CLOSING_Y: &str = "(import [x [g]])\n(defn yy [] 2)\n";
    let mut faults = Vec::new();
    for (user, loads) in [
        ("(import [x []])\n", false),
        ("(defn q [] 1)\n", false),
        ("(import [x [g]])\n", true),
        ("(defn q [] (x/g 1))\n", true),
    ] {
        let mut w = World::new(&[("x", X), ("y", Y), ("user", user)]);
        assert_eq!(w.answer("(x/g 4)"), Ok(2));
        let notices = w.save("y", CLOSING_Y);
        let reports = notices
            .iter()
            .filter(|notice| notice.contains("circular dependency"))
            .count();
        let named = notices.iter().any(|n| n.starts_with("[errors: y.cl]"));
        if reports != 1 || !(named || loads) || !w.s.is_locked() {
            faults.push(format!("{user}: {notices:?}"));
        }
        // A `user` refused for the cycle is released by its own save (CY3).
        w.save("y", Y);
        w.save("user", user);
        assert_eq!(w.answer("(x/g 4)"), Ok(2), "{user}");
        w.s.shutdown();
    }
    assert!(faults.is_empty(), "{faults:#?}");
}

// spec: repl/spec/14-file-watching.md §14.5 — row 7, with only expressions: the
// member whose save closes the cycle is rebuilt after `user`, whose rebuild
// from an empty text has by then dropped its references.
#[test]
fn a_cycle_closed_after_the_empty_rebuild_is_reported_once_and_locks() {
    let closing = [
        ("x", "(defn g [a] (z/zz))\n"),
        ("y", "(defn yy [] (x/g 1))\n"),
        ("z", "(defn zz [] (y/yy))\n"),
    ];
    let mut w = World::new(&[
        ("x", "(defn g [a] 2)\n"),
        ("y", "(defn yy [] 2)\n"),
        ("z", "(defn zz [] 2)\n"),
    ]);
    assert_eq!(w.answer("(x/g 4)"), Ok(2));
    assert!(w.has_no_file());
    let roots = closing
        .iter()
        .map(|(module, source)| {
            let file = w.file(module);
            std::fs::write(&file, source).unwrap();
            (ModuleFullPath::from(*module), file)
        })
        .collect();
    let notices = w.s.run_reload_passes(roots).notices();
    let reports = notices
        .iter()
        .filter(|notice| notice.contains("circular dependency"))
        .count();
    assert_eq!(reports, 1, "{notices:?}");
    assert!(w.s.is_locked(), "{notices:?}");
    w.save("z", "(defn zz [] 2)\n");
    assert_eq!(w.answer("(x/g 4)"), Ok(2));
    w.s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.9; design/int/repl-lifecycle.md §1.2
// (Absent is a recorded state) — row 8: a rebuild from the kept text leaves the
// file recorded absent, so one created afterwards is a change, whatever it
// holds, and its text wins.
#[test]
fn a_file_created_after_the_rebuild_is_loaded() {
    let kept = "(defn k [] (m/g 4))";
    for created in [
        format!("{kept}\n"),
        "(defn k [] (primitives/add-i64 (m/g 4) 100))\n".to_string(),
    ] {
        let mut w = World::new(&[("m", INT)]);
        w.define(NoFile::FailedSave, kept);
        w.save("m", STRING);
        let file = w.file("user");
        assert_eq!(
            w.s.shared.recorded_source(&file),
            Some(crate::watch::FileState::Absent)
        );
        // The next turn writes the held text, the kept definition (§32).
        assert_eq!(w.answer("(k)"), Ok(9));
        let written = std::fs::read_to_string(&file).unwrap();
        assert_eq!(written, format!("{kept}\n"));
        w.save("m", INT);
        assert_eq!(w.answer("(k)"), Ok(6), "a second save rebuilds it again");

        w.s.init_watcher();
        if w.s.watcher.is_none() {
            w.s.shutdown();
            return; // the OS notification API is unavailable here
        }
        std::fs::write(&file, &created).unwrap();
        // The text the turn wrote is no change; another is loaded.
        let expected: &[&str] = if created == written {
            &[]
        } else {
            &["[updated: user.cl]"]
        };
        let mut notices = Vec::new();
        for _ in 0..200 {
            notices = w.s.poll_watcher();
            if !notices.is_empty() || expected.is_empty() {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        assert_eq!(notices, expected);
        let added = if created.contains("100") { 100 } else { 0 };
        assert_eq!(w.answer("(k)"), Ok(6 + added));
        // From here `user` follows its file as any module does.
        assert_eq!(
            w.save("m", STRING),
            ["[updated: m.cl]", "[updated: user.cl]"]
        );
        assert_eq!(w.answer("(k)"), Ok(9 + added));
        w.s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.9 — row 8, while the session is
// locked: a created file is loaded in place of the kept text, and an error in
// it names it.
#[test]
fn a_file_created_while_locked_replaces_the_kept_text() {
    let mut w = World::new(&[("m", "(defn h [] 1)\n")]);
    w.define(
        NoFile::FailedSave,
        "(defn k [] (primitives/add-i64 (m/h) 1))",
    );
    w.save("m", "(defn h [] \"four\")\n");
    assert!(w.s.is_locked());
    let notices = w.save("user", "(defn k [] (nothing))\n");
    assert!(notices[0].starts_with("[errors: user.cl]"), "{notices:?}");
    let refusal = w.s.session_lock_refusal().unwrap();
    assert!(
        refusal.contains("user.cl — does not compile; fix it"),
        "{refusal}"
    );
    w.save("user", "(defn k [] 70)\n");
    assert_eq!(w.answer("(k)"), Ok(70));
    w.s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.3 — row 9: a rebuilt module with no
// file prints no notice, and each with a file prints its own.
#[test]
fn a_rebuilt_module_with_no_file_prints_no_notice() {
    for how in NO_FILE {
        let mut w = World::new(&[("m", INT), ("n", "(defn w [] (m/h))\n")]);
        w.define(how, "(defn k [] (m/g 4))");
        assert_eq!(w.save("m", STRING), ["[updated: m.cl]", "[updated: n.cl]"]);
        assert_eq!(w.answer("(k)"), Ok(9), "{how:?}: it was rebuilt");
        w.s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.2 — row 10: a holder with no file
// follows a change of the generic's own body with no type change.
#[test]
fn a_holder_with_no_file_follows_the_generics_own_body() {
    let mut w = World::new(&[("m", INT)]);
    assert_eq!(w.answer("(m/g 4)"), Ok(6));
    w.save("m", &INT.replace("(h) 5", "(h) 50"));
    assert_eq!(w.answer("(m/g 4)"), Ok(51));
    assert!(w.has_no_file());
    w.s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.2 — row 10, controls: with no file, a
// change of `h`'s body alone answers; a module with a file is rebuilt from the
// file; and a module with no file that does not depend on the change is
// untouched.
#[test]
fn reload_controls_beside_a_module_with_no_file() {
    let mut w = World::new(&[("m", INT)]);
    assert_eq!(w.answer("(m/g 4)"), Ok(6));
    w.save("m", &INT.replace("[] 1", "[] 2"));
    assert_eq!(w.answer("(m/g 4)"), Ok(7), "h's body alone");
    assert!(w.has_no_file());
    w.s.shutdown();

    let mut w = World::new(&[("m", INT), ("user", "(defn k [] (m/g 4))\n")]);
    assert_eq!(w.answer("(k)"), Ok(6));
    assert_eq!(
        w.save("m", STRING),
        ["[updated: m.cl]", "[updated: user.cl]"]
    );
    assert_eq!(w.answer("(k)"), Ok(9), "from its file");
    w.s.shutdown();

    let mut w = World::new(&[("m", INT)]);
    w.define(NoFile::FailedSave, "(defn k [] 7)");
    let k = |s: &CompilerSession| {
        let table = s
            .shared
            .symbol_tables
            .get(&ModuleFullPath::from("user"))
            .unwrap();
        let slot = table.get("k").unwrap().callable_got_slot().unwrap();
        table.got.load_slot(slot) as usize
    };
    let before = k(&w.s);
    assert_eq!(w.save("m", STRING), ["[updated: m.cl]"]);
    assert_eq!(k(&w.s), before, "the same code stands");
    assert_eq!(w.answer("(k)"), Ok(7));
    w.s.shutdown();
}

const INLINE: &str = "(mod ii (defn q [] 9))\n(defn k [] 7)\n";

// spec: repl/spec/14-file-watching.md §14.9, repl/spec/15-session-persistence.md
// §15.1 — §23.9 row 4: a deleted file holds no inline text to protect, so the
// next definition, with no reload between, writes the file whole, and so does
// the one after it. Before, while the file is there, a typed inline form is
// saved as any other turn, its body in the child's file.
#[test]
fn a_deleted_file_with_an_inline_module_is_written_whole() {
    let mut w = World::called(&[("user", INLINE)], "(k)", false);
    w.s.eval("(mod jj (defn r [] 4))").unwrap();
    assert_eq!(w.s.take_save_error(), None);
    w.s.eval("(defn one [] 1)").unwrap();
    assert_eq!(w.s.take_save_error(), None);
    let saved = w.saved("user");
    assert!(
        saved.contains("(mod jj)") && saved.contains("(defn one [] 1)"),
        "{saved}"
    );
    std::fs::remove_file(w.file("user")).unwrap();
    w.s.eval("(defn two [] 2)").unwrap();
    w.s.eval("(defn three [] 3)").unwrap();
    w.s.shutdown();
    w.s = open(w.root.path());
    for (source, value) in [
        ("(k)", 7),
        ("(one)", 1),
        ("(two)", 2),
        ("(three)", 3),
        ("(user.ii/q)", 9),
        ("(user.jj/r)", 4),
    ] {
        assert_eq!(w.answer(source), Ok(value), "{source}");
    }
    w.s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.9 — §23.9 row 4: the same for a
// documentation edit, which makes the file it finds missing.
#[cfg(feature = "agent")]
#[test]
fn a_documentation_edit_writes_a_deleted_file_with_an_inline_module() {
    let mut w = World::called(&[("user", INLINE)], "(k)", false);
    std::fs::remove_file(w.file("user")).unwrap();
    let edit = crate::save::document_edit::DocumentEdit::Preamble(Some("About.".to_string()));
    w.s.save_document_edit(&ModuleFullPath::from("user"), &edit)
        .unwrap();
    w.s.eval("(defn next [] 8)").unwrap();
    let saved = w.saved("user");
    for form in ["About.", "(mod ii)", "(defn k [] 7)", "(defn next [] 8)"] {
        assert!(saved.contains(form), "{form} in {saved}");
    }
    w.s.shutdown();
}

/// A dependent of `m` with a definition of every kind.
const HOLDER: &str = "(import [m [h]])
(deftype Token MkToken)
(deftrait T (v [self] primitives/Int))
(impl T Token (defn v [x] 5))
(defmacro seven [] (macros/SexpInt 7))
(defn k [] (primitives/add-i64 (h) 1))
";

/// `module` holds [`HOLDER`], and its file is deleted once `(k)` has answered.
/// A start compiles the entry module from its file, whatever the cache holds.
fn holder_deleted(module: &str, cached: bool) -> World {
    let files = [("m", "(defn h [] 1)\n"), (module, HOLDER)];
    let w = World::called(&files, &format!("({module}/k)"), cached);
    assert_eq!(
        w.s.shared.scheduler.is_cached_module(&module.into()),
        cached && module != "user",
        "{module}: precondition"
    );
    std::fs::remove_file(w.file(module)).unwrap();
    w
}

// spec: repl/spec/14-file-watching.md §14.9 — §23.9 row 1: a module whose file
// was deleted since it was loaded keeps every definition through a reload that
// rebuilds it, or through `/mod` recompiling it, fresh and from the cache; and
// the next definition writes its file whole.
#[test]
fn a_deleted_file_loses_no_definition_in_a_rebuild() {
    for (module, cached, by_mod) in [
        ("user", false, false),
        ("user", true, false),
        ("holder", false, false),
        ("holder", true, false),
        ("holder", true, true),
    ] {
        let leg = format!("{module} cached={cached} by_mod={by_mod}");
        let mut w = holder_deleted(module, cached);
        let k = if by_mod {
            2
        } else {
            assert_eq!(w.save("m", "(defn h [] 2)\n"), ["[updated: m.cl]"], "{leg}");
            3
        };
        assert_eq!(w.s.session_lock_refusal(), None, "{leg}");
        assert_eq!(w.s.handle_mod(module), None, "{leg}");
        let answers = [("(k)", k), ("(v MkToken)", 5), ("(seven)", 7)];
        for (source, value) in answers {
            assert_eq!(w.answer(source), Ok(value), "{leg}: {source}");
        }
        // The turns after the rebuild write the file back (§32).
        assert!(w.file(module).exists(), "{leg}: the file is back");
        w.s.eval("(defn next [] 8)").unwrap();
        w.s.shutdown();

        w.s = open(w.root.path());
        assert_eq!(w.s.handle_mod(module), None, "{leg}");
        for (source, value) in answers.into_iter().chain([("(next)", 8)]) {
            assert_eq!(w.answer(source), Ok(value), "{leg}: restarted: {source}");
        }
        w.s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9 — §23.9 row 2: where a
// definition of the deleted file no longer fits, its own error and the lock
// name the module and the save, and the save put right brings it back.
#[test]
fn a_deleted_files_definition_that_no_longer_fits_locks_the_session() {
    for (module, cached) in [
        ("user", false),
        ("user", true),
        ("holder", false),
        ("holder", true),
    ] {
        let leg = format!("{module} cached={cached}");
        let mut w = holder_deleted(module, cached);
        let notices = w.save("m", "(defn h [] \"s\")\n");
        let [updated, errors] = notices.as_slice() else {
            panic!("{leg}: {notices:?}");
        };
        assert_eq!(updated, "[updated: m.cl]", "{leg}");
        assert!(
            errors.starts_with(&format!("[errors: {module}]\n"))
                && errors.contains("mismatch")
                && !errors.contains(&format!("{module}.cl")),
            "{leg}: {errors}"
        );
        let lock = LOCK.replace("user (", &format!("{module} ("));
        assert_eq!(w.answer("(m/h)"), Err(lock), "{leg}");
        w.save("m", "(defn h [] 1)\n");
        assert_eq!(w.answer(&format!("({module}/k)")), Ok(2), "{leg}");
        w.s.shutdown();
    }
}

/// Write `text` to `user`'s file and poll: the notices, with no refusal before.
fn restored(w: &mut World, text: &str) -> Vec<String> {
    std::fs::write(w.file("user"), text).unwrap();
    w.s.compare_recorded_sources_at_next_poll();
    w.s.poll_watcher()
}

// spec: repl/spec/14-file-watching.md §14.9 — §23.9 row 3: a rebuild that finds
// its file missing records it absent, so any file that then appears is loaded
// with its notice: the same one, and one that differs.
#[test]
fn a_deleted_file_restored_after_a_rebuild_is_loaded() {
    let mut w = World::called(
        &[("m", "(defn h [] 1)\n"), ("user", "(defn k [] (m/h))\n")],
        "(k)",
        false,
    );
    w.s.init_watcher();
    if w.s.watcher.is_none() {
        w.s.shutdown();
        return; // the OS notification API is unavailable here
    }
    let file = w.file("user");
    for (text, value) in [("(defn k [] (m/h))\n", 2), ("(defn k [] 70)\n", 70)] {
        std::fs::remove_file(&file).unwrap();
        w.save("m", "(defn h [] 2)\n");
        let absent = Some(crate::watch::FileState::Absent);
        assert_eq!(w.s.shared.recorded_source(&file), absent);
        assert_eq!(w.answer("(k)"), Ok(2));
        // The turn wrote the held text back (§32): the same text is no
        // change, and another is loaded with its notice.
        let changed: &[&str] = if value == 2 {
            &[]
        } else {
            &["[updated: user.cl]"]
        };
        assert_eq!(restored(&mut w, text), changed);
        assert_eq!(w.answer("(k)"), Ok(value));
        let again = restored(&mut w, text);
        assert!(again.is_empty(), "control: no change, {again:?}");
        w.save("user", "(defn k [] (m/h))\n");
    }
    w.s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.5 — §23.9, owed item 4: a rebuild that
// fails because its file is missing locks the session, and the file restored
// unchanged opens it, at the poll and with no other save. The module is one that
// waited, one that failed by a save, and one that waits since the start. The
// last has never been compiled: the session opens without it, and says nothing
// of it, until its file is restored.
#[test]
fn a_file_missing_at_a_failed_rebuild_opens_the_session_when_restored() {
    let source = "(defn k [] (m/h))\n";
    let broken = "(defn h [] \n";
    for (leg, at_start) in [
        (broken, false),
        ("(defn other [] 1)\n", false),
        (broken, true),
    ] {
        let first = if at_start { leg } else { "(defn h [] 1)\n" };
        let root = tempfile::tempdir().unwrap();
        for (module, text) in [("m", first), ("user", source)] {
            std::fs::write(root.path().join(format!("{module}.cl")), text).unwrap();
        }
        let s = if at_start {
            waiting_since_the_start(root.path())
        } else {
            open(root.path())
        };
        let mut w = World { root, s };
        if !at_start {
            w.save("m", leg);
        }
        w.s.init_watcher();
        if w.s.watcher.is_none() {
            w.s.shutdown();
            return; // the OS notification API is unavailable here
        }
        let leg = format!("at_start={at_start}: {leg}");
        assert!(w.s.is_locked(), "{leg}");
        std::fs::remove_file(w.file("user")).unwrap();
        w.save("m", "(defn h [] 2)\n");
        assert_eq!(w.s.is_locked(), !at_start, "{leg}");
        let notices = restored(&mut w, source);
        assert_eq!(notices, ["[updated: user.cl]"], "{leg}");
        assert_eq!(w.answer("(k)"), Ok(2), "{leg}");
        w.s.shutdown();
    }
}

/// A prompt over `root` whose start failed, recovered as `main.rs` does.
fn waiting_since_the_start(root: &Path) -> CompilerSession {
    let mut s = unstarted(root, false);
    let error = s.register_module("user").expect_err("the start fails");
    s.recover_startup_failure("user", &error);
    s.mark_entry_eval_owned();
    s
}

// spec: repl/spec/14-file-watching.md §14.5 — §23.9: a module already waiting
// or failed when its file is deleted has no definitions left to keep, so the
// save it waited for does not bring it back empty: it stands failed, naming
// its file, until the file is restored.
#[test]
fn a_file_deleted_while_its_module_waits_is_not_taken_for_empty() {
    let source = "(defn k [] (m/h))\n";
    for broken in ["(defn h [] \n", "(defn other [] 1)\n"] {
        let mut w = World::called(&[("m", "(defn h [] 1)\n"), ("user", source)], "(k)", false);
        w.save("m", broken);
        assert!(w.s.is_locked(), "{broken}");
        std::fs::remove_file(w.file("user")).unwrap();
        let notices = w.save("m", "(defn h [] 2)\n");
        assert!(
            notices
                .iter()
                .any(|notice| notice.starts_with("[errors: user.cl]\n  ")
                    && notice.contains("cannot read")),
            "{broken}: {notices:?}"
        );
        assert!(w.s.is_locked(), "{broken}");
        w.save("user", source);
        assert_eq!(w.answer("(k)"), Ok(2), "{broken}");
        w.s.shutdown();
    }
}
