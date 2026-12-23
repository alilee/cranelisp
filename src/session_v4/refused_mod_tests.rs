//! The rows of `design/int/s130-src-defects.md` §33: a refused `mod` leaves the
//! declarations as they were, and no file of its own; and those of §35 for a
//! typed inline `mod`, which is saved at once.

use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;

use super::cached_start_tests::{Cache, answer, close, prompt};
use super::*;

pub(super) struct World {
    pub(super) root: tempfile::TempDir,
    /// `None` only while a start replaces it.
    s: Option<CompilerSession>,
    /// The priority workers of a recovered start.
    workers: usize,
}

impl World {
    /// A prompt over `user.cl`, or none when `user` is empty, and `files`
    /// beside it. Only a save to no file takes an inline body.
    pub(super) fn new(user: &str, files: &[(&str, &str)]) -> Self {
        let root = tempfile::tempdir().unwrap();
        std::fs::create_dir(root.path().join("user")).unwrap();
        let mut w = World {
            root,
            s: None,
            workers: 1,
        };
        if !user.is_empty() {
            w.write("user.cl", user);
        }
        for (file, text) in files {
            w.write(file, text);
        }
        w.s = Some(prompt(w.root.path(), Cache::On));
        w
    }

    /// The session ends, `change` runs, and the next one starts.
    pub(super) fn restart(&mut self, change: impl FnOnce(&Self)) {
        close(self.s.take().unwrap());
        change(self);
        self.s = Some(prompt(self.root.path(), Cache::On));
    }

    /// The session ends and the next one starts as `main.rs` starts one: a
    /// failed start is recovered, and locks the session.
    pub(super) fn restart_recovered(&mut self) {
        self.s.take().unwrap().shutdown();
        let root = self.root.path();
        let mut s = super::cached_start_tests::session_with_workers(
            root,
            RunMode::Repl,
            Cache::On,
            self.workers,
        );
        let started = s.register_module("user");
        let started = started.and_then(|()| s.wait_inmem_complete().map_err(Into::into));
        if let Err(error) = started {
            s.recover_startup_failure("user", &error);
        }
        s.mark_entry_eval_owned();
        self.s = Some(s);
    }

    /// `source` entered at the prompt: admitted as the read loop admits it,
    /// then evaluated. A refusal is the error.
    pub(super) fn entered(&mut self, source: &str) -> Result<i64, String> {
        match self.session().process_commands(source, &mut Vec::new()) {
            CommandResult::Compile(text) => self.turn(&text),
            CommandResult::Final(refusal) => Err(refusal),
            _ => Ok(0),
        }
    }

    /// Whether `module` declares the child `name`.
    pub(super) fn declares(&mut self, module: &str, name: &str) -> bool {
        let module = ModuleFullPath::from(module);
        let table = self.session().shared.symbol_tables.get(&module).unwrap();
        table
            .submodules
            .iter()
            .any(|decl| decl.name.as_ref() == name)
    }

    pub(super) fn defines(&mut self, name: &str) -> bool {
        let user = ModuleFullPath::from("user");
        let table = self.session().shared.symbol_tables.get(&user).unwrap();
        table.get(name).is_some()
    }

    /// The user saves `text` to `file`, and the session reloads `module`.
    pub(super) fn save(&mut self, module: &str, file: &str, text: &str) {
        self.write(file, text);
        let file = self.file(file);
        self.session()
            .reload_roots(vec![(ModuleFullPath::from(module), file)]);
    }

    pub(super) fn session(&mut self) -> &mut CompilerSession {
        self.s.as_mut().unwrap()
    }

    pub(super) fn file(&self, name: &str) -> PathBuf {
        self.root.path().join(name)
    }

    pub(super) fn write(&self, name: &str, text: &str) {
        std::fs::write(self.file(name), text).unwrap();
    }

    pub(super) fn read(&self, name: &str) -> Option<String> {
        std::fs::read_to_string(self.file(name)).ok()
    }

    /// A turn, whose save must not fail.
    pub(super) fn turn(&mut self, source: &str) -> Result<i64, String> {
        let answer = answer(self.session(), source);
        assert_eq!(self.session().take_save_error(), None, "{source}");
        answer
    }

    pub(super) fn refused(&mut self, source: &str) -> String {
        self.turn(source).expect_err(source)
    }

    /// `user`'s `mod` list, whole.
    pub(super) fn declared(&mut self) -> String {
        let user = ModuleFullPath::from("user");
        let table = self.session().shared.symbol_tables.get(&user).unwrap();
        format!("{:?}", table.submodules)
    }

    /// A turn after a refusal answers, a definition is saved without
    /// `refused`, and the poll finds nothing to rebuild.
    pub(super) fn carries_on(&mut self, refused: &str) {
        assert_eq!(self.turn("1"), Ok(1));
        self.turn("(defn k [] 7)").unwrap();
        let saved = self.read("user.cl").unwrap();
        assert!(saved.contains("(defn k [] 7)"), "{saved}");
        assert!(!saved.contains(refused), "{saved}");
        assert_eq!(self.session().poll_watcher(), Vec::<String>::new());
    }
}

impl Drop for World {
    fn drop(&mut self) {
        if let Some(mut s) = self.s.take() {
            s.shutdown();
        }
    }
}

/// A world whose last session loaded `user.m` from `GOOD`, and so stored it,
/// when `cached`; `user.cl` does not declare it and `m.cl` then holds `now`.
fn world_after(cached: bool, now: Option<&str>) -> World {
    const OLD: &str = "(defn old [] 1)\n";
    let mut w = World::new(OLD, &[]);
    if cached {
        w.write("user/m.cl", GOOD);
        w.turn("(mod m)").unwrap();
        assert_eq!(w.turn("(user.m/c)"), Ok(3));
    }
    w.restart(|w| {
        w.write("user.cl", OLD);
        match now {
            Some(text) => w.write("user/m.cl", text),
            None => drop(std::fs::remove_file(w.file("user/m.cl"))),
        }
    });
    w
}

const GOOD: &str = "(defn c [] 3)\n";

// spec: spec/08-modules.md §8.2; repl/spec/15-session-persistence.md §15.1 —
// rows 1 and 2: `(mod m)` with no file, and with one that does not compile, is
// refused and leaves nothing: the next turns answer, the file does not have it,
// and a restart is clean. Once the file is right the form is accepted. The child
// is fresh, or stored by a session before.
#[test]
fn a_refused_mod_of_a_file_is_not_declared() {
    for cached in [false, true] {
        for broken in [None, Some("(defn c [] (bad))\n")] {
            let leg = format!("cached={cached}, {broken:?}");
            let mut w = world_after(cached, broken);
            let before = w.declared();
            w.refused("(mod m)");
            assert_eq!(w.declared(), before, "{leg}");
            w.carries_on("(mod");
            assert_eq!(w.read("user/m.cl").as_deref(), broken, "{leg}");
            w.restart(|_| {});
            assert!(!w.session().is_locked(), "{leg}");
            assert_eq!(w.turn("(k)"), Ok(7), "{leg}");
            w.refused("(mod m)");
            w.write("user/m.cl", GOOD);
            w.turn("(mod m)").unwrap();
            assert_eq!(w.turn("(user.m/c)"), Ok(3), "{leg}");
            assert!(w.read("user.cl").unwrap().contains("(mod m)"), "{leg}");
        }
    }
}

/// `typed` is entered over `before`; the child `module`'s file `wrong` then
/// holds `body`, stands failed with `[errors: …]` and locks the session; a save
/// that compiles releases it, and a restart reports the same.
fn stands_failed(before: &[&str], typed: &str, (module, wrong, body): (&str, &str, &str)) {
    for restart in [false, true] {
        let mut w = World::new("", &[]);
        for turn in before {
            w.turn(turn).unwrap();
        }
        assert_eq!(w.turn(typed), Ok(0), "{typed}");
        assert_eq!(w.read(wrong).as_deref(), Some(body), "{typed}");
        let notices = w.session().poll_watcher();
        let name = wrong.rsplit('/').next().unwrap();
        let notice = format!("[errors: {name}]");
        assert!(notices.iter().any(|n| n.contains(&notice)), "{notices:?}");
        assert!(w.session().is_locked(), "{typed}");
        assert!(w.read("user.cl").unwrap().contains("(mod ii)"), "{typed}");
        assert!(w.declared().contains("\"ii\""), "{typed}");
        if restart {
            w.restart_recovered();
            let failed: Vec<_> = w.session().failed_modules.keys().cloned().collect();
            assert_eq!(failed, [ModuleFullPath::from(module)], "{typed}: a restart");
        } else {
            w.save(module, wrong, "(defn d [] 3)\n(defn c [] 3)\n");
            assert!(!w.session().is_locked(), "{typed}: the save releases it");
        }
    }
}

// spec: spec/08-modules.md §8.2.2 — §35 row 5, Q-0087 rule 2: a new child that
// fails, alone or as the second of two inner children, keeps its body in its
// file; the parent declares it and its file names it; `[errors: …]`; the session
// is locked until a save of the child compiles, and a restart reports the same.
#[test]
fn a_new_child_that_fails_stands_failed() {
    let child = ("user.ii", "user/ii.cl", "(defn c [] (bad))");
    stands_failed(&[], "(mod ii (defn c [] (bad)))", child);
    let inner = ("user.ii.kk", "user/ii/kk.cl", "(defn d [] (bad))");
    let typed = "(mod ii (mod jj (defn d [] 1)) (mod kk (defn d [] (bad))))";
    stands_failed(&[], typed, inner);
}

// spec: spec/08-modules.md §8.2.2 — §35 row 6: a loaded child that fails keeps
// the typed body in its file; `[errors: ii.cl]`, and no second error from the
// unit's own `mod`; the session is locked, and a save that compiles releases it.
// A restart reports the same.
#[test]
fn a_loaded_child_that_fails_stands_failed() {
    let child = ("user.ii", "user/ii.cl", "(defn c [] (bad))");
    stands_failed(
        &["(mod ii (defn c [] 3))"],
        "(mod ii (defn c [] (bad)))",
        child,
    );
}

// spec: spec/08-modules.md §8.2 — row 4: a refusal takes nothing from another
// `mod`: one accepted before it, on its own line or on the same one, or typed
// again beside a form that fails.
#[test]
fn a_refused_mod_takes_no_other_declaration() {
    for turns in [
        &["(mod good)", "(mod nofile)"][..],
        &["(mod good) (mod nofile)"],
        &["(mod good)", "(mod good) (bad)"],
        &["(mod good)", "(mod nofile) (mod good)", "(mod good)"],
    ] {
        let mut w = World::new("(defn old [] 1)\n", &[("user/good.cl", GOOD)]);
        for turn in turns {
            let refused = w.turn(turn).is_err();
            assert_eq!(refused, turn.contains("nofile") || turn.contains("bad"));
        }
        assert_eq!(w.turn("(user.good/c)"), Ok(3), "{turns:?}");
        w.carries_on("nofile");
        let saved = w.read("user.cl").unwrap();
        assert_eq!(saved.matches("(mod good)").count(), 1, "{turns:?}: {saved}");
    }
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.1 —
// row 5: the same name refused after it was accepted, at the prompt or in the
// file: the child's file is gone and cannot be written again. The declaration is
// the one that was there, whole, and the next save keeps it.
#[test]
fn a_refused_mod_keeps_the_declaration_accepted_before_it() {
    for from_file in [false, true] {
        let mut w = if from_file {
            World::new(
                "(mod other)\n(mod ii)\n(defn old [] 1)\n",
                &[("user/ii.cl", GOOD), ("user/other.cl", "")],
            )
        } else {
            let mut w = World::new("", &[]);
            w.turn("(mod ii (defn c [] 3))").unwrap();
            w
        };
        let before = w.declared();
        assert!(before.contains("\"ii\""), "{before}");
        let dir = w.file("user");
        std::fs::remove_file(w.file("user/ii.cl")).unwrap();
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o555)).unwrap();
        let answer = w.turn("(mod ii (defn c [] 4))");
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o755)).unwrap();
        let error = answer.expect_err("the form is refused");
        assert!(error.contains("Permission denied"), "{error}");
        assert_eq!(w.declared(), before, "from_file={from_file}");
        assert_eq!(w.turn("(user.ii/c)"), Ok(3), "from_file={from_file}");
        w.turn("(defn k [] 7)").unwrap();
        let saved = w.read("user.cl").unwrap();
        assert!(saved.contains("(mod ii)"), "from_file={from_file}: {saved}");
        assert!(saved.contains("(defn k [] 7)"), "{saved}");
    }
}

// spec: spec/08-modules.md §8.3, §8.4 — row 6, controls: no other refused
// declaration stays, and neither does a `mod` in a `begin`.
#[test]
fn no_other_refused_declaration_stays() {
    let files = [
        ("broken.cl", "(defn x [] (bad))\n"),
        ("m.cl", GOOD),
        ("user/good.cl", GOOD),
    ];
    for form in [
        "(import [nofile [x]])",
        "(import [broken [x]])",
        "(import [m [nope]])",
        "(import [(m mm) [nope]])",
        "(export [m [nope]])",
        "(platform nope)",
        "(begin (mod nofile) (defn z [] 1))",
        "(begin (mod good) (defn z [] 1))",
    ] {
        let mut w = World::new("(defn old [] 1)\n", &files);
        w.refused(form);
        for kind in ["(import", "(export", "(platform", "(mod"] {
            w.carries_on(kind);
        }
        w.refused("(mm/c)");
    }
}

const CALLED: &str = "(defn u [] (primitives/add-i64 (user.ii/c) 1))";

/// A prompt whose `u` calls the loaded child `ii`.
fn calling_ii() -> World {
    let mut w = World::new("", &[]);
    w.turn("(mod ii (defn c [] 3))").unwrap();
    w.turn(CALLED).unwrap();
    assert_eq!(w.turn("(u)"), Ok(4));
    w
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — §35 row
// 6b: while a typed child, or a save of its file, holds the lock, the caller's
// file keeps its text, and the form typed again with a body that compiles is
// admitted, rebuilds the child and its caller,
// and releases the lock. Typed beside another form it is refused whole. Control
// (MD1): `(mod m)` over a file that does not compile is refused and locks nothing.
#[test]
fn a_mended_form_is_admitted_while_locked() {
    for by_editor in [false, true] {
        let mut w = calling_ii();
        if by_editor {
            w.save("user.ii", "user/ii.cl", "(defn c [] (bad))\n");
        } else {
            w.turn("(mod ii (defn c [] (bad)))").unwrap();
        }
        assert!(w.session().is_locked(), "by_editor={by_editor}");
        let saved = w.read("user.cl").unwrap();
        assert!(saved.contains(CALLED), "by_editor={by_editor}: {saved}");
        let mixed = w.entered("(mod ii (defn c [] 5)) (defn z [] 1)");
        assert!(mixed.is_err(), "by_editor={by_editor}: {mixed:?}");
        assert!(!w.defines("z"), "by_editor={by_editor}");
        assert!(w.session().is_locked(), "by_editor={by_editor}");
        assert_eq!(
            w.entered("(mod ii (defn c [] 5))"),
            Ok(0),
            "by_editor={by_editor}"
        );
        assert!(!w.session().is_locked(), "by_editor={by_editor}");
        assert_eq!(w.entered("(u)"), Ok(6), "by_editor={by_editor}");
    }

    let mut w = World::new("(defn old [] 1)\n", &[("user/m.cl", "(bad)\n")]);
    let before = w.declared();
    assert!(w.entered("(mod m)").is_err());
    assert_eq!(w.declared(), before);
    assert!(!w.session().is_locked());
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — §35 row
// 7: a caller follows the new body. Where the new body breaks it, in the module
// or in a third one, the child is rebuilt, the caller stands failed and the
// session locks; a caller that takes any type is accepted.
#[test]
fn a_caller_follows_the_new_body() {
    let mut w = calling_ii();
    w.turn("(mod ii (defn c [] 7))").unwrap();
    assert_eq!(w.turn("(u)"), Ok(8));

    for (caller, breaking) in [
        ("user", "(mod ii (defn c [] \"s\"))"),
        ("user", "(mod ii (defn d [] 1))"),
        ("v", "(mod ii (defn c [] \"s\"))"),
    ] {
        let mut w = calling_ii();
        if caller == "v" {
            w.write("v.cl", "(defn k [] (primitives/add-i64 (user.ii/c) 1))\n");
            w.turn("(import [v [k]])").unwrap();
            assert_eq!(w.turn("(k)"), Ok(4));
        }
        assert_eq!(w.turn(breaking), Ok(0), "{caller} {breaking}");
        let failed: Vec<_> = w.session().failed_modules.keys().cloned().collect();
        assert!(
            failed.contains(&ModuleFullPath::from(caller)),
            "{breaking}: {failed:?}"
        );
        assert!(
            !failed.contains(&ModuleFullPath::from("user.ii")),
            "{breaking}: {failed:?}"
        );
    }

    let mut w = World::new("", &[]);
    w.turn("(mod ii (defn c [] 3))").unwrap();
    w.turn("(defn u [] (user.ii/c))").unwrap();
    w.turn("(mod ii (defn c [] \"s\"))").unwrap();
    assert!(!w.session().is_locked());
}

// spec: spec/08-modules.md §8.2.2 — §35 row 8: a definition on the line before
// the form is kept through the reload and saved, also where the parent's file
// was deleted and its definitions are the session's alone; where the child's
// file may not be written, the form is refused, the child keeps its bytes, and
// the definitions before and after it are entered and saved.
#[test]
fn a_definition_beside_the_form_is_kept() {
    let mut w = calling_ii();
    w.turn("(defn a [] 1) (mod ii (defn c [] 4))").unwrap();
    assert_eq!(w.turn("(a)"), Ok(1));
    assert_eq!(w.turn("(u)"), Ok(5));
    assert!(w.read("user.cl").unwrap().contains("(defn a [] 1)"));

    let mut deleted = calling_ii();
    std::fs::remove_file(deleted.file("user.cl")).unwrap();
    deleted
        .turn("(defn a [] 1) (mod ii (defn c [] 4))")
        .unwrap();
    assert_eq!(deleted.turn("(u)"), Ok(5));
    assert_eq!(deleted.turn("(a)"), Ok(1));
    let saved = deleted.read("user.cl").unwrap();
    assert!(
        saved.contains(CALLED) && saved.contains("(defn a [] 1)"),
        "{saved}"
    );

    let file = w.file("user/ii.cl");
    std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0o444)).unwrap();
    let refused = w.entered("(defn a [] 2) (mod ii (defn c [] 5)) (defn b [] 3)");
    std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0o644)).unwrap();
    assert!(refused.is_err(), "{refused:?}");
    assert_eq!(w.turn("(a)"), Ok(2));
    assert_eq!(w.turn("(b)"), Ok(3));
    assert_eq!(w.turn("(u)"), Ok(5));
    let saved = w.read("user.cl").unwrap();
    assert!(
        saved.contains("(defn a [] 2)") && saved.contains("(defn b [] 3)"),
        "{saved}"
    );
    assert_eq!(w.read("user/ii.cl").as_deref(), Some("(defn c [] 4)"));
}

// spec: spec/08-modules.md §8.2.2 — §35 row 9: a child's file changed on disk
// and not yet loaded is replaced by the typed body, which answers.
#[test]
fn a_typed_body_replaces_an_unseen_change() {
    let mut w = calling_ii();
    w.write("user/ii.cl", "(defn c [] 8)\n");
    w.turn("(mod ii (defn c [] 4))").unwrap();
    assert_eq!(w.read("user/ii.cl").as_deref(), Some("(defn c [] 4)"));
    assert_eq!(w.turn("(u)"), Ok(5));
}

// spec: spec/08-modules.md §8.2.2 — §35 row 10: a body that declares an inner
// child no longer leaves it undeclared and no longer loaded, and its file stays.
#[test]
fn an_inner_child_no_longer_declared_keeps_its_file() {
    let mut w = World::new("", &[]);
    w.turn("(mod ii (mod kk (defn d [] 1)) (defn c [] 2))")
        .unwrap();
    assert!(w.declares("user.ii", "kk"));
    w.turn("(mod ii (defn c [] 3))").unwrap();
    assert!(!w.declares("user.ii", "kk"));
    assert!(w.turn("(user.ii.kk/d)").is_err());
    assert_eq!(w.read("user/ii/kk.cl").as_deref(), Some("(defn d [] 1)"));
    assert_eq!(w.turn("(user.ii/c)"), Ok(3));
}

// spec: spec/08-modules.md §8.2.2 — evidence §13.153 PP1: a definition typed on
// the line of a form whose loaded child fails is saved, though the parent waits
// on the child, and the mend after it finds it in the session and in the file,
// and so does a restart; a form after the one that locked is not entered.
#[test]
fn a_definition_beside_a_failing_child_is_saved() {
    let mut w = calling_ii();
    let turn = w.turn("(defn a [] 1) (mod ii (defn c [] (bad))) (defn b [] 2)");
    assert_eq!(turn, Ok(0));
    assert!(w.session().is_locked());
    let saved = w.read("user.cl").unwrap();
    assert!(
        saved.contains("(defn a [] 1)") && saved.contains(CALLED) && !saved.contains("(defn b"),
        "{saved}"
    );
    assert_eq!(w.entered("(mod ii (defn c [] 5))"), Ok(0));
    assert!(!w.session().is_locked());
    assert_eq!(w.turn("(a)"), Ok(1));
    assert!(
        w.turn("(b)").is_err(),
        "a form after the lock is not entered"
    );
    assert_eq!(w.turn("(u)"), Ok(6));
    w.restart(|_| {});
    assert_eq!(w.turn("(a)"), Ok(1));
    assert_eq!(w.turn("(u)"), Ok(6));
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 —
// evidence §13.153 PP2: a child that failed at the start, mended by a typed
// form or by a save of its file, releases the lock, and its caller answers.
#[test]
fn a_child_that_failed_at_the_start_is_mended() {
    for typed in [true, false] {
        let mut w = World::new("", &[]);
        w.write("user.cl", &format!("(mod ii)\n{CALLED}\n"));
        w.write("user/ii.cl", "(defn c [] (bad))\n");
        w.restart_recovered();
        assert!(w.session().is_locked(), "typed={typed}");
        if typed {
            assert_eq!(w.entered("(mod ii (defn c [] 5))"), Ok(0));
        } else {
            w.save("user.ii", "user/ii.cl", "(defn c [] 5)\n");
        }
        assert!(!w.session().is_locked(), "typed={typed}");
        assert_eq!(w.entered("(u)"), Ok(6), "typed={typed}");
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — evidence §13.153 PP3: where the
// parent had no file, the lock a typed failing child leaves names the child's
// file and asks for nothing the turn wrote already.
#[test]
fn a_failing_child_with_no_parent_file_names_its_own_file() {
    let mut w = World::new("", &[]);
    assert_eq!(w.turn("(mod ii (defn c [] (bad)))"), Ok(0));
    assert_eq!(w.read("user.cl").as_deref(), Some("(mod ii)\n"));
    let refusal = w.entered("1").unwrap_err();
    assert!(refusal.contains("ii.cl — does not compile"), "{refusal}");
    assert!(!refusal.contains("has no source"), "{refusal}");
}

// spec: repl/spec/14-file-watching.md §14.2; spec/08-modules.md §8.2.2 —
// evidence §13.154 PL1: a loaded child whose file was a link, replaced by a file
// of its own by a typed form or by hand, is reloaded from it; what the link
// pointed to keeps its bytes.
#[test]
fn a_link_replaced_by_a_file_is_reloaded() {
    for typed in [true, false] {
        let mut w = World::new("", &[("target.cl", "(defn c [] 3)\n")]);
        std::os::unix::fs::symlink("../target.cl", w.file("user/ii.cl")).unwrap();
        w.turn("(mod ii)").unwrap();
        w.turn(CALLED).unwrap();
        assert_eq!(w.turn("(u)"), Ok(4), "typed={typed}");
        w.session().init_watcher();
        if typed {
            w.turn("(mod ii (defn c [] 4))").unwrap();
        } else {
            w.write("user/ii.tmp", "(defn c [] 4)\n");
            std::fs::rename(w.file("user/ii.tmp"), w.file("user/ii.cl")).unwrap();
        }
        w.session().compare_recorded_sources_at_next_poll();
        w.session().poll_watcher();
        assert!(!w.file("user/ii.cl").is_symlink(), "typed={typed}");
        assert_eq!(w.read("target.cl").as_deref(), Some("(defn c [] 3)\n"));
        assert_eq!(w.turn("(u)"), Ok(5), "typed={typed}");
    }
}

// spec: spec/08-modules.md §8.2.2 — §35 row 6c: a typed form is a save at its
// place in the turn, so a later form of the same turn sees the new body.
#[test]
fn a_later_form_of_the_turn_sees_the_new_body() {
    let mut w = calling_ii();
    assert_eq!(w.turn("(mod ii (defn c [] 4)) (u)"), Ok(5));
    assert_eq!(w.turn("(defn a [] 1) (mod ii (defn c [] 6)) (u)"), Ok(7));
    let saved = w.read("user.cl").unwrap();
    assert!(
        saved.contains("(defn a [] 1)") && saved.contains(CALLED),
        "{saved}"
    );
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — §35
// row 6c: after a failed start a new child typed while locked is declared in
// the parent's file by its line alone, where a save places a `mod` (§22.3:
// after the last `mod` among the forms that open the file), every other byte
// kept, and a restart once the parent is mended loads it.
#[test]
fn a_new_child_typed_after_a_failed_start_is_declared() {
    for ending in ["\n", ""] {
        let mut w = World::new("", &[]);
        let old = format!("(mod ii)\n{CALLED}{ending}");
        w.write("user.cl", &old);
        w.write("user/ii.cl", "(defn c [] (bad))\n");
        w.restart_recovered();
        assert!(w.session().is_locked());
        assert_eq!(w.entered("(mod kk (defn k [] 1))"), Ok(0));
        let declared = format!("(mod ii)\n(mod kk)\n{CALLED}{ending}");
        assert_eq!(w.read("user.cl"), Some(declared), "ending {ending:?}");
        assert_eq!(w.read("user/kk.cl").as_deref(), Some("(defn k [] 1)"));
        w.save("user.ii", "user/ii.cl", "(defn c [] 5)\n");
        assert!(!w.session().is_locked());
        w.restart(|_| {});
        assert_eq!(w.turn("(user.kk/k)"), Ok(1));
        assert_eq!(w.turn("(u)"), Ok(6));
    }
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — §35
// row 6d: from the form that locks, each later form of the turn is refused and
// named once with the lock's refusal, after the child's errors; a form before
// it keeps its confirmation, and a later `mod` with a body is refused too, its
// file not written.
#[test]
fn the_forms_after_a_lock_are_refused_by_name() {
    let laters = [
        ("(defn b [] 2)", "b"),
        ("(+ 1 2)", "an expression"),
        ("(mod jj (defn d [] 1))", "jj"),
    ];
    for (later, name) in laters {
        let mut w = calling_ii();
        let s = w.session();
        let answer = s.eval(&format!("(defn a [] 1) (mod ii (defn c [] (bad))) {later}"));
        let shown = answer.map(|result| {
            result.map(|mut result| {
                let text = s.format_turn_answer(&result);
                result.release_program_result();
                text
            })
        });
        assert!(
            matches!(&shown, Ok(Some(text)) if text.contains("user/a")),
            "{later}: {shown:?}"
        );
        assert_eq!(s.take_save_error(), None, "{later}");
        let notices = std::mem::take(&mut s.turn_notices).join("\n");
        let errors = notices.find("[errors: ii.cl]").expect(&notices);
        let refusal = format!("Not entered: {name}. Cannot evaluate: the session is locked");
        let at = notices.find(&refusal).expect(&notices);
        assert!(errors < at, "{notices}");
        assert_eq!(notices.matches("Not entered").count(), 1, "{notices}");
        assert_eq!(w.read("user/jj.cl"), None, "{later}");
        let saved = w.read("user.cl").unwrap();
        assert!(
            saved.contains("(defn a [] 1)") && !saved.contains("(defn b"),
            "{later}: {saved}"
        );
        assert_eq!(w.entered("(mod ii (defn c [] 5))"), Ok(0), "{later}");
        assert!(!w.session().is_locked(), "{later}");
        assert_eq!(w.turn("(a)"), Ok(1), "{later}");
        assert!(w.turn("(b)").is_err(), "{later}: b is undefined");
    }
}

// spec: spec/08-modules.md §8.1.1; repl/spec/14-file-watching.md §14.6 —
// evidence §13.153 PP2: a saved child whose parent's file does not declare it
// is reloaded alone; the parent is not reloaded with it.
#[test]
fn a_child_its_parents_file_does_not_declare_is_reloaded_alone() {
    let mut w = World::new("(defn keep [] 7)\n", &[]);
    w.write("user/ii.cl", "(defn c [] 2)\n");
    let file = w.file("user/ii.cl");
    let ii = ModuleFullPath::from("user.ii");
    let notices = w.session().reload_roots(vec![(ii, file)]).join("\n");
    assert!(!notices.contains("user.cl"), "{notices}");
    assert_eq!(w.turn("(keep)"), Ok(7));
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — §35
// row 6c: a new child typed while a sibling holds the lock, its parent
// compiled, is declared in the parent's file, and a restart loads it.
#[test]
fn a_new_child_typed_while_a_sibling_holds_the_lock_is_declared() {
    let mut w = calling_ii();
    w.turn("(mod ii (defn c [] (bad)))").unwrap();
    assert!(w.session().is_locked());
    let _ = w.entered("(mod kk (defn k [] 1))");
    let _ = w.session().take_save_error();
    let saved = w.read("user.cl").unwrap();
    assert!(
        saved.contains("(mod kk)") && saved.contains(CALLED),
        "{saved}"
    );
    assert_eq!(w.read("user/kk.cl").as_deref(), Some("(defn k [] 1)"));
    w.save("user.ii", "user/ii.cl", "(defn c [] 5)\n");
    assert!(!w.session().is_locked());
    w.restart(|_| {});
    assert_eq!(w.turn("(user.kk/k)"), Ok(1));
    assert_eq!(w.turn("(u)"), Ok(6));
}

/// A folder made read-only until the guard drops, a panic included.
struct ReadOnly(PathBuf);

impl ReadOnly {
    fn new(folder: &std::path::Path) -> Self {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(folder, std::fs::Permissions::from_mode(0o555)).unwrap();
        ReadOnly(folder.to_path_buf())
    }
}

impl Drop for ReadOnly {
    fn drop(&mut self) {
        use std::os::unix::fs::PermissionsExt;
        let _ = std::fs::set_permissions(&self.0, std::fs::Permissions::from_mode(0o755));
    }
}

/// The answer of `source` as the REPL shows it, or its error.
fn shown(s: &mut CompilerSession, source: &str) -> Result<String, String> {
    match s.eval(source) {
        Ok(Some(mut result)) => {
            let text = s.format_turn_answer(&result);
            result.release_program_result();
            Ok(text)
        }
        Ok(None) => Ok(String::new()),
        Err(error) => Err(error.to_string()),
    }
}

// spec: repl/spec/15-session-persistence.md §15.1; spec/08-modules.md §8.2.2 —
// §35 one turn, ST1: the parts of a split turn are one turn, so the save error
// of each part that saves is kept and shown after it. The `mod` part's reload
// rebuilds `user` from its file, which then holds all `user` has, so its save
// has nothing to change and writes nothing (§22.5 row 28).
#[test]
fn every_save_error_of_a_split_turn_is_shown() {
    let turns = [
        ("(defn a [] 1) (mod ii (defn c [] 4))", 1),
        ("(defn a [] 1) (mod ii (defn c [] 4)) (defn b [] 2)", 2),
    ];
    for (typed, saves) in turns {
        let mut w = calling_ii();
        let root = w.root.path().to_path_buf();
        let user = w.file("user.cl").display().to_string();
        let guard = ReadOnly::new(&root);
        let answer = shown(w.session(), typed);
        let error = w.session().take_save_error().unwrap_or_default();
        drop(guard);
        assert!(answer.is_ok(), "{answer:?}");
        assert_eq!(error.matches(&user).count(), saves, "{typed}: {error}");
    }
}

// spec: repl/spec/17-errors.md §17.1 — §35 one turn, ST2: an error, from an
// expression or a `begin`, abandons the rest of the turn, the parts after a
// split included, and the `mod` after it writes no file.
#[test]
fn an_error_abandons_the_rest_of_a_split_turn() {
    for first in ["(bad)", "(begin (defn e [] 1) (bad))"] {
        let mut w = calling_ii();
        let answer = w.turn(&format!("{first} (mod ii (defn c [] 5)) (defn b [] 2)"));
        assert!(answer.is_err(), "{first}");
        assert!(w.turn("(b)").is_err(), "{first}: b is not entered");
        let ii = w.read("user/ii.cl");
        assert_eq!(
            ii.as_deref(),
            Some("(defn c [] 3)"),
            "{first}: no file written"
        );
        assert!(!w.read("user.cl").unwrap().contains("(defn b"), "{first}");
    }
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — §35
// one turn, ST6: a bodied `mod` inside a `begin`, one or two deep, is a save
// at its place like one at the top, so an error before it leaves its file's bytes, comment included, and
// no later child's file is written.
#[test]
fn an_error_before_a_mod_in_a_begin_writes_nothing() {
    let kept = "; KEEP\n(defn c [] 3)";
    let mut wrong = Vec::new();
    for (open, close) in [("(begin ", ")"), ("(begin (begin ", "))")] {
        let mut w = calling_ii();
        w.write("user/ii.cl", kept);
        let typed = format!("(bad) {open}(mod ii (defn c [] 8)){close} (mod jj (defn d [] 7))");
        let answer = w.turn(&typed);
        let seen = (
            answer.is_err(),
            w.read("user/ii.cl"),
            w.read("user/jj.cl"),
            w.turn("(u)"),
        );
        if seen != (true, Some(kept.to_string()), None, Ok(4)) {
            wrong.push(format!("{typed}: {seen:?}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — §35
// row 6d, ST3: every form after the one that locks is named, a later `mod` that would
// release the lock included, and its file is not written.
#[test]
fn every_form_after_the_lock_is_named() {
    let mut w = World::new(
        "(mod ii)\n(mod jj)\n(defn u [] (if true (user.ii/c) (user.jj/d)))\n",
        &[
            ("user/ii.cl", "(defn c [] 1)\n"),
            ("user/jj.cl", "(defn d [] 2)\n"),
        ],
    );
    let typed = "(defn a [] 1) (mod ii (defn c [] \"x\")) (defn b [] 2) \
                 (mod jj (defn d [] \"y\")) (defn z [] 7)";
    let _ = shown(w.session(), typed);
    let notices = std::mem::take(&mut w.session().turn_notices).join("\n");
    assert!(
        notices.contains("Not entered: b, jj, z. Cannot evaluate"),
        "{notices}"
    );
    assert_eq!(w.read("user/jj.cl").as_deref(), Some("(defn d [] 2)\n"));
}

// spec: repl/spec/01-output.md §1.3 — §35 one turn, ST4: the confirmations of every
// part are shown in source order before the turn's value, a `begin`'s too.
#[test]
fn a_split_turn_confirms_every_definition() {
    for first in ["(defn a [] 1)", "(begin (defn a [] 1) (defn a2 [] 2))"] {
        let mut w = calling_ii();
        let text = shown(w.session(), &format!("{first} (mod ii (defn c [] 5)) (u)")).unwrap();
        let a = text.find("user/a").expect(&text);
        assert!(a < text.find(":primitives/Int 6").expect(&text), "{text}");
        if first.contains("a2") {
            assert!(text.contains("user/a2"), "{text}");
        }
    }
}

// spec: spec/08-modules.md §8.2.2 — §35 row 6d, ST5: a refused definition is
// named by its name for each definition head, whatever its shape.
#[test]
fn a_refused_parameterised_definition_is_named() {
    let mut w = calling_ii();
    let typed = "(defn a [] 1) (mod ii (defn c [] (bad))) (defn f [] 1) (def g 2) \
                 (defmacro m [x] x) (deftype (Box a) [:a val]) (deftype Unit) \
                 (deftrait (Show a) (show [a] String)) (mod- kk (defn k [] 1)) (f)";
    let _ = shown(w.session(), typed);
    let notices = std::mem::take(&mut w.session().turn_notices).join("\n");
    let named = "Not entered: f, g, m, Box, Unit, Show, kk, an expression. ";
    assert!(notices.contains(named), "{notices}");
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 —
// evidence §13.153 PP2: a descendant at depth two or three that failed at the
// start, mended by a save, rebuilds each ancestor whose file declares the one
// below it, and releases the lock.
#[test]
fn a_grandchild_that_failed_at_the_start_is_mended() {
    mended_after_a_failed_start(&[&["ii", "jj"], &["ii", "ii"]]);
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — §35
// row 6e: after a failed start, a child typed three levels down and then the
// parent mended by a save, and a child at depth three mended by a save of its
// own file, give the value, whichever order the reload's plan is run in;
// no error names a parent that does not declare its child. A load the start
// left in flight makes a failure intermittent, so the row runs 12 starts with
// one worker and asserts every one (evidence §13.157). The four-worker leg,
// carried as ACT-1151, runs only in the close-time full count: 1,080 starts
// under `CRANELISP_S130_FULL_STARTS=1` (evidence §13.159, §13.169).
// `ROW_6E_STARTS` and `ROW_6E_WORKERS` change the measure.
#[test]
fn a_chain_after_a_failed_start_is_mended_in_any_order() {
    let full = std::env::var("CRANELISP_S130_FULL_STARTS").as_deref() == Ok("1");
    let legs = if full {
        vec![(1, 12), (4, 1080)]
    } else {
        vec![(1, 12)]
    };
    let legs: Vec<(usize, usize)> = match std::env::var("ROW_6E_WORKERS") {
        Ok(list) => list.split(',').map(|n| (n.parse().unwrap(), 12)).collect(),
        Err(_) => legs,
    };
    let legs = legs.into_iter().map(|(workers, starts)| {
        (
            workers,
            std::env::var("ROW_6E_STARTS").map_or(starts, |n| n.parse().unwrap()),
        )
    });
    let mut red = Vec::new();
    let mut total = 0;
    for (workers, starts) in legs {
        total += starts;
        for start in 0..starts {
            let run = std::panic::catch_unwind(|| chain_mended(workers));
            if let Err(cause) = run {
                let cause = cause
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| cause.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_default();
                red.push(format!("workers {workers} start {start}: {cause}"));
            }
        }
    }
    println!("row 6e: {} of {total} starts red", red.len());
    assert!(red.is_empty(), "{} of {total} red: {red:#?}", red.len());
}

/// One start of row 6e, with `workers` priority workers.
fn chain_mended(workers: usize) {
    use crate::session_v4::lifecycle::hooks::{RootOrder, with_root_order};
    for order in [RootOrder::DeepestFirst, RootOrder::ShallowestFirst] {
        let mut w = World::new("", &[]);
        w.workers = workers;
        w.write("user.cl", "(mod ii)\n(defn bad [] (nope))\n");
        w.write("user/ii.cl", "(mod jj)\n");
        w.restart_recovered();
        assert!(w.session().is_locked(), "{order:?}");
        let typed = w.entered("(mod ii (mod jj (mod kk (defn k [] 1))))");
        assert!(typed.is_ok(), "{order:?}: {typed:?}");
        w.write("user.cl", "(mod ii)\n(defn bad [] 1)\n");
        let roots = ["user", "user.ii", "user.ii.jj", "user.ii.jj.kk"]
            .map(|module| {
                let file = format!("{}.cl", module.replace('.', "/"));
                (ModuleFullPath::from(module), w.file(&file))
            })
            .to_vec();
        let notices = with_root_order(order, || w.session().reload_roots(roots)).join("\n");
        assert!(
            !notices.contains("does not declare"),
            "{order:?}: {notices}"
        );
        assert!(!w.session().is_locked(), "{order:?}: {notices}");
        assert_eq!(w.turn("(user.ii.jj.kk/k)"), Ok(1), "{order:?}");
        assert_eq!(
            w.read("user/ii.cl").as_deref(),
            Some("(mod jj)"),
            "{order:?}"
        );
        assert_eq!(
            w.read("user/ii/jj.cl").as_deref(),
            Some("(mod kk)"),
            "{order:?}"
        );
        assert_eq!(
            w.read("user/ii/jj/kk.cl").as_deref(),
            Some("(defn k [] 1)"),
            "{order:?}"
        );

        for path in [["ii", "jj", "kk"], ["ii", "ii", "ii"]] {
            let mut w = failed_at(&path, workers);
            let child = format!("user.{}", path.join("."));
            let file = format!("user/{}.cl", path.join("/"));
            w.write(&file, "(defn c [] 5)\n");
            let saved = vec![(ModuleFullPath::from(&*child), w.file(&file))];
            let notices = with_root_order(order, || w.session().reload_roots(saved));
            assert!(!w.session().is_locked(), "{order:?} {child}: {notices:?}");
            assert_eq!(w.turn("(u)"), Ok(5), "{order:?} {child}");
        }
    }
}

/// A prompt whose start, with `workers` priority workers, failed at the end of
/// `path`, whose `u` calls it.
fn failed_at(path: &[&str], workers: usize) -> World {
    let mut w = World::new("", &[]);
    w.workers = workers;
    let child = format!("user.{}", path.join("."));
    w.write(
        "user.cl",
        &format!("(mod {})\n(defn u [] ({child}/c))\n", path[0]),
    );
    let mut dir = "user".to_string();
    for (parent, name) in path.iter().zip(&path[1..]) {
        dir = format!("{dir}/{parent}");
        std::fs::create_dir_all(w.file(&dir)).unwrap();
        w.write(&format!("{dir}.cl"), &format!("(mod {name})\n"));
    }
    w.write(
        &format!("{dir}/{}.cl", path.last().unwrap()),
        "(defn c [] (bad))\n",
    );
    w.restart_recovered();
    assert!(w.session().is_locked(), "{child}");
    w
}

/// A failed start at the end of each of `paths`, mended by a save of its file.
fn mended_after_a_failed_start(paths: &[&[&str]]) {
    for path in paths.iter().copied() {
        let mut w = World::new("", &[]);
        let child = format!("user.{}", path.join("."));
        let top = path[0];
        w.write(
            "user.cl",
            &format!("(mod {top})\n(defn u [] ({child}/c))\n"),
        );
        let mut dir = "user".to_string();
        for (parent, name) in path.iter().zip(&path[1..]) {
            dir = format!("{dir}/{parent}");
            std::fs::create_dir_all(w.file(&dir)).unwrap();
            w.write(&format!("{dir}.cl"), &format!("(mod {name})\n"));
        }
        let file = format!("{dir}/{}.cl", path.last().unwrap());
        w.write(&file, "(defn c [] (bad))\n");
        w.restart_recovered();
        assert!(w.session().is_locked(), "{child}");
        w.write(&file, "(defn c [] 5)\n");
        let saved = w.file(&file);
        let notices = w
            .session()
            .reload_roots(vec![(ModuleFullPath::from(&*child), saved)]);
        assert!(!w.session().is_locked(), "{child}: {notices:?}");
        assert_eq!(w.turn("(u)"), Ok(5), "{child}");
    }
}

// spec: spec/08-modules.md §8.2.2 — §35 one turn: a turn of `mod` forms alone
// runs form by form and stops at its first error, so a later form writes no
// file and is named.
#[test]
fn a_turn_of_mod_forms_alone_stops_at_its_first_error() {
    let mut w = calling_ii();
    let _ = shown(
        w.session(),
        "(mod ii (defn c [] (bad))) (mod jj (defn d [] 1))",
    );
    let notices = std::mem::take(&mut w.session().turn_notices).join("\n");
    assert!(notices.contains("Not entered: jj. "), "{notices}");
    assert_eq!(w.read("user/jj.cl"), None);
}

// spec: spec/08-modules.md §8.2.2 — WS12 shape g typed as two forms: the first
// is taken and writes its file; the second, whose file is the first's through
// a link, is refused naming both modules, and the first's file keeps its text.
// With equal texts, as the file holds, both are taken and give the value.
#[test]
fn two_forms_whose_files_are_one_through_a_link() {
    for (second, taken) in [("5", false), ("4", true)] {
        let mut w = World::new("", &[]);
        w.restart(|w| {
            w.write("user.cl", "(mod aa)\n(mod jj)\n(defn keep [] 7)\n");
            w.write("user/aa.cl", "(mod jj)\n");
            w.write(
                "user/jj.cl",
                if taken {
                    "(defn c [] 4)"
                } else {
                    "(defn c [] 3)"
                },
            );
            std::os::unix::fs::symlink(".", w.file("user/aa")).unwrap();
        });
        let typed = format!("(mod jj (defn c [] 4)) (mod aa (mod jj (defn c [] {second})))");
        let answer = shown(w.session(), &typed);
        assert_eq!(
            w.read("user/jj.cl").as_deref(),
            Some("(defn c [] 4)"),
            "{second}"
        );
        match taken {
            true => assert_eq!(w.turn("(user.aa.jj/c)"), Ok(4)),
            false => {
                let error = answer.expect_err(&typed);
                assert!(
                    error.contains("'user.aa.jj'") && error.contains("'user.jj'"),
                    "{error}"
                );
            }
        }
    }
}

/// A prompt whose `user.aa`'s folder is a link to `user`'s, so `user.jj` and
/// `user.aa.jj` are both loaded from `user/jj.cl`, which holds `c` as `held`.
fn one_file_two_modules(held: &str) -> World {
    let mut w = World::new("", &[]);
    w.restart(|w| {
        w.write("user.cl", "(mod aa)\n(mod jj)\n(defn keep [] 7)\n");
        w.write("user/aa.cl", "(mod jj)\n");
        w.write("user/jj.cl", &format!("(defn c [] {held})"));
        std::os::unix::fs::symlink(".", w.file("user/aa")).unwrap();
    });
    w
}

/// Both modules of the one file answer `value`, now and after a restart.
fn both_answer(w: &mut World, value: i64, leg: &str) {
    for restarted in [false, true] {
        if restarted {
            w.restart(|_| {});
        }
        assert_eq!(
            w.turn("(user.jj/c)"),
            Ok(value),
            "{leg} restarted={restarted}"
        );
        assert_eq!(
            w.turn("(user.aa.jj/c)"),
            Ok(value),
            "{leg} restarted={restarted}"
        );
    }
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.2 — §35
// PL2: a file that is two modules' through a linked folder reloads both when it
// is written, by a typed form with a different text or the same, and by an
// editor's save; typed in `user.aa` a different body is refused naming both
// modules, no file changed, and the same body is taken.
#[test]
fn both_modules_of_one_file_follow_its_write() {
    for held in ["3", "4"] {
        let mut w = one_file_two_modules(held);
        w.turn("(mod jj (defn c [] 4))").unwrap();
        both_answer(&mut w, 4, &format!("typed over {held}"));
    }
    let mut w = one_file_two_modules("3");
    w.save("user.jj", "user/jj.cl", "(defn c [] 6)\n");
    both_answer(&mut w, 6, "an editor's save");

    // Typed in `user.aa`: the file is `user.jj`'s too, so a different body is
    // refused naming both modules with no file changed; the same body is taken.
    for (body, taken) in [("5", false), ("3", true)] {
        let mut w = one_file_two_modules("3");
        let files = ["user.cl", "user/aa.cl", "user/jj.cl"].map(|file| w.read(file));
        w.entered("/mod user.aa").unwrap();
        let typed = shown(w.session(), &format!("(mod jj (defn c [] {body}))"));
        assert_eq!(typed.is_ok(), taken, "body {body}: {typed:?}");
        if let Err(error) = typed {
            assert!(
                error.contains("'user.aa.jj'") && error.contains("'user.jj'"),
                "{error}"
            );
        }
        assert_eq!(
            ["user.cl", "user/aa.cl", "user/jj.cl"].map(|file| w.read(file)),
            files,
            "body {body}"
        );
        w.entered("/mod user").unwrap();
        both_answer(&mut w, 3, &format!("typed in user.aa, body {body}"));
    }
}

// spec: spec/08-modules.md §8.2.2 — §35 row 9′: the child's file changed after
// the turn's poll and before the writer reads it is replaced by the typed body;
// changed after the writer's read and before its rename, the form is refused
// with "it changed on disk" and the file keeps the change.
#[test]
fn a_child_changed_while_its_form_is_saved() {
    use crate::source_file::Step;
    use crate::source_file::hook::{self, Act};
    for (at, change) in [
        (Step::Look, "(defn c [] 8)\n"),
        (Step::LookAgain, "(defn c [] 9)\n"),
    ] {
        let mut w = calling_ii();
        let mut fired = false;
        let changer = move |step: Step, target: &std::path::Path| {
            if step == at && !fired && target.ends_with("user/ii.cl") {
                fired = true;
                std::fs::write(target, change).unwrap();
            }
            Act::Go
        };
        let answer = hook::with(changer, || shown(w.session(), "(mod ii (defn c [] 4))")).unwrap();
        let file = w.read("user/ii.cl");
        if at == Step::Look {
            assert!(answer.is_ok(), "{answer:?}");
            assert_eq!(file.as_deref(), Some("(defn c [] 4)"));
            assert_eq!(w.turn("(u)"), Ok(5));
        } else {
            let error = answer.expect_err(&format!("refused: {file:?}"));
            assert!(error.contains("it changed on disk"), "{error}");
            assert_eq!(file.as_deref(), Some(change));
        }
    }
}

// spec: spec/08-modules.md §8.1.1; repl/spec/14-file-watching.md §14.2 — §35
// row 6f: a reference to a module with no table, read while an ancestor on its
// path is rebuilt, its fresh table installed and its `mod` forms not yet
// recorded, waits for the rebuild and then decides; it is not refused as
// undeclared. Held at `user.ii.jj`, whose save adds `(mod kk)`, and at
// `user.ii`.
#[test]
fn a_reference_through_a_rebuilding_ancestor_waits_for_it() {
    for held in ["user.ii.jj", "user.ii"] {
        let mut w = World::new("", &[]);
        w.write("user.cl", "(mod ii)\n");
        w.write("user/ii.cl", "(mod jj)\n");
        std::fs::create_dir_all(w.file("user/ii/jj")).unwrap();
        w.write("user/ii/jj.cl", "(defn j [] 0)\n");
        w.write("user/ii/jj/kk.cl", "(defn k [] 1)\n");
        w.restart(|_| {});
        assert_eq!(w.turn("(user.ii.jj/j)"), Ok(0), "{held}");
        w.write("user/ii/jj.cl", "(mod kk)\n");
        let answer = Arc::new(std::sync::Mutex::new(None));
        drive_when_rebuilt(held, Arc::clone(&w.session().shared), Arc::clone(&answer));
        let file = format!("{}.cl", held.replace('.', "/"));
        let mut saved = vec![(ModuleFullPath::from(held), w.file(&file))];
        saved.push((ModuleFullPath::from("user.ii.jj"), w.file("user/ii/jj.cl")));
        saved.dedup();
        let notices = w.session().reload_roots(saved);
        let (rebuilt, drive) = answer.lock().unwrap().take().expect("the hook ran");
        assert_eq!(rebuilt.as_ref(), held);
        let waited = crate::process_form::Drive::Wait(ModuleFullPath::from(held));
        assert_eq!(
            drive.map_err(|e| e.to_string()),
            Ok(waited),
            "{held}: {notices:?}"
        );
        assert_eq!(w.turn("(user.ii.jj.kk/k)"), Ok(1), "{held}: {notices:?}");
    }
}

type Driven = Arc<
    std::sync::Mutex<
        Option<(
            ModuleFullPath,
            Result<crate::process_form::Drive, cranelisp_types::CranelispError>,
        )>,
    >,
>;

/// Arm the rebuild hook so that, once `held`'s fresh table is installed, the
/// prompt's drive of `user.ii.jj.kk` from `user` is made and kept in `seen`.
fn drive_when_rebuilt(held: &'static str, shared: Arc<SharedState>, seen: Driven) {
    use super::nice_worker::hooks;
    hooks::arm(&hooks::REBUILD_OPENED, move |rebuilt| {
        if rebuilt.as_ref() != held {
            return drive_when_rebuilt(held, shared, seen);
        }
        let drive = crate::process_form::drive_reference_for_eval(
            &shared,
            &ModuleFullPath::from("user"),
            &ModuleFullPath::from("user.ii.jj.kk"),
        );
        *seen.lock().unwrap() = Some((rebuilt.clone(), drive));
    });
}

/// `user`'s file, with odd spacing and comments around and inside its `mod`.
const LAID_OUT: &str = ";; head\n\n(mod   jj ; the child\n  )  ; after\n\n;; k\n(defn k [] 7)\n";

/// `text` with its `mod` private.
fn made_private(text: &str) -> String {
    text.replacen("(mod ", "(mod- ", 1)
}

/// `notices` name `other.cl` as refused for a private child.
fn refused_other(notices: &[String]) -> bool {
    let shown = notices.join("\n");
    shown.contains("[errors: other.cl]") && shown.contains("private submodule of `user`")
}

// spec: spec/08-modules.md §8.2.2, §8.2.3; repl/spec/15-session-persistence.md
// §15.2.1 — Q-0099, §35 row 6h: a child typed with the other visibility changes
// the head of its form in the parent's file in place, every other byte kept, and
// back. The parent is live, or failed on its own save or since the start.
#[test]
fn a_typed_visibility_is_written_in_place() {
    let broken = LAID_OUT.replace("[] 7", "[] (nope)");
    for (leg, text, restart) in [
        ("live", LAID_OUT, false),
        ("failed", broken.as_str(), false),
        ("failed start", broken.as_str(), true),
    ] {
        let mut w = World::new(LAID_OUT, &[("user/jj.cl", "(defn c [] 3)")]);
        if restart {
            w.write("user.cl", text);
            w.restart_recovered();
        } else if text != LAID_OUT {
            w.save("user", "user.cl", text);
        }
        assert_eq!(w.session().is_locked(), text != LAID_OUT, "{leg}");
        for body in ["(defn c [] 1)", "(defn c [] 1)", "(defn c [] 2)"] {
            assert_eq!(w.entered(&format!("(mod- jj {body})")), Ok(0), "{leg}");
            assert_eq!(w.read("user.cl"), Some(made_private(text)), "{leg}");
            assert_eq!(w.entered(&format!("(mod jj {body})")), Ok(0), "{leg}");
            assert_eq!(w.read("user.cl").as_deref(), Some(text), "{leg}");
        }
        w.entered("(mod- jj (defn c [] 5))").unwrap();
        w.save("user", "user.cl", &made_private(LAID_OUT));
        assert!(!w.session().is_locked(), "{leg}");
        assert_eq!(w.turn("(user.jj/c)"), Ok(5), "{leg}");
        w.turn("(defn z [] 8)").unwrap();
        let saved = format!("{}\n(defn z [] 8)\n", made_private(LAID_OUT));
        assert_eq!(w.read("user.cl"), Some(saved), "{leg}");
    }
}

// spec: spec/08-modules.md §8.2.3; repl/spec/14-file-watching.md §14.5 —
// Q-0099, §35 row 6h: a module that may no longer reach the child fails and
// locks the session, as after an edited file; the child made public again
// releases it, and a restart agrees with both. The body typed is another, the
// same, or none; the parent calls the child itself, or does not.
#[test]
fn a_typed_visibility_compiles_dependents_again() {
    for body in [" (defn c [] 4)", " (defn c [] 3)", ""] {
        for calls in ["", "(defn u [] (user.jj/c))\n"] {
            let leg = format!("body {body:?}, {calls:?}");
            let value = if body.contains('4') { 4 } else { 3 };
            let text = format!("(mod jj) ; the child\n{calls}(defn k [] 7)\n");
            let files = [
                ("user/jj.cl", "(defn c [] 3)"),
                ("other.cl", "(defn w [] (user.jj/c))\n"),
            ];
            let mut w = World::new(&text, &files);
            assert_eq!(w.turn("(other/w)"), Ok(3), "{leg}");
            assert_eq!(w.entered(&format!("(mod- jj{body})")), Ok(0), "{leg}");
            let notices = w.session().poll_watcher();
            assert!(refused_other(&notices), "{leg}: {notices:?}");
            assert!(w.session().is_locked(), "{leg}");
            assert_eq!(w.read("user.cl"), Some(made_private(&text)), "{leg}");

            assert_eq!(w.entered(&format!("(mod jj{body})")), Ok(0), "{leg}");
            assert!(!w.session().is_locked(), "{leg}");
            assert_eq!(w.read("user.cl"), Some(text.clone()), "{leg}");
            assert_eq!(w.turn("(other/w)"), Ok(value), "{leg}");

            // Private again, and a new session: `other` is refused there too.
            w.entered(&format!("(mod- jj{body})")).unwrap();
            w.restart_recovered();
            assert!(!w.session().is_locked(), "{leg}");
            assert_eq!(w.turn("(user.jj/c)"), Ok(value), "{leg}");
            let refusal = w.refused("(other/w)");
            assert!(
                refusal.contains("private submodule of `user`"),
                "{leg}: {refusal}"
            );
        }
    }
}

// spec: spec/08-modules.md §8.2.3; repl/spec/17-multi-form-input.md §17.1 —
// Q-0099, §35 row 6h: a `mod` with no body changes the visibility at its place
// in the turn. The forms before it are saved, one after a refusal is not
// entered, and the child keeps its body.
#[test]
fn a_bodiless_visibility_takes_its_place_in_the_turn() {
    let mut w = World::new(LAID_OUT, &[("user/jj.cl", "(defn c [] 3)")]);
    w.refused("(nope) (mod- jj)");
    assert_eq!(w.read("user.cl").as_deref(), Some(LAID_OUT));
    assert_eq!(
        w.turn("(defn a [] (user.jj/c)) (mod- jj) (primitives/add-i64 (a) (user.jj/c))"),
        Ok(6)
    );
    let saved = w.read("user.cl").unwrap();
    assert!(saved.starts_with(&made_private(LAID_OUT)), "{saved}");
    assert!(saved.contains("(defn a [] (user.jj/c))"), "{saved}");
    assert_eq!(w.read("user/jj.cl").as_deref(), Some("(defn c [] 3)"));
    assert_eq!(w.turn("(mod- jj) (mod jj) (a)"), Ok(3));
    assert_eq!(
        w.read("user.cl"),
        Some(saved.replacen("(mod- ", "(mod ", 1))
    );
}

// spec: repl/spec/15-session-persistence.md §15.1; spec/08-modules.md §8.2.3 —
// Q-0099, §35 row 6h: where the parent's file cannot be written, the typed
// visibility is refused with the reason, and the files, the table and the
// modules compiled against it all stay as they were.
#[test]
fn a_visibility_that_cannot_be_written_is_refused() {
    for body in ["", " (defn c [] 4)", " (defn c [] 3)"] {
        let files = [
            ("user/jj.cl", "(defn c [] 3)"),
            ("other.cl", "(defn w [] (user.jj/c))\n"),
        ];
        let mut w = World::new(LAID_OUT, &files);
        assert_eq!(w.turn("(other/w)"), Ok(3));
        std::fs::set_permissions(w.root.path(), std::fs::Permissions::from_mode(0o555)).unwrap();
        let answer = answer(w.session(), &format!("(mod- jj{body})"));
        let _ = w.session().take_save_error();
        std::fs::set_permissions(w.root.path(), std::fs::Permissions::from_mode(0o755)).unwrap();
        let refusal = answer.expect_err(body);
        assert!(
            refusal.contains("user.cl") && refusal.contains("no file is changed"),
            "{body}: {refusal}"
        );
        assert_eq!(w.read("user.cl").as_deref(), Some(LAID_OUT), "{body}");
        assert!(w.declared().contains("Public"), "{body}: {}", w.declared());
        assert!(!w.session().is_locked(), "{body}");
        assert_eq!(w.read("user/jj.cl").as_deref(), Some("(defn c [] 3)"));
        assert_eq!(w.turn("(other/w)"), Ok(3), "{body}");
        w.turn("(defn z [] 8)").unwrap();
        let saved = format!("{LAID_OUT}\n(defn z [] 8)\n");
        assert_eq!(w.read("user.cl"), Some(saved), "{body}");
    }
}

// spec: spec/08-modules.md §8.2.3; repl/spec/15-session-persistence.md §15.1 —
// Q-0099, §35 *What agrees, whatever fails*: the parent's file failing at each
// step of its write, the child's written already or not, refuses the form, and
// after the poll the file, the table and the loaded modules agree.
#[test]
fn a_visibility_whose_write_fails_leaves_everything_agreeing() {
    use crate::source_file::Step;
    use crate::source_file::hook::{self, Act};
    for at in [
        Step::Create,
        Step::Write,
        Step::LookAgain,
        Step::Rename,
        Step::FlushDirectory,
    ] {
        for body in ["", " (defn c [] 4)"] {
            let leg = format!("{at:?}, {body:?}");
            let files = [
                ("user/jj.cl", "(defn c [] 3)"),
                ("other.cl", "(defn w [] (user.jj/c))\n"),
            ];
            let mut w = World::new(LAID_OUT, &files);
            w.session().init_watcher();
            assert_eq!(w.turn("(other/w)"), Ok(3), "{leg}");
            let mut failed = false;
            let full = move |step: Step, target: &std::path::Path| {
                if step == at && target.ends_with("user.cl") && !failed {
                    failed = true;
                    return Act::Full;
                }
                Act::Go
            };
            let typed = format!("(mod- jj{body})");
            let answer = hook::with(full, || answer(w.session(), &typed)).unwrap();
            assert!(answer.is_err(), "{leg}");
            let _ = w.session().take_save_error();
            w.session().compare_recorded_sources_at_next_poll();
            w.session().poll_watcher();

            // Only the last step fails once the file has the new text.
            let private = at == Step::FlushDirectory;
            let text = match private {
                true => made_private(LAID_OUT),
                false => LAID_OUT.to_string(),
            };
            assert_eq!(w.read("user.cl"), Some(text), "{leg}");
            assert_eq!(w.declared().contains("Private"), private, "{leg}");
            assert_eq!(w.session().is_locked(), private, "{leg}");
            w.entered("(mod jj)").unwrap();
            let written = w.read("user/jj.cl").unwrap().contains('4');
            let value = if written { 4 } else { 3 };
            assert_eq!(w.turn("(other/w)"), Ok(value), "{leg}");
        }
    }
}
