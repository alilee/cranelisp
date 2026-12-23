//! Rows 6i to 6s of `design/int/s130-src-defects.md` §35, *After `review` of
//! row 6h*: a typed `mod` leaves the parent's file, the child's and the loaded
//! modules agreeing.

use std::os::unix::fs::PermissionsExt;

use cranelisp_backend::cache::manifest::{hash_source, read_manifest};

use super::cached_start_tests::{Cache, answer, close, prompt, session};
use super::refused_mod_tests::World;
use super::*;

const CHILD: &str = "(defn c [] 3)\n";
const OTHER: &str = "(defn w [] (user.jj/c))\n";
const PLAIN: &str = "(mod jj)\n(defn k [] 7)\n";

fn mode(w: &World, file: &str, mode: u32) {
    std::fs::set_permissions(w.file(file), std::fs::Permissions::from_mode(mode)).unwrap();
}

/// A world over the files that `user` could not be read from as they are.
fn started(files: &[(&str, &str)]) -> World {
    let mut w = World::new("", &[]);
    for (file, text) in files {
        w.write(file, text);
    }
    w.restart_recovered();
    w
}

// spec: spec/08-modules.md §8.2.2, §8.2.3 — §35 row 6i: a parent's file that
// does not parse, that declares the child twice, or that still holds its body
// takes no typed form: the form is refused naming the file, and every file
// keeps its bytes. Once the file is mended and saved, each form is accepted.
#[test]
fn a_parent_that_cannot_take_the_form_refuses_it() {
    let texts = [
        ("(defn k [] 7) )\n(mod jj)\n", "does not parse"),
        ("(mod jj)\n(mod- jj)\n(defn k [] 7)\n", "more than once"),
        ("(mod- jj)\n(mod jj)\n(defn k [] 7)\n", "more than once"),
        ("(mod jj (defn c [] 3))\n(defn k [] 7)\n", "still holds"),
    ];
    for (text, why) in texts {
        let uncut = why == "still holds";
        for typed in [
            "(mod- jj (defn c [] 4))",
            "(mod jj (defn c [] 4))",
            "(mod- jj)",
        ] {
            let leg = format!("{text:?}, {typed}");
            let mut w = World::new(PLAIN, &[("user/jj.cl", CHILD)]);
            if uncut {
                w.restart(|w| {
                    w.write("user.cl", text);
                    mode(w, "user.cl", 0o444);
                    std::fs::remove_file(w.file("user/jj.cl")).unwrap();
                });
                mode(&w, "user.cl", 0o644);
            } else {
                w.save("user", "user.cl", text);
            }
            let child = w.read("user/jj.cl");
            let refusal = w.entered(typed).expect_err(&leg);
            assert!(refusal.contains("user.cl"), "{leg}: {refusal}");
            if typed.contains("defn") || why != "does not parse" {
                assert!(refusal.contains(why), "{leg}: {refusal}");
            }
            assert_eq!(w.read("user.cl").as_deref(), Some(text), "{leg}");
            assert_eq!(w.read("user/jj.cl"), child, "{leg}");

            w.save("user", "user.cl", PLAIN);
            assert!(!w.session().is_locked(), "{leg}");
            assert_eq!(w.entered(typed), Ok(0), "{leg}");
            let head = &typed[..typed.find(' ').unwrap()];
            let saved = PLAIN.replace("(mod", head);
            assert_eq!(w.read("user.cl"), Some(saved), "{leg}");
            let value = if typed.contains('4') { 4 } else { 3 };
            assert_eq!(w.turn("(user.jj/c)"), Ok(value), "{leg}");
            w.restart(|_| {});
            assert_eq!(w.turn("(user.jj/c)"), Ok(value), "{leg}");
        }
    }
}

// spec: spec/08-modules.md §8.2.2, §8.2.3 — §35 row 6j: two heads for one new
// child in a turn: the later holds.
#[test]
fn the_later_of_two_heads_in_a_turn_holds() {
    for (typed, head) in [
        ("(mod jj) (mod- jj)", "(mod- jj)"),
        ("(mod- jj) (mod jj)", "(mod jj)"),
        ("(mod jj) (mod- jj) (mod jj)", "(mod jj)"),
    ] {
        let mut w = World::new(
            "(defn k [] 7)\n",
            &[("user/jj.cl", CHILD), ("other.cl", OTHER)],
        );
        w.turn(typed).unwrap();
        let saved = w.read("user.cl").unwrap();
        assert!(
            saved.contains(head) && saved.matches("jj").count() == 1,
            "{typed}: {saved}"
        );
        for restarted in [false, true] {
            if restarted {
                w.restart(|_| {});
            }
            let other = w.turn("(other/w)");
            assert_eq!(other.is_ok(), head == "(mod jj)", "{typed}: {other:?}");
        }
    }
}

// spec: spec/05-definitions.md §5.13.2; spec/08-modules.md §8.2.2 — §35 row 6k:
// a `mod` with a body in a `begin`, typed, in a file that is run, or in one that
// is saved, is refused as such, and every file keeps its bytes.
#[test]
fn a_mod_in_a_begin_writes_nothing() {
    let refused = "may not appear inside `begin`";
    for typed in [
        "(begin (mod- jj (defn c [] 4)))",
        "(begin (mod jj (defn c [] 4)))",
        "(begin (defn q [] 1) (mod jj (defn c [] 4)))",
        "(begin (mod jj (defn c [] 4)) (mod jj (defn c [] 5)))",
        "(begin (begin (mod jj (defn c [] 4))))",
    ] {
        let mut w = World::new(PLAIN, &[("user/jj.cl", CHILD)]);
        let refusal = w.refused(typed);
        assert!(refusal.contains(refused), "{typed}: {refusal}");
        assert_eq!(w.read("user.cl").as_deref(), Some(PLAIN), "{typed}");
        assert_eq!(w.read("user/jj.cl").as_deref(), Some(CHILD), "{typed}");
        assert_eq!(w.turn("(user.jj/c)"), Ok(3), "{typed}");
    }
    let text = "(begin (mod jj (defn c [] 8)))\n(defn main [] (primitives/pure 1))\n";
    let mut w = World::new(PLAIN, &[("user/jj.cl", CHILD)]);
    w.save("user", "user.cl", text);
    assert!(w.session().is_locked());
    assert_eq!(w.read("user.cl").as_deref(), Some(text));
    assert_eq!(w.read("user/jj.cl").as_deref(), Some(CHILD));
    let mut run = session(w.root.path(), RunMode::Run, Cache::Off);
    let started = run.register_module("user").map(|_| ());
    let error = started
        .and_then(|()| run.wait_inmem_complete().map_err(Into::into))
        .expect_err("refused")
        .to_string();
    run.shutdown();
    assert!(error.contains(refused), "{error}");
    assert_eq!(w.read("user.cl").as_deref(), Some(text));
    assert_eq!(w.read("user/jj.cl").as_deref(), Some(CHILD));
}

// spec: repl/spec/14-file-watching.md §14.5 — §35 row 6l: a visibility that
// refuses one module, whose caller is an ancestor of the child, reports that
// module alone, by the typed form and by a save.
#[test]
fn only_the_module_at_fault_is_reported() {
    for caller in ["file", "prompt", "third"] {
        for typed in [true, false] {
            let leg = format!("{caller}, typed={typed}");
            let called = match caller {
                "file" => "(defn u [] (other/w))\n",
                _ => "",
            };
            let files = [
                ("user/jj.cl", "(mod kk)\n"),
                ("user/kk.cl", ""),
                ("other.cl", "(defn w [] (user.jj.kk/d))\n"),
                ("third.cl", "(defn t [] (other/w))\n"),
            ];
            let mut w = World::new("", &[]);
            w.restart(|w| {
                for (file, text) in files.iter().filter(|(file, _)| *file != "user/kk.cl") {
                    w.write(file, text);
                }
                std::fs::create_dir(w.file("user/jj")).unwrap();
                w.write("user/jj/kk.cl", "(defn d [] 5)\n");
                w.write("user.cl", &format!("(mod jj)\n{called}(defn k [] 7)\n"));
            });
            let call = if caller == "third" {
                "(third/t)"
            } else {
                "(other/w)"
            };
            assert_eq!(w.turn(call), Ok(5), "{leg}");
            let _ = w.session().poll_watcher();
            let notices = if typed {
                w.entered("(mod- jj)").unwrap();
                w.session().poll_watcher()
            } else {
                w.write("user/jj.cl", "(mod- kk)\n");
                let file = w.file("user/jj.cl");
                let jj = ModuleFullPath::from("user.jj");
                w.session().reload_roots(vec![(jj, file)])
            };
            let shown = notices.join("\n");
            assert_eq!(shown.matches("[errors: ").count(), 1, "{leg}: {shown}");
            assert!(shown.contains("[errors: other.cl]"), "{leg}: {shown}");
            let lock = w.entered("1").unwrap_err();
            assert!(
                lock.contains("other.cl") && !lock.contains("jj.cl") && !lock.contains("user.cl"),
                "{leg}: {lock}"
            );
            if typed {
                w.entered("(mod jj)").unwrap();
            } else {
                w.save("user.jj", "user/jj.cl", "(mod kk)\n");
            }
            assert!(!w.session().is_locked(), "{leg}");
            assert_eq!(w.turn(call), Ok(5), "{leg}");
        }
    }
}

// spec: repl/spec/14-file-watching.md §14.5; spec/08-modules.md §8.2.2 — §35
// row 6n: a typed body that writes a file a failed module asked for has that
// module tried again after the turn's unit and save, so the lock goes and the
// turn's later forms are entered; a body that fails moves the lock to its file.
#[test]
fn a_typed_body_for_a_missing_file_releases_its_askers() {
    for beside in [false, true] {
        let zz = if beside { "(mod zz)\n" } else { "" };
        let user = format!("{zz}(mod jj)\n(defn k [] 7)\n");
        let mut files = vec![("user.cl", user.as_str())];
        files.extend(beside.then_some(("user/zz.cl", "(defn z [] 2)\n")));
        let mut w = started(&files);
        assert!(w.entered("1").is_err(), "{beside}");
        assert_eq!(w.entered("(mod jj (defn c [] 1))"), Ok(0), "{beside}");
        assert!(!w.session().is_locked(), "{beside}");
        assert_eq!(w.turn("(user.jj/c)"), Ok(1), "{beside}");
        assert_eq!(w.turn("(k)"), Ok(7), "{beside}");
        w.restart(|_| {});
        assert_eq!(w.turn("(user.jj/c)"), Ok(1), "{beside}");

        let mut w = started(&files);
        let _ = w.entered("(mod jj (defn c [] (nope)))");
        let lock = w.entered("1").unwrap_err();
        assert!(
            lock.contains("jj.cl") && !lock.contains("user.cl"),
            "{beside}: {lock}"
        );
        assert_eq!(w.entered("(mod jj (defn c [] 1))"), Ok(0), "{beside}");
        assert_eq!(w.turn("(user.jj/c)"), Ok(1), "{beside}");
    }

    // Beside other code the turn is refused whole; alone, the form is a save.
    let mut w = started(&[("user.cl", PLAIN)]);
    assert!(w.entered("(mod jj (defn c [] 1)) (user.jj/c)").is_err());
    assert_eq!(w.read("user/jj.cl"), None);
    assert_eq!(w.entered("(mod jj (defn c [] 1))"), Ok(0));
    assert_eq!(w.entered("(user.jj/c)"), Ok(1));

    // Another module asks, before `user` declares the child.
    let mut w = World::new("(defn k [] 7)\n", &[("other.cl", "(defn w [] 2)\n")]);
    assert_eq!(w.turn("(other/w)"), Ok(2));
    w.save("other", "other.cl", OTHER);
    assert!(w.session().is_locked());
    assert_eq!(w.entered("(mod jj (defn c [] 1))"), Ok(0));
    assert!(!w.session().is_locked());
    assert_eq!(w.turn("(other/w)"), Ok(1));

    // Nobody asks: nothing is reloaded.
    let mut w = World::new("(defn k [] 7)\n", &[]);
    let _ = w.session().poll_watcher();
    w.turn("(mod jj (defn c [] 1))").unwrap();
    assert_eq!(w.session().poll_watcher(), Vec::<String>::new());
}

// spec: spec/08-modules.md §8.2.3; repl/spec/14-file-watching.md §14.2 — §35
// row 6o: the parent's file is two modules' through a link: a typed visibility
// changes both, and a later definition in the other keeps the head.
#[test]
fn both_parents_of_one_file_take_the_visibility() {
    let mut w = World::new("", &[]);
    w.restart(|w| {
        for dir in ["p", "q"] {
            std::fs::create_dir(w.file(dir)).unwrap();
        }
        w.write("p.cl", "(mod ch)\n");
        std::os::unix::fs::symlink("p.cl", w.file("q.cl")).unwrap();
        w.write("p/ch.cl", "(defn c [] 3)\n");
        w.write("q/ch.cl", "(defn c [] 5)\n");
        w.write("op.cl", "(defn w [] (p.ch/c))\n");
        w.write("oq.cl", "(defn w [] (q.ch/c))\n");
        w.write("user.cl", "(defn k [] 7)\n");
    });
    assert_eq!(w.turn("(op/w)"), Ok(3));
    assert_eq!(w.turn("(oq/w)"), Ok(5));
    w.entered("/mod p").unwrap();
    let _ = w.session().poll_watcher();
    w.entered("(mod- ch)").unwrap();
    let shown = w.session().poll_watcher().join("\n");
    assert!(
        shown.contains("[errors: op.cl]") && shown.contains("[errors: oq.cl]"),
        "{shown}"
    );
    assert_eq!(w.read("p.cl").as_deref(), Some("(mod- ch)\n"));
    w.entered("(mod ch)").unwrap();
    assert!(!w.session().is_locked());
    assert_eq!(w.turn("(op/w)"), Ok(3));
    assert_eq!(w.turn("(oq/w)"), Ok(5));
    let _ = w.session().poll_watcher();
    assert_eq!(w.session().poll_watcher(), Vec::<String>::new());

    // A session in which nobody outside them calls the children.
    w.restart(|_| {});
    assert_eq!(w.turn("(p.ch/c)"), Ok(3));
    assert_eq!(w.turn("(q.ch/c)"), Ok(5));
    w.entered("/mod p").unwrap();
    w.entered("(mod- ch)").unwrap();
    w.entered("/mod q").unwrap();
    w.turn("(defn later [] 1)").unwrap();
    let saved = w.read("q.cl").unwrap();
    assert!(
        saved.contains("(mod- ch)") && saved.contains("(defn later [] 1)"),
        "{saved}"
    );
    assert_eq!(saved.matches("ch)").count(), 1, "{saved}");
}

// spec: repl/spec/15-session-persistence.md §15.1 — §35 row 6m: a declaration
// owed to a text that does not parse is not written into it, and stays owed.
#[test]
fn an_owed_declaration_waits_for_a_text_that_parses() {
    let user = ModuleFullPath::from("user");
    let forms = cranelisp_frontend::parse("(mod jj)").unwrap();
    let owed = crate::process_form::mod_declarations(&forms, &user);
    for broken in ["(defn k [] (\n", "(mod aa)\n(defn k [] 7) )", ""] {
        let with = super::lifecycle::with_declarations(broken, &owed, &user);
        let took = broken.is_empty();
        assert_eq!(with.contains("(mod jj)"), took, "{broken:?}: {with}");
        assert!(took || with == broken, "{with}");
    }

    let mut w = World::new(PLAIN, &[("user/jj.cl", CHILD)]);
    w.write("user.cl", "(defn k [] (\n");
    w.save("user", "user.cl", "(defn k [] (\n");
    let held = w.session().held_texts.get_mut(&user).unwrap();
    held.mods = owed;
    w.session().settle_files();
    assert_eq!(w.read("user.cl").as_deref(), Some("(defn k [] (\n"));
    assert!(w.session().held_texts[&user].owes());
}

/// The source hash the manifest holds for `module` once the session ended.
fn stored_key(w: &World, module: &str) -> Option<String> {
    let manifest = read_manifest(&w.root.path().join(".cranelisp-cache")).unwrap();
    manifest.modules.get(module).map(|m| m.source_hash.clone())
}

const USES_LIB: &str = "(import [lib [c]])\n(defn k [] (c))\n";

// spec: repl/spec/00-cli-invocation.md §0.6; `design/int/int.md` §7.6.5 — §35 row 6p
// (RH1): a reload records the hash of the text it compiled, for the module
// saved, its dependents, the entry and `/mod`'s recompile, after an inline body
// is cut from it; so a file put back to an older text answers with that text.
#[test]
fn a_reload_records_the_text_it_compiled() {
    let lib = |value: &str| format!("(defn c [] {value})\n");
    let mut w = World::new(USES_LIB, &[("lib.cl", &lib("3"))]);
    assert_eq!(w.turn("(k)"), Ok(3));
    w.restart(|w| {
        assert_eq!(stored_key(w, "lib"), Some(hash_source(&lib("3"))));
        assert_eq!(stored_key(w, "user"), Some(hash_source(USES_LIB)));
    });
    w.save("lib", "lib.cl", &lib("4"));
    assert_eq!(w.turn("(k)"), Ok(4));
    w.restart(|w| {
        assert_eq!(stored_key(w, "lib"), Some(hash_source(&lib("4"))));
        assert_eq!(stored_key(w, "user"), Some(hash_source(USES_LIB)));
        w.write("lib.cl", &lib("3"));
    });
    assert_eq!(w.turn("(k)"), Ok(3), "the older text again");
    w.restart(|_| {});
    assert_eq!(w.turn("(k)"), Ok(3), "and from its cache");

    // The entry, and a text whose inline body was cut.
    let cut = format!("(mod jj)\n{USES_LIB}");
    let uncut = format!("(mod jj (defn d [] 9))\n{USES_LIB}");
    w.save("user", "user.cl", &uncut);
    assert_eq!(w.turn("(user.jj/d)"), Ok(9));
    w.restart(|w| {
        assert_eq!(w.read("user.cl").as_deref(), Some(cut.as_str()));
        assert_eq!(stored_key(w, "user"), Some(hash_source(&cut)));
    });

    // `/mod` over a file changed since its module was restored.
    w.write("lib.cl", &lib("6"));
    w.entered("/mod lib").unwrap();
    assert_eq!(w.turn("(c)"), Ok(6));
    w.restart(|w| assert_eq!(stored_key(w, "lib"), Some(hash_source(&lib("6")))));

    // A reload that fails leaves the stored entry, hash and object, alone.
    let object = w.file(".cranelisp-cache/lib.o");
    let before = std::fs::read(&object).unwrap();
    w.save("lib", "lib.cl", &lib("(nope)"));
    assert!(w.session().is_locked());
    let _ = w.session().wait_object_complete();
    w.restart_recovered();
    assert!(w.session().is_locked());
    assert_eq!(stored_key(&w, "lib"), Some(hash_source(&lib("6"))));
    assert_eq!(std::fs::read(&object).unwrap(), before);
    w.write("lib.cl", &lib("6"));
    w.restart_recovered();
    assert_eq!(w.turn("(k)"), Ok(6));
}

// spec: spec/08-modules.md §8.2.2 — §35 row 6r (VC9): a parent whose text the
// session does not hold, its file not readable, takes no body: the form is
// refused naming the file and nothing is written, so the body in it is not put
// over the typed one later. *Controls:* a parent read before, and one with no
// file, take it.
#[test]
fn a_parent_never_read_takes_no_body() {
    let mine = ";; mine\n(defn c [] 5)\n";
    for typed in ["(mod jj (defn c [] 4))", "(mod- jj (defn c [] 4))"] {
        for child in [None, Some(mine)] {
            let leg = format!("{typed} over {child:?}");
            let mut w = World::new("", &[]);
            let text = "(mod jj (defn c [] 3))\n";
            w.write("user.cl", text);
            if let Some(child) = child {
                w.write("user/jj.cl", child);
            }
            mode(&w, "user.cl", 0o000);
            assert_eq!(w.read("user.cl"), None, "permissions must bind the user");
            w.restart_recovered();
            let admitted = w.session().process_commands(typed, &mut Vec::new());
            assert!(matches!(admitted, CommandResult::Compile(_)), "{leg}");
            let refusal = answer(w.session(), typed).expect_err(&leg);
            let _ = w.session().take_save_error();
            assert!(
                refusal.contains("user.cl") && refusal.contains("cannot be read"),
                "{leg}: {refusal}"
            );
            assert_eq!(w.read("user/jj.cl").as_deref(), child, "{leg}");
            mode(&w, "user.cl", 0o644);
            assert_eq!(w.read("user.cl").as_deref(), Some(text), "{leg}");
            w.restart_recovered();
            assert_eq!(w.turn("(user.jj/c)"), Ok(3), "{leg}");
        }
    }

    let typed = "(mod jj (defn c [] 4))";
    for control in ["unreadable", "restored", "deleted", "never there"] {
        let mut w = match control {
            "never there" => World::new("", &[]),
            _ => World::new("(mod jj)\n", &[("user/jj.cl", CHILD)]),
        };
        match control {
            "unreadable" => mode(&w, "user.cl", 0o000),
            "restored" => {
                w.restart(|_| {});
                mode(&w, "user.cl", 0o000);
            }
            "deleted" => std::fs::remove_file(w.file("user.cl")).unwrap(),
            _ => {}
        }
        assert_eq!(w.entered(typed), Ok(0), "{control}");
        assert_eq!(w.turn("(user.jj/c)"), Ok(4), "{control}");
        let saved = w.read("user.cl").expect(control);
        assert_eq!(saved.trim(), "(mod jj)", "{control}");
        w.restart(|_| {});
        assert_eq!(w.turn("(user.jj/c)"), Ok(4), "{control}");
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — §35 row 6s (VC10): a module
// refused for its ancestor's failure keeps the declarations of the text it was
// rebuilt from, so its child, saved with it or after it, is not reported and
// nothing is locked.
#[test]
fn a_module_refused_for_its_ancestor_keeps_its_declarations() {
    let lib = "(mod kid)\n(defn l [] (p.q/f))\n";
    let kid = "(defn c [] 4)\n";
    let sound = "(mod q)\n";
    let broken = "(mod q)\n(defn b [] (nope))\n";
    for (together, p) in [(true, broken), (false, broken), (true, sound)] {
        let leg = format!("together={together}, p.cl {p:?}");
        let mut w = World::new("(defn k [] 5)\n", &[]);
        for folder in ["lib", "p"] {
            std::fs::create_dir(w.file(folder)).unwrap();
        }
        w.write("lib.cl", "(mod kid)\n(defn l [] 1)\n");
        w.write("lib/kid.cl", "(defn c [] 3)\n");
        w.write("p.cl", p);
        w.write("p/q.cl", "(defn f [] 9)\n");
        w.write("o.cl", "(defn o [] 6)\n");
        // Called in `o`, so `user` does not reach `lib`.
        w.entered("/mod o").unwrap();
        assert_eq!(w.turn("(lib/l)"), Ok(1), "{leg}");
        assert_eq!(w.turn("(lib.kid/c)"), Ok(3), "{leg}");
        w.entered("/mod user").unwrap();

        let root =
            |w: &World, module: &str, file: &str| (ModuleFullPath::from(module), w.file(file));
        w.write("lib.cl", lib);
        w.write("lib/kid.cl", kid);
        let saved = [root(&w, "lib", "lib.cl"), root(&w, "lib.kid", "lib/kid.cl")];
        let shown = if together {
            w.session().reload_roots(saved.to_vec())
        } else {
            let mut shown = w.session().reload_roots(saved[..1].to_vec());
            shown.extend(w.session().reload_roots(saved[1..].to_vec()));
            shown
        };
        let shown = shown.join("\n");
        assert!(!shown.contains("does not declare"), "{leg}: {shown}");
        if p == broken {
            assert_eq!(shown.matches("[errors: ").count(), 1, "{leg}: {shown}");
            assert!(shown.contains("[errors: lib.cl]"), "{leg}: {shown}");
            assert!(shown.contains("p.cl"), "{leg}: {shown}");
        }
        assert!(!w.session().is_locked(), "{leg}");
        assert_eq!(w.entered("(k)"), Ok(5), "{leg}");
        w.save("p", "p.cl", sound);
        w.entered("/mod o").unwrap();
        assert_eq!(w.turn("(lib/l)"), Ok(9), "{leg}");
        assert_eq!(w.turn("(lib.kid/c)"), Ok(4), "{leg}");
    }
}

// spec: repl/spec/00-cli-invocation.md §0.6; repl/spec/14-file-watching.md
// §14.7; `design/int/int.md` §7.6.5 — §35 row 6q (RH2): a session ended by a
// signal, after an editor's save or a definition typed in the module, leaves
// no object to be loaded for a text it was not made from.
#[test]
fn a_killed_session_leaves_no_entry_beside_a_later_object() {
    let lib = |value: i64| format!("(defn c [] {value})\n");
    for typed in [false, true] {
        for put_back in [true, false] {
            let leg = format!("typed={typed}, put back={put_back}");
            let mut w = World::new(USES_LIB, &[("lib.cl", &lib(3))]);
            assert_eq!(w.turn("(k)"), Ok(3), "{leg}");
            w.restart(|_| {});
            if typed {
                w.entered("/mod lib").unwrap();
                w.turn(lib(4).trim()).unwrap();
                w.entered("/mod user").unwrap();
            } else {
                w.save("lib", "lib.cl", &lib(4));
            }
            assert_eq!(w.turn("(k)"), Ok(4), "{leg}");
            // What a kill leaves: the disk once the objects are written, with
            // no end of the session.
            w.session().shared.scheduler.wait_object_complete().unwrap();
            let left = tempfile::tempdir().unwrap();
            let copied = std::process::Command::new("cp")
                .arg("-a")
                .arg(w.root.path().join("."))
                .arg(left.path())
                .status();
            assert!(copied.unwrap().success());
            if put_back {
                std::fs::write(left.path().join("lib.cl"), lib(3)).unwrap();
            }
            let now = if put_back { 3 } else { 4 };
            for cache in [Cache::On, Cache::On, Cache::Off] {
                let mut s = prompt(left.path(), cache);
                assert_eq!(answer(&mut s, "(k)"), Ok(now), "{leg}, {cache:?}");
                close(s);
            }
        }
    }
}
