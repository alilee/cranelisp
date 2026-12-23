use super::helpers::e2e::{CrOutput, Cranelisp, Stage};
use super::s130_name_evidence as e;
use std::time::Duration;

fn restarts(
    mut out: CrOutput,
    query: &str,
    value: Option<i32>,
    failed_file: Option<&str>,
) -> CrOutput {
    let parent = out.read_tmp("user.cl");
    for cold in [false, true] {
        let mut cr = out.run_again();
        if cold {
            cr = cr.cli_flag("--no-cache");
        }
        out = cr.stdin(&format!("{query}\n818181\n/quit\n")).output();
        if let Some(n) = value {
            assert!(
                e::value(&out.stdout, n)
                    && e::value(&out.stdout, 818181)
                    && e::clean(&e::text(&out)),
                "restart cold={cold}: {}",
                e::text(&out)
            );
        } else {
            assert!(
                !e::value(&out.stdout, 818181),
                "restart must stay locked cold={cold}: {}",
                e::text(&out)
            );
            assert!(
                e::text(&out).contains(failed_file.unwrap().rsplit('/').next().unwrap()),
                "restart must name failed file: {}",
                e::text(&out)
            );
        }
        assert_eq!(
            out.read_tmp("user.cl"),
            parent,
            "restart must preserve parent bytes cold={cold}"
        );
    }
    out
}

// Compare observable results, never reload notices. A bodyless failing load is
// the explicit MD1 exception in design §35, so new-failure cases test it apart.
fn twin(
    setup: fn() -> Cranelisp,
    body: &str,
    query: &str,
    value: Option<i32>,
    failed_file: Option<&str>,
    files: &[(&str, &str)],
) -> (CrOutput, CrOutput) {
    twin_head("mod", setup, body, query, value, failed_file, files)
}

fn twin_head(
    head: &str,
    setup: fn() -> Cranelisp,
    body: &str,
    query: &str,
    value: Option<i32>,
    failed_file: Option<&str>,
    files: &[(&str, &str)],
) -> (CrOutput, CrOutput) {
    let mut results = Vec::new();
    for typed in [true, false] {
        let form = format!("({head} jj {body})");
        let declaration = format!("({head} jj)");
        let mut stages = vec![Stage::Line("818181")];
        if typed {
            stages.push(Stage::Line(&form));
        } else {
            stages.extend([
                Stage::Write("user/jj.cl", body.as_bytes()),
                Stage::Wait(Duration::from_millis(300)),
                Stage::Line(&declaration),
            ]);
        }
        stages.extend([
            Stage::Line(query),
            Stage::Line("919191"),
            Stage::Line("/quit"),
        ]);
        let out = setup().staged_output(&stages);
        let t = e::text(&out);
        assert!(e::value(&out.stdout, 818181), "setup typed={typed}: {t}");
        if let Some(n) = value {
            assert!(
                e::value(&out.stdout, n) && e::value(&out.stdout, 919191),
                "answer and unlock typed={typed}: {t}"
            );
        } else {
            assert!(
                !e::value(&out.stdout, 919191)
                    && t.contains(failed_file.unwrap().rsplit('/').next().unwrap()),
                "failed and locked typed={typed}: {t}"
            );
        }
        for (path, expected) in files {
            assert_eq!(out.read_tmp(path), *expected, "typed={typed} {path}: {t}");
        }
        results.push(out);
    }
    let hand = results.pop().unwrap();
    let typed = results.pop().unwrap();
    assert_eq!(
        typed.read_tmp("user.cl"),
        hand.read_tmp("user.cl"),
        "parent bytes must agree"
    );
    for (path, _) in files {
        assert_eq!(typed.read_tmp(path), hand.read_tmp(path), "twin {path}");
    }
    let typed = restarts(typed, query, value, failed_file);
    let hand = restarts(hand, query, value, failed_file);
    for (path, expected) in files {
        assert_eq!(typed.read_tmp(path), *expected, "typed restart {path}");
        assert_eq!(hand.read_tmp(path), *expected, "hand restart {path}");
    }
    (typed, hand)
}

fn loaded() -> Cranelisp {
    e::bare()
        .user("(mod jj)\n")
        .file("user/jj.cl", "(defn c [] 3)")
}

fn new_failure(form: &str, files: &[(&str, &str)], bad_path: &str, query: &str) {
    let fixed = "(defn c [] 4)";
    let out = e::bare().staged_output(&[
        Stage::Line(form),
        Stage::Line("818181"),
        Stage::Line("(defn forbidden [] 7)"),
        Stage::Line("/sh cp user.cl failed-parent.cl"),
        Stage::Line(&format!("/sh cp {bad_path} failed-child.cl")),
        Stage::Write(bad_path, fixed.as_bytes()),
        Stage::Wait(Duration::from_millis(300)),
        Stage::Line(""),
        Stage::Line(query),
        Stage::Line("919191"),
        Stage::Line("/quit"),
    ]);
    let mut ev = e::Evidence::default();
    ev.leg(
        "P5 failing body locks and names child",
        !e::value(&out.stdout, 818181)
            && e::text(&out).contains(bad_path.rsplit('/').next().unwrap()),
        &out,
    );
    let parent = out.read_tmp("failed-parent.cl");
    ev.leg(
        "P5 failed child body on disk",
        out.read_tmp("failed-child.cl")
            == files.iter().find(|(path, _)| *path == bad_path).unwrap().1,
        &out,
    );
    ev.leg(
        "P5 declaration kept, code turn refused",
        parent.contains("(mod jj)") && !parent.contains("forbidden"),
        &out,
    );
    ev.leg(
        "P5 live save releases lock",
        e::value(&out.stdout, 4) && e::value(&out.stdout, 919191),
        &out,
    );
    for (path, text) in files {
        if *path != bad_path {
            ev.leg(path, out.read_tmp(path) == *text, &out);
        }
    }
    let mut out = restarts(out, query, Some(4), None);
    // Each failed-start leg receives the same original files; a startup must not
    // erase a declaration merely because its child cannot compile.
    for cold in [false, true] {
        let mut cr = out.run_again().file("user.cl", &parent);
        for (path, text) in files {
            cr = cr.file(path, text);
        }
        if cold {
            cr = cr.cli_flag("--no-cache");
        }
        out = cr.stdin(&format!("{query}\n818181\n/quit\n")).output();
        ev.leg(
            "P5 failed restart remains locked",
            !e::value(&out.stdout, 818181)
                && e::text(&out).contains(bad_path.rsplit('/').next().unwrap()),
            &out,
        );
        ev.leg(
            "P5 failed restart keeps parent bytes",
            out.read_tmp("user.cl") == parent,
            &out,
        );
        for (path, text) in files {
            ev.leg(path, out.read_tmp(path) == *text, &out);
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — P5: a new failing child keeps its source, locks, and a compiling save releases it.
#[test]
fn s130_part_p5_new_failing_child_keeps_files_lock_and_recover() {
    new_failure(
        "(mod jj (defn c [] missing))",
        &[("user/jj.cl", "(defn c [] missing)")],
        "user/jj.cl",
        "(user.jj/c)",
    );
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — P5: two inner children, the second failing, retain all extracted source and declarations.
#[test]
fn s130_part_p5_second_inner_child_fails() {
    new_failure(
        "(mod jj (mod aa (defn c [] 4)) (mod bb (defn c [] missing)))",
        &[
            ("user/jj.cl", "(mod aa) (mod bb)"),
            ("user/jj/aa.cl", "(defn c [] 4)"),
            ("user/jj/bb.cl", "(defn c [] missing)"),
        ],
        "user/jj/bb.cl",
        "(user.jj.bb/c)",
    );
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — P5: three levels retain source and declarations when the innermost fails.
#[test]
fn s130_part_p5_third_level_child_fails() {
    new_failure(
        "(mod jj (mod aa (mod bb (defn c [] missing))))",
        &[
            ("user/jj.cl", "(mod aa)"),
            ("user/jj/aa.cl", "(mod bb)"),
            ("user/jj/aa/bb.cl", "(defn c [] missing)"),
        ],
        "user/jj/aa/bb.cl",
        "(user.jj.aa.bb/c)",
    );
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.2, §14.5 — P6: replacing a loaded child by a failing body agrees with a save, including restarts and recovery.
#[test]
fn s130_part_p6_loaded_failure_matches_file_save() {
    let (typed, hand) = twin(
        loaded,
        "(defn c [] missing)",
        "(user.jj/c)",
        None,
        Some("user/jj.cl"),
        &[("user/jj.cl", "(defn c [] missing)")],
    );
    for out in [typed, hand] {
        // Restart restoration is separately observed; correction of the original
        // live failure is exercised below, without depending on startup recovery.
        assert_eq!(out.read_tmp("user/jj.cl"), "(defn c [] missing)");
    }
    for typed in [true, false] {
        let mut stages = Vec::new();
        if typed {
            stages.push(Stage::Line("(mod jj (defn c [] missing))"));
        } else {
            stages.extend([
                Stage::Write("user/jj.cl", b"(defn c [] missing)"),
                Stage::Wait(Duration::from_millis(300)),
                Stage::Line(""),
            ]);
        }
        stages.extend([
            Stage::Line("818181"),
            Stage::Write("user/jj.cl", b"(defn c [] 4)"),
            Stage::Wait(Duration::from_millis(300)),
            Stage::Line(""),
            Stage::Line("(user.jj/c)"),
            Stage::Line("919191"),
            Stage::Line("/quit"),
        ]);
        let out = loaded().staged_output(&stages);
        assert!(
            !e::value(&out.stdout, 818181)
                && e::value(&out.stdout, 4)
                && e::value(&out.stdout, 919191),
            "{}",
            e::text(&out)
        );
        restarts(out, "(user.jj/c)", Some(4), None);
    }
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.2 — P7: retyped or removed exports recompile parent and third-module callers; compatible callers answer.
#[test]
fn s130_part_p7_changed_type_and_removed_callee_rebuild_callers() {
    for (third, generic, removed) in [
        (false, false, false),
        (true, false, false),
        (false, true, false),
        (true, true, false),
        (false, false, true),
        (true, false, true),
    ] {
        let mut parent_bytes = None;
        for typed in [true, false] {
            let mut cr = loaded();
            let caller = if generic {
                "(defn u [] (user.jj/c))"
            } else {
                "(defn u [] (primitives/add-i64 (user.jj/c) 1))"
            };
            let query = if third { "(k)" } else { "(u)" };
            if third {
                cr = cr
                    .file("q.cl", caller)
                    .user("(mod jj)\n(import [q []])\n(defn k [] (q/u))\n");
            } else {
                cr = cr.user(&format!("(mod jj)\n{caller}\n"));
            }
            let body = if removed {
                "(defn d [] 9)"
            } else {
                "(defn c [] \"new\")"
            };
            let form = format!("(mod jj {body})");
            let mut stages = vec![Stage::Line(query)];
            if typed {
                stages.push(Stage::Line(&form));
            } else {
                stages.extend([
                    Stage::Write("user/jj.cl", body.as_bytes()),
                    Stage::Wait(Duration::from_millis(300)),
                    Stage::Line("(mod jj)"),
                ]);
            }
            stages.extend([
                Stage::Line(query),
                Stage::Line("818181"),
                Stage::Line("/quit"),
            ]);
            let mut out = cr.staged_output(&stages);
            assert!(
                e::value(&out.stdout, if generic { 3 } else { 4 }),
                "P7 caller setup: {}",
                e::text(&out)
            );
            assert_eq!(out.read_tmp("user/jj.cl"), body);
            if let Some(ref expected) = parent_bytes {
                assert_eq!(&out.read_tmp("user.cl"), expected, "P7 parent twin");
            } else {
                parent_bytes = Some(out.read_tmp("user.cl"));
            }
            if third {
                assert_eq!(out.read_tmp("q.cl"), caller);
            }
            if generic {
                assert!(
                    out.stdout.contains(":primitives/String \"new\"")
                        && e::value(&out.stdout, 818181),
                    "third={third} typed={typed}: {}",
                    e::text(&out)
                );
                for cold in [false, true] {
                    let mut cr = out.run_again();
                    if cold {
                        cr = cr.cli_flag("--no-cache");
                    }
                    let next = cr.stdin(&format!("{query}\n/quit\n")).output();
                    assert!(
                        next.stdout.contains(":primitives/String \"new\"")
                            && e::clean(&e::text(&next)),
                        "{}",
                        e::text(&next)
                    );
                    out = next;
                }
            } else {
                assert!(
                    !e::value(&out.stdout, 818181),
                    "caller must fail: {}",
                    e::text(&out)
                );
                restarts(
                    out,
                    query,
                    None,
                    Some(if third { "q.cl" } else { "user.cl" }),
                );
            }
        }
    }
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.4 — P8: a preceding definition survives a replacement and a refused unwritable child.
// defect: class=wrong-reject locus=src/inline_mod.rs found=S130 owner=/dev
#[cfg(unix)]
#[test]
fn s130_part_p8_prior_form_survives_replacement_and_write_refusal() {
    use std::os::unix::fs::PermissionsExt;
    let mut ev = e::Evidence::default();
    for blocked in [false, true] {
        let mut parent_bytes = None;
        for typed in [true, false] {
            let cr = loaded().user("(mod jj)\n(defn u [] (user.jj/c))\n");
            let root = cr.tmpdir_path();
            if blocked {
                std::fs::set_permissions(
                    root.join("user/jj.cl"),
                    std::fs::Permissions::from_mode(0o444),
                )
                .unwrap();
            }
            let mut stages = Vec::new();
            if typed {
                stages.push(Stage::Line("(defn a [] 1) (mod jj (defn c [] 4))"));
            } else {
                if blocked {
                    stages.push(Stage::Observe(|root| {
                        let error = std::fs::write(root.join("user/jj.cl"), "(defn c [] 4)")
                            .expect_err("the handwritten save must be refused too");
                        assert_eq!(error.kind(), std::io::ErrorKind::PermissionDenied);
                        Ok(())
                    }));
                } else {
                    stages.push(Stage::Write("user/jj.cl", b"(defn c [] 4)"));
                    stages.push(Stage::Wait(Duration::from_millis(300)));
                }
                stages.push(Stage::Line("(defn a [] 1) (mod jj)"));
            }
            stages.extend([
                Stage::Line("(a)"),
                Stage::Line("(user.jj/c)"),
                Stage::Line("818181"),
                Stage::Line("/quit"),
            ]);
            let mut out = cr.staged_output(&stages);
            std::fs::set_permissions(
                root.join("user/jj.cl"),
                std::fs::Permissions::from_mode(0o644),
            )
            .unwrap();
            ev.leg(
                &format!("P8 blocked={blocked} typed={typed} a and unlocked"),
                e::value(&out.stdout, 1) && e::value(&out.stdout, 818181),
                &out,
            );
            ev.leg(
                "P8 a saved",
                out.read_tmp("user.cl").contains("(defn a [] 1)"),
                &out,
            );
            if let Some(ref expected) = parent_bytes {
                ev.leg(
                    "P8 parent twin bytes",
                    &out.read_tmp("user.cl") == expected,
                    &out,
                );
            } else {
                parent_bytes = Some(out.read_tmp("user.cl"));
            }
            ev.leg(
                "P8 child bytes",
                out.read_tmp("user/jj.cl")
                    == if blocked {
                        "(defn c [] 3)"
                    } else {
                        "(defn c [] 4)"
                    },
                &out,
            );
            if blocked && typed {
                ev.leg(
                    "P8 write error",
                    e::text(&out).contains("Permission denied"),
                    &out,
                );
            }
            for cold in [false, true] {
                let mut cr = out.run_again();
                if cold {
                    cr = cr.cli_flag("--no-cache");
                }
                let next = cr.stdin("(a)\n818181\n/quit\n").output();
                ev.leg(
                    "P8 restart keeps a",
                    e::value(&next.stdout, 1) && e::value(&next.stdout, 818181),
                    &next,
                );
                out = next;
            }
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — P9 / point A: typed bodies supersede unseen disk edits and mend failed modules; mixed locked turns are refused whole.
#[test]
fn s130_part_p9_unseen_save_and_typed_locked_correction() {
    let mut parent_bytes = None;
    for typed in [true, false] {
        let mut stages = vec![
            Stage::Line("(user.jj/c)"),
            Stage::Write("user/jj.cl", b"(defn c [] 8)"),
        ];
        if typed {
            stages.push(Stage::Line("(mod jj (defn c [] 4))"));
        } else {
            stages.extend([
                Stage::Write("user/jj.cl", b"(defn c [] 4)"),
                Stage::Wait(Duration::from_millis(300)),
                Stage::Line("(mod jj)"),
            ]);
        }
        stages.extend([
            Stage::Line("(user.jj/c)"),
            Stage::Line("818181"),
            Stage::Line("/quit"),
        ]);
        let out = loaded().staged_output(&stages);
        assert!(
            e::value(&out.stdout, 4) && e::value(&out.stdout, 818181),
            "{}",
            e::text(&out)
        );
        assert_eq!(out.read_tmp("user/jj.cl"), "(defn c [] 4)");
        if let Some(ref expected) = parent_bytes {
            assert_eq!(&out.read_tmp("user.cl"), expected);
        } else {
            parent_bytes = Some(out.read_tmp("user.cl"));
        }
        restarts(out, "(user.jj/c)", Some(4), None);
    }
    for loaded_child in [false, true] {
        for external in [false, true] {
            if external && !loaded_child {
                continue;
            }
            let cr = if loaded_child {
                loaded().user("(mod jj)\n(defn u [] (user.jj/c))\n")
            } else {
                e::bare()
            };
            let mut stages = Vec::new();
            if external {
                stages.extend([
                    Stage::Write("user/jj.cl", b"(defn c [] missing)"),
                    Stage::Wait(Duration::from_millis(300)),
                    Stage::Line(""),
                ]);
            } else {
                stages.push(Stage::Line("(mod jj (defn c [] missing))"));
            }
            stages.extend([
                Stage::Line("(mod jj (defn c [] 8)) (defn forbidden [] 9)"),
                Stage::Observe(|root| {
                    assert_eq!(
                        std::fs::read_to_string(root.join("user/jj.cl")).unwrap(),
                        "(defn c [] missing)"
                    );
                    assert!(
                        !std::fs::read_to_string(root.join("user.cl"))
                            .unwrap()
                            .contains("forbidden")
                    );
                    Ok(())
                }),
                Stage::Line("(mod jj (defn c [] 4)) (mod kk (defn k [] 5))"),
                Stage::Line("(user.jj/c)"),
                Stage::Line("(user.kk/k)"),
                Stage::Line("818181"),
                Stage::Line("/quit"),
            ]);
            let out = cr.staged_output(&stages);
            assert!(
                e::value(&out.stdout, 4) && e::value(&out.stdout, 818181),
                "{}",
                e::text(&out)
            );
            assert_eq!(out.read_tmp("user/jj.cl"), "(defn c [] 4)");
            assert!(e::value(&out.stdout, 5));
            restarts(
                out,
                if loaded_child { "(u)" } else { "(user.jj/c)" },
                Some(4),
                None,
            );
        }
    }
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.2 — P10: replacement retires an omitted child declaration and leaves its file untouched.
#[test]
fn s130_part_p10_omitted_inner_child_keeps_its_file() {
    fn setup() -> Cranelisp {
        e::bare()
            .user("(mod jj)\n")
            .file("user/jj.cl", "(mod ii)\n(defn c [] 3)")
            .file("user/jj/ii.cl", ";; keep inner\n(defn z [] 8)\n")
    }
    for typed in [true, false] {
        let mut stages = vec![Stage::Line("(user.jj.ii/z)")];
        if typed {
            stages.push(Stage::Line("(mod jj (defn c [] 4))"));
        } else {
            stages.extend([
                Stage::Write("user/jj.cl", b"(defn c [] 4)"),
                Stage::Wait(Duration::from_millis(300)),
                Stage::Line("(mod jj)"),
            ]);
        }
        stages.extend([
            Stage::Line("(user.jj/c)"),
            Stage::Line("(user.jj.ii/z)"),
            Stage::Line("818181"),
            Stage::Line("/quit"),
        ]);
        let out = setup().staged_output(&stages);
        assert_eq!(
            out.stdout.lines().filter(|line| e::value(line, 8)).count(),
            1,
            "P10 only setup can reach omitted child: {}",
            e::text(&out)
        );
        assert!(
            e::value(&out.stdout, 4)
                && e::value(&out.stdout, 818181)
                && e::text(&out).contains("not a module"),
            "{}",
            e::text(&out)
        );
        assert_eq!(
            out.read_tmp("user/jj/ii.cl"),
            ";; keep inner\n(defn z [] 8)\n"
        );
    }
    let (typed, hand) = twin(
        setup,
        "(defn c [] 4)",
        "(user.jj/c)",
        Some(4),
        None,
        &[
            ("user/jj.cl", "(defn c [] 4)"),
            ("user/jj/ii.cl", ";; keep inner\n(defn z [] 8)\n"),
        ],
    );
    for mut out in [typed, hand] {
        for cold in [false, true] {
            let mut cr = out.run_again();
            if cold {
                cr = cr.cli_flag("--no-cache");
            }
            let next = cr.stdin("(user.jj.ii/z)\n/quit\n").output();
            assert!(
                !e::value(&next.stdout, 8) && e::text(&next).contains("ii"),
                "omitted child is not declared: {}",
                e::text(&next)
            );
            out = next;
        }
    }
}

const P14_DUPLICATE: &str = "(mod jj (defn c [] 4)) (mod jj (defn c [] 5))";

// spec: spec/08-modules.md §8.2.2; Q-0087 rule 5 — P14: duplicate bodies refuse before changing any file, typed or read.
#[test]
fn s130_part_p14_duplicate_bodies_change_no_files() {
    for typed in [true, false] {
        let cr = loaded();
        let out = if typed {
            cr.stdin(&format!("{P14_DUPLICATE}\n(user.jj/c)\n818181\n/quit\n"))
                .output()
        } else {
            cr.file("p.cl", P14_DUPLICATE)
                .file("p/jj.cl", ";; keep\n(defn c [] 3)")
                .run("p.cl")
                .output()
        };
        assert!(e::text(&out).contains("duplicate"), "{}", e::text(&out));
        assert_eq!(out.read_tmp("user.cl"), "(mod jj)\n");
        assert_eq!(out.read_tmp("user/jj.cl"), "(defn c [] 3)");
        if typed {
            assert!(e::value(&out.stdout, 3) && e::value(&out.stdout, 818181));
        } else {
            assert_eq!(out.read_tmp("p.cl"), P14_DUPLICATE);
            assert_eq!(out.read_tmp("p/jj.cl"), ";; keep\n(defn c [] 3)");
        }
        restarts(out, "(user.jj/c)", Some(3), None);
    }
}

// spec: spec/08-modules.md §8.2.2; repl/spec/05-error-presentation.md §5.1 — P14: by `--run` and `--link` the refusal is an ordinary error at the second declaration.
// defect: class=wrong-diagnostic locus=src/inline_mod.rs::Duplicate::error found=S130 owner=/dev
// QA: tests/plan/s130-evidence-delta.md §13.219 item 4 (DU1).
#[test]
fn s130_part_p14_duplicate_bodies_in_a_file_are_located() {
    let twice = "(mod jj (defn c [] 3))\n(mod jj (defn c [] 4))\n";
    let mut ev = e::Evidence::default();
    for (label, entry, holder, mode) in [
        ("entry", twice, "user.cl", "run"),
        ("entry", twice, "user.cl", "link"),
        (
            "imported file",
            "(import [lib [*]])\n(defn main [] (primitives/pure 0))\n",
            "lib.cl",
            "run",
        ),
        (
            "child file",
            "(mod jj)\n(defn main [] (primitives/pure 0))\n",
            "user/jj.cl",
            "run",
        ),
    ] {
        let cr = e::bare().file("user.cl", entry).file(holder, twice);
        let out = if mode == "run" {
            cr.run("user.cl").output()
        } else {
            cr.link("user.cl").output()
        };
        ev.leg(
            &format!("P14 {label} {mode}: refused at the second body"),
            out.status.code() == Some(1)
                && out.stderr.contains(&format!("{holder}:2:1: error:"))
                && out.stderr.contains("duplicate")
                && out.read_tmp(holder) == twice,
            &out,
        );
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2, §8.2.3 — P3: private typed modules keep their declaration's head after success, failure and repair.
#[test]
fn s130_part_p3_private_head_survives_failure_and_repair() {
    for failing in [false, true] {
        let body = if failing {
            "(defn c [] missing)"
        } else {
            "(defn c [] 4)"
        };
        let form = format!("(mod- jj {body})");
        let mut stages = vec![
            Stage::Line(&form),
            Stage::Line("/sh cp user.cl failed-parent.cl"),
            Stage::Line("/sh cp user/jj.cl failed-child.cl"),
        ];
        if failing {
            stages.extend([
                Stage::Line("818181"),
                Stage::Write("user/jj.cl", b"(defn c [] 4)"),
                Stage::Wait(Duration::from_millis(300)),
                Stage::Line(""),
            ]);
        }
        stages.extend([
            Stage::Line("(user.jj/c)"),
            Stage::Line("919191"),
            Stage::Line("/quit"),
        ]);
        let out = e::bare().staged_output(&stages);
        assert!(out.read_tmp("failed-parent.cl").contains("(mod- jj)"));
        assert_eq!(out.read_tmp("failed-child.cl"), body);
        assert!(
            e::value(&out.stdout, 4) && e::value(&out.stdout, 919191),
            "{}",
            e::text(&out)
        );
        if failing {
            assert!(!e::value(&out.stdout, 818181));
        }
        let mut out = restarts(out, "(user.jj/c)", Some(4), None);
        for cold in [false, true] {
            let mut cr = out.run_again().file(
                "outsider.cl",
                "(defn main [] (primitives/pure (user.jj/c)))\n",
            );
            if cold {
                cr = cr.cli_flag("--no-cache");
            }
            let next = cr.run("outsider.cl").output();
            assert_eq!(next.status.code(), Some(1));
            assert!(e::text(&next).contains("private"), "{}", e::text(&next));
            assert!(next.read_tmp("user.cl").contains("(mod- jj)"));
            out = next;
        }
    }
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.8 — P-layout: a typed field-layout change asks for restart, whose code uses the new layout.
#[test]
fn s130_part_p_layout_change_requires_restart() {
    let before = "(deftype T [:primitives/Int a :primitives/Int b])";
    let after = "(deftype T [:primitives/Int b :primitives/Int a])";
    let mut parent_bytes = None;
    for typed in [true, false] {
        let cr = e::bare()
            .user("(mod jj)\n(defn read-a [t] (user.jj/T.a t))\n")
            .file("user/jj.cl", before);
        let form = format!("(mod jj {after})");
        let mut stages = vec![Stage::Line("(read-a (user.jj/T 1 2))")];
        if typed {
            stages.push(Stage::Line(&form));
        } else {
            stages.extend([
                Stage::Write("user/jj.cl", after.as_bytes()),
                Stage::Wait(Duration::from_millis(300)),
                Stage::Line("(mod jj)"),
            ]);
        }
        stages.extend([Stage::Line("818181"), Stage::Line("/quit")]);
        let out = cr.staged_output(&stages);
        assert!(
            e::value(&out.stdout, 1)
                && e::text(&out).contains("restart")
                && !e::value(&out.stdout, 818181),
            "{}",
            e::text(&out)
        );
        assert_eq!(out.read_tmp("user/jj.cl"), after);
        if let Some(ref expected) = parent_bytes {
            assert_eq!(&out.read_tmp("user.cl"), expected);
        } else {
            parent_bytes = Some(out.read_tmp("user.cl"));
        }
        restarts(out, "(read-a (user.jj/T 1 2))", Some(2), None);
    }
}

// spec: spec/08-modules.md §8.2.2; design/int/s130-src-defects.md §42 WS12 — P-link: replacing a linked child detaches it and preserves every target's bytes.
// defect: class=partial-record-update locus=src/inline_mod.rs found=S130 owner=/dev
#[cfg(unix)]
#[test]
fn s130_part_p_linked_child_gets_own_file() {
    use std::os::unix::fs::{MetadataExt, symlink};
    let mut ev = e::Evidence::default();
    for shape in ["hard", "soft", "dangling"] {
        let mut parent_bytes = None;
        for typed in [true, false] {
            let cr = e::bare()
                .user(if shape == "dangling" {
                    ""
                } else {
                    "(mod jj)\n"
                })
                .file("target.cl", ";; target\n(defn c [] 3)")
                .file("replacement.cl", "(defn c [] 4)");
            let root = cr.tmpdir_path();
            std::fs::create_dir_all(root.join("user")).unwrap();
            if shape == "hard" {
                std::fs::hard_link(root.join("target.cl"), root.join("user/jj.cl")).unwrap();
            } else {
                symlink(
                    if shape == "dangling" {
                        "../missing.cl"
                    } else {
                        "../target.cl"
                    },
                    root.join("user/jj.cl"),
                )
                .unwrap();
            }
            let mut stages = Vec::new();
            if typed {
                stages.push(Stage::Line("(mod jj (defn c [] 4))"));
            } else {
                stages.extend([
                    Stage::Rename("replacement.cl", "user/jj.cl"),
                    Stage::Wait(Duration::from_millis(300)),
                    Stage::Line("(mod jj)"),
                ]);
            }
            stages.extend([
                Stage::Line("(user.jj/c)"),
                Stage::Line("818181"),
                Stage::Line("/quit"),
            ]);
            let out = cr.staged_output(&stages);
            ev.leg(
                &format!("{shape} typed={typed} value and unlocked"),
                e::value(&out.stdout, 4) && e::value(&out.stdout, 818181),
                &out,
            );
            if let Some(ref expected) = parent_bytes {
                ev.leg(
                    "P-link parent twin bytes",
                    &out.read_tmp("user.cl") == expected,
                    &out,
                );
            } else {
                parent_bytes = Some(out.read_tmp("user.cl"));
            }
            assert_eq!(out.read_tmp("target.cl"), ";; target\n(defn c [] 3)");
            assert_eq!(out.read_tmp("user/jj.cl"), "(defn c [] 4)");
            assert!(
                !std::fs::symlink_metadata(root.join("user/jj.cl"))
                    .unwrap()
                    .file_type()
                    .is_symlink()
            );
            assert_ne!(
                std::fs::metadata(root.join("target.cl")).unwrap().ino(),
                std::fs::metadata(root.join("user/jj.cl")).unwrap().ino()
            );
            assert!(!root.join("missing.cl").exists());
            restarts(out, "(user.jj/c)", Some(4), None);
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2; design/int/s130-src-defects.md §42 WS12 — P-link a–d: links to parent, siblings, shared and outside targets are detached before publishing child bodies.
#[cfg(unix)]
#[test]
fn s130_part_p_link_file_aliases_keep_targets() {
    use std::os::unix::fs::{MetadataExt, symlink};
    let mut ev = e::Evidence::default();
    for shape in [
        "parent",
        "sibling-body",
        "sibling-file",
        "shared",
        "outside",
        "hard-parent",
        "refused",
    ] {
        let outside = tempfile::tempdir().unwrap();
        let external = outside.path().join("outside.cl");
        std::fs::write(&external, ";; outside\n(defn c [] 3)").unwrap();
        let cr = e::bare()
            .user("(defn keep [] 7)\n")
            .file("user/bb.cl", ";; sibling\n(defn c [] 3)")
            .file("target.cl", ";; target\n(defn c [] 3)");
        let root = cr.tmpdir_path();
        let aa = root.join("user/aa.cl");
        let target = match shape {
            "parent" | "hard-parent" => root.join("user.cl"),
            "sibling-body" | "sibling-file" => root.join("user/bb.cl"),
            "outside" => external.clone(),
            _ => root.join("target.cl"),
        };
        if shape == "hard-parent" {
            std::fs::hard_link(&target, &aa).unwrap();
        } else {
            symlink(&target, &aa).unwrap();
        }
        if shape == "shared" {
            symlink(&target, root.join("user/bb.cl.link")).unwrap();
            std::fs::rename(root.join("user/bb.cl.link"), root.join("user/bb.cl")).unwrap();
        }
        let form = match shape {
            "sibling-body" | "shared" => "(mod aa (defn c [] 4)) (mod bb (defn c [] 5))",
            "refused" => "(begin (mod aa (defn c [] 4)) (mod aa (defn c [] 5)))",
            _ => "(mod aa (defn c [] 4))",
        };
        let out = cr
            .stdin(&format!("{form}\n(user.aa/c)\n(keep)\n818181\n/quit\n"))
            .output();
        ev.leg(
            shape,
            e::value(&out.stdout, 7)
                && e::value(&out.stdout, 818181)
                && (shape == "refused" || e::value(&out.stdout, 4)),
            &out,
        );
        if shape == "refused" {
            ev.leg(
                "P-link refused keeps link",
                std::fs::symlink_metadata(&aa)
                    .unwrap()
                    .file_type()
                    .is_symlink()
                    && out.read_tmp("target.cl") == ";; target\n(defn c [] 3)",
                &out,
            );
        } else {
            ev.leg(
                "P-link child own bytes",
                out.read_tmp("user/aa.cl") == "(defn c [] 4)"
                    && !std::fs::symlink_metadata(&aa)
                        .unwrap()
                        .file_type()
                        .is_symlink(),
                &out,
            );
            ev.leg(
                "P-link distinct inode",
                std::fs::metadata(&aa).unwrap().ino() != std::fs::metadata(&target).unwrap().ino(),
                &out,
            );
        }
        match shape {
            "parent" | "hard-parent" => ev.leg(
                "P-link parent preserved around declaration",
                out.read_tmp("user.cl").contains("(defn keep [] 7)")
                    && out.read_tmp("user.cl").contains("(mod aa)"),
                &out,
            ),
            "sibling-body" => ev.leg(
                "P-link sibling gets own body",
                out.read_tmp("user/bb.cl") == "(defn c [] 5)",
                &out,
            ),
            "sibling-file" => ev.leg(
                "P-link sibling unchanged",
                out.read_tmp("user/bb.cl") == ";; sibling\n(defn c [] 3)",
                &out,
            ),
            "outside" => ev.leg(
                "P-link outside unchanged",
                std::fs::read_to_string(&external).unwrap() == ";; outside\n(defn c [] 3)",
                &out,
            ),
            _ => ev.leg(
                "P-link shared target unchanged",
                out.read_tmp("target.cl") == ";; target\n(defn c [] 3)",
                &out,
            ),
        }
        restarts(
            out,
            if shape == "refused" {
                "(keep)"
            } else {
                "(user.aa/c)"
            },
            Some(if shape == "refused" { 7 } else { 4 }),
            None,
        );
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2; design/int/s130-src-defects.md §42 WS12 — P-link e–i: aliased folders and a linked parent cannot overwrite a different module's source.
#[cfg(unix)]
#[test]
fn s130_part_p_link_folder_collisions_keep_every_file() {
    use std::os::unix::fs::symlink;
    let mut ev = e::Evidence::default();
    for shape in [
        "e",
        "e-last-link",
        "f",
        "g",
        "g-equal",
        "h",
        "h-last-link",
        "i",
        "new-child",
        "linked-parent",
        "linked-parent-cut",
        "project-link",
    ] {
        if shape == "g" || shape == "g-equal" {
            folder_shape_g(&mut ev, shape == "g-equal");
            continue;
        }
        let cr = e::bare();
        let root = cr.tmpdir_path();
        let (cr, form, query, accepted) = match shape {
            "e" | "e-last-link" => {
                let cr = cr.user("(defn keep [] 7)\n");
                symlink(".", root.join("user")).unwrap();
                if shape == "e-last-link" {
                    std::fs::write(root.join("backing.cl"), "(defn keep [] 7)\n").unwrap();
                    std::fs::remove_file(root.join("user.cl")).unwrap();
                    symlink("backing.cl", root.join("user.cl")).unwrap();
                }
                (cr, "(mod user (defn c [] 4))", "(keep)", false)
            }
            "f" => {
                let cr = cr
                    .user("(mod aa)\n(defn keep [] 7)\n")
                    .file("user/aa.cl", "");
                symlink("..", root.join("user/aa")).unwrap();
                (cr, "(mod aa (mod user (defn c [] 4)))", "(keep)", false)
            }
            "h" | "h-last-link" => {
                let cr = cr
                    .user("(mod aa)\n(mod bb)\n(defn keep [] 7)\n")
                    .file("user/aa.cl", "")
                    .file("user/bb.cl", "(defn c [] 3)")
                    .file("target.cl", "(defn c [] 3)");
                symlink(".", root.join("user/aa")).unwrap();
                if shape == "h-last-link" {
                    std::fs::remove_file(root.join("user/bb.cl")).unwrap();
                    symlink("../target.cl", root.join("user/bb.cl")).unwrap();
                }
                (cr, "(mod aa (mod bb (defn c [] 4)))", "(keep)", false)
            }
            "i" => {
                let cr = cr.file("user/aa.cl", "(defn keep [] 7)\n");
                symlink("user/aa.cl", root.join("user.cl")).unwrap();
                (cr, "(mod aa (defn c [] 4))", "(keep)", false)
            }
            "new-child" => {
                let cr = cr.user("(defn keep [] 7)\n");
                std::fs::create_dir(root.join("storage")).unwrap();
                symlink("storage", root.join("user")).unwrap();
                (cr, "(mod jj (defn c [] 4))", "(user.jj/c)", true)
            }
            "linked-parent" | "linked-parent-cut" => {
                let cr = cr.file(
                    "backing.cl",
                    if shape == "linked-parent-cut" {
                        "(defn keep [] 7)\n(mod jj (defn c [] 4))\n"
                    } else {
                        "(defn keep [] 7)\n"
                    },
                );
                symlink("backing.cl", root.join("user.cl")).unwrap();
                (
                    cr,
                    if shape == "linked-parent-cut" {
                        "(defn later [] 8)"
                    } else {
                        "(mod jj (defn c [] 4))"
                    },
                    "(user.jj/c)",
                    true,
                )
            }
            _ => {
                let cr = cr.user("(defn keep [] 7)\n");
                symlink(".", root.join("project")).unwrap();
                (
                    cr.cli_flag("project/user.cl"),
                    "(mod jj (defn c [] 4))",
                    "(user.jj/c)",
                    true,
                )
            }
        };
        let watched = [
            "user.cl",
            "user/aa.cl",
            "user/jj.cl",
            "user/bb.cl",
            "target.cl",
            "backing.cl",
        ];
        let before: Vec<_> = watched
            .iter()
            .filter_map(|p| std::fs::read(root.join(p)).ok().map(|b| (*p, b)))
            .collect();
        let out = cr
            .stdin(&format!("{form}\n{query}\n818181\n/quit\n"))
            .output();
        ev.leg(
            &format!("P-link {shape} unlocked"),
            e::value(&out.stdout, 818181),
            &out,
        );
        if accepted {
            ev.leg(
                &format!("P-link {shape} accepted"),
                !e::text(&out).contains("Error:") && e::value(&out.stdout, 4),
                &out,
            );
            if shape == "linked-parent" || shape == "linked-parent-cut" {
                ev.leg(
                    "P-link parent remains link",
                    std::fs::symlink_metadata(root.join("user.cl"))
                        .unwrap()
                        .file_type()
                        .is_symlink(),
                    &out,
                );
            }
        } else {
            ev.leg(
                &format!("P-link {shape} refused"),
                e::text(&out).contains("Error:"),
                &out,
            );
            for (path, bytes) in &before {
                ev.leg(
                    &format!("P-link {shape} {path} unchanged"),
                    std::fs::read(root.join(path)).unwrap() == *bytes,
                    &out,
                );
            }
        }
        restarts(out, query, Some(if accepted { 4 } else { 7 }), None);
    }
    ev.finish();
}

#[cfg(unix)]
fn folder_shape_g(ev: &mut e::Evidence, equal: bool) {
    use std::os::unix::fs::{MetadataExt, symlink};
    fn stamp(root: &std::path::Path) -> String {
        let m = std::fs::metadata(root.join("user/jj.cl")).unwrap();
        format!("{} {:?}", m.ino(), m.modified().unwrap())
    }
    let parent = "(mod aa)\n(mod jj)\n";
    let cr = e::bare()
        .user(parent)
        .file("user/aa.cl", "(mod jj)\n")
        .file("user/jj.cl", "(defn c [] 3)");
    symlink(".", cr.tmpdir_path().join("user/aa")).unwrap();
    let forms = if equal {
        "(mod jj (defn c [] 4)) (mod aa (mod jj (defn c [] 4)))"
    } else {
        "(mod jj (defn c [] 4)) (mod aa (mod jj (defn c [] 5)))"
    };
    let out = cr.staged_output(&[
        Stage::Line(forms),
        Stage::Observe(|root| {
            std::fs::copy(root.join("user/jj.cl"), root.join("first-body.txt")).unwrap();
            std::fs::write(root.join("first-write.stamp"), stamp(root)).unwrap();
            Ok(())
        }),
        Stage::Wait(Duration::from_millis(50)),
        Stage::Line(forms),
        Stage::Observe(|root| {
            let before = std::fs::read_to_string(root.join("first-write.stamp")).unwrap();
            if stamp(root) != before {
                return Err(
                    "shape g: identical re-entry must not write the shared file again".into(),
                );
            }
            Ok(())
        }),
        Stage::Line("(user.jj/c)"),
        Stage::Line("(user.aa.jj/c)"),
        Stage::Line("/quit"),
    ]);
    late_capture(&format!("shape g equal={equal}"), &out);
    ev.leg(
        "g first form writes its body",
        out.read_tmp("first-body.txt") == "(defn c [] 4)",
        &out,
    );
    for turn in [0, 1] {
        let second = e::turn(&out, turn);
        ev.leg(
            "g second form disposition",
            if equal {
                e::clean(second)
            } else {
                second.contains("Error:")
                    && second.contains("user.jj")
                    && second.contains("user.aa.jj")
            },
            &out,
        );
    }
    ev.leg(
        "g first body retained",
        out.read_tmp("user/jj.cl") == "(defn c [] 4)",
        &out,
    );
    ev.leg(
        "g parent has no added blank line",
        out.read_tmp("user.cl") == parent,
        &out,
    );
    ev.leg(
        "g aa extracted text",
        out.read_tmp("user/aa.cl") == if equal { "(mod jj)" } else { "(mod jj)\n" },
        &out,
    );
    for turn in [2, 3] {
        ev.leg(
            "g both modules answer new value",
            e::value(e::turn(&out, turn), 4),
            &out,
        );
    }
    shared_file_restarts(ev, out, 4);
}

#[cfg(unix)]
fn shared_file_restarts(ev: &mut e::Evidence, mut out: CrOutput, n: i32) -> CrOutput {
    let parent = out.read_tmp("user.cl");
    for cold in [false, true] {
        let mut cr = out.run_again();
        if cold {
            cr = cr.cli_flag("--no-cache");
        }
        out = cr.staged_output(&[
            Stage::Line("(user.jj/c)"),
            Stage::Line("(user.aa.jj/c)"),
            Stage::Line("/quit"),
        ]);
        late_capture(&format!("shared file restart cold={cold}"), &out);
        for turn in [0, 1] {
            ev.leg(
                "shared file restart each module answers",
                e::value(e::turn(&out, turn), n),
                &out,
            );
        }
        ev.leg("shared file restart clean", e::clean(&e::text(&out)), &out);
        ev.leg(
            "shared file restart preserves parent",
            out.read_tmp("user.cl") == parent,
            &out,
        );
    }
    out
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — PL2: every module sharing a file sees typed and editor saves, with cached and cold restart parity.
// defect: class=wrong-result locus=src/session_v4 found=S130 owner=/dev
#[cfg(unix)]
#[test]
fn s130_part_p_late_pl2_shared_file_reloads_both_modules() {
    use std::os::unix::fs::symlink;
    let mut ev = e::Evidence::default();
    let parent = "(mod aa)\n(mod jj)\n";
    let cr = e::bare()
        .user(parent)
        .file("user/aa.cl", "(mod jj)\n")
        .file("user/jj.cl", "(defn c [] 3)");
    symlink(".", cr.tmpdir_path().join("user/aa")).unwrap();
    let mut out = cr.staged_output(&[
        Stage::Line("(user.jj/c)"),
        Stage::Line("(user.aa.jj/c)"),
        Stage::Line("(mod jj (defn c [] 4))"),
        Stage::Line("(user.jj/c)"),
        Stage::Line("(user.aa.jj/c)"),
        Stage::Line("(mod jj (defn c [] 4))"),
        Stage::Line("(user.jj/c)"),
        Stage::Line("(user.aa.jj/c)"),
        Stage::Line("/quit"),
    ]);
    late_capture("PL2 typed", &out);
    for turn in [0, 1] {
        ev.leg(
            "PL2 setup both loaded",
            e::value(e::turn(&out, turn), 3),
            &out,
        );
    }
    for turn in [3, 4, 6, 7] {
        ev.leg(
            "PL2 typed both answer",
            e::value(e::turn(&out, turn), 4),
            &out,
        );
    }
    ev.leg("PL2 typed clean", e::clean(&e::text(&out)), &out);
    ev.leg(
        "PL2 typed parent bytes",
        out.read_tmp("user.cl") == parent,
        &out,
    );
    out = shared_file_restarts(&mut ev, out, 4);
    out = out.run_again().staged_output(&[
        Stage::Write("user/jj.cl", b"(defn c [] 6)"),
        Stage::Wait(Duration::from_millis(300)),
        Stage::Line(""),
        Stage::Line("(user.jj/c)"),
        Stage::Line("(user.aa.jj/c)"),
        Stage::Line("/quit"),
    ]);
    late_capture("PL2 editor save", &out);
    for turn in [1, 2] {
        ev.leg(
            "PL2 editor both answer",
            e::value(e::turn(&out, turn), 6),
            &out,
        );
    }
    ev.leg("PL2 editor clean", e::clean(&e::text(&out)), &out);
    out = shared_file_restarts(&mut ev, out, 6);
    out = out.run_again().staged_output(&[
        Stage::Line("/mod user.aa"),
        Stage::Line("(mod jj (defn c [] 7))"),
        Stage::Line("(user.jj/c)"),
        Stage::Line("(user.aa.jj/c)"),
        Stage::Line("/quit"),
    ]);
    late_capture("PL2 typed in aa refused", &out);
    let refusal = e::turn(&out, 1);
    ev.leg(
        "PL2 refusal names both",
        refusal.contains("Error:") && refusal.contains("user.jj") && refusal.contains("user.aa.jj"),
        &out,
    );
    ev.leg(
        "PL2 refusal preserves all source files",
        out.read_tmp("user.cl") == parent
            && out.read_tmp("user/aa.cl") == "(mod jj)\n"
            && out.read_tmp("user/jj.cl") == "(defn c [] 6)",
        &out,
    );
    for turn in [2, 3] {
        ev.leg(
            "PL2 refusal preserves values",
            e::value(e::turn(&out, turn), 6),
            &out,
        );
    }
    shared_file_restarts(&mut ev, out, 6);
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2; Q-0087 rules 1, 4 and 6 — governing twins: typed bodies and hand-written files have identical values, bytes, lock state and cached/uncached restarts.
#[test]
fn s130_part_p_governing_twins_new_loaded_nested_private_and_comments() {
    fn fresh() -> Cranelisp {
        e::bare().user("").file("user/.keep", "")
    }
    fn commented() -> Cranelisp {
        e::bare()
            .user("(mod jj)\n")
            .file("user/jj.cl", ";; remove comment\n(defn c [] 4)")
    }
    fn private() -> Cranelisp {
        e::bare()
            .user("(mod- jj)\n")
            .file("user/jj.cl", "(defn c [] 3)")
    }
    for setup in [fresh as fn() -> Cranelisp, loaded, commented] {
        twin(
            setup,
            "(defn c [] 4)",
            "(user.jj/c)",
            Some(4),
            None,
            &[("user/jj.cl", "(defn c [] 4)")],
        );
    }
    twin(
        loaded,
        "(mod aa (mod bb (defn c [] 4)))",
        "(user.jj.aa.bb/c)",
        Some(4),
        None,
        &[
            ("user/jj.cl", "(mod aa)"),
            ("user/jj/aa.cl", "(mod bb)"),
            ("user/jj/aa/bb.cl", "(defn c [] 4)"),
        ],
    );
    twin_head(
        "mod-",
        private,
        "(defn c [] 4)",
        "(user.jj/c)",
        Some(4),
        None,
        &[("user/jj.cl", "(defn c [] 4)")],
    );
    twin_head(
        "mod-",
        private,
        "(defn c [] missing)",
        "(user.jj/c)",
        None,
        Some("jj.cl"),
        &[("user/jj.cl", "(defn c [] missing)")],
    );
}

fn late_capture(label: &str, out: &CrOutput) {
    eprintln!("CAPTURE {label}\n{}", e::text(out));
}

fn late_restarts(ev: &mut e::Evidence, mut out: CrOutput, query: &str, values: &[i32]) -> CrOutput {
    let parent = out.read_tmp("user.cl");
    for cold in [false, true] {
        let mut cr = out.run_again();
        if cold {
            cr = cr.cli_flag("--no-cache");
        }
        let mut stages: Vec<_> = query.lines().map(Stage::Line).collect();
        stages.extend([Stage::Line("919191"), Stage::Line("/quit")]);
        out = cr.staged_output(&stages);
        late_capture(&format!("restart no-cache={cold}"), &out);
        ev.leg(
            &format!("restart no-cache={cold}: answers and unlocked"),
            values.iter().all(|n| e::value(&out.stdout, *n))
                && e::value(&out.stdout, 919191)
                && e::clean(&e::text(&out)),
            &out,
        );
        ev.leg(
            "restart preserves parent bytes",
            out.read_tmp("user.cl") == parent,
            &out,
        );
    }
    out
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5; repl/spec/15-session-persistence.md §15.4 — PP1: a confirmed definition preceding a failing replacement survives its mend and both restarts, as with a file save.
// defect: class=partial-record-update locus=src/session_v4 found=S130 owner=/dev
#[test]
fn s130_part_p_late_pp1_confirmed_form_survives_failed_child_and_mend() {
    let mut ev = e::Evidence::default();
    let mut parents = Vec::new();
    for typed in [true, false] {
        let mut stages = Vec::new();
        if typed {
            stages.push(Stage::Line("(defn a [] 1) (mod jj (defn c [] (bad)))"));
        } else {
            stages.extend([
                Stage::Line("(defn a [] 1)"),
                Stage::Write("user/jj.cl", b"(defn c [] (bad))"),
                Stage::Wait(Duration::from_millis(300)),
                Stage::Line(""),
            ]);
        }
        stages.extend([
            Stage::Line("818181"),
            Stage::Line("/sh cp user.cl failed-parent.cl"),
            Stage::Line("(mod jj (defn c [] 5))"),
            Stage::Line("(a)"),
            Stage::Line("(u)"),
            Stage::Line("919191"),
            Stage::Line("/quit"),
        ]);
        let out = loaded()
            .user("(mod jj)\n(defn u [] (user.jj/c))\n")
            .staged_output(&stages);
        late_capture(&format!("PP1 typed={typed}"), &out);
        ev.leg("PP1 failure locks", !e::value(&out.stdout, 818181), &out);
        ev.leg("PP1 a confirmed", out.stdout.contains("user/a"), &out);
        ev.leg(
            "PP1 a saved before mend",
            out.read_tmp("failed-parent.cl").contains("(defn a [] 1)"),
            &out,
        );
        ev.leg(
            "PP1 a and u after mend",
            e::value(&out.stdout, 1) && e::value(&out.stdout, 5) && e::value(&out.stdout, 919191),
            &out,
        );
        ev.leg(
            "PP1 a remains saved",
            out.read_tmp("user.cl").contains("(defn a [] 1)"),
            &out,
        );
        parents.push(out.read_tmp("user.cl"));
        if parents.len() == 2 {
            ev.leg("PP1 parent twin bytes", parents[0] == parents[1], &out);
        }
        late_restarts(&mut ev, out, "(a)\n(u)", &[1, 5]);
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — PP2: both child-mend routes recover a failed start; a failure after a good start is the control.
// defect: class=wrong-reject locus=src/session_v4 found=S130 owner=/dev
#[test]
fn s130_part_p_late_pp2_failed_start_mended_by_typed_body_or_save_twenty_starts() {
    let mut ev = e::Evidence::default();
    for depth in 1..=3 {
        for failed_start in [true, false] {
            for typed in [true, false] {
                let starts = if depth == 3 && failed_start { 20 } else { 1 };
                for start in 1..=starts {
                    let path = format!("user/{}.cl", vec!["jj"; depth].join("/"));
                    let module = format!("user.{}", vec!["jj"; depth].join("."));
                    let mut cr = e::bare().user(&format!("(mod jj)\n(defn u [] ({module}/c))\n"));
                    for level in 1..depth {
                        cr = cr.file(
                            &format!("user/{}.cl", vec!["jj"; level].join("/")),
                            "(mod jj)\n",
                        );
                    }
                    let cr = cr.file(
                        &path,
                        if failed_start {
                            "(defn c [] (bad))"
                        } else {
                            "(defn c [] 3)"
                        },
                    );
                    let mut body = "(defn c [] 5)".to_string();
                    for _ in 0..depth {
                        body = format!("(mod jj {body})");
                    }
                    let mut stages = Vec::new();
                    if !failed_start {
                        stages.extend([
                            Stage::Line("(u)"),
                            Stage::Write(&path, b"(defn c [] (bad))"),
                            Stage::Wait(Duration::from_millis(300)),
                            Stage::Line(""),
                        ]);
                    }
                    stages.push(Stage::Line("818181"));
                    if typed {
                        stages.push(Stage::Line(&body));
                    } else {
                        stages.extend([
                            Stage::Write(&path, b"(defn c [] 5)"),
                            Stage::Wait(Duration::from_millis(300)),
                            Stage::Line(""),
                        ]);
                    }
                    stages.extend([
                        Stage::Line("(u)"),
                        Stage::Line("919191"),
                        Stage::Line("/quit"),
                    ]);
                    let out = cr.staged_output(&stages);
                    late_capture(
                        &format!(
                            "PP2 start={start}/{starts} depth={depth} failed-start={failed_start} typed={typed}"
                        ),
                        &out,
                    );
                    ev.leg("PP2 setup locked", !e::value(&out.stdout, 818181), &out);
                    if !failed_start {
                        ev.leg("PP2 good-start control", e::value(&out.stdout, 3), &out);
                    }
                    ev.leg(
                        "PP2 child mended on disk",
                        out.read_tmp(&path) == "(defn c [] 5)",
                        &out,
                    );
                    ev.leg(
                        "PP2 mend unlocks and u answers",
                        e::value(&out.stdout, 5) && e::value(&out.stdout, 919191),
                        &out,
                    );
                    late_restarts(&mut ev, out, "(u)", &[5]);
                }
            }
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — PP3: a missing declaring parent is restored and only the failed child needs a remedy.
// defect: class=wrong-diagnostic locus=src/session_v4 found=S130 owner=/dev
#[test]
fn s130_part_p_late_pp3_lock_remedy_matches_existing_parent() {
    let mut ev = e::Evidence::default();
    let mut out = e::bare().staged_output(&[
        Stage::Line("(mod jj (defn c [] (bad)))"),
        Stage::Line("818181"),
        Stage::Line("/quit"),
    ]);
    for leg in ["live", "cached restart", "uncached restart"] {
        if leg != "live" {
            let mut cr = out.run_again();
            if leg == "uncached restart" {
                cr = cr.cli_flag("--no-cache");
            }
            out = cr.staged_output(&[Stage::Line("818181"), Stage::Line("/quit")]);
        }
        late_capture(&format!("PP3 {leg}"), &out);
        let t = e::turn(&out, if leg == "live" { 1 } else { 0 });
        ev.leg(
            "PP3 declared parent exists",
            out.read_tmp("user.cl").contains("(mod jj)"),
            &out,
        );
        ev.leg(
            "PP3 lock names failing child without false remedy",
            !e::value(&out.stdout, 818181)
                && t.contains("jj.cl — does not compile")
                && !t.contains("create ")
                && !t.contains("does not declare"),
            &out,
        );
    }
    // Establish a loaded child, then remove only this case's parent file.
    let control = loaded().staged_output(&[
        Stage::Remove("user.cl"),
        Stage::Write("user/jj.cl", b"(defn c [] (bad))"),
        Stage::Wait(Duration::from_millis(300)),
        Stage::Line(""),
        Stage::Line("818181"),
        Stage::Line("/quit"),
    ]);
    late_capture("PP3 missing-parent control", &control);
    ev.leg(
        "PP3 missing-parent control restores declaration without false remedy",
        control.read_tmp("user.cl").contains("(mod jj)")
            && e::text(&control).contains("jj.cl — does not compile")
            && !e::text(&control).contains("create ")
            && !e::text(&control).contains("does not declare"),
        &control,
    );
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — §35.6: a failed loaded replacement keeps the typed bytes before any mend or restart.
#[test]
fn s130_part_p_late_clause6_failed_loaded_body_stays_on_disk() {
    let mut ev = e::Evidence::default();
    let mut out = e::bare()
        .user("(mod ii)\n")
        .file("user/ii.cl", "(defn c [] 3)")
        .staged_output(&[
            Stage::Line("(mod ii (defn c [] (bad)))"),
            Stage::Line("818181"),
            Stage::Line("/quit"),
        ]);
    for leg in ["live", "cached restart", "uncached restart"] {
        if leg != "live" {
            let mut cr = out.run_again();
            if leg == "uncached restart" {
                cr = cr.cli_flag("--no-cache");
            }
            out = cr.staged_output(&[Stage::Line("818181"), Stage::Line("/quit")]);
        }
        late_capture(&format!("clause 6 {leg}"), &out);
        ev.leg(
            "6 failing typed body, not old bytes",
            out.read_tmp("user/ii.cl") == "(defn c [] (bad))",
            &out,
        );
        ev.leg(
            "6 failed child locks",
            !e::value(&out.stdout, 818181) && e::text(&out).contains("ii.cl"),
            &out,
        );
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.2, §14.5 — §35.7b: an incompatible dependent stands failed, rather than refusing the typed turn.
#[test]
fn s130_part_p_late_clause7b_dependent_is_failed_not_refused() {
    let mut ev = e::Evidence::default();
    for third in [false, true] {
        let cr = if third {
            loaded()
                .user("(mod jj)\n(import [q []])\n")
                .file("q.cl", "(defn u [] (primitives/add-i64 (user.jj/c) 1))")
        } else {
            loaded().user("(mod jj)\n(defn u [] (primitives/add-i64 (user.jj/c) 1))\n")
        };
        let out = cr.staged_output(&[
            Stage::Line(if third { "(q/u)" } else { "(u)" }),
            Stage::Line("(mod jj (defn c [] \"new\"))"),
            Stage::Line("818181"),
            Stage::Line("/quit"),
        ]);
        late_capture(&format!("clause 7b third={third}"), &out);
        let turn = e::turn(&out, 1);
        let lock = e::turn(&out, 2);
        ev.leg(
            "7b compatible setup loaded",
            e::value(e::turn(&out, 0), 4),
            &out,
        );
        let file = if third { "q.cl" } else { "user.cl" };
        ev.leg(
            "7b dependent's errors notice",
            turn.contains(&format!("[errors: {file}]")),
            &out,
        );
        ev.leg(
            "7b dependent failed, not refused",
            lock.contains(&format!("{file} — does not compile"))
                && !turn.contains("Not entered")
                && !e::value(&out.stdout, 818181),
            &out,
        );
        ev.leg(
            "7b typed child committed",
            out.read_tmp("user/jj.cl") == "(defn c [] \"new\")",
            &out,
        );
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.4 — §35.8: a definition in the same turn survives the loaded child's successful reload.
#[test]
fn s130_part_p_late_clause8_same_turn_definition_survives_reload() {
    let mut ev = e::Evidence::default();
    let out = loaded()
        .user("(mod jj)\n(defn u [] (user.jj/c))\n")
        .staged_output(&[
            Stage::Line("(defn a [] 1) (mod jj (defn c [] 4))"),
            Stage::Line("(a)"),
            Stage::Line("(u)"),
            Stage::Line("/quit"),
        ]);
    late_capture("clause 8", &out);
    ev.leg("8 same-turn a answers", e::value(e::turn(&out, 1), 1), &out);
    ev.leg("8 child reloaded", e::value(e::turn(&out, 2), 4), &out);
    ev.leg(
        "8 a saved",
        out.read_tmp("user.cl").contains("(defn a [] 1)"),
        &out,
    );
    late_restarts(&mut ev, out, "(a)\n(u)", &[1, 4]);
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.9 — deleting a dependent's file does not discard its definitions when its child is saved.
#[test]
fn s130_part_p_late_plant8_deleted_dependent_survives_child_save() {
    let out = loaded()
        .user("(mod jj)\n(defn u [] (user.jj/c))\n(defn a [] 17)\n")
        .staged_output(&[
            Stage::Line("(u)"),
            Stage::Remove("user.cl"),
            Stage::Observe(|root| {
                if root.join("user.cl").exists() {
                    return Err("dependent file still exists".into());
                }
                Ok(())
            }),
            Stage::Write("user/jj.cl", b"(defn c [] 4)"),
            Stage::Wait(Duration::from_millis(300)),
            Stage::Line(""),
            Stage::Line("(u)"),
            Stage::Line("(a)"),
            Stage::Line("/quit"),
        ]);
    late_capture("plant 8 deleted dependent", &out);
    let mut ev = e::Evidence::default();
    ev.leg(
        "plant 8 loaded dependent control",
        e::value(e::turn(&out, 0), 3),
        &out,
    );
    ev.leg(
        "plant 8 caller survives and sees new child",
        e::value(e::turn(&out, 2), 4),
        &out,
    );
    ev.leg(
        "plant 8 other dependent definition survives",
        e::value(e::turn(&out, 3), 17),
        &out,
    );
    ev.leg("plant 8 reload clean", e::clean(&e::text(&out)), &out);
    ev.finish();
}

// Control only: the prompt polls before input; clause 9's between-poll-and-write condition is unit-only.
// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — §35.9: a save that failed to load is replaced by the typed body, without keeping the unseen bytes.
#[test]
fn s130_part_p_late_clause9_unloaded_failed_save_is_replaced() {
    let mut ev = e::Evidence::default();
    let out = e::bare()
        .user("(mod ii)\n")
        .file("user/ii.cl", "(defn c [] 3)")
        .staged_output(&[
            Stage::Write("user/ii.cl", b"(defn c [] (bad))"),
            Stage::Wait(Duration::from_millis(300)),
            Stage::Line(""),
            Stage::Line("818181"),
            Stage::Line("(mod ii (defn c [] 4))"),
            Stage::Line("(user.ii/c)"),
            Stage::Line("919191"),
            Stage::Line("/quit"),
        ]);
    late_capture("clause 9 unloaded save", &out);
    ev.leg(
        "9 saved change not loaded",
        !e::value(&out.stdout, 818181),
        &out,
    );
    ev.leg(
        "9 body supersedes failed save",
        out.read_tmp("user/ii.cl") == "(defn c [] 4)"
            && e::value(&out.stdout, 4)
            && e::value(&out.stdout, 919191),
        &out,
    );
    late_restarts(&mut ev, out, "(user.ii/c)", &[4]);
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2 — §35.13: at the prompt, a read-only imported parent is checked before replacing its child's differing file; an equal child is accepted.
#[cfg(unix)]
#[test]
fn s130_part_p_late_clause13_parent_tried_before_child_replacement() {
    use std::os::unix::fs::PermissionsExt;
    let mut ev = e::Evidence::default();
    for equal in [false, true] {
        let parent = ";; keep parent\n(mod jj (defn c [] 4))\n";
        let child = if equal {
            "(defn c [] 4)"
        } else {
            ";; keep child\n(defn c [] 3)\n"
        };
        let cr = e::bare().file("p.cl", parent).file("p/jj.cl", child);
        let root = cr.tmpdir_path();
        std::fs::set_permissions(root.join("p.cl"), std::fs::Permissions::from_mode(0o444))
            .unwrap();
        let out = cr.staged_output(&[
            Stage::Line("(import [p [*]])"),
            Stage::Line(if equal { "(p.jj/c)" } else { "818181" }),
            Stage::Line("/quit"),
        ]);
        std::fs::set_permissions(root.join("p.cl"), std::fs::Permissions::from_mode(0o644))
            .unwrap();
        late_capture(&format!("clause 13 equal={equal}"), &out);
        ev.leg("13 parent unchanged", out.read_tmp("p.cl") == parent, &out);
        ev.leg("13 child unchanged", out.read_tmp("p/jj.cl") == child, &out);
        ev.leg(
            "13 accepted iff no replacement",
            if equal {
                e::value(&out.stdout, 4) && e::clean(&e::text(&out))
            } else {
                e::text(&out).contains("Permission denied") && e::value(&out.stdout, 818181)
            },
            &out,
        );
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — §35.6c: a new child while locked is declared without losing the parent's bytes, with either a failed parent or a compiled parent and failed sibling.
#[test]
fn s130_part_p_late_6c_new_child_while_parent_failed_or_sibling_locked() {
    let mut ev = e::Evidence::default();
    for failed_parent in [true, false] {
        let parent = if failed_parent {
            ";; keep leading bytes\n(defn keep [] (bad))\n;; keep trailing bytes\n"
        } else {
            ";; keep leading bytes\n(mod ii)\n(defn keep [] 7)\n;; keep trailing bytes\n"
        };
        let cr = e::bare().user(parent).file("user/ii.cl", "(defn c [] 3)");
        let mut stages = Vec::new();
        if !failed_parent {
            stages.push(Stage::Line("(mod ii (defn c [] (bad)))"));
        }
        stages.extend([
            Stage::Line("818181"),
            Stage::Line("/sh cp user.cl locked-parent.cl"),
            Stage::Line("(mod kk (defn k [] 1))"),
            Stage::Line("/quit"),
        ]);
        let out = cr.staged_output(&stages);
        late_capture(&format!("6c failed-parent={failed_parent}"), &out);
        ev.leg("6c setup locked", !e::value(&out.stdout, 818181), &out);
        let saved = out.read_tmp("user.cl");
        let before = out.read_tmp("locked-parent.cl");
        eprintln!("6c parent before={before:?} after={saved:?}");
        ev.leg(
            "6c declaration added once and every other byte kept",
            saved
                == if failed_parent {
                    before.replacen("\n", "\n(mod kk)\n\n", 1)
                } else {
                    before.replacen("(mod ii)\n", "(mod ii)\n(mod kk)\n", 1)
                },
            &out,
        );
        ev.leg(
            "6c new child body",
            out.read_tmp("user/kk.cl") == "(defn k [] 1)",
            &out,
        );
        // Mend only the original fault; never supply the declaration from the test.
        let next = if failed_parent {
            let mended = saved.replace("(bad)", "7");
            out.run_again().file("user.cl", &mended)
        } else {
            out.run_again().file("user/ii.cl", "(defn c [] 5)")
        };
        let out = next.staged_output(&[
            Stage::Line("(user.kk/k)"),
            Stage::Line("(keep)"),
            Stage::Line("/quit"),
        ]);
        late_capture("6c first mended restart", &out);
        ev.leg(
            "6c mended restart loads kk",
            e::value(&out.stdout, 1) && e::value(&out.stdout, 7) && e::clean(&e::text(&out)),
            &out,
        );
        late_restarts(&mut ev, out, "(user.kk/k)\n(keep)", &[1, 7]);
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.5 — §35.6d: ordered confirmation, one child error, explicit refused names, and a later bodied mod refused without writing.
#[test]
fn s130_part_p_late_6d_forms_after_lock_are_named_or_taken() {
    let mut ev = e::Evidence::default();
    for later in ["(defn b [] 2)", "(+ 1 2)", "(mod jj (defn d [] 1))"] {
        let form = format!("(defn a [] 1) (mod ii (defn c [] (bad))) {later}");
        let out = e::bare()
            .user("(defn + [x y] (primitives/add-i64 x y))\n")
            .staged_output(&[
                Stage::Line(&form),
                Stage::Line("/sh cp user.cl failed-parent.cl"),
                Stage::Line("(mod ii (defn c [] 5))"),
                Stage::Line("(a)"),
                Stage::Line("(b)"),
                Stage::Line("919191"),
                Stage::Line("/quit"),
            ]);
        late_capture(&format!("6d later={later}"), &out);
        let turn = e::turn(&out, 0);
        let confirmation = turn.find("user/a");
        let error = turn.find("[errors: ii.cl]");
        ev.leg(
            "6d a confirmed before child error",
            matches!((confirmation, error), (Some(a), Some(b)) if a < b),
            &out,
        );
        ev.leg(
            "6d child error exactly once",
            turn.matches("[errors: ii.cl]").count() == 1
                && turn.matches("undefined variable: bad").count() == 1,
            &out,
        );
        let name = if later.starts_with("(mod") {
            ev.leg(
                "6d later mod writes no file",
                !out.tmp_exists("user/jj.cl"),
                &out,
            );
            "jj"
        } else if later.starts_with("(defn") {
            "b"
        } else {
            "an expression"
        };
        let refusal = format!("Not entered: {name}. Cannot evaluate: the session is locked");
        ev.leg(
            "6d later refusal ordered and names form",
            turn.find(&refusal)
                .is_some_and(|r| error.is_some_and(|e| e < r))
                && turn.matches("Not entered:").count() == 1
                && turn
                    .contains("ii.cl — does not compile; fix it and save a version that compiles"),
            &out,
        );
        let parent = out.read_tmp("failed-parent.cl");
        ev.leg(
            "6d a saved, b absent",
            parent.contains("(defn a [] 1)") && !parent.contains("(defn b"),
            &out,
        );
        ev.leg(
            "6d mend keeps a, b undefined",
            e::value(e::turn(&out, 3), 1)
                && e::turn(&out, 4).contains("undefined")
                && !e::value(&out.stdout, 2)
                && e::value(&out.stdout, 919191),
            &out,
        );
        late_restarts(&mut ev, out, "(a)", &[1]);
    }
    ev.finish();
}

#[cfg(unix)]
struct RestorePermissions(std::path::PathBuf, std::fs::Permissions);
#[cfg(unix)]
impl RestorePermissions {
    fn set(path: std::path::PathBuf, mode: u32) -> Self {
        use std::os::unix::fs::PermissionsExt;
        let old = std::fs::metadata(&path).unwrap().permissions();
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(mode)).unwrap();
        Self(path, old)
    }
}
#[cfg(unix)]
impl Drop for RestorePermissions {
    fn drop(&mut self) {
        if self.0.exists() {
            std::fs::set_permissions(&self.0, self.1.clone()).expect("restore fixture permissions");
        }
    }
}

// spec: repl/spec/15-session-persistence.md §15.1; repl/spec.md §17.1 — ST1: every failed save is reported and the split turn leaves the process usable.
#[cfg(unix)]
#[test]
fn s130_part_p_late_st1_two_and_three_save_errors_do_not_panic() {
    let mut ev = e::Evidence::default();
    for count in [2, 3] {
        let cr = e::bare().file("user/keep.cl", "");
        let restore = RestorePermissions::set(cr.tmpdir_path(), 0o555);
        let form = if count == 2 {
            "(defn a [] 1) (mod ii (defn c [] 4))"
        } else {
            "(defn a [] 1) (mod ii (defn c [] 4)) (defn b [] 2)"
        };
        let out = cr.staged_output(&[
            Stage::Line(form),
            Stage::Line("(a)"),
            Stage::Line("818181"),
            Stage::Line("/quit"),
        ]);
        drop(restore);
        late_capture(&format!("ST1 count={count}"), &out);
        ev.leg(
            "ST1 exit 0 and prompt continues",
            out.status.code() == Some(0)
                && e::value(&out.stdout, 818181)
                && e::value(e::turn(&out, 1), 1),
            &out,
        );
        ev.leg(
            "ST1 every save error shown",
            e::turn(&out, 0).matches("failed to save ").count() == count,
            &out,
        );
        ev.leg(
            "ST1 child writable control",
            out.read_tmp("user/ii.cl") == "(defn c [] 4)",
            &out,
        );
    }
    ev.finish();
}

// spec: repl/spec.md §17.1; spec/08-modules.md §8.2.2 — ST2: a first error stops before a later module write and definition; the valid twin enters both.
#[test]
fn s130_part_p_late_st2_first_error_stops_before_mod_and_definition() {
    let mut ev = e::Evidence::default();
    for first in ["(bad)", "(begin (bad) (defn hidden [] 9))", "(defn a [] 1)"] {
        let valid = first == "(defn a [] 1)";
        let old = "(defn c [] 3)";
        let out = e::bare().file("user/ii.cl", old).staged_output(&[
            Stage::Line(&format!("{first} (mod ii (defn c [] 5)) (defn b [] 2)")),
            Stage::Line("(b)"),
            Stage::Line("818181"),
            Stage::Line("/quit"),
        ]);
        late_capture(&format!("ST2 first={first}"), &out);
        ev.leg(
            "ST2 later body changed iff first valid",
            out.read_tmp("user/ii.cl") == if valid { "(defn c [] 5)" } else { old },
            &out,
        );
        ev.leg(
            "ST2 later definition entered iff first valid",
            if valid {
                e::value(e::turn(&out, 1), 2)
            } else {
                e::turn(&out, 0).contains("undefined variable: bad")
                    && e::turn(&out, 1).contains("undefined")
                    && (!out.tmp_exists("user.cl") || !out.read_tmp("user.cl").contains("(defn b"))
            },
            &out,
        );
        ev.leg(
            "ST2 process continues",
            out.status.success() && e::value(&out.stdout, 818181),
            &out,
        );
    }
    ev.finish();
}

// spec: repl/spec/14-file-watching.md §14.5; repl/spec.md §17.1 — ST3: a later mend in the abandoned line cannot erase the names of refused forms.
#[test]
fn s130_part_p_late_st3_later_mend_does_not_hide_refused_names() {
    let mut ev = e::Evidence::default();
    let out = e::bare()
        .user("(mod ii)\n(mod jj)\n(defn u [] (if true (user.ii/c) (user.jj/d)))\n")
        .file("user/ii.cl", "(defn c [] 1)")
        .file("user/jj.cl", "(defn d [] 2)")
        .staged_output(&[
            Stage::Line("(defn a [] 1) (mod ii (defn c [] \"x\")) (defn b [] 2) (mod jj (defn d [] \"y\")) (defn z [] 7)"),
            Stage::Line("/sh cp user/jj.cl refused-child.cl"),
            Stage::Line("(mod jj (defn d [] \"y\"))"),
            Stage::Line("(b)"), Stage::Line("(z)"), Stage::Line("818181"), Stage::Line("/quit"),
        ]);
    late_capture("ST3", &out);
    let turn = e::turn(&out, 0);
    ev.leg(
        "ST3 refused forms named once",
        turn.contains("Not entered: b, jj, z.") && turn.matches("Not entered:").count() == 1,
        &out,
    );
    ev.leg(
        "ST3 later save not taken",
        out.read_tmp("refused-child.cl") == "(defn d [] 2)",
        &out,
    );
    ev.leg(
        "ST3 next-turn mend unlocks, refused defs absent",
        e::turn(&out, 3).contains("undefined")
            && e::turn(&out, 4).contains("undefined")
            && e::value(&out.stdout, 818181),
        &out,
    );
    ev.finish();
}

// spec: repl/spec/01-display-format.md §1.3 — ST4: definitions before a module reload retain their confirmations even when the last form returns a value.
#[test]
fn s130_part_p_late_st4_confirmations_before_mod_are_kept() {
    let mut ev = e::Evidence::default();
    for first in ["(defn a [] 1)", "(begin (defn a [] 1) (defn b [] 2))"] {
        let out = e::bare()
            .user("(mod ii)\n(defn u [] (user.ii/c))\n")
            .file("user/ii.cl", "(defn c [] 3)")
            .staged_output(&[
                Stage::Line(&format!("{first} (mod ii (defn c [] 5)) (u)")),
                Stage::Line("(a)"),
                Stage::Line("/quit"),
            ]);
        late_capture(&format!("ST4 first={first}"), &out);
        let turn = e::turn(&out, 0);
        ev.leg("ST4 confirmation precedes value", matches!((turn.find("user/a"), turn.find(":primitives/Int 5")), (Some(a), Some(v)) if a < v) && (!first.starts_with("(begin") || turn.contains("user/b")), &out);
        ev.leg(
            "ST4 accepted definition answers",
            e::value(e::turn(&out, 1), 1),
            &out,
        );
    }
    ev.finish();
}

// spec: repl/spec/14-file-watching.md §14.5; spec/03-types.md §3.3 — ST5: a refused parameterized type is named by its constructor head.
#[test]
fn s130_part_p_late_st5_refused_parameterized_type_is_named() {
    let out = e::bare().staged_output(&[
        Stage::Line("(mod ii (defn c [] (bad))) (deftype (Box a) [:a val])"),
        Stage::Line("/quit"),
    ]);
    late_capture("ST5", &out);
    assert!(
        e::turn(&out, 0).contains("Not entered: Box.")
            && !out.read_tmp("user.cl").contains("deftype"),
        "{}",
        e::text(&out)
    );
}

fn st6_body_after_error(depth: usize, error_last: bool) {
    const OLD: &str = "; KEEP\n(defn c [] 3)";
    // A `begin` refuses a `mod`, so only the unwrapped body is taken.
    let taken = error_last && depth == 0;
    let mut ev = e::Evidence::default();
    for workers in [1, 4] {
        let started = std::time::Instant::now();
        let label = format!("ST6 depth={depth} error_last={error_last} workers={workers}");
        let mut body = "(mod ii (defn c [] 8))".to_owned();
        for _ in 0..depth {
            body = format!("(begin {body})");
        }
        let line = if error_last {
            format!("{body} (mod jj (defn d [] 7)) (bad)")
        } else {
            format!("(bad) {body} (mod jj (defn d [] 7))")
        };
        let worker_count = workers.to_string();
        let mut out = e::bare()
            .cli_flag("--priority-workers")
            .cli_flag(&worker_count)
            .user("(mod ii)\n")
            .file("user/ii.cl", OLD)
            .staged_output(&[
                Stage::Line("(user.ii/c)"),
                Stage::Line(&line),
                Stage::Line("(user.ii/c)"),
                Stage::Line("818181"),
                Stage::Line("/quit"),
            ]);
        late_capture(&label, &out);
        ev.leg(
            &format!("{label}: setup and intended error"),
            e::value(e::turn(&out, 0), 3)
                && e::turn(&out, 1).contains(if error_last && depth > 0 {
                    "may not appear inside `begin`"
                } else {
                    "undefined variable: bad"
                }),
            &out,
        );
        let expected = if taken { 8 } else { 3 };
        for phase in ["live", "cached restart", "cold restart"] {
            if phase != "live" {
                let mut cr = out
                    .run_again()
                    .cli_flag("--priority-workers")
                    .cli_flag(&worker_count);
                if phase == "cold restart" {
                    cr = cr.cli_flag("--no-cache");
                }
                let query = if taken {
                    "(user.ii/c)\n(user.jj/d)\n818181\n/quit\n"
                } else {
                    "(user.ii/c)\n818181\n/quit\n"
                };
                out = cr.stdin(query).output();
                late_capture(&format!("{label} {phase}"), &out);
            }
            ev.leg(
                &format!("{label} {phase}: child bytes"),
                out.read_tmp("user/ii.cl") == if taken { "(defn c [] 8)" } else { OLD },
                &out,
            );
            ev.leg(
                &format!("{label} {phase}: later child exists iff reached"),
                if taken {
                    out.tmp_exists("user/jj.cl") && out.read_tmp("user/jj.cl") == "(defn d [] 7)"
                } else {
                    !out.tmp_exists("user/jj.cl")
                },
                &out,
            );
            ev.leg(
                &format!("{label} {phase}: child value and continuation"),
                out.status.success()
                    && e::value(
                        if phase == "live" {
                            e::turn(&out, 2)
                        } else {
                            &out.stdout
                        },
                        expected,
                    )
                    && e::value(&out.stdout, 818181)
                    && (phase == "live" || e::clean(&e::text(&out)))
                    && (!taken || phase == "live" || e::value(&out.stdout, 7)),
                &out,
            );
        }
        eprintln!("TIMING {label}: {:.3}s", started.elapsed().as_secs_f64());
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.2 — ST6: an unwrapped body after an error stays untouched, including both restarts.
#[test]
fn s130_part_p_late_st6_unwrapped_not_entered_control() {
    st6_body_after_error(0, false);
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.2 — ST6: a skipped body inside begin preserves exact bytes and its old value.
// defect: class=partial-record-update locus=src/process_form/form_walk.rs found=S130 owner=/dev
#[test]
fn s130_part_p_late_st6_begin_not_entered_keeps_child_bytes() {
    st6_body_after_error(1, false);
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.2 — ST6: a skipped body inside two begins preserves exact bytes and its old value.
// defect: class=partial-record-update locus=src/process_form/form_walk.rs found=S130 owner=/dev
#[test]
fn s130_part_p_late_st6_two_begins_not_entered_keeps_child_bytes() {
    st6_body_after_error(2, false);
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.2 — ST6: unwrapped bodies reached before an error are written and restored.
#[test]
fn s130_part_p_late_st6_unwrapped_error_last_takes_bodies() {
    st6_body_after_error(0, true);
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.2 — ST6: a body inside a begin is refused and its child keeps its bytes and value, though an error follows it.
#[test]
fn s130_part_p_late_st6_begin_error_last_keeps_child_bytes() {
    st6_body_after_error(1, true);
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.2 — ST6: the same inside two begins.
#[test]
fn s130_part_p_late_st6_two_begins_error_last_keeps_child_bytes() {
    st6_body_after_error(2, true);
}
