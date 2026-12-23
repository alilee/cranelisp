//! Conditions 111 (PN1) and 112 (PM1): source names and loaded-platform misses.
mod helpers;
use helpers::e2e::{CrOutput, Cranelisp, PreludeVariant, Stage};
use std::time::Duration;

fn project() -> Cranelisp {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .use_workspace_platforms()
        .timeout(Duration::from_secs(20))
}

fn text(o: &CrOutput) -> String {
    format!("{}{}", o.stdout, o.stderr)
}

fn member_refusal(t: &str, module: &str, member: &str) -> bool {
    ["has no member", module, member]
        .iter()
        .all(|s| t.contains(s))
        && !["codegen incomplete", "not loaded", "internal"]
            .iter()
            .any(|s| t.contains(s))
}

fn macro_member_refusal(t: &str, module: &str, member: &str) -> bool {
    t.contains("unresolved cross-module reference")
        && t.contains(&format!("{module}/{member}"))
        && !t.contains("internal")
}

fn record(errors: &mut Vec<String>, leg: &str, ok: bool, o: &CrOutput) {
    eprintln!("{leg}: {}\n{}", o.status, text(o));
    if !ok {
        errors.push(format!("{leg}: {}\n{}", o.status, text(o)));
    }
}

fn located(t: &str, file: &str) -> bool {
    t.lines()
        .any(|line| line.contains(file) && (line.contains("error") || line.contains("Error")))
}

// spec: spec/08-modules.md §8.5, §8.9.3 — condition 112, PM1 a–d and their source-module twins.
// PM1 non-progress class awaits QA; corrective owner is /dev on src/.
// Old compiler: every platform batch leg exceeded 20 s; source twins refused promptly.
#[test]
fn pm1_missing_platform_member_is_refused_in_batch() {
    let mut errors = Vec::new();
    for module in ["platform.stdio", "n"] {
        for leg in ["entry", "imported", "type", "macro"] {
            for mode in if matches!(leg, "entry" | "imported") {
                &["run", "link"][..]
            } else {
                &["run"][..]
            } {
                let member = if leg == "type" { "Zz" } else { "pritn" };
                let expression = format!("({module}/pritn \"a\")");
                let body = match leg {
                    "type" => {
                        format!("(defn f [:{module}/Zz x] 0)\n(defn main [] (primitives/pure 0))\n")
                    }
                    "macro" => format!(
                        "(defmacro bad [] {expression})\n(defn main [] (primitives/pure (bad)))\n"
                    ),
                    _ => format!("(defn main [] {expression})\n"),
                };
                let cr = project().file("n.cl", "(defn v [] 1)\n");
                let (cr, file) = if leg == "imported" {
                    (
                        cr.file("m.cl", &format!("(defn f [] {expression})\n"))
                            .user("(platform stdio)\n(import [m [f]])\n(defn main [] (f))\n"),
                        "m.cl",
                    )
                } else {
                    (cr.user(&format!("(platform stdio)\n{body}")), "user.cl")
                };
                let cr = if *mode == "link" {
                    cr.link("user.cl")
                } else {
                    cr.run("user.cl")
                };
                let label = format!("PM1 {leg} {module} {mode}");
                match cr.try_output() {
                    Ok(o) => record(
                        &mut errors,
                        &label,
                        o.status.code() == Some(1)
                            && located(&text(&o), file)
                            && if leg == "macro" {
                                macro_member_refusal(&text(&o), module, member)
                            } else {
                                member_refusal(&text(&o), module, member)
                            }
                            && !o.tmp_exists("user"),
                        &o,
                    ),
                    Err(e) => errors.push(format!("{label}: {e}")),
                }
            }
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/08-modules.md §8.5, §8.9.3; repl/spec/05-error-presentation.md — condition 112, PM1 e.
// defect: class=wrong-diagnostic locus=cranelisp::process_form::dependency found=S130 owner=/dev
#[test]
fn pm1_missing_platform_member_at_prompt_begin_and_type_recovers() {
    let mut errors = Vec::new();
    for module in ["platform.stdio", "n"] {
        for command in [
            format!("({module}/pritn \"a\")"),
            format!("(begin ({module}/pritn \"a\") 555555)"),
            format!("/type {module}/pritn"),
        ] {
            let cr = project().file("n.cl", "(defn v [] 1)\n").stdin(&format!(
                "(platform stdio)\n(platform.stdio/print \"loaded\")\n(import [n [v]])\n818181\n{command}\n919191\n929292\n/quit\n"
            ));
            match cr.try_output() {
                Ok(o) => {
                    let turn = helpers::e2e::marked_repl_turn(&o);
                    record(
                        &mut errors,
                        &command,
                        o.status.success()
                            && member_refusal(turn, module, "pritn")
                            && o.stdout.contains(":primitives/Int 929292"),
                        &o,
                    );
                }
                Err(e) => errors.push(format!("{command}: {e}")),
            }
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

fn missing_member_save(module: &str) {
    let broken = format!("(defn f [] ({module}/pritn \"a\"))\n");
    let o = project()
        .file("n.cl", "(defn v [] 1)\n")
        .file("m.cl", "(defn f [] (primitives/pure 3))\n")
        .staged_output(&[
            Stage::Line("(platform stdio)"),
            Stage::Line("(import [m [f]])"),
            Stage::Line("(f)"),
            Stage::Write("m.cl", broken.as_bytes()),
            Stage::Wait(Duration::from_millis(700)),
            Stage::Line("(f)"),
            Stage::Write("m.cl", b"(defn f [] (primitives/pure 5))\n"),
            Stage::Wait(Duration::from_millis(700)),
            Stage::Line("(f)"),
            Stage::Line("/quit"),
        ]);
    let t = text(&o);
    assert!(
        o.status.success()
            && t.contains(":primitives/Int 3")
            && located(&t, "m.cl")
            && member_refusal(&t, module, "pritn")
            && t.contains("does not compile")
            && t.contains(":primitives/Int 5"),
        "{t}"
    );
}

// spec: spec/08-modules.md §8.5, §8.9.3; repl/spec/14-file-watching.md — condition 112, PM1 f.
// PM1 non-progress class awaits QA; corrective owner is /dev on src/.
// Old compiler: after the save, no prompt or diagnostic before the 20 s kill.
#[test]
fn pm1_missing_platform_member_save_locks_and_repair_recovers() {
    missing_member_save("platform.stdio");
}

// spec: spec/08-modules.md §8.5; repl/spec/14-file-watching.md — condition 112, PM1 f source twin.
#[test]
fn pm1_missing_source_member_save_locks_and_repair_recovers() {
    missing_member_save("n");
}

// spec: spec/08-modules.md §8.3, §8.9.3 — condition 112, PM1 g.
#[test]
fn pm1_present_platform_member_and_missing_import_controls() {
    let mut errors = Vec::new();
    for imported in [false, true] {
        for mode in ["run", "link"] {
            let cr = project().file(
                "m.cl",
                "(defn f [] (platform.stdio/print \"present-member\"))\n",
            );
            let body = if imported {
                "(import [m [f]])\n(defn main [] (f))"
            } else {
                "(defn main [] (platform.stdio/print \"present-member\"))"
            };
            let cr = cr.user(&format!("(platform stdio)\n{body}\n"));
            let o = if mode == "link" {
                cr.link_then_run("user.cl")
            } else {
                cr.run("user.cl")
            }
            .output();
            record(
                &mut errors,
                "present member",
                o.status.success() && o.stdout.contains("present-member"),
                &o,
            );
            let cr = project().user("(platform stdio)\n(import [platform.stdio [pritn]])\n(defn main [] (primitives/pure 0))\n");
            let o = if mode == "link" {
                cr.link("user.cl")
            } else {
                cr.run("user.cl")
            }
            .output();
            record(
                &mut errors,
                "missing import",
                o.status.code() == Some(1)
                    && ["pritn", "platform.stdio", "not found"]
                        .iter()
                        .all(|s| text(&o).contains(s))
                    && !o.tmp_exists("user"),
                &o,
            );
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

fn reserved(t: &str, file: &str) -> bool {
    t.contains("reserved")
        && t.contains("platform")
        && t.contains(file)
        && ![
            "internal",
            "multiple definition",
            "undefined reference",
            "; Linking:",
            "linker (cc)",
        ]
        .iter()
        .any(|s| t.contains(s))
}

// spec: spec/08-modules.md §8.1.2 — condition 111, PN1 a, b and e.
// defect: class=silent-accept locus=cranelisp::session_v4::lifecycle found=S130 owner=/dev
#[test]
fn pn1_reserved_platform_entry_import_and_nested_child_are_refused() {
    let mut errors = Vec::new();
    for leg in ["entry", "import", "child"] {
        for mode in ["run", "link"] {
            let cr = project()
                .file(
                    "platform.cl",
                    "(defn v [] 5)\n(defn main [] (primitives/pure 5))\n",
                )
                .file("m.cl", "(mod platform)\n")
                .file("m/platform.cl", "(defn v [] 5)\n")
                .user(if leg == "child" {
                    "(import [m.platform [v]])\n(defn main [] (primitives/pure (v)))\n"
                } else {
                    "(import [platform [v]])\n(defn main [] (primitives/pure (v)))\n"
                });
            let entry = if leg == "entry" {
                "platform.cl"
            } else {
                "user.cl"
            };
            let o = if mode == "link" {
                cr.link(entry)
            } else {
                cr.run(entry)
            }
            .output();
            let t = text(&o);
            record(
                &mut errors,
                &format!("PN1 {leg} {mode}"),
                o.status.code() == Some(1)
                    && if leg == "child" {
                        reserved(&t, "m/platform.cl") || reserved(&t, "m.cl")
                    } else {
                        reserved(&t, "platform.cl")
                    }
                    && (leg == "entry"
                        || located(&t, "user.cl")
                        || (leg == "child" && located(&t, "m.cl")))
                    && !o.tmp_exists(entry.trim_end_matches(".cl"))
                    && !o.tmp_exists(".cranelisp-cache/platform.o")
                    && !o.tmp_exists(".cranelisp-cache/platform.meta.json")
                    && (leg != "entry" || !o.tmp_exists(".cranelisp-cache")),
                &o,
            );
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/08-modules.md §8.1.2; repl/spec/03-slash-commands.md — condition 111, PN1 b and e prompt routes.
// defect: class=silent-accept locus=cranelisp::process_form::dependency found=S130 owner=/dev
#[test]
fn pn1_reserved_platform_prompt_routes_keep_user_and_recover() {
    let mut errors = Vec::new();
    for command in [
        "(import [platform [v]])",
        "(platform/v)",
        "/mod platform",
        "/exports platform",
        "/doc platform",
        "(import [m.platform [v]])",
    ] {
        let o = project()
            .file("platform.cl", "(defn v [] 5)\n")
            .file("m.cl", "(mod platform)\n")
            .file("m/platform.cl", "(defn v [] 5)\n")
            .stdin(&format!(
                "818181\n{command}\n919191\n(defn pn-after [] 929292)\n(pn-after)\n/quit\n"
            ))
            .output();
        let turn = helpers::e2e::marked_repl_turn(&o);
        record(
            &mut errors,
            command,
            o.status.success()
                && if command.contains("m.platform") {
                    reserved(turn, "m/platform.cl") || reserved(turn, "m.cl")
                } else {
                    reserved(turn, "platform.cl")
                }
                && o.stdout.contains("user/pn-after")
                && o.stdout.contains(":primitives/Int 929292"),
            &o,
        );
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

fn platform_tree(root: &str, tree: &str) -> Cranelisp {
    let cr = project();
    match tree {
        "macro" => cr.file(&format!("{root}.cl"), "(mod x)\n")
            .file(&format!("{root}/x.cl"), "(defmacro m [] `3)\n")
            .file("a.cl", &format!("(defn g [] ({root}.x/m))\n"))
            .user("(import [a [g]])\n(defn main [] (primitives/pure (g)))\n"),
        "symbols" => cr.file(&format!("{root}.cl"), "(mod a_b)\n(mod a)\n")
            .file(&format!("{root}/a_b.cl"), "(defn f [] 3)\n")
            .file(&format!("{root}/a.cl"), "(mod b)\n")
            .file(&format!("{root}/a/b.cl"), "(defn f [] 40)\n")
            .user(&format!("(defn main [] (primitives/pure (primitives/add-i64 ({root}.a_b/f) ({root}.a.b/f))))\n")),
        "stdio" => cr.file(&format!("{root}.cl"), "(mod stdio)\n")
            .file(&format!("{root}/stdio.cl"), "(defn f [] 5)\n")
            .file("a.cl", &format!("(defn g [] ({root}.stdio/f))\n"))
            .user("(platform stdio)\n(import [a [g]])\n(defn main [] (primitives/pure (g)))\n"),
        _ => unreachable!(),
    }
}

// spec: spec/08-modules.md §8.1.2, §8.9.3 — condition 111, PN1 c/d, cold and second run of the three trees.
// defect: class=silent-accept locus=cranelisp::process_form::dependency found=S130 owner=/dev
#[test]
fn pn1_reserved_platform_trees_are_refused_cold_and_again() {
    let mut errors = Vec::new();
    for tree in ["macro", "symbols", "stdio", "stdio-import", "stdio-present"] {
        for root in ["platform", "plat"] {
            for mode in ["run", "link"] {
                let mut cr = platform_tree(
                    root,
                    if tree.starts_with("stdio") {
                        "stdio"
                    } else {
                        tree
                    },
                );
                if tree == "stdio-import" {
                    cr = cr.file(
                        "a.cl",
                        &format!("(import [{root}.stdio [f]])\n(defn g [] (f))\n"),
                    );
                } else if tree == "stdio-present" {
                    cr = cr.user("(platform stdio)\n(defn main [] (platform.stdio/print \"loaded-platform\"))\n");
                }
                for pass in 0..2 {
                    let o = if mode == "link" {
                        cr.link_then_run("user.cl")
                    } else {
                        cr.run("user.cl")
                    }
                    .output();
                    let t = text(&o);
                    let ok = if tree == "stdio-present" {
                        o.status.success()
                            && o.stdout.contains("loaded-platform")
                            && !t.contains("reserved")
                    } else if root == "platform" {
                        o.status.code() == Some(1)
                            && if tree == "stdio" {
                                located(&t, "a.cl")
                                    && member_refusal(&t, "platform.stdio", "f")
                                    && !t.contains("reserved")
                            } else if tree == "stdio-import" {
                                located(&t, "a.cl")
                                    && t.contains("not found in module")
                                    && t.contains("platform.stdio")
                                    && t.contains("'f'")
                                    && !t.contains("reserved")
                            } else {
                                reserved(&t, "platform.cl")
                            }
                            && !o.tmp_exists("user")
                    } else {
                        let expected = if tree == "macro" {
                            3
                        } else if tree == "symbols" {
                            43
                        } else {
                            5
                        };
                        o.status.code() == Some(expected)
                    };
                    record(
                        &mut errors,
                        &format!("PN1 {tree} {root} {mode} pass={pass}"),
                        ok,
                        &o,
                    );
                    cr = o
                        .run_again()
                        .use_workspace_platforms()
                        .timeout(Duration::from_secs(20));
                }
            }
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/08-modules.md §8.1.2, §8.9.3 — condition 111, PN1 d and missing-platform control; condition 108, GS2.
#[test]
fn pn1_legal_prefixes_and_loaded_platform_remain_usable() {
    let mut errors = Vec::new();
    for name in ["platform_x", "platform-x"] {
        for entry in [false, true] {
            for mode in ["run", "link"] {
                let path = format!("{name}.cl");
                let cr = project()
                    .file(&path, "(defn v [] 5)\n(defn main [] (primitives/pure 5))\n")
                    .user(&format!(
                        "(import [{name} [v]])\n(defn main [] (primitives/pure (v)))\n"
                    ));
                let file = if entry { &path } else { "user.cl" };
                let o = if mode == "link" {
                    cr.link_then_run(file)
                } else {
                    cr.run(file)
                }
                .output();
                record(
                    &mut errors,
                    &format!("PN1 legal {file} {mode}"),
                    o.status.code() == Some(5),
                    &o,
                );
            }
        }
    }
    let o = project().file("platform.cl", "(mod stdio)\n")
        .file("platform/stdio.cl", "(defn print [s] (primitives/pure 99))\n")
        .user("(platform stdio)\n(import [platform.stdio [print]])\n(defn main [] (print \"loaded-platform\"))\n")
        .run("user.cl").output();
    record(
        &mut errors,
        "PN1 loaded platform",
        o.status.success() && o.stdout.contains("loaded-platform"),
        &o,
    );
    let o = project()
        .user("(import [platform.stdio [print]])\n(defn main [] (primitives/pure 0))\n")
        .run("user.cl")
        .output();
    record(
        &mut errors,
        "PN1 unloaded platform",
        o.status.code() == Some(1)
            && text(&o).contains("not found")
            && !text(&o).contains("reserved"),
        &o,
    );
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/08-modules.md §8.1.2; repl/spec/14-file-watching.md §14.4 — condition 111, PN1 f.
#[test]
fn pn1_reserved_platform_import_save_locks_and_repair_recovers_in_user() {
    let o = project()
        .file("platform.cl", "(defn v [] 9)\n")
        .file("m.cl", "(defn f [] 3)\n")
        .staged_output(&[
            Stage::Line("(import [m [f]])"),
            Stage::Line("(defn pn-before [] 3)"),
            Stage::Line("(f)"),
            Stage::Write("m.cl", b"(import [platform [v]])\n(defn f [] (v))\n"),
            Stage::Wait(Duration::from_millis(700)),
            Stage::Line("616161"),
            Stage::Write("m.cl", b"(defn f [] 5)\n"),
            Stage::Wait(Duration::from_millis(700)),
            Stage::Line("(f)"),
            Stage::Line("(defn pn-after [] 929292)"),
            Stage::Line("(pn-after)"),
            Stage::Line("/quit"),
        ]);
    let t = text(&o);
    let (_, after_initial) = t.split_once(":primitives/Int 3").expect(&t);
    let (failed, repaired) = after_initial.split_once(":primitives/Int 5").expect(&t);
    assert!(
        o.status.success()
            && o.stdout.contains("user/pn-before")
            && located(failed, "m.cl")
            && reserved(failed, "platform.cl")
            && failed.contains("does not compile")
            && !t.contains(":primitives/Int 616161")
            && repaired.contains("user/pn-after")
            && repaired.contains(":primitives/Int 929292")
            && !o.stdout.contains("; m> ")
            && !o.stdout.contains("; platform> "),
        "{t}"
    );
}
