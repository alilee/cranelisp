use super::helpers::e2e::{CrOutput, Cranelisp, Stage};
use super::s130_name_evidence as e;

fn mode(cr: Cranelisp, mode: &str, file: &str, expr: &str) -> CrOutput {
    match mode {
        "run" => cr.run(file).output(),
        "link" => cr
            .file(
                "driver.cl",
                &format!(
                    "(import [{} []])\n(defn main [] ({}/main))\n",
                    file.trim_end_matches(".cl"),
                    file.trim_end_matches(".cl")
                ),
            )
            .link_then_run("driver.cl")
            .output(),
        _ => cr.stdin(&format!("{expr}\n/quit\n")).output(),
    }
}
fn answer(o: &CrOutput, mode: &str, n: i32) -> bool {
    e::clean(&e::text(o))
        && if mode == "repl" {
            o.status.success() && e::value(&o.stdout, n)
        } else {
            o.status.code() == Some(n)
        }
}
fn restart(o: CrOutput, no_cache: bool, expr: &str) -> CrOutput {
    let cr = o.run_again();
    let cr = if no_cache {
        cr.cli_flag("--no-cache")
    } else {
        cr
    };
    cr.stdin(&format!("{expr}\n/quit\n")).output()
}

// spec: spec/08-modules.md §8.2.2 — MI1 / §35 rows 1, 4, 11; Q-0086 B: file bodies replace differing child files once.
// defect: class=silent-accept locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[test]
fn s130_mi1_file_body_wins_and_a_later_child_edit_survives() {
    let mut ev = e::Evidence::default();
    for mode_name in ["run", "link", "repl"] {
        for nested in [false, true] {
            let (body, path, call) = if nested {
                ("(mod ii (mod jj (defn c [] 4)))", "p/ii/jj.cl", "p.ii.jj/c")
            } else {
                ("(mod jj (defn c [] 4))", "p/jj.cl", "p.jj/c")
            };
            let source =
                format!(";; before\n{body}\n;; after\n(defn main [] (primitives/pure ({call})))\n");
            let expected = source.replace(body, if nested { "(mod ii)" } else { "(mod jj)" });
            let cr = e::bare()
                .file("p.cl", &source)
                .file(path, "(defn c [] 3)\n");
            let cr = if mode_name == "repl" {
                cr.cli_flag("p.cl")
            } else {
                cr
            };
            let o = mode(cr, mode_name, "p.cl", &format!("({call})"));
            ev.leg(
                &format!("MI1 W {mode_name} nested={nested} value"),
                answer(&o, mode_name, 4),
                &o,
            );
            eprintln!(
                "MI1 {mode_name} parent={:?} child={:?}",
                o.read_tmp("p.cl"),
                o.read_tmp(path)
            );
            ev.leg(
                "MI1 child and parent bytes",
                o.read_tmp("p.cl") == expected
                    && o.read_tmp(path).trim() == "(defn c [] 4)"
                    && (!nested || o.read_tmp("p/ii.cl").trim() == "(mod jj)"),
                &o,
            );
            // The old inline form has gone: the next start must keep a later editor's bytes.
            let o = o
                .run_again()
                .file(path, "(defn c [] 8)\n")
                .run("p.cl")
                .output();
            ev.leg(
                "MI1 extraction happens once",
                answer(&o, "run", 8) && o.read_tmp(path) == "(defn c [] 8)\n",
                &o,
            );
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2 — typed MI1, allocated to Q-0087 with part P: re-entered and corrected nested bodies cannot silently use earlier text.
// defect: class=silent-accept locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[test]
fn s130_mi1_prompt_reentry_and_nested_correction_answer_the_new_body() {
    let mut ev = e::Evidence::default();
    for (name, first, second, call, path) in [
        (
            "reentry",
            "(mod jj (defn c [] 3))",
            "(mod jj (defn c [] 4))",
            "user.jj/c",
            "user/jj.cl",
        ),
        (
            "existing",
            "",
            "(mod jj (defn c [] 4))",
            "user.jj/c",
            "user/jj.cl",
        ),
        (
            "nested-correction",
            "(mod ii (mod jj (defn c [] 3)) (defn bad [] missing))",
            "(mod ii (mod jj (defn c [] 4)))",
            "user.ii.jj/c",
            "user/ii/jj.cl",
        ),
        (
            "nested-control",
            "",
            "(mod ii (mod jj (defn c [] 4)))",
            "user.ii.jj/c",
            "user/ii/jj.cl",
        ),
        (
            "one-level-control",
            "(mod jj (defn c [] missing))",
            "(mod jj (defn c [] 4))",
            "user.jj/c",
            "user/jj.cl",
        ),
    ] {
        for no_cache in [false, true] {
            let mut cr = e::bare();
            if name == "existing" {
                cr = cr.file(path, "(defn c [] 3)\n");
            }
            let o = if name == "nested-correction" || name == "one-level-control" {
                let (failed_path, fixed) = if name == "nested-correction" {
                    ("user/ii.cl", "(mod jj)")
                } else {
                    (path, "(defn c [] 4)")
                };
                let fixed_child = "(defn c [] 4)";
                cr.staged_output(&[
                    Stage::Line(first),
                    Stage::Line("818181"),
                    Stage::Observe(if name == "nested-correction" {
                        |root| {
                            assert_eq!(
                                std::fs::read_to_string(root.join("user/ii/jj.cl")).unwrap(),
                                "(defn c [] 3)"
                            );
                            assert_eq!(
                                std::fs::read_to_string(root.join("user/ii.cl")).unwrap(),
                                "(mod jj) (defn bad [] missing)"
                            );
                            Ok(())
                        }
                    } else {
                        |root| {
                            assert_eq!(
                                std::fs::read_to_string(root.join("user/jj.cl")).unwrap(),
                                "(defn c [] missing)"
                            );
                            Ok(())
                        }
                    }),
                    Stage::Write(failed_path, fixed.as_bytes()),
                    Stage::Write(path, fixed_child.as_bytes()),
                    Stage::LineUntilOutput("", "[updated:"),
                    Stage::Line(&format!("({call})")),
                    Stage::Line("/quit"),
                ])
            } else {
                cr.stdin(&format!("{first}\n{second}\n({call})\n/quit\n"))
                    .output()
            };
            if name == "nested-correction" || name == "one-level-control" {
                ev.leg(
                    "MI1 failing body locks and names file",
                    !e::value(&o.stdout, 818181)
                        && e::text(&o).contains("[errors:")
                        && e::text(&o).contains(".cl"),
                    &o,
                );
            }
            ev.leg(
                &format!("MI1 {name} value"),
                o.status.success()
                    && e::value(&o.stdout, 4)
                    && o.read_tmp(path).trim() == "(defn c [] 4)",
                &o,
            );
            let o = restart(o, no_cache, &format!("({call})"));
            ev.leg(
                &format!("MI1 {name} restart no_cache={no_cache}"),
                answer(&o, "repl", 4),
                &o,
            );
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2 — MI3 (typed leg allocated to Q-0087 with part P): extraction retains the body's complete comments and layout.
// defect: class=authored-order-loss locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[test]
fn s130_mi3_inline_body_keeps_comments_and_layout_whole() {
    let body = "\n  ;; before\n  (defn c [] 4)\n\n  ;; between\n  (defn d [] 5)\n  ;; after\n";
    let mut ev = e::Evidence::default();
    for mode_name in ["repl", "run", "link"] {
        let form = format!("(mod jj{body})");
        let cr = e::bare();
        let o = if mode_name == "repl" {
            cr.stdin(&format!("{form}\n(user.jj/c)\n/quit\n")).output()
        } else {
            mode(
                cr.file(
                    "p.cl",
                    &format!("{form}\n(defn main [] (primitives/pure (p.jj/c)))\n"),
                ),
                mode_name,
                "p.cl",
                "",
            )
        };
        let path = if mode_name == "repl" {
            "user/jj.cl"
        } else {
            "p/jj.cl"
        };
        eprintln!(
            "MI3 {mode_name} expected={body:?} actual={:?}",
            o.read_tmp(path)
        );
        ev.leg(
            &format!("MI3 {mode_name} full body"),
            answer(&o, mode_name, 4) && o.read_tmp(path) == body,
            &o,
        );
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2, §8.2.3 — MI2 / §35 row 3: private children stay private after extraction, cached and uncached.
// defect: class=silent-accept locus=src/process_form/dependency.rs::rewrite_parent_inline_mod found=S130 owner=/dev
#[test]
fn s130_mi2_inline_private_child_keeps_outsiders_refused() {
    let mut ev = e::Evidence::default();
    for inline in [true, false] {
        for mode_name in ["run", "link"] {
            let original = if inline {
                "(mod- jj (defn c [] 4))\n"
            } else {
                "(mod- jj)\n"
            };
            let cr = e::bare()
                .file("p.cl", original)
                .file("p/jj.cl", "(defn c [] 4)\n")
                .user("(import [p []])\n(defn main [] (primitives/pure (p.jj/c)))\n");
            let mut o = if mode_name == "run" {
                cr.run("user.cl").output()
            } else {
                cr.link("user.cl").output()
            };
            let first = e::text(&o);
            ev.leg(
                "MI2 initial outsider refusal",
                o.status.code() == Some(1) && first.contains("private"),
                &o,
            );
            for no_cache in [false, true] {
                let cr = o.run_again();
                let cr = if no_cache && mode_name == "run" {
                    cr.cli_flag("--no-cache")
                } else {
                    if no_cache && cr.tmpdir_path().join(".cranelisp-cache").exists() {
                        std::fs::remove_dir_all(cr.tmpdir_path().join(".cranelisp-cache")).unwrap();
                    }
                    cr
                };
                o = if mode_name == "run" {
                    cr.run("user.cl").output()
                } else {
                    cr.link("user.cl").output()
                };
                ev.leg(
                    &format!("MI2 inline={inline} {mode_name} no_cache={no_cache}"),
                    o.status.code() == Some(1)
                        && e::text(&o) == first
                        && o.read_tmp("p.cl") == "(mod- jj)\n",
                    &o,
                );
            }
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2 — §35 row 2; Q-0087 rule 4: differing text is replaced; exact text is not written.
#[test]
fn s130_mi_equal_forms_replace_comments_keep_exact_bytes() {
    use std::os::unix::fs::MetadataExt;
    for mode_name in ["run", "link"] {
        for original in [";; author comment\n(defn c [] 4)\n", "(defn c [] 4)"] {
            let cr = e::bare()
                .file(
                    "p.cl",
                    "(mod jj (defn c [] 4))\n(defn main [] (primitives/pure (p.jj/c)))\n",
                )
                .file("p/jj.cl", original);
            let inode = std::fs::metadata(cr.tmpdir_path().join("p/jj.cl"))
                .unwrap()
                .ino();
            let o = mode(cr, mode_name, "p.cl", "");
            assert!(answer(&o, mode_name, 4), "{}", e::text(&o));
            assert_eq!(o.read_tmp("p/jj.cl"), "(defn c [] 4)");
            if original == "(defn c [] 4)" {
                assert_eq!(
                    std::fs::metadata(o.tmpdir.join("p/jj.cl")).unwrap().ino(),
                    inode
                );
            }
        }
    }
}

fn aliases(with_x_child: bool) -> Cranelisp {
    let cr = e::bare()
        .file("a.cl", "(mod b)\n")
        .file("a/b.cl", "(defn c [] 1)\n")
        .file("x.cl", if with_x_child { "(mod b)\n" } else { "" });
    if with_x_child {
        cr.file("x/b.cl", "(defn c [] 2)\n")
    } else {
        cr
    }
}

// spec: spec/08-modules.md §8.11.2.1; repl/spec/15-session-persistence.md §15.1 — AL1 / AL2: accepted source must retain one meaning and open again; Q-0089 either-or.
// defect: class=mode-divergence locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_al1_al2_alias_preserves_meaning_or_is_refused() {
    let mut ev = e::Evidence::default();
    for variant in [
        "import",
        "qualified",
        "string",
        "missing",
        "z-control",
        "qualified-z-control",
        "string-z-control",
    ] {
        for no_cache in [false, true] {
            let setup = match variant {
                "qualified" | "qualified-z-control" => "(defn k [] (a.b/c))",
                "string" | "string-z-control" => {
                    "(defmacro m [s] (match s [(macros/SexpStr text) `(~(macros/SexpSym text)) _ (macros/SexpInt 0)]))\n(defn k [] (m \"a.b/c\"))"
                }
                _ => "(import [a.b [c]])\n(defn k [] (c))",
            };
            let alias = if variant.ends_with("z-control") {
                "(import [(x z) []])"
            } else {
                "(import [(x a) []])"
            };
            let j = if variant.starts_with("qualified") {
                "(defn j [] (a.b/c))"
            } else {
                "(defn j [] (k))"
            };
            let o = aliases(variant != "missing")
                .stdin(&format!(
                    "{setup}\n(k)\n/sh cp user.cl before.cl\n{alias}\n{j}\n(k)\n(j)\n/quit\n"
                ))
                .output();
            let t = e::text(&o);
            let saved = o.read_tmp("user.cl");
            let refused = !saved.contains(alias);
            let vals = ::regex::Regex::new(r":primitives/Int ([12])\b")
                .unwrap()
                .captures_iter(&o.stdout)
                .map(|c| c[1].parse::<i32>().unwrap())
                .collect::<Vec<_>>();
            let immediate = vals.last().copied().unwrap_or(0);
            let earlier = vals.get(vals.len().saturating_sub(2)).copied().unwrap_or(0);
            ev.leg(
                &format!("AL {variant} session/refusal"),
                o.status.success()
                    && vals.first() == Some(&1)
                    && if refused {
                        !saved.contains(alias) && t.contains("Error") && vals.ends_with(&[1, 1])
                    } else {
                        e::clean(&t) && vals.len() >= 3 && vals[vals.len() - 2] == immediate
                    },
                &o,
            );
            let o = restart(o, no_cache, "(k)\n(j)");
            ev.leg(
                &format!("AL {variant} restart no_cache={no_cache}"),
                answer(&o, "repl", if refused { 1 } else { earlier })
                    && e::value(e::turn(&o, 0), if refused { 1 } else { earlier })
                    && e::value(e::turn(&o, 1), if refused { 1 } else { immediate })
                    && o.stdout
                        .matches(&format!(
                            ":primitives/Int {}",
                            if refused { 1 } else { immediate }
                        ))
                        .count()
                        == 2,
                &o,
            );
            let o = o
                .run_again()
                .file(
                    "entry.cl",
                    "(import [user [k]])\n(defn main [] (primitives/pure (k)))\n",
                )
                .run("entry.cl")
                .output();
            ev.leg(
                &format!("AL {variant} saved file run"),
                answer(&o, "run", if refused { 1 } else { earlier }),
                &o,
            );
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.11.2.1 — AL3: an alias only leads a path; it cannot replace a full path's inner child, including a type path.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-types/src/resolve.rs::substitute_module_alias found=S130 owner=/arch
#[test]
fn s130_al3_alias_cannot_capture_inner_component_of_full_path() {
    let mut ev = e::Evidence::default();
    for (label, alias, expr, n) in [
        ("full", "(import [(x.b a) []])", "(p.a/c)", 5),
        (
            "import-control",
            "(import [(x.b a) []])\n(import [p.a [c]])",
            "(c)",
            5,
        ),
        ("z-control", "(import [(x.b z) []])", "(p.a/c)", 5),
        ("none-control", "", "(p.a/c)", 5),
        ("short-control", "(import [(x.b a) []])", "(a/c)", 2),
        (
            "type",
            "(import [(x.b a) []])",
            "(let [v :p.a/T (p.a/T 5)] (p.a/get v))",
            5,
        ),
    ] {
        for mode_name in ["run", "link", "repl"] {
            let source = format!(
                "(mod a)\n{alias}\n(defn k [] {expr})\n(defn main [] (primitives/pure (k)))\n"
            );
            let cr=e::bare().file("p.cl",&source).file("p/a.cl","(defn c [] 5)\n(deftype T [:primitives/Int n])\n(defn get [:T x] (match x [(T n) n]))\n")
                .file("x.cl","(mod b)\n").file("x/b.cl","(defn c [] 2)\n(deftype T [:primitives/Int n])\n(defn get [:T x] 2)\n");
            let cr = if mode_name == "repl" {
                cr.cli_flag("p.cl")
            } else {
                cr
            };
            let o = mode(cr, mode_name, "p.cl", "(k)");
            ev.leg(
                &format!("AL3 {label} {mode_name}"),
                answer(&o, mode_name, n),
                &o,
            );
        }
    }
    ev.finish();
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2.1 — MC1 standing cell: refuse without saving or accept and open again; Q-0085 does not change this.
// defect: class=mode-divergence locus=src/process_form/macro_clause.rs found=S130 owner=/dev
// Exact refusal expectations wait for Q-0085.
#[test]
fn s130_mc1_accepted_macro_cannot_lock_the_next_start() {
    let mut ev = e::Evidence::default();
    for no_cache in [false, true] {
        let o=e::bare().stdin("(defn h [x] :macros/Sexp x)\n/sh cp user.cl before.cl\n(defmacro m [a] (h a))\n(m 7)\n/quit\n").output();
        let refused = !o.read_tmp("user.cl").contains("defmacro");
        ev.leg(
            "MC1 standing initial",
            o.status.success()
                && if refused {
                    e::preserved(&o) && e::turn(&o, 2).contains("Error")
                } else {
                    e::value(&o.stdout, 7)
                },
            &o,
        );
        let o = restart(o, no_cache, if refused { "919191" } else { "(m 7)" });
        ev.leg(
            &format!("MC1 standing restart no_cache={no_cache}"),
            answer(&o, "repl", if refused { 919191 } else { 7 }),
            &o,
        );
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2 — §35 row 4: recursively extract fresh bodies and retain each parent's surrounding bytes.
// defect: class=authored-order-loss locus=src/process_form/dependency.rs::rewrite_parent_inline_mod found=S130 owner=/dev
#[test]
fn s130_mi_imported_inline_extraction_preserves_each_file() {
    let mut ev = e::Evidence::default();
    for mode_name in ["run", "link"] {
        for route in ["import", "qualified", "inner-import"] {
            if !e::full_starts() && route != "qualified" {
                continue;
            }
            let count = if e::full_starts() { 15 } else { 1 };
            eprintln!("MI4 one worker {mode_name} route={route} fresh={count}");
            for start in 0..count {
                let cr = imported_inline_project(3, route, false, false, mode_name)
                    .cli_flag("--priority-workers")
                    .cli_flag("1");
                let o = if mode_name == "run" {
                    cr.run("driver.cl").output()
                } else {
                    cr.link_then_run("driver.cl").output()
                };
                let files = ["p/ii.cl", "p/ii/jj.cl", "p/ii/jj/kk.cl"]
                    .iter()
                    .all(|p| o.tmp_exists(p));
                ev.leg(
                    &format!("MI4 one worker {mode_name} route={route} fresh={start}"),
                    answer(&o, mode_name, 4) && files,
                    &o,
                );
            }
        }
    }
    for mode_name in ["run", "link"] {
        let source = ";; outer\n(mod ii\n;; middle\n(mod jj\n;; inner\n(mod kk (defn c [] 4))\n)\n)\n(defn main [] (primitives/pure (p.ii.jj.kk/c)))\n";
        let cr = e::bare().file("p.cl", source);
        let mut o = if mode_name == "run" {
            cr.run("p.cl").output()
        } else {
            cr.link("p.cl")
                .cli_flag("-o")
                .cli_flag("entry-probe")
                .output()
        };
        if mode_name == "link" && o.status.success() {
            let exec = std::process::Command::new(o.tmpdir.join("entry-probe"))
                .current_dir(&o.tmpdir)
                .output()
                .unwrap();
            o.status = exec.status;
            o.stdout.push_str(&String::from_utf8_lossy(&exec.stdout));
            o.stderr.push_str(&String::from_utf8_lossy(&exec.stderr));
        }
        ev.leg(
            &format!("MI fresh three levels {mode_name} value"),
            answer(&o, mode_name, 4),
            &o,
        );
        for path in ["p.cl", "p/ii.cl", "p/ii/jj.cl", "p/ii/jj/kk.cl"] {
            eprintln!(
                "MI recursive {mode_name} {path}: {:?}",
                std::fs::read_to_string(o.tmpdir.join(path))
            );
        }
        ev.leg(
            "MI recursive files",
            ["p.cl", "p/ii.cl", "p/ii/jj.cl", "p/ii/jj/kk.cl"]
                .iter()
                .all(|path| o.tmp_exists(path))
                && o.read_tmp("p.cl")
                    == ";; outer\n(mod ii)\n(defn main [] (primitives/pure (p.ii.jj.kk/c)))\n"
                && o.read_tmp("p/ii.cl") == "\n;; middle\n(mod jj)\n"
                && o.read_tmp("p/ii/jj.cl") == "\n;; inner\n(mod kk)\n"
                && o.read_tmp("p/ii/jj/kk.cl").trim() == "(defn c [] 4)",
            &o,
        );
        let control = mode(
            e::bare()
                .file(
                    "p.cl",
                    "(mod ii)\n(defn main [] (primitives/pure (p.ii.jj.kk/c)))\n",
                )
                .file("p/ii.cl", "(mod jj)\n")
                .file("p/ii/jj.cl", "(mod kk)\n")
                .file("p/ii/jj/kk.cl", "(defn c [] 4)\n"),
            mode_name,
            "p.cl",
            "",
        );
        ev.leg(
            &format!("MI pre-extracted three-level control {mode_name}"),
            answer(&control, mode_name, 4),
            &control,
        );
    }
    for depth in 1..=4 {
        let names = ["ii", "jj", "kk", "ll"];
        let qualified = format!("p.{}", names[..depth].join("."));
        for mode_name in ["run", "link", "repl"] {
            for route in ["import", "qualified", "inner-import"] {
                for no_cache in [false, true] {
                    for extracted in [false, true] {
                        if !e::full_starts()
                            && (depth != 3 || route != "qualified" || no_cache || extracted)
                        {
                            continue;
                        }
                        let cr =
                            imported_inline_project(depth, route, no_cache, extracted, mode_name);
                        let input = if route == "qualified" {
                            format!("({qualified}/c)\n/quit\n")
                        } else {
                            "(import [p []])\n(p/main)\n/quit\n".to_string()
                        };
                        let mut o = match mode_name {
                            "run" => cr.run("driver.cl").output(),
                            "link" => cr.link_then_run("driver.cl").output(),
                            _ => cr.stdin(&input).output(),
                        };
                        for again in [false, true] {
                            if again {
                                if no_cache && mode_name == "link" {
                                    // The case owns this regenerable cache. Link requires caching enabled;
                                    // removing its cache gives the corresponding cold-start leg.
                                    let cache = o.tmpdir.join(".cranelisp-cache");
                                    if cache.exists() {
                                        std::fs::remove_dir_all(cache).unwrap();
                                    }
                                }
                                let mut cr = o.run_again();
                                if no_cache && mode_name != "link" {
                                    cr = cr.cli_flag("--no-cache");
                                }
                                o = match mode_name {
                                    "run" => cr.run("driver.cl").output(),
                                    "link" => cr.link_then_run("driver.cl").output(),
                                    _ => cr.stdin(&input).output(),
                                };
                            }
                            ev.leg(&format!("MI4 imported depth={depth} {mode_name} route={route} no_cache={no_cache} extracted={extracted} again={again}"),
                                answer(&o,mode_name,4) && (mode_name!="link" || o.linked_execution_elapsed.is_some()),&o);
                        }
                    }
                }
            }
        }
    }
    ev.finish();
}

// spec: repl/spec/14-file-watching.md §14.2; spec/08-modules.md §8.2.2 — §35 row 9 second leg, Q-0086 B: the inline body wins over the simultaneous child edit.
// defect: class=silent-accept locus=src/session_v4/lifecycle.rs::run_reload_plan found=S130 owner=/dev
#[test]
fn s130_mi_parent_inline_body_replaces_simultaneous_child_save() {
    const PARENT: &str = "(mod jj (defn c [] 4))\n(defn k [] (p.jj/c))\n";
    const CHILD: &str = ";; external child\n(defn c [] 8)\n";
    let mut ev = e::Evidence::default();
    for earlier in [false, true] {
        let mut stages = vec![Stage::Line("(import [p [k]])"), Stage::Line("(k)")];
        if earlier {
            stages.extend([
                Stage::Write("p/jj.cl", CHILD.as_bytes()),
                Stage::Line(""),
                Stage::Line("(k)"),
            ]);
        }
        stages.push(Stage::Write("p.cl", PARENT.as_bytes()));
        if !earlier {
            stages.push(Stage::Write("p/jj.cl", CHILD.as_bytes()));
        }
        stages.extend([
            Stage::Line(""),
            Stage::Line("(k)"),
            Stage::Line("818181"),
            Stage::Line("/sh true"),
            Stage::Line("919191"),
            Stage::Line("/quit"),
        ]);
        let mut o = e::bare()
            .file("p.cl", "(mod jj)\n(defn k [] (p.jj/c))\n")
            .file("p/jj.cl", "(defn c [] 3)\n")
            .staged_output(&stages);
        ev.leg(
            &format!("row9b earlier={earlier} setup"),
            e::value(&o.stdout, 3),
            &o,
        );
        if earlier {
            ev.leg(
                "row9b child changed one poll earlier",
                e::value(&o.stdout, 8),
                &o,
            );
        }
        ev.leg(
            &format!("row9b earlier={earlier} body answer"),
            e::value(&o.stdout, 4),
            &o,
        );
        ev.leg(
            &format!("row9b earlier={earlier} child body bytes"),
            o.read_tmp("p/jj.cl").trim() == "(defn c [] 4)",
            &o,
        );
        ev.leg(
            &format!("row9b earlier={earlier} parent bytes"),
            o.read_tmp("p.cl") == "(mod jj)\n(defn k [] (p.jj/c))\n",
            &o,
        );
        let quiet = super::helpers::e2e::marked_repl_turn(&o);
        ev.leg(
            &format!("row9b earlier={earlier} next poll quiet unlocked"),
            !quiet.contains("[updated:") && e::clean(quiet) && e::value(&o.stdout, 919191),
            &o,
        );
        for no_cache in [false, true] {
            let cr = if no_cache {
                o.run_again().cli_flag("--no-cache")
            } else {
                o.run_again()
            };
            let next = cr.stdin("(k)\n/quit\n").output();
            ev.leg(
                &format!("row9b earlier={earlier} restart no_cache={no_cache}"),
                answer(&next, "repl", 4),
                &next,
            );
            o = next;
        }
    }
    ev.finish();
}

#[cfg(unix)]
fn readonly(root: &std::path::Path, paths: &[&str], read_only: bool) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    for path in paths {
        std::fs::set_permissions(
            root.join(path),
            std::fs::Permissions::from_mode(if read_only { 0o444 } else { 0o644 }),
        )
        .map_err(|err| err.to_string())?;
    }
    Ok(())
}

// spec: spec/08-modules.md §8.2.2 — §35 row 13: a later write failure restores earlier files; a replaced child requires its parent's rewrite to succeed.
// defect: class=partial-record-update locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[cfg(unix)]
#[test]
fn s130_mi_file_extraction_write_failure_restores_previous_bytes() {
    let mut ev = e::Evidence::default();
    for mode_name in ["run", "link"] {
        for (label, source, blocked) in [
            (
                "second-child",
                "(mod aa (defn c [] 4))\n(mod bb (defn c [] 5))\n(defn main [] (primitives/pure 4))\n",
                "p/bb.cl",
            ),
            (
                "parent",
                "(mod aa (defn c [] 4))\n(defn main [] (primitives/pure 4))\n",
                "p.cl",
            ),
        ] {
            let cr = e::bare()
                .file("p.cl", source)
                .file("p/aa.cl", "(defn c [] 3)\n")
                .file("p/bb.cl", "(defn c [] 3)\n");
            readonly(&cr.tmpdir_path(), &[blocked], true).unwrap();
            let o = mode(cr, mode_name, "p.cl", "");
            readonly(&o.tmpdir, &[blocked], false).unwrap();
            ev.leg(
                &format!("MI write failure {label} {mode_name}"),
                o.status.code() == Some(1)
                    && e::text(&o).contains("p")
                    && o.read_tmp("p.cl") == source
                    && o.read_tmp("p/aa.cl") == "(defn c [] 3)\n"
                    && o.read_tmp("p/bb.cl") == "(defn c [] 3)\n",
                &o,
            );
        }
        let source = "(mod aa (defn c [] 3))\n(defn main [] (primitives/pure (p.aa/c)))\n";
        let cr = e::bare()
            .file("p.cl", source)
            .file("p/aa.cl", ";; keep\n(defn c [] 3)\n");
        readonly(&cr.tmpdir_path(), &["p.cl"], true).unwrap();
        let o = mode(cr, mode_name, "p.cl", "");
        readonly(&o.tmpdir, &["p.cl"], false).unwrap();
        ev.leg(
            &format!("MI readonly differing comments refusal {mode_name}"),
            o.status.code() == Some(1)
                && e::text(&o).contains("Permission denied")
                && o.read_tmp("p.cl") == source
                && o.read_tmp("p/aa.cl") == ";; keep\n(defn c [] 3)\n",
            &o,
        );
    }
    ev.finish();
}

fn imported_inline_project(
    depth: usize,
    route: &str,
    no_cache: bool,
    extracted: bool,
    mode_name: &str,
) -> Cranelisp {
    let names = ["ii", "jj", "kk", "ll"];
    let qualified = format!("p.{}", names[..depth].join("."));
    let mut body = "(defn c [] 4)".to_string();
    for name in names[..depth].iter().rev() {
        body = format!("(mod {name} {body})");
    }
    let mut cr = e::bare();
    if no_cache && mode_name != "link" {
        cr = cr.cli_flag("--no-cache");
    }
    let ending = if route == "inner-import" {
        format!("(import [{qualified} [c]])\n(defn main [] (primitives/pure (c)))\n")
    } else {
        format!("(defn main [] (primitives/pure ({qualified}/c)))\n")
    };
    cr = cr.file(
        "p.cl",
        &format!("{}\n{ending}", if extracted { "(mod ii)" } else { &body }),
    );
    let driver = if route == "qualified" {
        format!("(defn main [] (primitives/pure ({qualified}/c)))\n")
    } else {
        "(import [p []])\n(defn main [] (p/main))\n".to_string()
    };
    cr = cr.file("driver.cl", &driver);
    if extracted {
        for level in 1..=depth {
            let path = format!("p/{}.cl", names[..level].join("/"));
            let text = if level == depth {
                "(defn c [] 4)\n".to_string()
            } else {
                format!("(mod {})\n", names[level])
            };
            cr = cr.file(&path, &text);
        }
    }

    cr
}

fn refused_load_second_answer(siblings: bool, workers: usize) {
    let count = if e::full_starts() { 150 } else { 10 };
    eprintln!(
        "DL5 siblings={siblings} workers={workers} fresh={count} full={}",
        e::full_starts()
    );
    let mut ev = e::Evidence::default();
    let mut silent = 0;
    let mut panicked = 0;
    for i in 0..count {
        let mut cr = e::bare()
            .cli_flag("--no-cache")
            .cli_flag("--priority-workers")
            .cli_flag(&workers.to_string())
            .file("p.cl", "(mod ii)\n(defn main [] (p.ii.jj.kk/c))\n")
            .file("p/ii/jj.cl", "(mod zz)\n(defn j0 [] 0)\n")
            .file("p/ii/jj/zz.cl", "(defn z0 [] 0)\n");
        let mut ii = String::new();
        if siblings {
            for k in 0..6 {
                ii.push_str(&format!("(mod k{k})\n"));
                cr = cr.file(&format!("p/ii/k{k}.cl"), &format!("(defn a{k} [] 0)\n"));
            }
        }
        ii.push_str("(mod jj)\n");
        let o = cr
            .file("p/ii.cl", &ii)
            .timeout(std::time::Duration::from_secs(10))
            .stdin("(p/main)\n(primitives/add-i64 40 2)\n/quit\n")
            .output_until_answer(":primitives/Int 42");
        let label = format!("DL5 siblings={siblings} workers={workers} start={i}");
        let answered = e::value(&o.stdout, 42) && o.elapsed <= std::time::Duration::from_secs(10);
        let no_panic = !e::text(&o).contains("panicked");
        silent += usize::from(!answered);
        panicked += usize::from(!no_panic);
        ev.leg(
            &format!("{label} no start is silent (42 within 10s)"),
            answered,
            &o,
        );
        ev.leg(&format!("{label} no start writes panicked"), no_panic, &o);
        ev.leg(
            &format!("{label} first refusal names missing child"),
            e::text(&o).contains("p.ii.jj.kk"),
            &o,
        );
    }
    eprintln!(
        "DL5 COUNTS siblings={siblings} workers={workers} starts={count} silent={silent} panicked={panicked}"
    );
    ev.finish();
}

// spec: spec/08-modules.md §8.10.2; design/int/s130-src-defects.md §40 — DL5: a failed file load leaves the second turn answerable.
// defect: class=lost-wakeup locus=src/eval.rs::refuse_turn_load found=S130 owner=/dev
#[test]
fn s130_dl5_plain_one_worker_second_answer() {
    refused_load_second_answer(false, 1);
}

// spec: spec/08-modules.md §8.10.2; design/int/s130-src-defects.md §40 — DL5: four workers settle before discarding a failed load.
// defect: class=lost-wakeup locus=src/eval.rs::refuse_turn_load found=S130 owner=/dev
#[test]
fn s130_dl5_plain_four_workers_second_answer() {
    refused_load_second_answer(false, 4);
}

// spec: spec/08-modules.md §8.10.2; design/int/s130-src-defects.md §40 — DL5: declared siblings do not strand the next turn with one worker.
// defect: class=lost-wakeup locus=src/eval.rs::refuse_turn_load found=S130 owner=/dev
#[test]
fn s130_dl5_siblings_one_worker_second_answer() {
    refused_load_second_answer(true, 1);
}

// spec: spec/08-modules.md §8.10.2; design/int/s130-src-defects.md §40 — DL5: declared siblings do not strand the next turn with four workers.
// defect: class=lost-wakeup locus=src/eval.rs::refuse_turn_load found=S130 owner=/dev
#[test]
fn s130_dl5_siblings_four_workers_second_answer() {
    refused_load_second_answer(true, 4);
}

fn imported_inline_attempt(
    cr: Cranelisp,
    mode_name: &str,
    input: &str,
    four: bool,
) -> Result<CrOutput, super::helpers::e2e::CrError> {
    let cr = if four {
        e::four_workers(cr)
    } else {
        cr.cli_flag("--priority-workers").cli_flag("1")
    };
    let cr = cr.timeout(std::time::Duration::from_secs(3));
    match mode_name {
        "run" => cr.run("driver.cl").try_output(),
        "link" => cr.link_then_run("driver.cl").try_output(),
        _ => Ok(cr
            .timeout(std::time::Duration::from_secs(10))
            .stdin(input)
            .output_until_answer(":primitives/Int 42")),
    }
}

fn imported_inline_four(depth: usize, mode_name: &str) {
    let mut ev = e::Evidence::default();
    let names = ["ii", "jj", "kk", "ll"];
    let qualified = format!("p.{}", names[..depth].join("."));
    for route in ["import", "qualified", "inner-import"] {
        for extracted in [false, true] {
            let input = if route == "qualified" {
                format!("({qualified}/c)\n(primitives/add-i64 40 2)\n/quit\n")
            } else {
                "(import [p []])\n(p/main)\n(primitives/add-i64 40 2)\n/quit\n".to_string()
            };
            let label = format!("MI4 four depth={depth} {mode_name} {route} extracted={extracted}");
            let make = || imported_inline_project(depth, route, false, extracted, mode_name);
            if depth >= 3 {
                for (control_depth, four) in [(depth, false), (2, true)] {
                    if !four && mode_name != "repl" {
                        continue;
                    }
                    let control_input = if route == "qualified" {
                        format!(
                            "(p.{}/c)\n(primitives/add-i64 40 2)\n/quit\n",
                            names[..control_depth].join(".")
                        )
                    } else {
                        input.clone()
                    };
                    let cr =
                        imported_inline_project(control_depth, route, false, extracted, mode_name);
                    match imported_inline_attempt(cr, mode_name, &control_input, four) {
                        Ok(o) => ev.leg(
                            &format!("{label} control depth={control_depth} four={four}"),
                            if mode_name == "repl" {
                                e::clean(&e::text(&o)) && e::value(&o.stdout, 4)
                            } else {
                                answer(&o, mode_name, 4)
                            },
                            &o,
                        ),
                        Err(err) => ev.problem(&format!("{label} control"), &err.to_string()),
                    }
                }
            }
            let mut warm = None;
            for cached in [false, true] {
                let mut panics = 0;
                let mut timeouts = 0;
                let mut answers = 0;
                let count = e::start_count(cached);
                for i in 0..count {
                    let cr = if cached {
                        // A timed-out capture owns and drops its temporary project.
                        // Re-prime a new project before trying another cached start.
                        if warm.is_none() {
                            match imported_inline_attempt(make(), mode_name, &input, true) {
                                Ok(o) => warm = Some(o.run_again()),
                                Err(err) => {
                                    ev.problem(
                                        &format!("{label} cache seed for {i}"),
                                        &err.to_string(),
                                    );
                                    continue;
                                }
                            }
                        }
                        warm.take().unwrap()
                    } else {
                        make()
                    };
                    match imported_inline_attempt(cr, mode_name, &input, true) {
                        Ok(o) => {
                            if depth >= 3 || mode_name == "repl" {
                                let no_panic = !e::text(&o).contains("panicked");
                                panics += usize::from(!no_panic);
                                ev.leg(
                                    &format!(
                                        "MI5 {label} cached={cached} start={i} no worker panic"
                                    ),
                                    no_panic,
                                    &o,
                                );
                                let answered = mode_name != "repl"
                                    || (e::value(&o.stdout, 42)
                                        && o.elapsed <= std::time::Duration::from_secs(10));
                                timeouts += usize::from(!answered);
                                ev.leg(&format!("MI6 {label} cached={cached} start={i} second answer within bound"), answered, &o);
                            }
                            let accepted = if mode_name == "repl" {
                                e::clean(&e::text(&o)) && e::value(&o.stdout, 4)
                            } else {
                                answer(&o, mode_name, 4)
                            };
                            answers += usize::from(accepted);
                            let files = (1..=depth).all(|level| {
                                let path = format!("p/{}.cl", names[..level].join("/"));
                                let expected = if level == depth {
                                    "(defn c [] 4)".to_string()
                                } else {
                                    format!("(mod {})", names[level])
                                };
                                o.tmp_exists(&path) && o.read_tmp(&path).trim() == expected
                            });
                            if !files {
                                eprintln!(
                                    "{label} file transcript: {:?}",
                                    (1..=depth)
                                        .map(|level| {
                                            let path = format!("p/{}.cl", names[..level].join("/"));
                                            let contents =
                                                std::fs::read_to_string(o.tmpdir.join(&path));
                                            (path, contents)
                                        })
                                        .collect::<Vec<_>>()
                                );
                            }
                            ev.leg(
                                &format!("{label} cached={cached} start={i}"),
                                accepted
                                    && files
                                    && (mode_name != "link"
                                        || o.linked_execution_elapsed.is_some()),
                                &o,
                            );
                            warm = Some(o.run_again());
                        }
                        Err(err) => {
                            use super::helpers::e2e::CrError;
                            match &err {
                                CrError::TimeoutCaptured { stderr, .. } => {
                                    timeouts += 1;
                                    let panic = stderr.contains("panicked");
                                    panics += usize::from(panic);
                                    if depth >= 3 {
                                        if panic {
                                            ev.problem(
                                                &format!("MI5 {label} cached={cached} start={i}"),
                                                stderr,
                                            );
                                        } else {
                                            eprintln!(
                                                "GREEN MI5 {label} cached={cached} start={i} no worker panic"
                                            );
                                        }
                                    }
                                    ev.problem(
                                        &format!("MI6 {label} cached={cached} start={i}"),
                                        &err.to_string(),
                                    );
                                }
                                CrError::Timeout(_) => {
                                    timeouts += 1;
                                    ev.problem(
                                        &format!("MI6 {label} cached={cached} start={i}"),
                                        &err.to_string(),
                                    );
                                }
                                _ => ev.problem(
                                    &format!("{label} harness cached={cached} start={i}"),
                                    &err.to_string(),
                                ),
                            }
                        }
                    }
                }
                eprintln!(
                    "MI COUNTS {label} cached={cached} attempts={} answers={answers} panics={panics} timeouts={timeouts}",
                    count
                );
            }
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2 — MI4 and §35 row 4: 1 extracted levels preserve files and value with four workers in run.
// defect: class=silent-accept locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[test]
fn s130_mi4_four_workers_depth1_run() {
    imported_inline_four(1, "run");
}

// spec: spec/08-modules.md §8.2.2 — MI4 and §35 row 4: 1 extracted levels preserve files and value with four workers in link.
// defect: class=silent-accept locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[test]
fn s130_mi4_four_workers_depth1_link() {
    imported_inline_four(1, "link");
}

// spec: spec/08-modules.md §8.2.2 — MI4 and §35 row 4: 1 extracted levels preserve files and value with four workers in repl.
// defect: class=silent-accept locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[test]
fn s130_mi4_four_workers_depth1_repl() {
    imported_inline_four(1, "repl");
}

// spec: spec/08-modules.md §8.2.2 — MI4 and §35 row 4: 2 extracted levels preserve files and value with four workers in run.
// defect: class=silent-accept locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[test]
fn s130_mi4_four_workers_depth2_run() {
    imported_inline_four(2, "run");
}

// spec: spec/08-modules.md §8.2.2 — MI4 and §35 row 4: 2 extracted levels preserve files and value with four workers in link.
// defect: class=silent-accept locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[test]
fn s130_mi4_four_workers_depth2_link() {
    imported_inline_four(2, "link");
}

// spec: spec/08-modules.md §8.2.2 — MI4 and §35 row 4: 2 extracted levels preserve files and value with four workers in repl.
// defect: class=silent-accept locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[test]
fn s130_mi4_four_workers_depth2_repl() {
    imported_inline_four(2, "repl");
}

// spec: spec/08-modules.md §8.2.2 — MI4 and §35 row 4: 3 extracted levels preserve files and value with four workers in run.
// defect: class=silent-accept locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[test]
fn s130_mi4_four_workers_depth3_run() {
    imported_inline_four(3, "run");
}

// spec: spec/08-modules.md §8.2.2 — MI4 and §35 row 4: 3 extracted levels preserve files and value with four workers in link.
// defect: class=silent-accept locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[test]
fn s130_mi4_four_workers_depth3_link() {
    imported_inline_four(3, "link");
}

// spec: spec/08-modules.md §8.2.2 — MI4 and §35 row 4: 3 extracted levels preserve files and value with four workers in repl.
// defect: class=silent-accept locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[test]
fn s130_mi4_four_workers_depth3_repl() {
    imported_inline_four(3, "repl");
}

// spec: spec/08-modules.md §8.2.2 — MI4 and §35 row 4: 4 extracted levels preserve files and value with four workers in run.
// defect: class=silent-accept locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[test]
fn s130_mi4_four_workers_depth4_run() {
    imported_inline_four(4, "run");
}

// spec: spec/08-modules.md §8.2.2 — MI4 and §35 row 4: 4 extracted levels preserve files and value with four workers in link.
// defect: class=silent-accept locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[test]
fn s130_mi4_four_workers_depth4_link() {
    imported_inline_four(4, "link");
}

// spec: spec/08-modules.md §8.2.2 — MI4 and §35 row 4: 4 extracted levels preserve files and value with four workers in repl.
// defect: class=silent-accept locus=src/process_form/dependency.rs::write_inline_mod_to_disk found=S130 owner=/dev
#[test]
fn s130_mi4_four_workers_depth4_repl() {
    imported_inline_four(4, "repl");
}

// spec: spec/08-modules.md §8.2.2 — §35 row 2's typed leg, allocated to Q-0087 with part P.
#[test]
fn s130_mi_typed_equal_forms_replace_comments_keep_exact_bytes_q0087() {
    use std::os::unix::fs::MetadataExt;
    for original in [
        ";; authored child comment\n(defn c [] 4)\n",
        "(defn c [] 4)",
    ] {
        let cr = e::bare().user("(mod jj)\n").file("user/jj.cl", original);
        let inode = std::fs::metadata(cr.tmpdir_path().join("user/jj.cl"))
            .unwrap()
            .ino();
        let o = cr
            .stdin("(mod jj (defn c [] 4))\n(user.jj/c)\n/quit\n")
            .output();
        assert!(answer(&o, "repl", 4), "{}", e::text(&o));
        assert_eq!(o.read_tmp("user/jj.cl"), "(defn c [] 4)");
        if original == "(defn c [] 4)" {
            assert_eq!(
                std::fs::metadata(o.tmpdir.join("user/jj.cl"))
                    .unwrap()
                    .ino(),
                inode
            );
        }
    }
}

// spec: spec/08-modules.md §8.2.2 — §35 row 4's typed leg, allocated to Q-0087 with part P.
// defect: class=silent-accept locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_mi_typed_three_levels_reentered_q0087() {
    let o = e::bare().stdin("(mod ii (mod jj (mod kk (defn c [] 3))))\n(mod ii (mod jj (mod kk (defn c [] 4))))\n(user.ii.jj.kk/c)\n/quit\n").output();
    assert!(answer(&o, "repl", 4), "{}", e::text(&o));
    assert_eq!(o.read_tmp("user/ii.cl").trim(), "(mod jj)");
    assert_eq!(o.read_tmp("user/ii/jj.cl").trim(), "(mod kk)");
    assert_eq!(o.read_tmp("user/ii/jj/kk.cl").trim(), "(defn c [] 4)");
}

// spec: spec/08-modules.md §8.2.2 — WS11 / §13.129: unwritable parent and edited child give the same refusal with and without a cache.
#[cfg(unix)]
#[test]
fn s130_readonly_inline_parent_edited_child_cached_and_cold_agree() {
    let source = "(mod aa (defn c [] 4))\n(defn main [] (primitives/pure (p.aa/c)))\n";
    let cr = e::bare().file("p.cl", source);
    readonly(&cr.tmpdir_path(), &["p.cl"], true).unwrap();
    let seed = cr.run("p.cl").output();
    assert!(answer(&seed, "run", 4), "{}", e::text(&seed));
    assert_eq!(seed.read_tmp("p.cl"), source);
    let root = seed.tmpdir.clone();
    let cached = seed
        .run_again()
        .file("p/aa.cl", "(defn c [] 8)\n")
        .run("p.cl")
        .output();
    let cached_text = e::text(&cached);
    let cold = cached
        .run_again()
        .cli_flag("--no-cache")
        .run("p.cl")
        .output();
    readonly(&root, &["p.cl"], false).unwrap();
    assert_eq!(cold.status.code(), Some(1));
    assert!(cached_text.contains("Permission denied"), "{cached_text}");
    assert_eq!(cached_text, e::text(&cold));
    assert_eq!(cold.read_tmp("p.cl"), source);
    assert_eq!(cold.read_tmp("p/aa.cl"), "(defn c [] 8)\n");
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.4 — §35 row 13's typed leg, allocated to Q-0087 with part P.
// defect: class=silent-accept locus=src/process_form/dependency.rs found=S130 owner=/dev
#[cfg(unix)]
#[test]
fn s130_mi_typed_second_child_write_failure_keeps_old_bytes_q0087() {
    let cr = e::bare()
        .user("(mod ii)\n")
        .file("user/ii.cl", "(mod aa)\n(mod bb)\n")
        .file("user/ii/aa.cl", "(defn c [] 3)\n")
        .file("user/ii/bb.cl", "(defn c [] 3)\n");
    readonly(&cr.tmpdir_path(), &["user/ii/bb.cl"], true).unwrap();
    let o = cr.stdin("(mod ii (mod aa (defn c [] 4)) (mod bb (defn c [] 5)))\n818181\n(user.ii.aa/c)\n(user.ii.bb/c)\n/quit\n").output();
    assert!(
        e::value(&o.stdout, 818181)
            && o.stdout.matches(":primitives/Int 3").count() == 2
            && !e::text(&o).contains("[errors:"),
        "{}",
        e::text(&o)
    );
    readonly(&o.tmpdir, &["user/ii/bb.cl"], false).unwrap();
    assert_eq!(o.read_tmp("user/ii/aa.cl"), "(defn c [] 3)\n");
    assert_eq!(o.read_tmp("user/ii/bb.cl"), "(defn c [] 3)\n");
    assert!(
        e::text(&o).contains("Permission denied") && e::text(&o).contains("bb"),
        "{}",
        e::text(&o)
    );
}

// ---------------------------------------------------------------------------
// VC1 to VC10: a `mod` typed or saved over a declared child.
// QA: tests/plan/s130-evidence-delta.md §13.217 items 6, 7 and 9.
// ---------------------------------------------------------------------------

const VC_SETTLE: std::time::Duration = std::time::Duration::from_millis(400);
/// A module that calls the child, so it compiles while the child is public.
const VC_OTHER: &str = "(defn w [] (user.jj/c))\n";

/// Restarts a project with the cache, then without, and judges each start.
fn vc_restarts(
    ev: &mut e::Evidence,
    label: &str,
    mut o: CrOutput,
    expr: &str,
    accept: impl Fn(&CrOutput) -> bool,
) -> CrOutput {
    for no_cache in [false, true] {
        o = restart(o, no_cache, expr);
        ev.leg(
            &format!("{label}: restart no_cache={no_cache}"),
            accept(&o),
            &o,
        );
    }
    o
}

/// The reply refuses the form and blames the parent's file.
fn vc_refused(reply: &str, file: &str) -> bool {
    reply.contains("Error") && reply.contains(file)
}

// spec: spec/08-modules.md §8.2.2, §8.2.3 — VC1, VC2, VC9: a typed body is refused when its parent's file holds the old body, does not parse or cannot be read, and no file changes.
// defect: class=lost-update locus=src/session_v4/lifecycle.rs::changed_visibility found=S130 owner=/dev
#[cfg(unix)]
#[test]
fn s130_vc1_vc2_parent_text_that_cannot_take_the_form() {
    let mut ev = e::Evidence::default();
    let uncut = "(mod jj (defn c [] 3))\n";

    // (a) VC1: the parent was read-only at the start, so its body was not cut.
    let cr = e::bare().file("user.cl", uncut);
    readonly(&cr.tmpdir_path(), &["user.cl"], true).unwrap();
    let o = cr.staged_output(&[
        Stage::Line("(user.jj/c)"),
        Stage::Line("/sh cp user/jj.cl child.before"),
        Stage::Observe(|root| readonly(root, &["user.cl"], false)),
        Stage::Line("(mod jj (defn c [] 4))"),
        Stage::Line("/quit"),
    ]);
    ev.leg(
        "VC1 the form is refused and both files keep their bytes",
        e::value(e::turn(&o, 0), 3)
            && vc_refused(e::turn(&o, 2), "user.cl")
            && o.read_tmp("user.cl") == uncut
            && o.read_tmp("user/jj.cl") == o.read_tmp("child.before"),
        &o,
    );
    vc_restarts(&mut ev, "VC1", o, "(user.jj/c)", |o| answer(o, "repl", 3));

    // (b) VC2: a save has left the parent's text unparseable.
    let broken = "(defn a [] (1\n(mod jj)\n";
    let mended = "(defn a [] 1)\n(mod jj)\n";
    let o = e::bare()
        .file("user.cl", mended)
        .file("user/jj.cl", "(defn c [] 3)\n")
        .file("other.cl", VC_OTHER)
        .staged_output(&[
            Stage::Line("(other/w)"),
            Stage::Write("user.cl", broken.as_bytes()),
            Stage::Wait(VC_SETTLE),
            Stage::Line(""),
            Stage::Line("(mod- jj (defn c [] 4))"),
            Stage::Line("/sh cp user.cl parent.refused"),
            Stage::Line("/sh cp user/jj.cl child.refused"),
            Stage::Write("user.cl", mended.as_bytes()),
            Stage::Wait(VC_SETTLE),
            Stage::Line(""),
            Stage::Line("(mod- jj (defn c [] 4))"),
            Stage::Line("/sh cp user.cl parent.private"),
            Stage::Line("(other/w)"),
            Stage::Line("(mod jj)"),
            Stage::Line("(other/w)"),
            Stage::Line("/quit"),
        ]);
    ev.leg(
        "VC2 the form is refused and both files keep their bytes",
        e::value(e::turn(&o, 0), 3)
            && vc_refused(e::turn(&o, 2), "user.cl")
            && o.read_tmp("parent.refused") == broken
            && o.read_tmp("child.refused") == "(defn c [] 3)\n",
        &o,
    );
    let private = o.read_tmp("parent.private");
    ev.leg(
        "VC2 the mended parent takes one private declaration",
        private.matches("(mod").count() == 1
            && private.contains("(mod- jj)")
            && !e::value(e::turn(&o, 8), 4),
        &o,
    );
    ev.leg(
        "VC2 the child is public again",
        e::value(e::turn(&o, 10), 4) && o.read_tmp("user.cl") == mended,
        &o,
    );
    vc_restarts(&mut ev, "VC2", o, "(other/w)", |o| answer(o, "repl", 4));

    // (c) VC9: the parent cannot be read at the start.
    for head in ["mod", "mod-"] {
        for child in [None, Some("(defn c [] 9)\n")] {
            use std::os::unix::fs::PermissionsExt;
            let mut cr = e::bare().file("user.cl", uncut);
            if let Some(text) = child {
                cr = cr.file("user/jj.cl", text);
            }
            let parent = cr.tmpdir_path().join("user.cl");
            std::fs::set_permissions(&parent, std::fs::Permissions::from_mode(0o000)).unwrap();
            if std::fs::read(&parent).is_ok() {
                ev.problem(
                    "VC9 cannot detect",
                    "this user reads a file of mode 000, as root does; run as another user",
                );
                continue;
            }
            let form = format!("({head} jj (defn c [] 4))");
            let o = cr.staged_output(&[Stage::Line(&form), Stage::Line("/quit")]);
            readonly(&o.tmpdir, &["user.cl"], false).unwrap();
            let label = format!("VC9 {head} child={}", child.is_some());
            ev.leg(
                &format!("{label}: refused and both files keep their bytes"),
                vc_refused(e::turn(&o, 0), "user.cl")
                    && o.read_tmp("user.cl") == uncut
                    && match child {
                        Some(text) => o.read_tmp("user/jj.cl") == text,
                        None => !o.tmp_exists("user/jj.cl"),
                    },
                &o,
            );
            vc_restarts(&mut ev, &label, o, "(user.jj/c)", |o| answer(o, "repl", 3));
        }
    }
    let o = e::bare()
        .stdin("(mod jj (defn c [] 4))\n(user.jj/c)\n/quit\n")
        .output();
    ev.leg(
        "VC9 empty folder control",
        answer(&o, "repl", 4) && o.read_tmp("user.cl").contains("(mod jj)"),
        &o,
    );
    vc_restarts(&mut ev, "VC9 empty folder control", o, "(user.jj/c)", |o| {
        answer(o, "repl", 4)
    });
    ev.finish();
}

// spec: spec/08-modules.md §8.2.2, §8.2.3 — VC3: of two heads for one new child on one line, the last holds.
// defect: class=silent-accept locus=src/inline_mod.rs::split_at_save found=S130 owner=/dev
#[test]
fn s130_vc3_two_heads_in_one_turn_the_last_holds() {
    let mut ev = e::Evidence::default();
    for (line, declaration, public) in [
        ("(mod jj) (mod- jj)", "(mod- jj)", false),
        ("(mod- jj) (mod jj)", "(mod jj)", true),
    ] {
        let o = e::bare()
            .file("user/jj.cl", "(defn c [] 3)\n")
            .file("other.cl", VC_OTHER)
            .stdin(&format!("{line}\n(other/w)\n/quit\n"))
            .output();
        let judged = |reply: &str| {
            if public {
                e::value(reply, 3)
            } else {
                !e::value(reply, 3) && reply.contains("private")
            }
        };
        ev.leg(
            &format!("VC3 {line}: file and caller"),
            o.read_tmp("user.cl").trim() == declaration && judged(e::turn(&o, 1)),
            &o,
        );
        vc_restarts(&mut ev, &format!("VC3 {line}"), o, "(other/w)", |o| {
            judged(&e::text(o))
        });
    }
    ev.finish();
}

// spec: repl/spec/14-file-watching.md §14.5 — VC4: a child made private fails its outside caller alone, and the lock names that caller alone.
// defect: class=wrong-diagnostic locus=src/session_v4/lifecycle.rs::wait_unattempted found=S130 owner=/dev
#[test]
fn s130_vc4_only_the_caller_is_reported() {
    let o = e::bare()
        .user("(mod jj)\n")
        .file("user/jj.cl", "(mod kk)\n")
        .file("user/jj/kk.cl", "(defn d [] 7)\n")
        .file("other.cl", "(defn w [] (user.jj.kk/d))\n")
        .stdin("(other/w)\n(mod- jj)\n1\n(mod jj)\n(other/w)\n/quit\n")
        .output();
    let mut ev = e::Evidence::default();
    let (made_private, locked) = (e::turn(&o, 1), e::turn(&o, 2));
    ev.leg(
        "VC4 the caller alone is reported",
        e::value(e::turn(&o, 0), 7)
            && made_private.contains("other.cl")
            && !made_private.contains("does not declare")
            && !made_private.contains("[errors: jj.cl]"),
        &o,
    );
    ev.leg(
        "VC4 the lock names the caller alone",
        locked.contains("locked") && locked.contains("other.cl") && !locked.contains("jj.cl"),
        &o,
    );
    ev.leg("VC4 released", e::value(e::turn(&o, 4), 7), &o);
    ev.finish();
}

// spec: spec/05-definitions.md §5.13.2; spec/08-modules.md §8.2.2 — VC5: a `mod` inside a `begin` is refused and writes nothing, typed, run and saved.
// defect: class=lost-update locus=src/inline_mod.rs::inline_forms found=S130 owner=/dev
#[test]
fn s130_vc5_mod_in_begin_neg_writes_nothing() {
    const PARENT: &str = "(mod jj)\n";
    const CHILD: &str = "(defn c [] 3)\n";
    let mut ev = e::Evidence::default();
    let refusal = |t: &str| t.contains("may not appear inside `begin`") && t.contains("§5.13.2");
    for form in [
        "(begin (mod- jj (defn c [] 4)))",
        "(begin (mod jj (defn c [] 4)))",
        "(begin (defn q [] 1) (mod jj (defn c [] 4)))",
    ] {
        let o = e::bare()
            .user(PARENT)
            .file("user/jj.cl", CHILD)
            .stdin(&format!("{form}\n(user.jj/c)\n/quit\n"))
            .output();
        ev.leg(
            &format!("VC5 typed {form}"),
            refusal(e::turn(&o, 0))
                && e::value(e::turn(&o, 1), 3)
                && o.read_tmp("user/jj.cl") == CHILD
                && (form.contains("(defn q") || o.read_tmp("user.cl") == PARENT)
                && o.read_tmp("user.cl").contains("(mod jj)"),
            &o,
        );
    }
    let source = "(begin (mod jj (defn c [] 8)))\n(defn main [] (primitives/pure (user.jj/c)))\n";
    let o = e::bare()
        .user(source)
        .file("user/jj.cl", CHILD)
        .run("user.cl")
        .output();
    ev.leg(
        "VC5 run",
        o.status.code() == Some(1)
            && refusal(&e::text(&o))
            && o.read_tmp("user.cl") == source
            && o.read_tmp("user/jj.cl") == CHILD,
        &o,
    );
    let o = e::bare()
        .user(PARENT)
        .file("user/jj.cl", CHILD)
        .staged_output(&[
            Stage::Line("(user.jj/c)"),
            Stage::Write("user.cl", source.as_bytes()),
            Stage::Wait(VC_SETTLE),
            Stage::Line(""),
            Stage::Line("/quit"),
        ]);
    ev.leg(
        "VC5 save",
        e::value(e::turn(&o, 0), 3)
            && refusal(&e::text(&o))
            && o.read_tmp("user.cl") == source
            && o.read_tmp("user/jj.cl") == CHILD,
        &o,
    );
    ev.finish();
}

// spec: repl/spec/14-file-watching.md §14.5 — VC6: a typed body for a child whose file was missing at the start releases the lock.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs::typed_children_askers found=S130 owner=/dev
#[test]
fn s130_vc6_typed_body_for_a_missing_child_releases() {
    let mut ev = e::Evidence::default();
    for (parent, sibling) in [("(mod jj)\n", false), ("(mod zz)\n(mod jj)\n", true)] {
        let project = || {
            let cr = e::bare().user(parent);
            if sibling {
                cr.file("user/zz.cl", "(defn z [] 2)\n")
            } else {
                cr
            }
        };
        let o = project()
            .stdin("1\n(mod jj (defn c [] 1))\n(user.jj/c)\n/quit\n")
            .output();
        ev.leg(
            &format!("VC6 typed body releases, sibling={sibling}"),
            e::turn(&o, 0).contains("locked")
                && e::value(e::turn(&o, 2), 1)
                && o.read_tmp("user/jj.cl").trim() == "(defn c [] 1)",
            &o,
        );
        if sibling {
            let o = project().staged_output(&[
                Stage::Line("1"),
                Stage::Write("user/jj.cl", b"(defn c [] 1)\n"),
                Stage::Wait(VC_SETTLE),
                Stage::Line(""),
                Stage::Line("(user.jj/c)"),
                Stage::Line("/quit"),
            ]);
            ev.leg(
                "VC6 editor's file releases control",
                e::turn(&o, 0).contains("locked") && e::value(e::turn(&o, 2), 1),
                &o,
            );
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.2.3 — VC7: a visibility typed into one of two modules that share a file holds for both.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs::record_visibility found=S130 owner=/dev
#[cfg(unix)]
#[test]
fn s130_vc7_both_parents_of_one_file_change() {
    let mut ev = e::Evidence::default();
    for typed in [true, false] {
        let cr = e::bare()
            .file("p.cl", "(mod ch)\n")
            .file("p/ch.cl", "(defn c [] 3)\n")
            .file("q/ch.cl", "(defn c [] 5)\n")
            .file("op.cl", "(defn w [] (p.ch/c))\n")
            .file("oq.cl", "(defn w [] (q.ch/c))\n");
        std::os::unix::fs::symlink("p.cl", cr.tmpdir_path().join("q.cl")).unwrap();
        let mut stages = vec![Stage::Line("(op/w)"), Stage::Line("(oq/w)")];
        if typed {
            stages.extend([
                Stage::Line("/mod p"),
                Stage::Line("(mod- ch)"),
                Stage::Line("/mod user"),
            ]);
        } else {
            stages.extend([
                Stage::Write("p.cl", b"(mod- ch)\n"),
                Stage::Wait(VC_SETTLE),
                Stage::Line(""),
            ]);
        }
        let first = stages
            .iter()
            .filter(|s| matches!(s, Stage::Line(_)))
            .count();
        stages.extend([
            Stage::Line("(op/w)"),
            Stage::Line("(oq/w)"),
            Stage::Line("/quit"),
        ]);
        let o = cr.staged_output(&stages);
        let label = if typed {
            "VC7 typed"
        } else {
            "VC7 edited control"
        };
        ev.leg(
            &format!("{label}: both callers are refused"),
            e::value(e::turn(&o, 0), 3)
                && e::value(e::turn(&o, 1), 5)
                && !e::value(e::turn(&o, first), 3)
                && !e::value(e::turn(&o, first + 1), 5)
                && e::text(&o).contains("op.cl")
                && e::text(&o).contains("oq.cl"),
            &o,
        );
        ev.leg(
            &format!("{label}: the file"),
            o.read_tmp("p.cl").trim() == "(mod- ch)",
            &o,
        );
        vc_restarts(&mut ev, label, o, "(op/w)\n(oq/w)", |o| {
            !e::value(&o.stdout, 3) && !e::value(&o.stdout, 5)
        });
    }
    ev.finish();
}

// spec: repl/spec/17a-agent-language-awareness.md §17.19 — VC8: `/search` lists the public names of a module while it is public, and not while it is private.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_vc8_search_follows_visibility() {
    let mut ev = e::Evidence::default();
    for (first, then, listed) in [
        ("(mod jj)", "(mod- jj)", false),
        ("(mod- jj)", "(mod jj)", true),
    ] {
        for typed in [true, false] {
            let saved = format!("{then}\n");
            let mut stages = vec![
                Stage::Line("(user.jj/cde)"),
                Stage::Wait(VC_SETTLE),
                Stage::Line("/search cde"),
            ];
            if typed {
                stages.push(Stage::Line(then));
            } else {
                stages.extend([
                    Stage::Write("user.cl", saved.as_bytes()),
                    Stage::Wait(VC_SETTLE),
                ]);
                stages.push(Stage::Line(""));
            }
            stages.extend([
                Stage::Wait(VC_SETTLE),
                Stage::Line("/search cde"),
                Stage::Line("/quit"),
            ]);
            let o = e::bare()
                .user(&format!("{first}\n"))
                .file("user/jj.cl", "(defn cde [] 3)\n")
                .staged_output(&stages);
            let row = |reply: &str| reply.contains("user.jj");
            let label = format!("VC8 {then} typed={typed}");
            ev.leg(
                &format!("{label}: before control"),
                e::value(e::turn(&o, 0), 3) && row(e::turn(&o, 1)) != listed,
                &o,
            );
            ev.leg(
                &format!("{label}: after"),
                row(e::turn(&o, 3)) == listed,
                &o,
            );
            let o = o.run_again().staged_output(&[
                Stage::Line("(user.jj/cde)"),
                Stage::Wait(VC_SETTLE),
                Stage::Line("/search cde"),
                Stage::Line("/quit"),
            ]);
            ev.leg(
                &format!("{label}: restart control"),
                row(e::turn(&o, 1)) == listed,
                &o,
            );
        }
    }
    ev.finish();
}

// spec: repl/spec/14-file-watching.md §14.5 — VC10: a module refused for a module it reaches keeps its own declarations, so its child is not reported.
// defect: class=wrong-diagnostic locus=src/session_v4/lifecycle.rs::settle_rebuild found=S130 owner=/dev
#[test]
fn s130_vc10_a_refused_module_keeps_its_declarations() {
    let mut ev = e::Evidence::default();
    // `user` reaches `lib` and so waits with it; `o` does not, and answers.
    for together in [true, false] {
        let mut stages = vec![
            Stage::Line("(lib/l)"),
            Stage::Line("(lib.kid/c)"),
            Stage::Line("/mod o"),
            Stage::Line("(k)"),
            Stage::Write("lib.cl", b"(mod kid)\n(defn l [] (p.q/f))\n"),
        ];
        if !together {
            stages.extend([Stage::Wait(VC_SETTLE), Stage::Line("(k)")]);
        }
        stages.extend([
            Stage::Write("lib/kid.cl", b"(defn c [] 4)\n"),
            Stage::Wait(VC_SETTLE),
            Stage::Line("(k)"),
        ]);
        let failed = stages
            .iter()
            .filter(|s| matches!(s, Stage::Line(_)))
            .count();
        stages.extend([
            Stage::Write("p.cl", b"(mod q)\n"),
            Stage::Wait(VC_SETTLE),
            Stage::Line("/mod user"),
            Stage::Line("(lib/l)"),
            Stage::Line("(lib.kid/c)"),
            Stage::Line("/quit"),
        ]);
        let o = e::bare()
            .user("(import [lib []])\n")
            .file("lib.cl", "(mod kid)\n(defn l [] 1)\n")
            .file("lib/kid.cl", "(defn c [] 3)\n")
            .file("p.cl", "(mod q)\n(defn bad [] (nope))\n")
            .file("p/q.cl", "(defn f [] 9)\n")
            .file("o.cl", "(defn k [] 5)\n")
            .staged_output(&stages);
        let t = e::text(&o);
        let label = format!("VC10 together={together}");
        ev.leg(
            &format!("{label}: the true cause alone is reported"),
            e::value(e::turn(&o, 0), 1)
                && e::value(e::turn(&o, 1), 3)
                && t.contains("lib.cl")
                && t.contains("p.cl")
                && !t.contains("[errors: kid.cl]")
                && !t.contains("locked")
                && !t.contains("does not declare"),
            &o,
        );
        ev.leg(
            &format!("{label}: a module apart from it answers"),
            (3..failed).all(|i| e::value(e::turn(&o, i), 5)),
            &o,
        );
        ev.leg(
            &format!("{label}: the mended cause releases both"),
            e::value(e::turn(&o, failed + 1), 9) && e::value(e::turn(&o, failed + 2), 4),
            &o,
        );
    }
    ev.finish();
}

// spec: repl/spec/14-file-watching.md §14.5; spec/08-modules.md §8.2.2 — a typed child that is accepted while a sibling stands failed is not answered with the sibling's error.
// defect: class=wrong-diagnostic locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
// The locus is by symptom: which step of the typed form's turn reads the failed sibling is not known.
#[test]
fn s130_typed_child_is_not_refused_with_a_failed_siblings_error() {
    let mut ev = e::Evidence::default();
    for (label, from_start) in [
        ("failed by a save", false),
        ("failed at the start control", true),
    ] {
        let bad = "(defn c [] (nope))\n";
        let good = "(defn c [] 3)\n";
        let mut stages = Vec::new();
        if !from_start {
            stages.extend([
                Stage::Line("(user.jj/c)"),
                Stage::Write("user/jj.cl", bad.as_bytes()),
                Stage::Wait(VC_SETTLE),
                Stage::Line(""),
            ]);
        }
        let typed = stages
            .iter()
            .filter(|s| matches!(s, Stage::Line(_)))
            .count();
        stages.extend([
            Stage::Line("(mod kk (defn k [] 1))"),
            Stage::Write("user/jj.cl", good.as_bytes()),
            Stage::Wait(VC_SETTLE),
            Stage::Line(""),
            Stage::Line("(user.kk/k)"),
            Stage::Line("/quit"),
        ]);
        let o = e::bare()
            .user("(mod jj)\n")
            .file("user/jj.cl", if from_start { bad } else { good })
            .staged_output(&stages);
        ev.leg(
            &format!("{label}: the child is accepted control"),
            o.read_tmp("user/kk.cl").trim() == "(defn k [] 1)"
                && o.read_tmp("user.cl").contains("(mod kk)")
                && e::value(e::turn(&o, typed + 2), 1),
            &o,
        );
        ev.leg(
            &format!("{label}: the reply does not refuse it"),
            !e::turn(&o, typed).contains("Error:"),
            &o,
        );
    }
    ev.finish();
}

// spec: repl/spec/14-file-watching.md §14.5 — the lock's advice for a missing module file is enough to release it.
// defect: class=wrong-diagnostic locus=lock-advice-for-a-missing-module-file found=S130 owner=/dev
// QA: tests/plan/s130-evidence-delta.md §13.217 item 4 and §13.219 (missing-file wording). The locus is the symptom.
// Either repair is accepted: making the file releases the lock, or the message also says to save or to start again.
#[test]
fn s130_lock_advice_for_a_missing_file_is_enough_in_an_unwatched_folder() {
    let mut ev = e::Evidence::default();
    for (label, parent, watched) in [
        ("watched folder control", "(mod zz)\n(mod jj)\n", true),
        ("unwatched folder", "(mod jj)\n", false),
    ] {
        let cr = e::bare().user(parent);
        let cr = if watched {
            cr.file("user/zz.cl", "(defn z [] 2)\n")
        } else {
            // The folder exists, but holds no loaded source file, so it is not watched.
            cr.file("user/notes.txt", "")
        };
        let saved = format!("{parent}(defn a [] 1)\n");
        let o = cr.staged_output(&[
            Stage::Line("1"),
            Stage::Write("user/jj.cl", b"(defn c [] 3)\n"),
            Stage::Wait(VC_SETTLE),
            Stage::Line(""),
            Stage::Line("(user.jj/c)"),
            Stage::Write("user.cl", saved.as_bytes()),
            Stage::Wait(VC_SETTLE),
            Stage::Line(""),
            Stage::Line("(user.jj/c)"),
            Stage::Line("/quit"),
        ]);
        let lock = e::turn(&o, 0);
        let further_step = lock
            .lines()
            .filter(|line| line.contains("is missing"))
            .any(|line| {
                ["save", "restart", "start again"]
                    .iter()
                    .any(|w| line.contains(w))
            });
        ev.leg(
            &format!(
                "{label}: locked on the missing file, and open once user.cl is saved, control"
            ),
            lock.contains("locked")
                && lock.contains("jj.cl is missing")
                && e::value(e::turn(&o, 4), 3),
            &o,
        );
        ev.leg(
            &format!("{label}: the advice is enough"),
            e::value(e::turn(&o, 2), 3) || further_step,
            &o,
        );
    }
    ev.finish();
}
