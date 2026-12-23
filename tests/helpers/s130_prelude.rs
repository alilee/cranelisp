use super::helpers::e2e::{CrOutput, Cranelisp};
use super::s130_evidence as e;

fn project(reverse: bool, explicit: bool, single: bool, trait_call: bool) -> Cranelisp {
    let imports = if single {
        "(import [m [*]])\n"
    } else if reverse {
        "(import [w [*]])\n(import [m [*]])\n"
    } else {
        "(import [m [*]])\n(import [w [*]])\n"
    };
    let imports = if trait_call {
        imports.replace("(import [w", "(export [w")
    } else {
        imports.to_owned()
    };
    let child = if trait_call { "(tt 3)" } else { "(pp)" };
    let entry = if single {
        "(import [prelude []])\n"
    } else {
        ""
    };
    e::bare()
        .file("prelude.cl", &format!("{imports}(defn pp [] 7)\n"))
        .file("m.cl", "(import [prelude []])\n(mod c)\n")
        .file("w.cl", "(import [prelude []])\n(deftrait T (tt [self] primitives/Int))\n(impl T primitives/Int (defn tt [x] 6))\n")
        .file("m/c.cl", &format!("{}(defn k [] {child})\n", if explicit { "(import [prelude [*]])\n" } else { "" }))
        .file("main.cl", &format!("{entry}(defn main [] (primitives/pure (m.c/k)))\n"))
}

fn capture(cr: Cranelisp, mode: &str, single: bool) -> CrOutput {
    let cr = cr.env("CRANELISP_MODULE_TRACE", "1");
    match mode {
        "run" => cr.run("main.cl").output(),
        "link" => cr
            .timeout(std::time::Duration::from_secs(10))
            .link_then_run("main.cl")
            .output(),
        "repl" => cr
            .stdin(&format!(
                "{}(m.c/k)\n/quit\n",
                if single {
                    "(import [prelude []])\n"
                } else {
                    ""
                }
            ))
            .output(),
        _ => unreachable!(),
    }
}

fn answers(o: &CrOutput, mode: &str, n: i32) -> bool {
    let text = e::text(o);
    e::clean(if mode == "repl" { &o.stdout } else { &text })
        && !text.contains("panicked")
        && o.status.code() == Some(if mode == "repl" { 0 } else { n })
        && (mode != "repl" || e::value(&o.stdout, n))
}

fn matrix(controls: bool, trait_call: bool) {
    let mut ev = e::Evidence::default();
    for (reverse, explicit, single) in if controls {
        vec![
            (true, false, false),
            (false, true, false),
            (false, false, true),
        ]
    } else {
        vec![(false, false, false), (true, false, false)]
    } {
        for mode in ["run", "link", "repl"] {
            let label = format!(
                "PR1 reverse={reverse} explicit={explicit} single={single} trait={trait_call} {mode}"
            );
            let fresh_count = if trait_call { e::start_count(false) } else { 1 };
            let expected = if trait_call { 6 } else { 7 };
            for start in 0..fresh_count {
                let o = capture(project(reverse, explicit, single, trait_call), mode, single);
                let ok = answers(&o, mode, expected);
                ev.leg(&format!("{label} fresh={start}"), ok, &o);
                if single || start != 0 {
                    continue;
                }
                if !ok {
                    eprintln!("NOT RUN {label} cached: fresh setup did not produce a valid child");
                    continue;
                }
                let o = capture(
                    o.run_again().expects_exit_without_reading_stdin(),
                    mode,
                    single,
                );
                ev.leg(&format!("{label} cached"), answers(&o, mode, expected), &o);
                ev.leg(
                    &format!("{label} child restored"),
                    o.stderr.contains("cache hit (.meta valid) for m.c"),
                    &o,
                );
            }
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.8.1 — implicit prelude import in a declared child equals the explicit import.
// defect: class=wrong-reject locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_pr1_declared_child_sees_prelude_in_both_import_orders() {
    matrix(false, false);
}

// spec: spec/08-modules.md §8.8.1 — exchanged imports, explicit child import and single-import opt-out controls.
#[test]
fn s130_pr1_prelude_controls_answer_seven() {
    matrix(true, false);
}

// spec: spec/08-modules.md §8.8.1; spec/07-traits.md §7.4.1 — a declared child sees implementations imported through its prelude.
// defect: class=wrong-reject locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_pr1_child_implementation_twenty_fresh_starts_and_cached() {
    matrix(false, true);
}

// spec: spec/08-modules.md §8.10.2 — a truly circular prelude is refused with its complete cycle text.
#[test]
fn s130_pr1_truly_circular_prelude_keeps_whole_text() {
    let mut ev = e::Evidence::default();
    for mode in ["run", "link", "repl"] {
        let cr = e::bare()
            .file("prelude.cl", "(import [m [*]])\n")
            .file("m.cl", "(defn k [] (pp))\n")
            .file("main.cl", "(defn main [] (primitives/pure 7))\n");
        let o = match mode {
            "run" => cr.run("main.cl").output(),
            "link" => cr.link("main.cl").output(),
            _ => cr.stdin("7\n/quit\n").output(),
        };
        let t = e::text(&o);
        let message = "circular dependency detected: m -> prelude -> m";
        let refused = if mode == "repl" {
            t.contains("[errors: m.cl]")
        } else {
            t.contains("module 'm' failed:")
        };
        ev.leg(
            &format!("circular prelude {mode}"),
            refused
                && t.lines().any(|line| line.trim_end().ends_with(message))
                && o.status.code() == Some(if mode == "repl" { 0 } else { 1 })
                && !e::value(&o.stdout, 7),
            &o,
        );
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.8.1, §8.3.8 — restoring a child retains its reference to the prelude even if the entry opts out.
// defect: class=wrong-reject locus=src/process_form/cache_restore.rs found=S130 owner=/dev
#[test]
fn s130_pr3_single_import_optout_cached_child_retains_prelude() {
    let mut ev = e::Evidence::default();
    for mode in ["run", "link", "repl"] {
        let o = capture(project(false, false, true, false), mode, true);
        let ok = answers(&o, mode, 7);
        ev.leg(&format!("single-import {mode} fresh control"), ok, &o);
        if !ok {
            continue;
        }
        let mut cr = o.run_again();
        for start in 1..=3 {
            let o = capture(cr.expects_exit_without_reading_stdin(), mode, true);
            ev.leg(
                &format!("PR3 single-import {mode} cached={start} child restored"),
                o.stderr.contains("cache hit (.meta valid) for m.c"),
                &o,
            );
            ev.leg(
                &format!("PR3 single-import {mode} cached={start}"),
                answers(&o, mode, 7),
                &o,
            );
            cr = o.run_again();
        }
    }
    ev.finish();
}

fn smallest_cached_prelude(controls: bool) {
    let mut ev = e::Evidence::default();
    for explicit in [false, true] {
        for ordinary in if controls {
            vec![false, true]
        } else {
            vec![false]
        } {
            let optout = !controls || ordinary;
            let provider = if ordinary { "p" } else { "prelude" };
            let import = if explicit || ordinary {
                format!("(import [{provider} [pp]])\n")
            } else {
                String::new()
            };
            let entry = format!(
                "{}(defn main [] (primitives/pure (c/k)))\n",
                if optout {
                    "(import [prelude []])\n"
                } else {
                    ""
                }
            );
            for mode in ["run", "link", "repl"] {
                let mut cr = e::bare()
                    .file(&format!("{provider}.cl"), "(defn pp [] 7)\n")
                    .file("c.cl", &format!("{import}(defn k [] (pp))\n"))
                    .file("e.cl", &entry)
                    .user(&entry);
                for start in 0..4 {
                    let cr_traced = cr
                        .env("CRANELISP_MODULE_TRACE", "1")
                        .expects_exit_without_reading_stdin();
                    let out = match mode {
                        "run" => cr_traced.run("e.cl").output(),
                        "link" => cr_traced
                            .timeout(std::time::Duration::from_secs(10))
                            .link_then_run("e.cl")
                            .output(),
                        "repl" => cr_traced.stdin("(c/k)\n/quit\n").output(),
                        _ => unreachable!(),
                    };
                    let label = format!(
                        "smallest prelude explicit={explicit} ordinary={ordinary} optout={optout} {mode} start={start}"
                    );
                    if start > 0 {
                        ev.leg(
                            &format!("{label} child restored"),
                            out.stderr.contains("cache hit (.meta valid) for c"),
                            &out,
                        );
                    }
                    ev.leg(&label, answers(&out, mode, 7), &out);
                    cr = out.run_again();
                }
            }
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.8.1, §8.3.8 — a cached module keeps its prelude reference when the entry opts out.
// defect: class=wrong-reject locus=src/process_form/cache_restore.rs found=S130 owner=/dev
#[test]
fn s130_pr3_smallest_optout_cached_child_retains_prelude() {
    smallest_cached_prelude(false);
}

// spec: spec/08-modules.md §8.8.1, §8.3.8 — ordinary imports and an entry using its prelude survive the same cached starts.
#[test]
fn s130_pr3_smallest_cached_prelude_controls() {
    smallest_cached_prelude(true);
}

fn repeated_fixture(name: &str) -> Cranelisp {
    if name == "cycle-macro" {
        return e::bare().prelude("(defmacro call-x [] `(x/one))\n(defn two [] (call-x))\n")
            .file("x.cl", "(defn one [] 1)\n")
            .user("(import [x [one]])\n(import [prelude [two]])\n(defn main [] (primitives/pure (one)))\n");
    }
    let root = format!("s130-prelude/{name}");
    let cr = e::bare().fixture(&format!("{root}/entry.source"), "user.cl");
    if name.starts_with("child-") {
        cr.fixture_tree(&format!("{root}/lib"), "lib")
            .lib_dir("lib")
    } else {
        cr.fixture(&format!("{root}/prelude.cl"), "prelude.cl")
            .fixture(&format!("{root}/x.cl"), "x.cl")
    }
}

fn workers(cr: Cranelisp, four: bool) -> Cranelisp {
    if four {
        cr.cli_flag("--priority-workers").cli_flag("4")
    } else {
        cr
    }
}

// spec: spec/08-modules.md §8.8.1 — qualified prelude references publish before a declared child uses them, at each start.
// defect: class=wrong-reject locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_pr1_qualified_call_sixty_fresh_starts_four_workers_and_default() {
    let mut ev = e::Evidence::default();
    for name in ["child-none", "child-super"] {
        for four in [true, false] {
            let mut failures = 0;
            for start in 0..e::start_count(false) {
                let o = workers(repeated_fixture(name), four)
                    .run("user.cl")
                    .output();
                let ok = answers(&o, "run", 7);
                failures += usize::from(!ok);
                ev.leg(
                    &format!(
                        "PR1 {name} workers={} fresh={start}",
                        if four { 4 } else { 1 }
                    ),
                    ok,
                    &o,
                );
            }
            eprintln!(
                "PR1 RATE {name} workers={} refused={failures}; see S130 STARTS count",
                if four { 4 } else { 1 }
            );
        }
        let o = workers(repeated_fixture(name), true)
            .run("user.cl")
            .output();
        let mut cr = o.run_again().lib_dir("lib");
        for start in 0..e::start_count(true) {
            let o = workers(cr, true).run("user.cl").output();
            ev.leg(
                &format!("PR1 {name} four workers cached={start}"),
                answers(&o, "run", 7),
                &o,
            );
            cr = o.run_again().lib_dir("lib");
        }
        // A written prelude import waits for publication on the current binary.
        let o = workers(
            repeated_fixture(name).file(
                "lib/m/c.cl",
                "(import [prelude [*]])\n(defn j [] 2)\n(defn k [] (pp))\n",
            ),
            true,
        )
        .run("user.cl")
        .output();
        ev.leg(
            &format!("PR1 {name} written-import control"),
            answers(&o, "run", 7),
            &o,
        );
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.10.2 — one cycle refusal independent of module scheduling; a macro-written cycle need not name one file.
// defect: class=wrong-reject locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_pr2_cycle_sixty_fresh_starts_four_workers_and_default() {
    let mut ev = e::Evidence::default();
    for name in ["cycle-export", "cycle-call", "cycle-macro"] {
        for four in [true, false] {
            let mut x = 0;
            let mut prelude = 0;
            for start in 0..e::start_count(false) {
                let o = workers(repeated_fixture(name), four)
                    .run("user.cl")
                    .output();
                let t = e::text(&o);
                x += usize::from(t.contains("module 'x' failed: circular"));
                prelude += usize::from(t.contains("module 'prelude' failed: circular"));
                let message = "module 'x' failed: circular dependency detected: x -> prelude -> x";
                ev.leg(
                    &format!(
                        "PR2 {name} workers={} fresh={start}",
                        if four { 4 } else { 1 }
                    ),
                    o.status.code() == Some(1)
                        && if name == "cycle-macro" {
                            t.lines().any(|l| {
                                l.trim_end()
                                    .ends_with("circular dependency detected: x -> prelude -> x")
                            })
                        } else {
                            t.lines().any(|l| l.trim_end().ends_with(message))
                        },
                    &o,
                );
            }
            eprintln!(
                "PR2 RATE {name} workers={} x={x} prelude={prelude} total follows S130 STARTS count",
                if four { 4 } else { 1 }
            );
        }
        let o = workers(
            repeated_fixture(name).file("x.cl", "(import [prelude []])\n(defn one [] 1)\n"),
            true,
        )
        .run("user.cl")
        .output();
        ev.leg(
            &format!("PR2 {name} opt-out control"),
            answers(&o, "run", 1),
            &o,
        );
    }
    ev.finish();
}

fn saved_prelude_cycle(change_prelude: bool, restore: bool) {
    use super::helpers::e2e::{Stage::*, marked_repl_turn};
    let opted = "(import [prelude []])\n(defn one [] 1)\n";
    let implicit = "(defn one [] 1)\n";
    let (initial_prelude, final_prelude) = if change_prelude {
        ("(defn two [] 2)\n", "(defn two [] (x/one))\n")
    } else {
        ("(defn two [] (x/one))\n", "(defn two [] (x/one))\n")
    };
    let initial_x = if change_prelude || restore {
        implicit
    } else {
        opted
    };
    let (path, contents) = if change_prelude {
        ("prelude.cl", final_prelude)
    } else {
        ("x.cl", if restore { opted } else { implicit })
    };
    let o = workers(
        e::bare()
            .file("prelude.cl", initial_prelude)
            .file("x.cl", initial_x)
            .user("(import [x [one]])\n"),
        true,
    )
    .staged_output(&[
        Line("(one)"),
        Write(path, contents.as_bytes()),
        Line("/sh true"),
        Line("818181"),
        Line("(one)"),
        Line("919191"),
    ]);
    eprintln!(
        "PR1 save change_prelude={change_prelude} restore={restore}:\n{}",
        e::text(&o)
    );
    let mut ev = e::Evidence::default();
    let cycle = "circular dependency detected: x -> prelude -> x";
    let after = e::turn(&o, 3);
    ev.leg(
        "PR1 save reached watcher",
        o.stdout.contains(&format!("[updated: {path}]"))
            || o.stdout.contains(if restore {
                "[errors: prelude.cl]"
            } else {
                "[errors: x.cl]"
            }),
        &o,
    );
    if restore {
        ev.leg(
            "PR1 opt-out restored",
            e::value(after, 1) && e::clean(after),
            &o,
        );
    } else {
        ev.leg(
            "PR1 save refuses x and leaves no callable",
            e::text(&o).contains(cycle)
                && o.stdout.contains("[errors: x.cl]")
                && (after.contains("Cannot evaluate") || after.contains("undefined"))
                && !e::value(after, 1),
            &o,
        );
    }
    let next = workers(o.run_again(), true)
        .stdin("818181\n(one)\n919191\n/quit\n")
        .output();
    if restore {
        ev.leg(
            "PR1 restored restart control",
            e::value(marked_repl_turn(&next), 1) && e::clean(&e::text(&next)),
            &next,
        );
    } else {
        ev.leg(
            "PR1 cycle restart matches save",
            e::text(&next).contains(cycle) && !e::value(e::turn(&next, 1), 1),
            &next,
        );
    }
    ev.finish();
}

// spec: repl/spec/14-file-watching.md §14.2; spec/08-modules.md §8.10.2 — dropping x's opt-out ends as restarting the same files does.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_pr1_save_drops_optout_matches_restart() {
    saved_prelude_cycle(false, false);
}

// spec: repl/spec/14-file-watching.md §14.2; spec/08-modules.md §8.10.2 — adding a prelude reference to x ends as restarting does.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_pr1_save_prelude_reaches_x_matches_restart() {
    saved_prelude_cycle(true, false);
}

// spec: repl/spec/14-file-watching.md §14.2; spec/08-modules.md §8.10.2 — restoring the opt-out makes both files usable again.
#[test]
fn s130_pr1_save_restores_optout_matches_restart() {
    saved_prelude_cycle(false, true);
}

// spec: spec/08-modules.md §8.8.1; spec/07-traits.md §7.4.1 — row 11's imported implementation is visible with four workers at every start.
// defect: class=wrong-reject locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_pr1_row11_four_workers_sixty_fresh_twenty_cached() {
    let mut ev = e::Evidence::default();
    for reverse in [false, true] {
        for mode in ["run", "link", "repl"] {
            e::four_worker_starts(
                || project(reverse, false, false, true),
                |cr| capture(cr, mode, false),
                |i, cached, o| {
                    ev.leg(
                        &format!("row11 four reverse={reverse} {mode} cached={cached} start={i}"),
                        answers(o, mode, 6),
                        o,
                    )
                },
                true,
            );
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.8.1; spec/07-traits.md §7.4.1 — row 11's written import waits for the prelude's implementations.
#[test]
fn s130_pr1_row11_four_workers_written_import_controls() {
    let mut ev = e::Evidence::default();
    for reverse in [false, true] {
        for mode in ["run", "link", "repl"] {
            let o = capture(
                e::four_workers(project(reverse, true, false, true)),
                mode,
                false,
            );
            ev.leg(
                &format!("row11 written control reverse={reverse} {mode}"),
                answers(&o, mode, 6),
                &o,
            );
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.8.1, §8.10.2 — section 38 PR1d: source order is depth first through an opted-out export.
#[test]
fn s130_pr1_first_offender_is_depth_first_through_exports() {
    let mut ev = e::Evidence::default();
    for workers in [1, 4] {
        for mode in ["run", "link", "repl"] {
            let off = "(import [prelude []])\n";
            let cr = e::bare()
                .cli_flag("--priority-workers")
                .cli_flag(&workers.to_string())
                .prelude(&format!("{off}(defn p [] (a/bb))\n"))
                .file(
                    "a.cl",
                    &format!("{off}(export [b [*]])\n(export [y [*]])\n"),
                )
                .file("b.cl", &format!("{off}(defn bb [] (z/zz))\n"))
                .file("y.cl", "(defn yy [] 2)\n")
                .file("z.cl", "(defn zz [] 3)\n")
                .user(&format!(
                    "{off}(import [y []])\n(defn main [] (primitives/pure (y/yy)))\n"
                ));
            let cr = if mode == "link" {
                cr
            } else {
                cr.cli_flag("--no-cache")
            };
            let o = match mode {
                "run" => cr.run("user.cl").output(),
                "link" => cr.link("user.cl").output(),
                _ => cr.stdin("(y/yy)\n/quit\n").output(),
            };
            let t = e::text(&o);
            let refused_z = if mode == "repl" {
                t.contains("[errors: z.cl]")
            } else {
                t.contains("module 'z' failed:")
            };
            ev.leg(
                &format!("PR1d fork behind call {mode} workers={workers}"),
                refused_z
                    && t.contains("circular dependency detected: z -> prelude -> a -> b -> z")
                    && !t.contains("module 'y' failed:")
                    && !t.contains("[errors: y.cl]"),
                &o,
            );
        }
    }
    for mode in ["run", "link", "repl"] {
        for optout_z in [true, false] {
            let cr = e::bare()
                .prelude("(export [a [*]])\n(export [y [*]])\n")
                .file("a.cl", "(import [prelude []])\n(export [z [*]])\n")
                .file("y.cl", "(defn yy [] 2)\n")
                .file(
                    "z.cl",
                    if optout_z {
                        "(import [prelude []])\n(defn zz [] 3)\n"
                    } else {
                        "(defn zz [] 3)\n"
                    },
                )
                .user("(defn main [] (primitives/pure 7))\n");
            let o = match mode {
                "run" => cr.run("user.cl").output(),
                "link" => cr.link("user.cl").output(),
                _ => cr.stdin("7\n/quit\n").output(),
            };
            let offender = if optout_z { "y" } else { "z" };
            let text = e::text(&o);
            let message =
                format!("circular dependency detected: {offender} -> prelude -> a -> {offender}");
            let message = if optout_z {
                "circular dependency detected: y -> prelude -> y"
            } else {
                &message
            };
            let refused = if mode == "repl" {
                text.contains(&format!("[errors: {offender}.cl]"))
            } else {
                text.contains(&format!("module '{offender}' failed:"))
            };
            ev.leg(
                &format!("PR1d depth-first {mode} optout_z={optout_z}"),
                refused
                    && text.lines().any(|l| l.trim_end().ends_with(message))
                    && o.status.code() == Some(if mode == "repl" { 0 } else { 1 })
                    && !e::value(&o.stdout, 7),
                &o,
            );
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.8.1 — IX3: the uncached background reader indexes the child that uses its prelude; cached control.
// defect: class=wrong-reject locus=src/session_v4/index_worker.rs found=S130 owner=/dev
#[test]
fn s130_ix3_prompt_index_sees_prelude_after_optout_entry() {
    let mut ev = e::Evidence::default();
    use super::helpers::e2e::Stage;
    for start in 0..20 {
        let o = project(false, false, true, false)
            .cli_flag("--no-cache")
            .env("CRANELISP_MODULE_TRACE", "1")
            .user("(import [prelude []])\n")
            .staged_output(&[
                Stage::Line("7"),
                Stage::Wait(std::time::Duration::from_secs(1)),
                Stage::Line("/quit"),
            ]);
        eprintln!("IX3 uncached start={start} transcript:\n{}", e::text(&o));
        ev.leg(
            &format!("IX3 start={start} prompt control"),
            e::value(&o.stdout, 7) && o.status.success(),
            &o,
        );
        ev.leg(
            &format!("IX3 start={start} no missing-index note"),
            !o.stderr.contains("index: could not index m.c:"),
            &o,
        );
    }
    ev.finish();
}

fn lookup_only_cached_type(controls: bool) {
    let mut ev = e::Evidence::default();
    let shapes: &[&str] = if controls {
        &["entry-match", "written-import", "annotated", "generic"]
    } else {
        &["lookup-only", "generic-constant"]
    };
    for shape in shapes {
        for third in [false, true] {
            for mode in ["run", "link", "repl"] {
                let generic_function = *shape == "generic";
                let generic = generic_function || *shape == "generic-constant";
                let b = if generic {
                    "(deftype (P a) [:a v])\n"
                } else {
                    "(deftype P [:primitives/Int v])\n"
                };
                let c = match *shape {
                    "written-import" => "(import [b [P]])\n(defn k [] (P 7))\n",
                    "generic" => "(defn k [x] (b/P x))\n",
                    _ => "(defn k [] (b/P 7))\n",
                };
                let call = match (*shape, third) {
                    ("generic", true) => "(d/k 7)",
                    ("generic", false) => "(c/k 7)",
                    (_, true) => "(d/k)",
                    _ => "(c/k)",
                };
                let expr = if *shape == "entry-match" {
                    format!("(match {call} [(b/P v) 4])")
                } else if *shape == "annotated" {
                    format!("(use-p {call})")
                } else {
                    format!("(let [v {call}] 4)")
                };
                let mut cr = e::bare()
                    .file("b.cl", b)
                    .file("c.cl", c)
                    .file(
                        "d.cl",
                        if generic_function {
                            "(defn k [x] (c/k x))\n"
                        } else {
                            "(defn k [] (c/k))\n"
                        },
                    )
                    .user(&format!(
                        "{}(defn main [] (primitives/pure {expr}))\n",
                        if *shape == "annotated" {
                            "(defn use-p [:b/P p] 4)\n"
                        } else {
                            ""
                        }
                    ));
                for start in 0..4 {
                    let o = match mode {
                        "run" => cr.run("user.cl").output(),
                        "link" => cr
                            .timeout(std::time::Duration::from_secs(10))
                            .link_then_run("user.cl")
                            .output(),
                        _ => cr.stdin(&format!("{expr}\n/quit\n")).output(),
                    };
                    let label = format!("LK1 {shape} third={third} {mode} start={start}");
                    ev.leg(
                        &format!("{label} no keying drift"),
                        !e::text(&o).contains("keying drift"),
                        &o,
                    );
                    ev.leg(&label, answers(&o, mode, 4), &o);
                    cr = o.run_again();
                }
            }
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.3.8, §8.5; design/int/s130-src-defects.md §39 — LK1: restoring a constructor's caller loads its path-only type dependency.
// defect: class=wrong-reject locus=src/process_form/cache_restore.rs::walk_restored_module found=S130 owner=/dev
#[test]
fn s130_lk1_cached_path_only_constructor_keeps_type() {
    lookup_only_cached_type(false);
}

// spec: spec/08-modules.md §8.3.8, §8.5 — LK1: direct matching, a written import, a type annotation and a generic type keep their cached behavior.
#[test]
fn s130_lk1_cached_type_four_controls() {
    lookup_only_cached_type(true);
}

// spec: spec/08-modules.md §8.8.1, §8.3.8; design/int/s130-src-defects.md §39 — PR3a/b: cached generic bodies, templates and prelude types retain their provider, including re-exports.
// defect: class=wrong-reject locus=src/process_form/cache_restore.rs found=S130 owner=/dev
#[test]
fn s130_pr3_cached_body_template_and_type_keep_prelude() {
    let mut ev = e::Evidence::default();
    for kind in ["function", "generic", "macro", "type"] {
        for reexport in [false, true] {
            for explicit in [false, true] {
                let provider = if kind == "type" {
                    "(deftype P [:primitives/Int v])\n"
                } else {
                    "(defn pp [] 7)\n"
                };
                let name = if kind == "type" { "P" } else { "pp" };
                let c_body = match kind {
                    "generic" => "(defn k [x] (pp))\n",
                    "macro" => "(defmacro k [] `(pp))\n",
                    "type" => "(defn k [] (P 7))\n",
                    _ => "(defn k [] (pp))\n",
                };
                let expr = match kind {
                    "generic" => "(c/k 3)",
                    "type" => "(let [v (c/k)] 7)",
                    _ => "(c/k)",
                };
                for mode in ["run", "link", "repl"] {
                    let mut cr = e::bare()
                        .prelude(if reexport {
                            "(export [w [*]])\n"
                        } else {
                            provider
                        })
                        .file("w.cl", &format!("(import [prelude []])\n{provider}"))
                        .file(
                            "c.cl",
                            &format!(
                                "{}{c_body}",
                                if explicit {
                                    format!("(import [prelude [{name}]])\n")
                                } else {
                                    String::new()
                                }
                            ),
                        )
                        .user(&format!(
                            "(import [prelude []])\n(defn main [] (primitives/pure {expr}))\n"
                        ));
                    for start in 0..5 {
                        // Link requires its object cache; removing this case's owned,
                        // regenerable cache gives its cold-start control.
                        if start == 4 {
                            if mode == "link" {
                                let seed = cr.run("user.cl").output();
                                let cache = seed.tmpdir.join(".cranelisp-cache");
                                if cache.exists() {
                                    std::fs::remove_dir_all(cache).unwrap();
                                }
                                cr = seed.run_again();
                            } else {
                                cr = cr.cli_flag("--no-cache");
                            }
                        }
                        let o = match mode {
                            "run" => cr.run("user.cl").output(),
                            "link" => cr
                                .timeout(std::time::Duration::from_secs(10))
                                .link_then_run("user.cl")
                                .output(),
                            _ => cr.stdin(&format!("{expr}\n/quit\n")).output(),
                        };
                        let label = format!(
                            "PR3 {kind} reexport={reexport} explicit={explicit} {mode} start={start}"
                        );
                        ev.leg(&label, answers(&o, mode, 7), &o);
                        cr = o.run_again();
                    }
                }
            }
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.3.8, §8.8.1 — PR3d: a changed prelude invalidates its caller's cached body.
#[test]
fn s130_pr3_changed_prelude_rebuilds_child_control() {
    let mut ev = e::Evidence::default();
    for mode in ["run", "link", "repl"] {
        let mut cr = e::bare()
            .prelude("(defn pp [] 7)\n")
            .file("c.cl", "(defn k [] (pp))\n")
            .user("(import [prelude []])\n(defn main [] (primitives/pure (c/k)))\n");
        for expected in [7, 9] {
            if expected == 9 {
                cr = cr.prelude("(defn pp [] 9)\n");
            }
            let o = match mode {
                "run" => cr.run("user.cl").output(),
                "link" => cr
                    .timeout(std::time::Duration::from_secs(10))
                    .link_then_run("user.cl")
                    .output(),
                _ => cr.stdin("(c/k)\n/quit\n").output(),
            };
            ev.leg(
                &format!("PR3 changed-prelude control {mode} expected={expected}"),
                answers(&o, mode, expected),
                &o,
            );
            cr = o.run_again();
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.8.1, §8.3.8 — a cached start with no prelude recipient does not load the prelude.
#[test]
fn s130_pr3_no_recipient_cached_start_does_not_load_prelude() {
    let mut ev = e::Evidence::default();
    for mode in ["run", "link", "repl"] {
        let cr = e::bare()
            .prelude("(defn pp [] 99)\n")
            .file("c.cl", "(import [prelude []])\n(defn k [] 7)\n")
            .user("(import [prelude []])\n(defn main [] (primitives/pure (c/k)))\n");
        let seed = alias_capture(cr, mode);
        ev.leg(
            &format!("PR3 no recipient {mode} seed"),
            answers(&seed, mode, 7),
            &seed,
        );
        // An invalid prelude makes an accidental load observable as a refusal.
        let warm = alias_capture(
            seed.run_again()
                .prelude("(defn must-not-be-read []")
                .env("CRANELISP_MODULE_TRACE", "1"),
            mode,
        );
        ev.leg(
            &format!("PR3 no recipient {mode} cached child"),
            warm.stderr.contains("cache hit (.meta valid) for c"),
            &warm,
        );
        ev.leg(
            &format!("PR3 no recipient {mode} no prelude load"),
            answers(&warm, mode, 7) && !warm.stderr.lines().any(|line| line.contains("prelude")),
            &warm,
        );
    }
    ev.finish();
}

fn alias_capture(cr: Cranelisp, mode: &str) -> CrOutput {
    match mode {
        "run" => cr.run("user.cl").output(),
        "link" => cr
            .timeout(std::time::Duration::from_secs(10))
            .link_then_run("user.cl")
            .output(),
        _ => cr.stdin("(c/k)\n/quit\n").output(),
    }
}

// spec: spec/08-modules.md §8.6.6, §8.8.1, §8.10.2 — PR6: written imports follow aliases when deciding whether a module receives the prelude.
// defect: class=wrong-reject locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_pr6_prelude_alias_and_cycle_twins_sixty_fresh_twenty_cached() {
    let mut ev = e::Evidence::default();
    for workers in [1, 4] {
        for mode in ["run", "link", "repl"] {
            for shape in ["alias", "without-alias", "reverse-alias"] {
                let mut warm = None;
                for cached in [false, true] {
                    for start in 0..e::start_count(cached) {
                        let cr = if cached {
                            warm.take().unwrap()
                        } else {
                            let import = match shape {
                                "alias" => {
                                    "(import [(other prelude) []])\n(import [prelude [pp]])\n"
                                }
                                "reverse-alias" => "(import [(prelude p) []])\n(import [p [pp]])\n",
                                _ => "(import [prelude [pp]])\n",
                            };
                            e::bare().prelude("(import [x [one]])\n(defn pp [] 7)\n")
                                .file("x.cl", &format!("{import}(defn one [] (pp))\n"))
                                .file("other.cl", "(import [prelude []])\n(defn pp [] 7)\n")
                                .file("c.cl", "(import [prelude []])\n(defn k [] (x/one))\n")
                                .user("(import [prelude []])\n(defn main [] (primitives/pure (c/k)))\n")
                        };
                        let o = alias_capture(
                            cr.cli_flag("--priority-workers")
                                .cli_flag(&workers.to_string())
                                .env("CRANELISP_MODULE_TRACE", "1"),
                            mode,
                        );
                        let text = e::text(&o);
                        let ok = if shape == "alias" {
                            answers(&o, mode, 7)
                        } else {
                            let (line, span) = if shape == "reverse-alias" {
                                (2, "26..43")
                            } else {
                                (1, "0..23")
                            };
                            let path = o.tmpdir.join("x.cl");
                            let cycle = "circular dependency detected: x -> prelude -> x";
                            let expected = if mode == "repl" {
                                format!("  module error in {}: at {span}: {cycle}", path.display())
                            } else {
                                format!(
                                    "x.cl:{line}:1: error: module error in {}: at {span}: module 'x' failed: {cycle}",
                                    path.display()
                                )
                            };
                            let refusals: Vec<_> = text
                                .lines()
                                .filter(|line| line.contains("circular dependency detected:"))
                                .collect();
                            let refusal = refusals == [expected.as_str()]
                                && (mode != "repl" || text.contains("[errors: x.cl]"));
                            refusal
                                && o.status.code() == Some(if mode == "repl" { 0 } else { 1 })
                                && !e::value(&o.stdout, 7)
                        };
                        ev.leg(
                            &format!(
                                "PR6 {shape} {mode} workers={workers} cached={cached} start={start}"
                            ),
                            ok,
                            &o,
                        );
                        if cached && shape == "alias" {
                            ev.leg(
                                "PR6 cached alias restores x",
                                o.stderr.contains("cache hit (.meta valid) for x"),
                                &o,
                            );
                        }
                        warm = Some(o.run_again());
                    }
                }
            }
        }
    }
    ev.finish();
}

fn typed_prelude_cycle(shape: &str) {
    let mut ev = e::Evidence::default();
    let off = "(import [prelude []])\n";
    for cached in [false, true] {
        for form in ["import", "export"] {
            let indirect = shape != "direct";
            let through_n = shape.starts_with("second-");
            let qualified = shape.ends_with("qualified");
            let older = shape == "older-cycle";
            let edge = if qualified {
                "(defn one [] (x/one))\n"
            } else {
                "(export [x [one]])\n"
            };
            let m = if through_n {
                format!("{off}(import [n [nn]])\n(defn one [] (nn))\n")
            } else if older {
                format!("{off}(defn older [] (a/f))\n(defn one [] (x/one))\n")
            } else {
                format!("{off}{edge}")
            };
            let cr = e::bare()
                .prelude("; keep this prelude byte for byte\n(defn pp [] 7)\n")
                .user(off)
                .file("x.cl", "(defn one [] 3)\n")
                .file("m.cl", &m)
                .file("n.cl", &format!("{off}{edge}(defn nn [] 5)\n"))
                .file("a.cl", &format!("{off}(defn f [] (b/f))\n"))
                .file("b.cl", &format!("{off}(defn f [] (a/f))\n"));
            let seed = cr.stdin("(prelude/pp)\n/quit\n").output();
            ev.leg("typed cycle seed answers", e::value(&seed.stdout, 7), &seed);
            let before = seed.read_tmp("prelude.cl");
            let module = if indirect { "m" } else { "x" };
            let input = format!("/mod prelude\n818181\n({form} [{module} [one]])\n919191\n/quit\n");
            let mut cr = seed.run_again().env("CRANELISP_MODULE_TRACE", "1");
            if !cached {
                cr = cr.cli_flag("--no-cache");
            }
            let out = cr.stdin(&input).output();
            let label = format!("PR5/PR1l {shape} {form} cached={cached}");
            if cached {
                ev.leg(
                    &format!("{label} restores prelude cache"),
                    out.stderr.contains("cache hit (.meta valid) for prelude"),
                    &out,
                );
            }
            let cycle = if older {
                "circular dependency detected: b -> a -> b"
            } else if through_n {
                "circular dependency detected: x -> prelude -> m -> n -> x"
            } else if indirect {
                "circular dependency detected: x -> prelude -> m -> x"
            } else {
                "circular dependency detected: x -> prelude -> x"
            };
            let refusal = e::turn(&out, 2);
            ev.leg(
                &format!("{label} typed refusal"),
                refusal.contains(cycle)
                    || (older
                        && refusal
                            .contains("circular dependency detected: x -> prelude -> m -> x")),
                &out,
            );
            ev.leg(
                &format!("{label} prelude bytes"),
                out.read_tmp("prelude.cl") == before,
                &out,
            );
            let mut cr = out.run_again();
            if older {
                // Once the unrelated cycle is mended, the turn's own cycle
                // must still be refused rather than saved.
                cr = cr.file("b.cl", &format!("{off}(defn f [] 4)\n"));
                let mended = cr.stdin(&input).output();
                ev.leg(
                    &format!("{label} own cycle after mend"),
                    e::turn(&mended, 2)
                        .contains("circular dependency detected: x -> prelude -> m -> x"),
                    &mended,
                );
                ev.leg(
                    &format!("{label} bytes after mend"),
                    mended.read_tmp("prelude.cl") == before,
                    &mended,
                );
                cr = mended.run_again();
            }
            for uncached in [false, true] {
                if uncached {
                    cr = cr.cli_flag("--no-cache");
                }
                let next = cr.stdin("(prelude/pp)\n/quit\n").output();
                ev.leg(
                    &format!("{label} restart uncached={uncached}"),
                    next.status.success() && e::value(&next.stdout, 7) && e::clean(&e::text(&next)),
                    &next,
                );
                cr = next.run_again();
            }
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.8.1, §8.10.2; repl/spec/15-session-persistence.md §15.4 — PR5: typed imports and exports refuse a direct prelude cycle without saving or locking restart.
// defect: class=module-state locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_pr5_typed_direct_cycle_keeps_prelude_and_restart() {
    typed_prelude_cycle("direct");
}

// spec: spec/08-modules.md §8.8.1, §8.10.2; repl/spec/15-session-persistence.md §15.4 — PR1l: the typed edge walks an intermediate export.
// defect: class=module-state locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_pr1l_typed_cycle_through_export_keeps_prelude_and_restart() {
    typed_prelude_cycle("export");
}

// spec: spec/08-modules.md §8.5, §8.8.1, §8.10.2; repl/spec/15-session-persistence.md §15.4 — PR1l: the typed edge walks a qualified call.
// defect: class=module-state locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_pr1l_typed_cycle_through_qualified_call_keeps_prelude_and_restart() {
    typed_prelude_cycle("qualified");
}

// spec: spec/08-modules.md §8.8.1, §8.10.2; repl/spec/15-session-persistence.md §15.4 — PR1l: a second module exports the prelude recipient.
// defect: class=module-state locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_pr1l_typed_cycle_through_second_export_keeps_prelude_and_restart() {
    typed_prelude_cycle("second-export");
}

// spec: spec/08-modules.md §8.5, §8.8.1, §8.10.2; repl/spec/15-session-persistence.md §15.4 — PR1l: a second module calls the prelude recipient.
// defect: class=module-state locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_pr1l_typed_cycle_through_second_call_keeps_prelude_and_restart() {
    typed_prelude_cycle("second-qualified");
}

// spec: spec/08-modules.md §8.5, §8.8.1, §8.10.2; repl/spec/15-session-persistence.md §15.4 — PR1l: an older reachable cycle also refuses the turn; mending it reveals the prelude cycle.
// defect: class=module-state locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_pr1l_older_reachable_cycle_does_not_save_prelude() {
    typed_prelude_cycle("older-cycle");
}

// spec: spec/08-modules.md §8.8.1, §8.10.2; repl/spec/15-session-persistence.md §15.4 — PR5: a typed import in an opted-out intermediary cannot close the prelude cycle or alter either file.
// Control: green before PR5 and part P; this does not establish either repair.
#[test]
fn s130_pr5_typed_intermediary_cycle_keeps_files_and_restart() {
    let mut ev = e::Evidence::default();
    for cached in [false, true] {
        let seed = e::bare()
            .prelude("(import [m [mm]])\n(defn pp [] 7)\n")
            .file("m.cl", "(import [prelude []])\n(defn mm [] 4)\n")
            .file("x.cl", "(defn one [] 3)\n")
            .user("(import [prelude []])\n")
            .stdin("(prelude/pp)\n/quit\n")
            .output();
        ev.leg("PR5 intermediary seed", e::value(&seed.stdout, 7), &seed);
        let prelude = seed.read_tmp("prelude.cl");
        let m = seed.read_tmp("m.cl");
        let mut cr = seed.run_again().env("CRANELISP_MODULE_TRACE", "1");
        if !cached {
            cr = cr.cli_flag("--no-cache");
        }
        let out = cr
            .stdin("/mod m\n818181\n(import [x [one]])\n919191\n/quit\n")
            .output();
        if cached {
            ev.leg(
                "PR5 intermediary restores m cache",
                out.stderr.contains("cache hit (.meta valid) for m"),
                &out,
            );
        }
        ev.leg(
            &format!("PR5 intermediary refusal cached={cached}"),
            super::helpers::e2e::marked_repl_turn(&out)
                .contains("circular dependency detected: x -> prelude -> m -> x"),
            &out,
        );
        ev.leg(
            "PR5 intermediary bytes",
            out.read_tmp("prelude.cl") == prelude && out.read_tmp("m.cl") == m,
            &out,
        );
        let mut cr = out.run_again();
        for uncached in [false, true] {
            if uncached {
                cr = cr.cli_flag("--no-cache");
            }
            let next = cr.stdin("(prelude/pp)\n/quit\n").output();
            ev.leg(
                &format!("PR5 intermediary restart uncached={uncached}"),
                next.status.success() && e::value(&next.stdout, 7) && e::clean(&e::text(&next)),
                &next,
            );
            cr = next.run_again();
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.5, §8.8.1, §8.10.2 — PR1l: written indirect cycles name the prelude recipient on twenty four-worker starts, with and without cache.
#[test]
fn s130_pr1l_written_indirect_cycles_twenty_four_worker_starts() {
    let mut ev = e::Evidence::default();
    for second in [false, true] {
        for qualified in [false, true] {
            let off = "(import [prelude []])\n";
            let edge = if qualified {
                "(defn one [] (x/one))\n"
            } else {
                "(export [x [one]])\n"
            };
            let mut cr = e::bare()
                .prelude("(import [m [one]])\n(defn pp [] 7)\n")
                .file(
                    "m.cl",
                    &format!(
                        "{off}{}",
                        if second { "(import [n [one]])\n" } else { edge }
                    ),
                )
                .file("n.cl", &format!("{off}{edge}"))
                .file("x.cl", "(defn one [] 3)\n")
                .user("(defn main [] (primitives/pure 7))\n");
            let cycle = if second {
                "circular dependency detected: x -> prelude -> m -> n -> x"
            } else {
                "circular dependency detected: x -> prelude -> m -> x"
            };
            for uncached in [false, true] {
                for start in 0..20 {
                    cr = e::four_workers(cr);
                    if uncached {
                        cr = cr.cli_flag("--no-cache");
                    }
                    let out = cr.stdin("(prelude/pp)\n/quit\n").output();
                    let t = e::text(&out);
                    ev.leg(&format!("PR1l written second={second} qualified={qualified} uncached={uncached} start={start}"),
                        t.contains(cycle) && t.contains("[errors: x.cl]") && !e::value(&out.stdout, 7), &out);
                    cr = out.run_again();
                }
            }
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.3.8, §8.5, §8.10.2 — PR1l controls: a qualified-call cycle retains its diagnostic and a declared child can import its parent.
#[test]
fn s130_pr1l_qualified_cycle_and_child_parent_controls() {
    let cycle = e::bare()
        .file("a.cl", "(defn f [] (b/f))\n")
        .file("b.cl", "(defn f [] (a/f))\n")
        .stdin("(a/f)\n/quit\n")
        .output();
    assert!(
        e::text(&cycle).contains("circular dependency detected: b -> a -> b"),
        "{}",
        e::text(&cycle)
    );
    let child = e::bare()
        .file("a.cl", "(mod child)\n(defn f [] 7)\n")
        .file("a/child.cl", "(import [super [f]])\n(defn g [] (f))\n")
        .stdin("(a.child/g)\n/quit\n")
        .output();
    assert!(
        e::value(&child.stdout, 7) && e::clean(&e::text(&child)),
        "{}",
        e::text(&child)
    );
}
