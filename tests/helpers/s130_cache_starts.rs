use super::helpers::e2e::{CrOutput, Cranelisp};
use super::s130_overlap_evidence as e;

fn answer(o: &CrOutput, mode: &str, n: i32) -> bool {
    e::clean(&e::text(o))
        && o.status.code() == Some(if mode == "repl" { 0 } else { n })
        && (mode != "repl" || e::value(&o.stdout, n))
}

fn dotted(cr: Cranelisp, mode: &str) -> CrOutput {
    if mode == "repl" {
        cr.cli_flag("a.b").stdin("(f)\n/quit\n").output()
    } else {
        cr.run("a.b").output()
    }
}

const CHILD: &str = "(deftype T C)\n(defn f [] 7)\n(defn main [] (primitives/pure (f)))\n";

// spec: spec/08-modules.md §8.10.1, §8.3.8 — D1: a parent that only declares the dotted entry restores with four workers.
#[test]
fn s130_d1_parent_four_workers_sixty_fresh_twenty_cached() {
    let mut ev = e::Evidence::default();
    for mode in ["run", "repl"] {
        e::four_worker_starts(
            || e::bare().file("a.cl", "(mod b)\n").file("a/b.cl", CHILD),
            |cr| dotted(cr.env("CRANELISP_MODULE_TRACE", "1"), mode),
            |i, cached, o| {
                ev.leg(
                    &format!("D1 four {mode} cached={cached} start={i}"),
                    answer(o, mode, 7)
                        && (!cached || o.stderr.contains("cache hit (.meta valid) for a\n")),
                    o,
                )
            },
            true,
        );
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.10.1, §8.3.8 — D2: a parent using the child rechecks, including after f moves to another slot.
#[test]
fn s130_d2_parent_uses_child_four_workers_sixty_fresh_twenty_cached() {
    let mut ev = e::Evidence::default();
    for usage in [
        "(defn p [] (a.b/f))",
        "(import [a.b [f]])\n(defn p [] (f))",
        "(defn p [:a.b/T x] 9)",
    ] {
        for mode in ["run", "repl"] {
            e::four_worker_starts(
                || {
                    e::bare()
                        .file("a.cl", &format!("(mod b)\n{usage}\n"))
                        .file("a/b.cl", CHILD)
                },
                |cr| dotted(cr.env("CRANELISP_MODULE_TRACE", "1"), mode),
                |i, cached, o| {
                    ev.leg(
                        &format!("D2 four {usage} {mode} cached={cached} start={i}"),
                        answer(o, mode, 7) && !o.stderr.contains("cache hit (.meta valid) for a\n"),
                        o,
                    )
                },
                true,
            );
            let old = dotted(
                e::four_workers(
                    e::bare()
                        .file("a.cl", &format!("(mod b)\n{usage}\n"))
                        .file("a/b.cl", CHILD),
                ),
                mode,
            );
            ev.leg("D2 slot move initial control", answer(&old, mode, 7), &old);
            let moved = CHILD.replace("(defn f [] 7)", "(defn earlier [] 99)\n(defn f [] 8)");
            let o = dotted(
                e::four_workers(old.run_again().file("a/b.cl", &moved)),
                mode,
            );
            ev.leg("D2 moved f answers 8", answer(&o, mode, 8), &o);
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.6.7, §8.10.1, §8.3.8 — D3: an explicitly imported implementation writer remains a dependency.
#[test]
fn s130_d3_imported_child_impl_four_workers_sixty_fresh_twenty_cached() {
    let mut ev = e::Evidence::default();
    let child =
        "(import [tr [E ee]])\n(impl E primitives/Int (defn ee [x] 7))\n(defn token [] 0)\n";
    let make = || {
        e::bare()
            .file("tr.cl", "(deftrait E (ee [self] primitives/Int))\n")
            .file("a.cl", "(mod c)\n(import [a.c [token]])\n")
            .file("a/c.cl", child)
            .user("(import [a [*] tr [ee]])\n(defn main [] (primitives/pure (ee 3)))\n")
    };
    e::four_worker_starts(
        make,
        |cr| cr.run("user.cl").output(),
        |i, cached, o| {
            ev.leg(
                &format!("D3 four cached={cached} start={i}"),
                answer(o, "run", 7),
                o,
            )
        },
        true,
    );
    let old = e::four_workers(make()).run("user.cl").output();
    ev.leg("D3 edit setup control", answer(&old, "run", 7), &old);
    let new = e::four_workers(
        old.run_again()
            .file("a/c.cl", &child.replace("[x] 7", "[x] 8")),
    )
    .run("user.cl")
    .output();
    ev.leg("D3 changed implementation", answer(&new, "run", 8), &new);
    std::fs::remove_file(new.tmpdir.join("a/c.cl")).unwrap();
    let gone = e::four_workers(new.run_again()).run("user.cl").output();
    let t = e::text(&gone);
    ev.leg(
        "D3 missing writer refused",
        gone.status.code() == Some(1) && t.to_lowercase().contains("error"),
        &gone,
    );
    let cold = e::four_workers(gone.run_again())
        .cli_flag("--no-cache")
        .run("user.cl")
        .output();
    ev.leg(
        "D3 missing writer fresh control",
        cold.status.code() == Some(1) && e::text(&cold) == t,
        &cold,
    );
    ev.finish();
}

// spec: spec/08-modules.md §8.10.1, §8.3.8 — D4: a declared child is checked afresh while its parent restores.
#[test]
fn s130_d4_changed_child_four_workers_sixty_fresh_twenty_cached() {
    let mut ev = e::Evidence::default();
    let make = || {
        e::bare()
            .file("a.cl", "(mod b)\n")
            .file("a/b.cl", CHILD)
            .user("(import [a []])\n(defn main [] (primitives/pure (a.b/f)))\n")
    };
    e::four_worker_starts(
        make,
        |cr| cr.run("user.cl").output(),
        |i, cached, o| {
            ev.leg(
                &format!("D4 four cached={cached} start={i}"),
                answer(o, "run", 7),
                o,
            )
        },
        true,
    );
    for broken in [false, true] {
        let old = e::four_workers(make()).run("user.cl").output();
        ev.leg("D4 initial control", answer(&old, "run", 7), &old);
        let body = if broken {
            "(defn f []".to_string()
        } else {
            CHILD.replace("[] 7", "[] 8")
        };
        let out = e::four_workers(old.run_again().file("a/b.cl", &body))
            .env("CRANELISP_MODULE_TRACE", "1")
            .run("user.cl")
            .output();
        ev.leg(
            "D4 restored parent observes child",
            out.stderr.contains("cache hit (.meta valid) for a\n")
                && if broken {
                    out.status.code() == Some(1) && e::text(&out).to_lowercase().contains("error")
                } else {
                    answer(&out, "run", 8)
                },
            &out,
        );
        let cold = e::four_workers(out.run_again())
            .cli_flag("--no-cache")
            .run("user.cl")
            .output();
        ev.leg(
            "D4 changed child fresh control",
            if broken {
                cold.status.code() == Some(1)
            } else {
                answer(&cold, "run", 8)
            },
            &cold,
        );
        std::fs::remove_file(cold.tmpdir.join("a/b.cl")).unwrap();
        let gone = e::four_workers(cold.run_again()).run("user.cl").output();
        ev.leg(
            "D4 missing child refused",
            gone.status.code() == Some(1) && e::text(&gone).contains("a.b"),
            &gone,
        );
    }
    ev.finish();
}

// spec: design/int/session-transaction.md §7.5, §8.2; repl/spec/00-cli-invocation.md §0.6 — §29's many-instance starts retain capacity with four workers.
#[test]
fn s130_many_instances_four_workers_sixty_fresh_twenty_cached() {
    let source = many_instance_source();
    let mut ev = e::Evidence::default();
    e::four_worker_starts(
        || e::bare().user(&source),
        |cr| cr.run("user.cl").output(),
        |i, cached, o| {
            ev.leg(
                &format!("many instances four cached={cached} start={i}"),
                answer(o, "run", 7),
                o,
            )
        },
        true,
    );
    ev.finish();
}

fn many_instance_source() -> String {
    let mut source = String::new();
    for i in 0..300 {
        source.push_str(&format!(
            "(defn id{i} [x] x)\n(defn use{i} [] (id{i} {i}))\n"
        ));
    }
    source.push_str("(defn main [] (primitives/pure (primitives/add-i64 (use0) (use7))))\n");
    source
}

// spec: design/int/session-transaction.md §7.5, §8.2; repl/spec/00-cli-invocation.md §0.6 — §29's many-instance cached starts keep capacity when modes alternate.
#[test]
fn s130_many_instances_four_workers_twenty_cached_mixed_modes() {
    let first = e::four_workers(e::bare().user(&many_instance_source()))
        .run("user.cl")
        .output();
    let mut ev = e::Evidence::default();
    ev.leg(
        "many instances mixed setup",
        answer(&first, "run", 7),
        &first,
    );
    let mut cr = first.run_again();
    let count = if e::full_starts() {
        e::start_count(true)
    } else {
        3
    };
    eprintln!("many instances mixed count={count}");
    for i in 0..count {
        let mode = ["run", "link", "repl"][i % 3];
        let cr_four = e::four_workers(cr);
        let o = match mode {
            "run" => cr_four.run("user.cl").output(),
            "link" => cr_four
                .timeout(std::time::Duration::from_secs(10))
                .link_then_run("user.cl")
                .output(),
            _ => cr_four.stdin("(use7)\n/quit\n").output(),
        };
        ev.leg(
            &format!("many instances four mixed cached={i} {mode}"),
            answer(&o, mode, 7) && (mode != "link" || o.linked_execution_elapsed.is_some()),
            &o,
        );
        cr = o.run_again();
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.3.8; repl/spec/15-session-persistence.md §15.4 — §29's entry importer restores at the third start, including with four workers.
#[test]
fn s130_entry_importer_four_workers_sixty_sequences_twenty_cached() {
    let input = "/mod imp\n(k)\n/quit\n";
    let mut ev = e::Evidence::default();
    e::four_worker_starts(
        || {
            let first = e::four_workers(
                e::bare()
                    .user("(defn f [] 7)\n")
                    .file("imp.cl", "(import [user [f]])\n(defn k [] (f))\n"),
            )
            .stdin(input)
            .output();
            assert!(
                answer(&first, "repl", 7),
                "entry importer first start: {}",
                e::text(&first)
            );
            let second = e::four_workers(first.run_again()).stdin(input).output();
            assert!(
                answer(&second, "repl", 7),
                "entry importer second start: {}",
                e::text(&second)
            );
            second.run_again()
        },
        |cr| cr.env("CRANELISP_MODULE_TRACE", "1").stdin(input).output(),
        |i, cached, o| {
            ev.leg(
                &format!("entry importer four third-start sequence={i} cached={cached}"),
                answer(o, "repl", 7) && o.stderr.contains("cache hit (.meta valid) for imp"),
                o,
            )
        },
        true,
    );
    ev.finish();
}
