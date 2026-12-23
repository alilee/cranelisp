use super::helpers::e2e::Cranelisp;
use super::s130_evidence as e;

fn fixture(kind: &str) -> Cranelisp {
    let (tr, a, b) = match kind {
        "constructor" => (
            "(deftype (Opt a) Nn (Sm [:a v]))",
            "(import [tr [Sm]])\n(defn a1 [] (let [v (Sm 1)] 11))",
            "(import [tr [Sm]])\n(defn b1 [] (let [v (Sm 1)] 13))",
        ),
        "concrete" => (
            "(defn gen [:primitives/Int x] 1)",
            "(defn a1 [] (primitives/add-i64 (tr/gen 1) 10))",
            "(defn b1 [] (primitives/add-i64 (tr/gen 2) 12))",
        ),
        "own" => (
            "(defn gen [x] 1)",
            "(defn ga [x] 1)\n(defn a1 [] (primitives/add-i64 (ga 1) 10))",
            "(defn gb [x] 1)\n(defn b1 [] (primitives/add-i64 (gb 2) 12))",
        ),
        "different" => (
            "(defn gen [x] 1)",
            "(defn a1 [] (primitives/add-i64 (tr/gen 1) 10))",
            "(defn b1 [] (primitives/add-i64 (tr/gen \"s\") 12))",
        ),
        _ => (
            "(defn gen [x] 1)",
            "(defn a1 [] (primitives/add-i64 (tr/gen 1) 10))",
            "(defn b1 [] (primitives/add-i64 (tr/gen 2) 12))",
        ),
    };
    e::bare().file("tr.cl", tr).file("a.cl", a).file("b.cl", b)
}
fn run(cr: Cranelisp, mode: &str, source: &str, expr: &str) -> super::helpers::e2e::CrOutput {
    if mode == "repl" {
        return cr.stdin(&format!("{source}\n{expr}\n/quit\n")).output();
    }
    let cr = cr.file(
        "main.cl",
        &format!("{source}\n(defn main [] (primitives/pure {expr}))\n"),
    );
    match mode {
        "run" => cr.run("main.cl").output(),
        "link" => cr
            .timeout(std::time::Duration::from_secs(10))
            .link_then_run("main.cl")
            .output(),
        _ => cr.stdin(&format!("{source}\n{expr}\n/quit\n")).output(),
    }
}
fn answer(o: &super::helpers::e2e::CrOutput, mode: &str) -> bool {
    if mode == "repl" {
        o.status.success() && e::value(&e::text(o), 24) && e::clean(&e::text(o))
    } else {
        o.status.code() == Some(24)
    }
}

// spec: spec/08-modules.md §8.3, §8.6 — IM1: compiled instances are not wildcard names.
// defect: class=wrong-reject locus=src/imports.rs found=S130 owner=/dev
#[test]
fn s130_im1_wildcards_share_instances_and_preserve_real_clashes() {
    im1(
        false,
        &[
            "generic",
            "family",
            "constructor",
            "by-name",
            "different",
            "concrete",
            "own",
            "home",
            "reexport",
        ],
    );
}

fn im1(four: bool, kinds: &[&str]) {
    let mut evidence = e::Evidence::default();
    for &kind in kinds {
        for mode in ["run", "link", "repl"] {
            let import = if kind == "by-name" {
                "(import [a [a1] b [b1]])"
            } else if kind == "home" {
                "(import [tr [*] a [*] b [b1]])"
            } else {
                "(import [a [*] b [*]])"
            };
            let make = || {
                let cr = fixture(kind);
                if kind == "family" {
                    cr.file("tr.cl", "(defn gen ([x] 1) ([x y] 2))")
                } else if kind == "home" {
                    cr.file("tr.cl", "(defn gen [x] 1)\n(defn own [] (gen 1))")
                } else if kind == "reexport" {
                    cr.file(
                        "a.cl",
                        "(export [b [*]])\n(defn a1 [] (primitives/add-i64 (tr/gen 1) 10))",
                    )
                } else {
                    cr
                }
            };
            if four {
                e::four_worker_starts(
                    make,
                    |cr| run(cr, mode, import, "(primitives/add-i64 (a1) (b1))"),
                    |i, cached, o| {
                        evidence.leg(
                            &format!("IM1 four {kind} {mode} cached={cached} start={i}"),
                            answer(o, mode) && (!cached || o.stderr.contains("cache hit")),
                            o,
                        )
                    },
                    true,
                );
            } else {
                let o = run(make(), mode, import, "(primitives/add-i64 (a1) (b1))");
                evidence.leg(&format!("IM1 {kind} {mode}"), answer(&o, mode), &o);
                let cached = o.run_again().env("CRANELISP_MODULE_TRACE", "1");
                let o = run(cached, mode, import, "(primitives/add-i64 (a1) (b1))");
                evidence.leg(
                    &format!("IM1 {kind} {mode} cached"),
                    answer(&o, mode) && o.stderr.contains("cache hit"),
                    &o,
                );
            }
            let o = run(make(), mode, import, "(primitives/str-len (a1))");
            evidence.leg(
                &format!("IM1 {kind} {mode} wrong-type twin"),
                e::mismatch(&e::text(&o)) && (mode != "repl" || e::clean(e::turn(&o, 0))),
                &o,
            );
        }
    }
    for mode in ["run", "link", "repl"] {
        let o = run(
            e::bare()
                .file("a.cl", "(defn a1 [] 11)")
                .file("b.cl", "(defn a1 [] 13)"),
            mode,
            "(import [a [*] b [*]])",
            "(a1)",
        );
        evidence.leg(
            &format!("IM1 true clash {mode}"),
            e::text(&o).contains("overlap"),
            &o,
        );
    }
    evidence.finish();
}

// spec: spec/09-macros.md §9.1; spec/08-modules.md §8.3 — IN-1: public macro code reaches its home generic instance.
#[test]
fn s130_in1_public_macro_calls_generic_fresh_and_cached() {
    let mut evidence = e::Evidence::default();
    for mode in ["run", "link", "repl"] {
        let make = e::bare().file("dep.cl", "(defn- private-id [x] x)\n(defn public-id [x] (private-id x))\n").file("mac.cl", "(import [dep [public-id]])\n(defmacro twenty-four [] (public-id (macros/SexpInt 24)))\n");
        let source = "(import [mac [twenty-four]])";
        let o = run(make, mode, source, "(twenty-four)");
        evidence.leg(&format!("IN-1 macro {mode} fresh"), answer(&o, mode), &o);
        let cr = o.run_again().env("CRANELISP_MODULE_TRACE", "1");
        let o = run(
            cr,
            mode,
            &format!("{source}\n; force the consumer to expand from the cached macro"),
            "(twenty-four)",
        );
        evidence.leg(
            &format!("IN-1 macro {mode} cached"),
            answer(&o, mode) && o.stderr.contains("cache hit (.meta valid) for mac"),
            &o,
        );
    }
    evidence.finish();
}

fn im2_fixture(cause: &str) -> Cranelisp {
    match cause {
        "instance" => fixture("generic"),
        "clash" => e::bare()
            .file("a.cl", "(defn a1 [] 11)\n(defn x [] 1)")
            .file("b.cl", "(defn b1 [] 13)\n(defn x [] 2)"),
        "type" => e::bare()
            .file("a.cl", "(defn a1 [] 11)")
            .file("b.cl", "(defn b1 [] (primitives/add-i64 true 1))"),
        "parse" => e::bare()
            .file("a.cl", "(defn a1 [] 11)")
            .file("b.cl", "(defn b1 []"),
        _ => e::bare()
            .file("a.cl", "(defn a1 [] 11)")
            .file("b.cl", "(defn b1 [] 13)"),
    }
}
fn warm(cr: Cranelisp, cached: bool) -> Cranelisp {
    if !cached {
        return cr;
    }
    let o = cr.stdin("(a/a1)\n/quit\n").output();
    assert!(
        e::value(&e::text(&o), 11) && e::clean(&e::text(&o)),
        "cache setup: {}",
        e::text(&o)
    );
    o.run_again().env("CRANELISP_MODULE_TRACE", "1")
}
fn undefined(t: &str, name: &str) -> bool {
    t.contains("undefined") && t.contains(name)
}

// spec: repl/spec/15-session-persistence.md §15.4; spec/08-modules.md §8.5.4 — IM2: refused imports and exports commit nothing.
// defect: class=partial-record-update locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_im2_refused_multi_module_forms_leave_no_names_alias_or_saved_definition() {
    let mut evidence = e::Evidence::default();
    for cause in [
        "instance",
        "clash",
        "missing",
        "type",
        "parse",
        "import-alias",
        "export-alias",
        "name",
    ] {
        for cached in [false, true] {
            let form = match cause {
                "missing" => "(import [a [a1] nope [*]])",
                "import-alias" => "(import [(a al) [a1] b [nosuch]])",
                "export-alias" => "(export [(a al) [a1] b [nosuch]])",
                "name" => "(import [a [a1] b [nosuch]])",
                _ => "(import [a [*] b [*]])",
            };
            let alias = cause.ends_with("alias");
            let o = warm(im2_fixture(cause), cached)
                .stdin(&format!(
                    "{form}\n(a/a1)\n(a1)\n(b1)\n{}\n(defn q [] (a1))\n/quit\n",
                    if alias { "(al/a1)" } else { "0" }
                ))
                .output();
            if cached {
                assert!(
                    o.stderr.contains("cache hit (.meta valid) for a"),
                    "not cached: {}",
                    e::text(&o)
                );
            }
            if cause == "instance" {
                evidence.leg(
                    &format!("IM2 shared-instance accepting control cached={cached}"),
                    e::clean(e::turn(&o, 0))
                        && e::value(e::turn(&o, 2), 11)
                        && e::value(e::turn(&o, 3), 13),
                    &o,
                );
                continue;
            }
            let refused = e::turn(&o, 0).to_lowercase().contains("error");
            let ok = refused
                && e::value(e::turn(&o, 1), 11)
                && undefined(e::turn(&o, 2), "a1")
                && undefined(e::turn(&o, 3), "b1")
                && (!alias || !e::value(e::turn(&o, 4), 11))
                && undefined(e::turn(&o, 5), "a1")
                && !o.tmp_exists("user.cl");
            evidence.leg(&format!("IM2 {cause} cached={cached}"), ok, &o);
            // A surprising subject result stops this leg; only a sound refusal reaches the restart check.
            if ok {
                let next = o.run_again().stdin("7\n/quit\n").output();
                evidence.leg(
                    &format!("IM2 {cause} cached={cached} restart"),
                    e::value(&e::text(&next), 7) && e::clean(&e::text(&next)),
                    &next,
                );
            }
        }
    }
    evidence.finish();
}

// spec: spec/08-modules.md §8.3; repl/spec/15-session-persistence.md §15.4 — IM2 controls and load-before-clash ordering.
#[test]
fn s130_im2_valid_import_controls_and_missing_module_precedes_clash() {
    let mut evidence = e::Evidence::default();
    for cached in [false, true] {
        for form in [
            "(import [a [a1] b [b1]])",
            "(import [a [a1] a [a2]])",
            "(import [(a al) []])",
            "(import [a []])",
        ] {
            let cr = e::bare()
                .file("a.cl", "(defn a1 [] 11)\n(defn a2 [] 12)")
                .file("b.cl", "(defn b1 [] 13)");
            let o = warm(cr, cached)
                .stdin(&format!("{form}\n(a/a1)\n/quit\n"))
                .output();
            evidence.leg(
                &format!("IM2 control {form} cached={cached}"),
                e::clean(&e::text(&o)) && e::value(&e::text(&o), 11),
                &o,
            );
        }
        let o = warm(im2_fixture("name"), cached)
            .stdin("(defn a1 [] 99)\n(import [a [a1] nope [*]])\n(a1)\n/quit\n")
            .output();
        evidence.leg(
            &format!("IM2 missing-before-clash cached={cached}"),
            e::turn(&o, 1).contains("nope")
                && !e::turn(&o, 1).contains("overlap")
                && e::value(e::turn(&o, 2), 99),
            &o,
        );
    }
    evidence.finish();
}

// spec: repl/spec/15-session-persistence.md §15.4 — IM2: a refused import cannot poison a later saved definition or restart.
// defect: class=partial-record-update locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_im2_definition_after_refusal_and_restart() {
    let mut evidence = e::Evidence::default();
    for cached in [false, true] {
        let o = warm(im2_fixture("missing"), cached)
            .stdin("(import [a [a1] nope [*]])\n(a/a1)\n(a1)\n(defn q [] (a1))\n/quit\n")
            .output();
        evidence.leg(
            &format!("IM2 definition refused cached={cached}"),
            undefined(e::turn(&o, 3), "a1") && !o.tmp_exists("user.cl"),
            &o,
        );
        let next = o.run_again().stdin("7\n/quit\n").output();
        evidence.leg(
            &format!("IM2 clean restart cached={cached}"),
            e::clean(&e::text(&next)) && e::value(&e::text(&next), 7),
            &next,
        );
    }
    evidence.finish();
}

// spec: spec/08-modules.md §8.3, §8.6 — IM1: a later REPL import does not import an instance, and the home generic remains redefinable.
// defect: class=wrong-reject locus=src/imports.rs found=S130 owner=/dev
#[test]
fn s130_im1_separate_turn_imports_and_generic_redefinition() {
    let mut evidence = e::Evidence::default();
    let o = fixture("generic")
        .stdin("(import [a [*]])\n(import [b [*]])\n(primitives/add-i64 (a1) (b1))\n/quit\n")
        .output();
    evidence.leg(
        "IM1 second import on later turn",
        e::clean(&e::text(&o)) && e::value(e::turn(&o, 2), 24),
        &o,
    );
    let o = fixture("generic")
        .stdin("/mod tr\n(defn gen [x] 2)\n(gen 1)\n/quit\n")
        .output();
    evidence.leg(
        "IM1 generic home redefinition",
        e::clean(&e::text(&o)) && e::value(&e::text(&o), 2),
        &o,
    );
    evidence.finish();
}

// spec: spec/08-modules.md §8.3, §8.6 — IM1's shared instances remain independent of module worker order.
// defect: class=wrong-reject locus=src/imports.rs found=S130 owner=/dev
#[test]
fn s130_im1_four_workers_generic_family_constructor() {
    im1(true, &["generic", "family", "constructor"]);
}

// spec: spec/08-modules.md §8.3, §8.6 — IM1's by-name, distinct-instance and concrete variants with four workers.
#[test]
fn s130_im1_four_workers_named_different_concrete() {
    im1(true, &["by-name", "different", "concrete"]);
}

// spec: spec/08-modules.md §8.3, §8.6 — IM1's home, own and re-exported variants with four workers.
#[test]
fn s130_im1_four_workers_own_home_reexport() {
    im1(true, &["own", "home", "reexport"]);
}

// spec: spec/08-modules.md §8.5.4; repl/spec/15-session-persistence.md §15.4 — IM2's refused forms publish no partial names with four workers.
// defect: class=partial-record-update locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_im2_four_workers_sixty_fresh_twenty_cached() {
    let mut ev = e::Evidence::default();
    for cause in [
        "instance",
        "clash",
        "missing",
        "type",
        "parse",
        "import-alias",
        "export-alias",
        "name",
    ] {
        let form = match cause {
            "missing" => "(import [a [a1] nope [*]])",
            "import-alias" => "(import [(a al) [a1] b [nosuch]])",
            "export-alias" => "(export [(a al) [a1] b [nosuch]])",
            "name" => "(import [a [a1] b [nosuch]])",
            _ => "(import [a [*] b [*]])",
        };
        let alias = cause.ends_with("alias");
        e::four_worker_starts(
            || im2_fixture(cause),
            |cr| {
                cr.stdin(&format!(
                    "{form}\n(a/a1)\n(a1)\n(b1)\n{}\n(defn q [] (a1))\n/quit\n",
                    if alias { "(al/a1)" } else { "0" }
                ))
                .output()
            },
            |i, cached, o| {
                let ok = if cause == "instance" {
                    e::clean(e::turn(o, 0))
                        && e::value(e::turn(o, 2), 11)
                        && e::value(e::turn(o, 3), 13)
                } else {
                    e::turn(o, 0).to_lowercase().contains("error")
                        && e::value(e::turn(o, 1), 11)
                        && undefined(e::turn(o, 2), "a1")
                        && undefined(e::turn(o, 3), "b1")
                        && (!alias || !e::value(e::turn(o, 4), 11))
                        && undefined(e::turn(o, 5), "a1")
                        && !o.tmp_exists("user.cl")
                };
                ev.leg(
                    &format!("IM2 four {cause} cached={cached} start={i}"),
                    ok,
                    o,
                );
            },
            true,
        );
    }
    ev.finish();
}
