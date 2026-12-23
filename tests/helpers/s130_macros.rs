use super::helpers::e2e::{Cranelisp, PreludeVariant, Stage};
use super::s130_name_evidence as e;

fn bare() -> Cranelisp {
    e::bare().with_prelude(PreludeVariant::None)
}
fn clear_cache(root: &std::path::Path) -> Result<(), String> {
    let cache = root.join(".cranelisp-cache");
    if cache.exists() {
        std::fs::remove_dir_all(cache).map_err(|e| e.to_string())?;
    }
    Ok(())
}

// spec: spec/09-macros.md §9.3.4; repl/spec/15-session-persistence.md §15.1, §15.2.1 — MC1: refuse the own-module call at the macro declaration, retain only the helper, restart clean with and without cache.
// defect: class=mode-divergence locus=src/process_form/macro_clause.rs found=S130 owner=/dev
// Exact refusal expectations wait for Q-0085; the standing no-lock cell is independent.
#[test]
fn s130_mc1_refused_macro_is_absent_and_both_restarts_are_clean() {
    let mut ev = e::Evidence::default();
    let helper = "(defn h [x] :macros/Sexp x)";
    let mac = "(defmacro m [a] (h a))";
    let message = "undefined variable: h — macro expansion may not reference same-module non-macro definitions; define `h` in a dependency module (or import it)";
    for same_line in [false, true] {
        let input = if same_line {
            format!("{helper} {mac}\n")
        } else {
            format!("{helper}\n{mac}\n")
        };
        let o = bare()
            .stdin(&format!("{input}(m 3)\n(h (macros/SexpInt 7))\n/quit\n"))
            .output();
        let diagnostic = if same_line {
            e::turn(&o, 0)
        } else {
            e::turn(&o, 1)
        };
        ev.leg(
            &format!("MC1 same_line={same_line} declaration"),
            o.status.success() && diagnostic.contains(message) && diagnostic.contains(" at "),
            &o,
        );
        let saved = o.read_tmp("user.cl");
        ev.leg(
            "MC1 helper saved, macro absent",
            saved.contains(helper)
                && !saved.contains("defmacro")
                && !saved.contains("(m 3)")
                && e::text(&o).contains("undefined variable: m"),
            &o,
        );
        let o = e::restart(o, "919191");
        ev.leg(
            "MC1 cached restart",
            e::clean(&e::text(&o)) && e::value(&o.stdout, 919191) && o.read_tmp("user.cl") == saved,
            &o,
        );
        let o = o
            .run_again()
            .staged_output(&[Stage::Observe(clear_cache), Stage::Line("/quit")]);
        let o = e::restart(o, "919191");
        ev.leg(
            "MC1 uncached restart",
            e::clean(&e::text(&o)) && e::value(&o.stdout, 919191) && o.read_tmp("user.cl") == saved,
            &o,
        );
    }
    for mode in ["repl", "run", "link"] {
        let source = format!("{helper}\n{mac}\n(defn main [] (primitives/pure (m 3)))\n");
        let cr = bare().user(&source);
        let o = match mode {
            "run" => cr.run("user.cl").output(),
            "link" => cr.link("user.cl").output(),
            _ => cr.stdin("919191\n/quit\n").output(),
        };
        ev.leg(
            &format!("MC1 spoiled file {mode}"),
            e::text(&o).contains(message)
                && o.read_tmp("user.cl") == source
                && o.status.code() == Some(if mode == "repl" { 0 } else { 1 })
                && if mode == "repl" {
                    e::text(&o).contains("Cannot evaluate") && !e::value(&o.stdout, 919191)
                } else {
                    true
                },
            &o,
        );
    }
    ev.finish();
}

// spec: spec/09-macros.md §9.3.4; repl/spec/18-redefinition.md §18.4 — MC1 row 2: the earlier macro and the file's exact bytes survive a refused replacement.
// defect: class=wrong-accept locus=src/process_form/macro_clause.rs found=S130 owner=/dev
// Exact refusal expectations wait for Q-0085; the standing no-lock cell is independent.
#[test]
fn s130_mc1_refused_replacement_preserves_old_macro_and_source() {
    let mut ev = e::Evidence::default();
    for (name, support, candidate, message) in [
        (
            "function",
            "(defn h [x] :macros/Sexp x)",
            "(defmacro m [a] (h a))",
            "undefined variable: h — macro expansion may not reference same-module non-macro definitions; define `h` in a dependency module (or import it)",
        ),
        (
            "value",
            "(defn h [x] :macros/Sexp x)",
            "(defmacro m [a] (let [f h] (f a)))",
            "undefined variable: h — macro expansion may not reference same-module non-macro definitions; define `h` in a dependency module (or import it)",
        ),
        (
            "qualified",
            "(defn h [x] :macros/Sexp x)",
            "(defmacro m [a] (user/h a))",
            "undefined variable: h — macro expansion may not reference same-module non-macro definitions; define `h` in a dependency module (or import it)",
        ),
        (
            "generic",
            "(defn h [x] x)",
            "(defmacro m [a] (h a))",
            "undefined variable: h — macro expansion may not reference same-module non-macro definitions; define `h` in a dependency module (or import it)",
        ),
        (
            "type",
            "(deftype Box Bx)",
            "(defmacro m [a] (let [v :Box Bx] a))",
            "unknown type `Box` — macro expansion may not reference same-module non-macro definitions; define `Box` in a dependency module (or import it)",
        ),
        (
            "impl",
            "(import [tr [Sh sh]])\n(impl Sh primitives/Int (defn sh [x] (macros/SexpInt 7)))",
            "(defmacro m [a] (sh 3))",
            "no impl of trait tr/Sh for type primitives/Int — macro expansion may not reference same-module non-macro definitions; define `sh` in a dependency module (or import it)",
        ),
    ] {
        let o=bare().file("tr.cl","(deftrait Sh (sh [self] macros/Sexp))\n").stdin(&format!("{support}\n(defmacro m [a] a)\n/sh cp user.cl before.cl\n{candidate}\n(m 3)\n/quit\n")).output();
        // Imports add a turn only in the impl fixture.
        let turn = if name == "impl" { 4 } else { 3 };
        ev.leg(
            &format!("MC1 {name} declaration refusal"),
            e::turn(&o, turn).contains(message) && !e::turn(&o, turn).contains("internal"),
            &o,
        );
        ev.leg(
            &format!("MC1 {name} retains old bytes and value"),
            e::preserved(&o) && e::value(&o.stdout, 3),
            &o,
        );
        let o = e::restart(o, "(m 3)");
        ev.leg(
            &format!("MC1 {name} retained restart"),
            e::clean(&e::text(&o)) && e::value(&o.stdout, 3),
            &o,
        );
    }
    ev.finish();
}

// spec: spec/09-macros.md §9.3.4, §9.8 — MC1 rows 3/4: dependency helpers, shadowing and template references remain accepted.
#[test]
fn s130_mc1_dependency_shadowing_and_template_controls() {
    let mut ev = e::Evidence::default();
    for (name, forms, expr) in [
        (
            "dependency",
            "(import [dep [h]])\n(defmacro m [a] (h a))",
            "(m 7)",
        ),
        (
            "generic-dependency",
            "(import [dep [id]])\n(defmacro m [a] (id a))",
            "(m 7)",
        ),
        ("parameter", "(defn h [x] x)\n(defmacro m [h] h)", "(m 7)"),
        (
            "let",
            "(defn h [x] x)\n(defmacro m [a] (let [h a] h))",
            "(m 7)",
        ),
        (
            "template-before",
            "(defn h [x] (primitives/add-i64 x 4))\n(defmacro m [a] `(h ~a))",
            "(m 3)",
        ),
        (
            "template-after",
            "(defmacro m [a] `(h ~a))\n(defn h [x] (primitives/add-i64 x 4))",
            "(m 3)",
        ),
        (
            "macro-in-template",
            "(defmacro k [a] a)\n(defmacro m [a] `(k ~a))",
            "(m 7)",
        ),
    ] {
        for mode in ["repl", "run", "link"] {
            let cr = bare().file("dep.cl", "(defn h [x] :macros/Sexp x)\n(defn id [x] x)\n");
            let o = match mode {
                "run" => cr
                    .user(&format!("{forms}\n(defn main [] (primitives/pure {expr}))"))
                    .run("user.cl")
                    .output(),
                "link" => cr
                    .user(&format!("{forms}\n(defn main [] (primitives/pure {expr}))"))
                    .link_then_run("user.cl")
                    .output(),
                _ => cr.stdin(&format!("{forms}\n{expr}\n/quit\n")).output(),
            };
            ev.leg(
                &format!("MC1 {name} {mode}"),
                e::clean(&e::text(&o))
                    && if mode == "repl" {
                        o.status.success() && e::value(&o.stdout, 7)
                    } else {
                        o.status.code() == Some(7)
                    },
                &o,
            );
            if mode == "repl" {
                let o = e::restart(o, expr);
                ev.leg(
                    &format!("MC1 {name} restart"),
                    e::clean(&e::text(&o)) && e::value(&o.stdout, 7),
                    &o,
                );
            }
        }
    }
    ev.finish();
}

// spec: spec/09-macros.md §9.2.5, §9.12 — MB1: a macro body may call a local or imported macro; template calls are the control.
// defect: class=wrong-reject locus=src/process_form/form_walk.rs found=S130 owner=/dev
#[test]
fn s130_mb1_macro_body_calls_local_and_imported_macro() {
    let mut ev = e::Evidence::default();
    for imported in [false, true] {
        for template in [false, true] {
            for mode in ["repl", "run", "link"] {
                let pre = if imported {
                    "(import [dep [k]])"
                } else {
                    "(defmacro k [a] a)"
                };
                let body = if template { "`(k ~a)" } else { "(k a)" };
                let forms = format!("{pre}\n(defmacro m [a] {body})");
                let cr = bare().file("dep.cl", "(defmacro k [a] a)\n");
                let o = match mode {
                    "run" => cr
                        .user(&format!("{forms}\n(defn main [] (primitives/pure (m 3)))"))
                        .run("user.cl")
                        .output(),
                    "link" => cr
                        .user(&format!("{forms}\n(defn main [] (primitives/pure (m 3)))"))
                        .link_then_run("user.cl")
                        .output(),
                    _ => cr.stdin(&format!("{forms}\n(m 3)\n/quit\n")).output(),
                };
                ev.leg(
                    &format!("MB1 imported={imported} template={template} {mode}"),
                    e::clean(&e::text(&o))
                        && if mode == "repl" {
                            o.status.success() && e::value(&o.stdout, 3)
                        } else {
                            o.status.code() == Some(3)
                        },
                    &o,
                );
            }
        }
    }
    ev.finish();
}

// spec: spec/09-macros.md §9.3.4; repl/spec/15-session-persistence.md §15.1 — MC1 row 5: entering another module does not bypass refusal or change its backing bytes.
// defect: class=wrong-accept locus=src/process_form/macro_clause.rs found=S130 owner=/dev
// Exact refusal expectations wait for Q-0085; the standing no-lock cell is independent.
#[test]
fn s130_mc1_mod_command_refusal_preserves_file() {
    let original = "(defn h [x] :macros/Sexp x)\n";
    let o = bare()
        .file("targetmod.cl", original)
        .stdin("/mod targetmod\n(defmacro m [a] (h a))\n919191\n/quit\n")
        .output();
    let t = e::text(&o);
    assert!(t.contains("undefined variable: h — macro expansion may not reference same-module non-macro definitions; define `h` in a dependency module (or import it)")&&o.read_tmp("targetmod.cl")==original&&e::value(&o.stdout,919191),"MC1 /mod: {t}");
}
