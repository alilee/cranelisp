//! The rows of `design/int/s130-src-defects.md` §39: a start from the cache
//! loads every module that a restored module reads.

use super::cached_start_tests::Cache;
use super::inline_file_tests::Project;
use super::*;

const MODES: [RunMode; 3] = [RunMode::Run, RunMode::Link, RunMode::Repl];

/// A fresh start, three from the cache and one without it each answer `value`.
fn every_start_answers(leg: &str, files: &[(&str, &str)], value: i64) {
    for mode in MODES {
        let p = Project::new(files);
        for (start, cache) in [Cache::On, Cache::On, Cache::On, Cache::On, Cache::Off]
            .into_iter()
            .enumerate()
        {
            assert_eq!(
                p.start(mode, cache, 1),
                Ok((mode != RunMode::Link).then_some(value)),
                "{leg}: {mode:?} start {start}"
            );
        }
    }
}

/// The entry opts out of the prelude and asks `c`, which receives it.
fn opted_out(expression: &str) -> String {
    format!("(import [prelude []])\n(defn main [] (primitives/pure {expression}))\n")
}

// spec: spec/08-modules.md §8.8.1, §8.3.8 — PR3a and PR3b: a restored module
// that calls a prelude function, names one in a generic body or in a template,
// makes a value of a prelude type or imports the name, finds the prelude though
// the entry opts out of it; the same when the prelude re-exports it.
#[test]
fn a_restored_module_finds_the_prelude_its_entry_opts_out_of() {
    const GIVES: &str = "(defn pp [] 7)\n(deftype P [:primitives/Int v])\n";
    let through = format!("(import [prelude []])\n{GIVES}");
    for (leg, c, expression) in [
        ("a call", "(defn k [] (pp))\n", "(c/k)"),
        ("a generic body", "(defn k [x] (pp))\n", "(c/k 3)"),
        ("a template", "(defmacro k [] `(pp))\n", "(c/k)"),
        ("a type", "(defn k [] (P 7))\n", "(let [v (c/k)] 7)"),
        (
            "an import by name",
            "(import [prelude [pp]])\n(defn k [] (pp))\n",
            "(c/k)",
        ),
    ] {
        let entry = opted_out(expression);
        for (prelude, from) in [(GIVES, "its own"), ("(export [w [*]])\n", "re-exported")] {
            every_start_answers(
                &format!("{leg}, {from}"),
                &[
                    ("prelude.cl", prelude),
                    ("w.cl", &through),
                    ("c.cl", c),
                    ("user.cl", &entry),
                ],
                7,
            );
        }
    }
}

// spec: spec/08-modules.md §8.5.4 — LK1: a restored module that names a
// constructor by its path alone brings the type's home with it, directly and
// through a third module, for a plain and a generic type.
#[test]
fn a_restored_module_brings_a_type_named_by_path() {
    for (leg, b) in [
        ("plain", "(deftype P [:primitives/Int v])\n"),
        ("generic", "(deftype (P a) [:a v])\n"),
    ] {
        for (third, call) in [(false, "(c/k)"), (true, "(d/k)")] {
            every_start_answers(
                &format!("{leg}, third module {third}"),
                &[
                    ("b.cl", b),
                    ("c.cl", "(defn k [] (b/P 7))\n"),
                    ("d.cl", "(defn k [] (c/k))\n"),
                    (
                        "user.cl",
                        &format!("(defn main [] (primitives/pure (let [v {call}] 4)))\n"),
                    ),
                ],
                4,
            );
        }
    }
}

// spec: spec/08-modules.md §8.5.4 — LK1's controls: the entry matches on the
// constructor, the module imports it, a parameter is annotated with the type,
// and the constructor's function is generic.
#[test]
fn a_type_that_another_route_brings_is_found_at_each_start() {
    let plain = "(deftype P [:primitives/Int v])\n";
    let by_path = "(defn k [] (b/P 7))\n";
    let takes = "(defn use-p [:b/P p] 4)\n";
    for (leg, b, c, entry, body) in [
        ("a match", plain, by_path, "", "(match (c/k) [(b/P v) 4])"),
        (
            "an import",
            plain,
            "(import [b [P]])\n(defn k [] (P 7))\n",
            "",
            "(let [v (c/k)] 4)",
        ),
        ("an annotation", plain, by_path, takes, "(use-p (c/k))"),
        (
            "a generic function",
            "(deftype (P a) [:a v])\n",
            "(defn k [x] (b/P x))\n",
            "",
            "(let [v (c/k 7)] 4)",
        ),
    ] {
        let entry = format!("{entry}(defn main [] (primitives/pure {body}))\n");
        every_start_answers(leg, &[("b.cl", b), ("c.cl", c), ("user.cl", &entry)], 4);
    }
}

// spec: spec/08-modules.md §8.8.1 — PR3d's controls: the entry receives the
// prelude, an ordinary module stands in its place, there is no prelude file, and
// the prelude changes between two starts.
#[test]
fn a_restored_module_with_no_missing_prelude_answers_as_before() {
    let pp = "(defn pp [] 7)\n";
    let k = "(defn k [] (pp))\n";
    let receives = "(defn main [] (primitives/pure (c/k)))\n";
    let opts_out = opted_out("(c/k)");
    for (leg, files) in [
        (
            "the entry receives it",
            [("prelude.cl", pp), ("c.cl", k), ("user.cl", receives)],
        ),
        (
            "an ordinary module",
            [
                ("p.cl", pp),
                ("c.cl", "(import [p [pp]])\n(defn k [] (pp))\n"),
                ("user.cl", &opts_out),
            ],
        ),
        (
            "no prelude file",
            [
                ("other.cl", pp),
                ("c.cl", "(defn k [] 7)\n"),
                ("user.cl", &opts_out),
            ],
        ),
    ] {
        every_start_answers(leg, &files, 7);
    }
    for mode in [RunMode::Run, RunMode::Repl] {
        let p = Project::new(&[("prelude.cl", pp), ("c.cl", k), ("user.cl", &opts_out)]);
        assert_eq!(p.start(mode, Cache::On, 1), Ok(Some(7)), "{mode:?}");
        p.write("prelude.cl", "(defn pp [] 9)\n");
        for start in ["changed", "cached"] {
            assert_eq!(p.start(mode, Cache::On, 1), Ok(Some(9)), "{mode:?} {start}");
        }
    }
}
