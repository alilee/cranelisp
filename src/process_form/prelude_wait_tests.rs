//! The rows of `design/int/s130-src-defects.md` §38 that need a session: a
//! module that receives the prelude is checked against a usable one, and a
//! cycle with the prelude has one refusal, at every start. Four workers check
//! modules at once; the rules themselves are held by the rows in `dependency`.

use std::path::Path;

use cranelisp_types::{CodegenBehaviour, ModuleFullPath};

use crate::session_v4::cached_start_tests::{Cache, answer};
use crate::session_v4::inline_file_tests::Project;
use crate::session_v4::{CompilerSession, RunMode, SessionSettings};

const STARTS: usize = 20;
const OPTS_OUT: &str = "(import [prelude []])\n";

/// The entry's start over `root` with four workers: the session, and the error
/// that refused the entry's load.
fn start(root: &Path, no_cache: bool) -> (CompilerSession, Option<String>) {
    start_with(root, no_cache, 4)
}

/// The entry's start over `root` with `workers` priority workers.
fn start_with(root: &Path, no_cache: bool, workers: usize) -> (CompilerSession, Option<String>) {
    let settings = SessionSettings {
        no_color: true,
        no_cache,
        codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
        priority_workers: workers,
        nice_workers: 1,
        run_mode: RunMode::Repl,
    };
    let mut s = CompilerSession::new(settings, root.to_path_buf(), "user").unwrap();
    s.set_lib_dirs(Vec::new());
    let refused = match s.register_module("user") {
        Ok(_) => s.wait_inmem_complete().err().map(|e| e.to_string()),
        Err(error) => Some(error.to_string()),
    };
    s.mark_entry_eval_owned();
    (s, refused)
}

fn write(root: &Path, files: &[(&str, &str)]) {
    for (name, text) in files {
        let path = root.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
}

// spec: spec/08-modules.md §8.8.1; spec/07-traits.md §7.4.1 — PR1a: a child
// `m` declares uses a prelude name, and an implementation the prelude brings
// from `w`, however the prelude reaches `m` and wherever it does: one answer
// at each fresh start, and from the cache.
#[test]
fn a_declared_child_sees_the_prelude_however_the_prelude_reaches_its_parent() {
    const W: &str = "(import [w [T tt]])\n";
    const PP: &str = "(defn pp [] 7)\n(export [w [T tt]])\n";
    for prelude in [
        format!("(import [m [one]])\n{W}{PP}"),
        format!("{W}(import [m [one]])\n{PP}"),
        format!("(export [m [one]])\n{W}{PP}"),
        format!("{W}{PP}(defn call [] (m/one))\n"),
    ] {
        let root = tempfile::tempdir().unwrap();
        let w = format!(
            "{OPTS_OUT}(deftrait T (tt [self] primitives/Int))\n\
             (impl T primitives/Int (defn tt [x] 6))\n"
        );
        let m = format!("{OPTS_OUT}(mod c)\n(defn one [] 1)\n");
        write(
            root.path(),
            &[
                ("prelude.cl", &prelude),
                ("w.cl", &w),
                ("m.cl", &m),
                ("m/c.cl", "(defn k [] (pp))\n(defn i [] (tt 3))\n"),
                ("user.cl", "(defn u [] (m.c/k))\n"),
            ],
        );
        for leg in (0..STARTS).map(|_| true).chain([false, false]) {
            let (mut s, refused) = start(root.path(), leg);
            assert_eq!(refused, None, "no_cache={leg}: {prelude}");
            assert_eq!(answer(&mut s, "(u)"), Ok(7), "no_cache={leg}: {prelude}");
            assert_eq!(
                answer(&mut s, "(m.c/i)"),
                Ok(6),
                "no_cache={leg}: {prelude}"
            );
            if !leg {
                s.wait_object_complete().unwrap();
            }
            s.shutdown();
        }
    }
}

// spec: spec/08-modules.md §8.8.1, §8.10.2 — PR1b: the prelude exports `x` or
// calls it, and `x` receives the prelude by the implicit import or a written
// one; whichever the entry imports first, every start has one refusal, naming
// `x`.
#[test]
fn a_prelude_cycle_has_one_refusal_at_every_start() {
    const CYCLE: &str = "circular dependency detected: x -> prelude -> x";
    for reach in ["(export [x [one]])\n", "(defn call [] (x/one))\n"] {
        for receives in ["", "(import [prelude [*]])\n"] {
            for entry in [
                "(import [prelude [two]])\n(import [x [one]])\n",
                "(import [x [one]])\n(import [prelude [two]])\n",
                "(import [x [one]])\n",
                "(import [prelude []])\n(import [x [one]])\n",
            ] {
                let root = tempfile::tempdir().unwrap();
                let prelude = format!("{reach}(defn two [] 2)\n");
                let x = format!("{receives}(defn one [] 1)\n");
                write(
                    root.path(),
                    &[("prelude.cl", &prelude), ("x.cl", &x), ("user.cl", entry)],
                );
                let mut texts = std::collections::BTreeSet::new();
                for _ in 0..STARTS {
                    let (mut s, refused) = start(root.path(), true);
                    texts.insert(refused.expect("the cycle is refused"));
                    s.shutdown();
                }
                let one: Vec<&String> = texts.iter().collect();
                assert!(
                    one.len() == 1 && one[0].contains(CYCLE) && !one[0].contains("prelude.cl"),
                    "{reach}{receives}{entry}: {texts:#?}"
                );
            }
        }
    }
}

// spec: spec/08-modules.md §8.10.2 — PR1c, PR1d: with two offenders the one
// the prelude loads first is named, whichever the entry imports first.
#[test]
fn of_two_offenders_the_prelude_s_first_is_named() {
    let chain = [
        ("prelude.cl", "(export [y [one]])\n"),
        ("y.cl", "(export [x [one]])\n(defn two [] 2)\n"),
        ("x.cl", "(defn one [] 1)\n"),
    ];
    let beside = [
        ("prelude.cl", "(export [a [one]])\n(export [y [two]])\n"),
        ("a.cl", "(import [prelude []])\n(export [z [one]])\n"),
        ("y.cl", "(defn two [] 2)\n"),
        ("z.cl", "(defn one [] 1)\n"),
    ];
    for (files, entries, cycle) in [
        (
            &chain[..],
            ["(import [x [one]])\n", "(import [y [two]])\n"],
            "circular dependency detected: y -> prelude -> y",
        ),
        (
            &beside[..],
            ["(import [y [two]])\n", "(import [z [one]])\n"],
            "circular dependency detected: z -> prelude -> a -> z",
        ),
    ] {
        for entry in entries {
            let root = tempfile::tempdir().unwrap();
            write(root.path(), files);
            write(root.path(), &[("user.cl", &format!("{OPTS_OUT}{entry}"))]);
            for _ in 0..STARTS {
                let (mut s, refused) = start(root.path(), true);
                let refused = refused.expect("the cycle is refused");
                assert!(refused.contains(cycle), "{entry}: {refused}");
                s.shutdown();
            }
        }
    }
}

const CYCLE: &str = "circular dependency detected: x -> prelude -> x";

/// The refusals of a first start over `files` in `mode`, with four workers.
fn refusal(mode: RunMode, files: &[(&str, &str)]) -> String {
    Project::new(files)
        .start(mode, Cache::Off, 4)
        .expect_err("the program is refused")
}

// spec: spec/08-modules.md §8.8.1 — PR1g: a start walks the prelude's files
// once, however many modules ask; a save that makes one of them the offender is
// answered by a fresh walk, and so is the save that takes it back.
#[test]
fn a_start_walks_the_prelude_once_and_a_save_walks_again() {
    const MODULES: usize = 100;
    let root = tempfile::tempdir().unwrap();
    let mut prelude = String::new();
    for i in 0..MODULES {
        prelude += &format!("(import [m{i} [f{i}]])\n");
        let m = format!("{OPTS_OUT}(mod c)\n(defn f{i} [] {i})\n");
        write(
            root.path(),
            &[
                (&format!("m{i}.cl"), &m),
                (&format!("m{i}/c.cl"), "(defn k [] (pp))\n"),
            ],
        );
    }
    prelude += "(defn pp [] 7)\n";
    write(
        root.path(),
        &[("prelude.cl", &prelude), ("user.cl", "(defn u [] (pp))\n")],
    );
    let (mut s, refused) = start(root.path(), true);
    assert_eq!(refused, None);
    assert_eq!(answer(&mut s, "(u)"), Ok(7));
    assert_eq!(s.shared.scheduler.prelude_walks(), 1);

    let file = root.path().join("m50.cl");
    let mut save = |text: &str| {
        std::fs::write(&file, text).unwrap();
        s.run_reload_passes(vec![(ModuleFullPath::from("m50"), file.clone())])
            .notices()
    };
    let closed = save("(mod c)\n(defn f50 [] 50)\n");
    let cycle = "circular dependency detected: m50 -> prelude -> m50";
    assert!(closed.iter().any(|n| n.contains(cycle)), "{closed:?}");
    let opened = save(&format!("{OPTS_OUT}(mod c)\n(defn f50 [] 51)\n"));
    assert!(
        opened.iter().all(|n| n.starts_with("[updated:")),
        "{opened:?}"
    );
    assert_eq!(answer(&mut s, "(m50/f50)"), Ok(51));
    s.shutdown();
}

// spec: spec/08-modules.md §8.10.2 — PR1g: once a save takes `x` out of what the
// prelude reaches, `x` reports its own error and not the cycle of the earlier
// walk.
#[test]
fn a_walk_made_before_a_save_is_not_answered_after_it() {
    let root = tempfile::tempdir().unwrap();
    write(
        root.path(),
        &[
            ("prelude.cl", "(export [x [one]])\n(defn two [] 2)\n"),
            ("x.cl", "(defn one [] (nope))\n"),
            ("user.cl", "(import [x [one]])\n"),
        ],
    );
    let (mut s, refused) = start(root.path(), true);
    assert!(refused.expect("refused").ends_with(CYCLE));
    let file = root.path().join("prelude.cl");
    std::fs::write(&file, "(defn two [] 2)\n").unwrap();
    let notices = s
        .run_reload_passes(vec![(ModuleFullPath::from("prelude"), file)])
        .notices();
    s.shutdown();
    let of_x = notices.iter().find(|n| n.starts_with("[errors: x.cl]"));
    assert!(
        of_x.is_some_and(|n| n.contains("undefined variable: nope")),
        "{notices:?}"
    );
}

// spec: spec/08-modules.md §8.10.2 — PR1h: a cycle that only a macro's
// expansion writes is refused at each of 60 starts with one cycle text,
// whichever module closes it.
#[test]
fn a_cycle_a_macro_writes_has_one_cycle_text() {
    for start in 0..60 {
        let refusal = refusal(
            RunMode::Run,
            &[
                (
                    "prelude.cl",
                    "(defmacro call-x [] `(x/one))\n(defn two [] (call-x))\n",
                ),
                ("x.cl", "(defn one [] 1)\n"),
                (
                    "user.cl",
                    "(import [x [one]])\n(import [prelude [two]])\n(defn main [] (primitives/pure (one)))\n",
                ),
            ],
        );
        assert!(refusal.ends_with(CYCLE), "start {start}: {refusal}");
    }
}

// spec: spec/08-modules.md §8.8.1, §8.10.2 — PR1i: a cycle by imports alone, with
// the implicit import and a written one, from an entry that receives the prelude
// and from one that opts out, refuses `x` and does not blame the entry. Two
// modules that import each other, with no prelude between them, are refused as
// ever.
#[test]
fn a_cycle_of_imports_refuses_the_module_that_receives_the_prelude() {
    let main = "(import [x [one]])\n(defn main [] (primitives/pure (one)))\n";
    for mode in [RunMode::Run, RunMode::Link, RunMode::Repl] {
        for written in ["", "(import [prelude [two]])\n"] {
            for opts_out in ["", OPTS_OUT] {
                let leg = format!("{mode:?} {written}{opts_out}");
                let refusal = refusal(
                    mode,
                    &[
                        ("prelude.cl", "(import [x [one]])\n(defn two [] 2)\n"),
                        ("x.cl", &format!("{written}(defn one [] 1)\n")),
                        ("user.cl", &format!("{opts_out}{main}")),
                    ],
                );
                assert!(refusal.ends_with(CYCLE), "{leg}: {refusal}");
                assert!(refusal.contains("x.cl"), "{leg}: {refusal}");
                assert!(!refusal.contains("user.cl"), "{leg}: {refusal}");
            }
        }
        let refusal = refusal(
            mode,
            &[
                ("prelude.cl", "(defn two [] 2)\n"),
                ("x.cl", "(import [y [yy]])\n(defn one [] (yy))\n"),
                ("y.cl", "(import [x [one]])\n(defn yy [] 1)\n"),
                ("user.cl", main),
            ],
        );
        assert!(
            refusal.contains("circular dependency detected: x -> y -> x"),
            "{mode:?}: {refusal}"
        );
    }
}

// spec: spec/08-modules.md §8.10.2; repl/spec/14-file-watching.md §14.2 — PR1i at
// a save: an import of `x` added to the prelude refuses `x`, as a restart does.
#[test]
fn a_save_that_closes_a_cycle_of_imports_refuses_the_module_at_fault() {
    for entry in [
        "(import [x [one]])\n",
        "(import [prelude []])\n(import [x [one]])\n",
    ] {
        let root = tempfile::tempdir().unwrap();
        write(
            root.path(),
            &[
                ("prelude.cl", "(defn two [] 2)\n"),
                ("x.cl", "(defn one [] 1)\n"),
                ("user.cl", entry),
            ],
        );
        let (mut s, refused) = start(root.path(), true);
        assert_eq!(refused, None);
        let file = root.path().join("prelude.cl");
        std::fs::write(&file, "(import [x [one]])\n(defn two [] 2)\n").unwrap();
        let notices = s
            .run_reload_passes(vec![(ModuleFullPath::from("prelude"), file)])
            .notices();
        s.shutdown();
        assert!(
            notices
                .iter()
                .any(|n| n.starts_with("[errors: x.cl]") && n.ends_with(CYCLE)),
            "{entry}: {notices:?}"
        );
        assert!(
            notices.iter().all(|n| !n.starts_with("[errors: user.cl]")),
            "{entry}: {notices:?}"
        );
        let (mut s, refused) = start(root.path(), true);
        s.shutdown();
        assert!(refused.expect("refused").ends_with(CYCLE), "{entry}");
    }
}

// spec: spec/08-modules.md §8.10.2 — PR1j: the refusal stands at the offender's
// written import or export of the prelude, else at its first form, with the line
// in the offender's file. A null import beside a written one is not the place.
#[test]
fn the_refusal_of_a_prelude_cycle_has_its_place_in_the_offender() {
    for (x, line) in [
        ("; a comment\n\n(defn one [] 1)\n", 3),
        ("(defn one [] 1)\n(import [prelude [two]])\n", 2),
        ("(defn one [] 1)\n\n(export [prelude [two]])\n", 3),
    ] {
        for reach in [
            "(import [x [one]])",
            "(export [x [one]])",
            "(defn f [] (x/one))",
        ] {
            let root = tempfile::tempdir().unwrap();
            write(
                root.path(),
                &[
                    ("prelude.cl", &format!("{reach}\n(defn two [] 2)\n")),
                    ("x.cl", x),
                    ("user.cl", "(import [x [one]])\n"),
                ],
            );
            let (mut s, refused) = start(root.path(), true);
            assert!(refused.expect("refused").ends_with(CYCLE));
            let error = cranelisp_types::CranelispError::from(
                s.shared
                    .scheduler
                    .module_failure(&ModuleFullPath::from("x"))
                    .expect("x failed"),
            );
            let at = error.location();
            assert_eq!(
                at.file(),
                Some(root.path().join("x.cl").as_path()),
                "{x}{reach}"
            );
            let range = at.line_col().expect("a line");
            assert_eq!(range.start.line, line, "{x}{reach}: {error}");
            s.shutdown();
        }
    }
}

/// The project of PR5: `x` receives the prelude, `m` opts out and is
/// imported by the prelude when `with_m`.
fn typed_project(root: &Path, with_m: bool, x: &str) {
    let prelude = if with_m {
        "(import [m [mm]])\n(defn pp [] 7)\n"
    } else {
        "(defn pp [] 7)\n"
    };
    write(
        root,
        &[
            ("prelude.cl", prelude),
            ("m.cl", &format!("{OPTS_OUT}(defn mm [] 5)\n")),
            ("x.cl", x),
            ("user.cl", "(defn u [] (pp))\n"),
        ],
    );
}

// spec: repl/spec.md §5.5; spec/08-modules.md §8.10.2 — PR1l's place: a typed
// turn whose cycle the root closes by a qualified symbol is refused at that
// symbol, with one worker and with four; closed by a written import, at the
// import (the control).
#[test]
fn a_typed_turn_closing_a_cycle_by_a_qualified_symbol_is_refused_at_it() {
    for (turn, at) in [
        ("(defn mm [] (x/one))", "at 13..18:"),
        ("(import [x [one]])", "at 9..16:"),
    ] {
        for workers in [1, 4] {
            let leg = format!("{turn} workers={workers}");
            let root = tempfile::tempdir().unwrap();
            typed_project(root.path(), true, "(defn one [] 1)\n");
            let (mut s, refused) = start_with(root.path(), true, workers);
            assert_eq!(refused, None, "{leg}");
            assert_eq!(s.handle_mod("m"), None, "{leg}");
            let error = s.eval(turn).map(|_| ()).expect_err("the turn is refused");
            s.shutdown();
            let error = error.to_string();
            assert!(
                error.contains(at)
                    && error.ends_with("circular dependency detected: x -> prelude -> m -> x"),
                "{leg}: {error}"
            );
        }
    }
}

// spec: repl/spec.md §5.5; spec/08-modules.md §8.10.2 — PR1l's place through
// a macro: a typed turn whose qualified symbol comes from an expansion is
// refused at the written form that expanded, not at the expansion's span.
#[test]
fn a_qualified_symbol_from_an_expansion_is_refused_at_its_written_form() {
    let root = tempfile::tempdir().unwrap();
    write(
        root.path(),
        &[
            ("prelude.cl", "(import [m [mm]])\n(defn pp [] 7)\n"),
            (
                "m.cl",
                "(import [prelude []])\n(defmacro call-x [] `(x/one))\n(defn mm [] 5)\n",
            ),
            ("x.cl", "(defn one [] 1)\n"),
            ("user.cl", "(defn u [] (pp))\n"),
        ],
    );
    let (mut s, refused) = start(root.path(), true);
    assert_eq!(refused, None);
    assert_eq!(s.handle_mod("m"), None);
    let error = s
        .eval("(begin (defn fine [] 2) (defn mm [] (call-x)))")
        .map(|_| ())
        .expect_err("the turn is refused");
    s.shutdown();
    let error = error.to_string();
    assert!(
        error.contains("at 24..45:")
            && error.contains("circular dependency detected: x -> prelude -> m -> x"),
        "{error}"
    );
}

/// A start over `root`, answered by `(u)`; `cached` reads and writes the cache.
fn next_start(root: &Path, cached: bool, leg: &str) {
    let (mut s, refused) = start(root, !cached);
    assert_eq!(refused, None, "{leg}: the next start, cached={cached}");
    assert_eq!(answer(&mut s, "(u)"), Ok(7), "{leg}: cached={cached}");
    s.wait_object_complete().unwrap();
    s.shutdown();
}

// spec: spec/08-modules.md §8.10.2, §8.8.1 — PR5: a typed turn that closes a
// cycle through the prelude is refused with the cycle's text, beginning with
// the module that receives the prelude; the module's file keeps its bytes;
// and the next start, cached and uncached, answers. Typed into the prelude as
// an import and as an export, and into `m`, which the prelude imports.
#[test]
fn a_typed_turn_that_closes_a_cycle_through_the_prelude_is_refused() {
    for (module, turn, cycle) in [
        ("prelude", "(import [x [one]])", CYCLE),
        ("prelude", "(export [x [one]])", CYCLE),
        (
            "m",
            "(import [x [one]])",
            "circular dependency detected: x -> prelude -> m -> x",
        ),
    ] {
        for cached in [false, true] {
            let leg = format!("{module} {turn} cached={cached}");
            let root = tempfile::tempdir().unwrap();
            typed_project(root.path(), module == "m", "(defn one [] 1)\n");
            if cached {
                next_start(root.path(), true, &leg);
            }
            let file = root.path().join(format!("{module}.cl"));
            let bytes = std::fs::read(&file).unwrap();
            let (mut s, refused) = start(root.path(), !cached);
            assert_eq!(refused, None, "{leg}");
            assert_eq!(s.handle_mod(module), None, "{leg}");
            let error = s.eval(turn).map(|_| ()).expect_err("the turn is refused");
            s.shutdown();
            assert!(error.to_string().ends_with(cycle), "{leg}: {error}");
            assert_eq!(std::fs::read(&file).unwrap(), bytes, "{leg}: the file");
            next_start(root.path(), false, &leg);
            next_start(root.path(), true, &leg);
        }
    }
}

// spec: spec/08-modules.md §8.8.1 — PR5 control: a typed import of a module
// that opts out closes no cycle; it is accepted and saved.
#[test]
fn a_typed_import_of_a_module_that_opts_out_is_accepted_neg() {
    let root = tempfile::tempdir().unwrap();
    typed_project(root.path(), false, &format!("{OPTS_OUT}(defn one [] 1)\n"));
    let (mut s, refused) = start(root.path(), true);
    assert_eq!(refused, None);
    assert_eq!(s.handle_mod("prelude"), None);
    s.eval("(import [x [one]])").expect("accepted");
    s.shutdown();
    let saved = std::fs::read_to_string(root.path().join("prelude.cl")).unwrap();
    assert!(saved.contains("(import [x [one]])"), "{saved}");
    next_start(root.path(), false, "opts out");
}

/// `review`'s programs of PR1k: the prelude imports `x`, and `x` reads `pp`
/// through its first lines.
fn alias_program(x: &str) -> Project {
    Project::new(&[
        ("prelude.cl", "(import [x [one]])\n(defn pp [] 7)\n"),
        ("other.cl", &format!("{OPTS_OUT}(defn pp [] 7)\n")),
        ("x.cl", &format!("{x}(defn one [] (pp))\n")),
        (
            "user.cl",
            "(import [x [one]])\n(defn main [] (primitives/pure (one)))\n",
        ),
    ])
}

// spec: spec/08-modules.md §8.3.4, §8.8.1 — PR1k: the walk resolves a name
// through the file's aliases, as the loader does. The alias `prelude` for
// `other` is no prelude, and the program gives 7; the alias `p` for the
// prelude, by import or by an export mount, is, and `x` is refused with the
// cycle each time. With one worker and with four, 20 starts each, in every
// mode. *Control:* the same programs with the names written out.
#[test]
fn an_alias_in_a_walked_file_resolves_as_the_loader_resolves_it() {
    let valid = [
        "(import [(other prelude) []])\n(import [prelude [pp]])\n",
        "(import [prelude []])\n(import [other [pp]])\n",
    ];
    let cycles = [
        "(import [(prelude p) []])\n(import [p [pp]])\n",
        "(export [(prelude p) []])\n(import [p [pp]])\n",
        "(import [prelude [pp]])\n",
    ];
    for mode in [RunMode::Run, RunMode::Link, RunMode::Repl] {
        for workers in [1, 4] {
            for x in valid {
                let project = alias_program(x);
                for start in 0..STARTS {
                    let value = project.start(mode, Cache::Off, workers);
                    let expected = (!matches!(mode, RunMode::Link)).then_some(7);
                    assert_eq!(value, Ok(expected), "{mode:?} {workers} {start}: {x}");
                }
            }
            for x in cycles {
                let project = alias_program(x);
                for start in 0..STARTS {
                    let refused = project
                        .start(mode, Cache::Off, workers)
                        .expect_err("refused");
                    assert!(
                        refused.contains("x.cl") && refused.ends_with(CYCLE),
                        "{mode:?} {workers} {start}: {x}: {refused}"
                    );
                }
            }
        }
    }
}

/// PR1l's shapes: `m` opts out and reaches `x` by an export, by a qualified
/// call with no import, or through `n`, which does either.
const WAIT_SHAPES: [(&str, &str, &str); 4] = [
    ("export", "(export [x [one]])\n(defn mm [] 1)\n", ""),
    ("qualified", "(defn mm [] (x/one))\n", ""),
    (
        "n export",
        "(import [n [nn]])\n(defn mm [] (nn))\n",
        "(export [x [one]])\n(defn nn [] 1)\n",
    ),
    (
        "n qualified",
        "(import [n [nn]])\n(defn mm [] (nn))\n",
        "(defn nn [] (x/one))\n",
    ),
];

fn wait_project(root: &Path, m: &str, n: &str, prelude: &str) {
    write(
        root,
        &[
            ("prelude.cl", prelude),
            ("m.cl", &format!("{OPTS_OUT}{m}")),
            ("n.cl", &format!("{OPTS_OUT}{n}")),
            ("x.cl", "(defn one [] 1)\n"),
            ("user.cl", "(defn u [] (pp))\n"),
        ],
    );
}

// spec: spec/08-modules.md §8.10.2, §8.8.1 — PR1l: a typed import into the
// prelude of `m`, which reaches `x` by an export or a qualified symbol,
// directly or through `n`, is refused with the cycle's text; `prelude.cl`
// keeps its bytes; the next start, cached and uncached, answers.
#[test]
fn a_typed_turn_closing_a_cycle_through_exports_or_qualified_symbols_is_refused() {
    for (shape, m, n) in WAIT_SHAPES {
        let cycle = if n.is_empty() {
            "circular dependency detected: x -> prelude -> m -> x"
        } else {
            "circular dependency detected: x -> prelude -> m -> n -> x"
        };
        for cached in [false, true] {
            let leg = format!("{shape} cached={cached}");
            let root = tempfile::tempdir().unwrap();
            wait_project(root.path(), m, n, "(defn pp [] 7)\n");
            if cached {
                next_start(root.path(), true, &leg);
            }
            let file = root.path().join("prelude.cl");
            let bytes = std::fs::read(&file).unwrap();
            let (mut s, refused) = start(root.path(), !cached);
            assert_eq!(refused, None, "{leg}");
            assert_eq!(s.handle_mod("prelude"), None, "{leg}");
            let error = s
                .eval("(import [m [mm]])")
                .map(|_| ())
                .expect_err("the turn is refused");
            s.shutdown();
            assert!(error.to_string().ends_with(cycle), "{leg}: {error}");
            assert_eq!(std::fs::read(&file).unwrap(), bytes, "{leg}: the file");
            next_start(root.path(), false, &leg);
            next_start(root.path(), true, &leg);
        }
    }
}

// spec: spec/08-modules.md §8.10.2 — PR1l at a start: the same files with the
// import written into `prelude.cl` refuse `x` with the cycle's text, at 20
// starts with four workers.
#[test]
fn a_start_with_the_cycle_through_exports_or_qualified_symbols_refuses_x() {
    for (shape, m, n) in WAIT_SHAPES {
        let cycle = if n.is_empty() {
            "circular dependency detected: x -> prelude -> m -> x"
        } else {
            "circular dependency detected: x -> prelude -> m -> n -> x"
        };
        let root = tempfile::tempdir().unwrap();
        wait_project(root.path(), m, n, "(import [m [mm]])\n(defn pp [] 7)\n");
        for at in 0..STARTS {
            let (mut s, refused) = start(root.path(), true);
            s.shutdown();
            let refused = refused.expect("refused");
            assert!(
                refused.contains("x.cl") && refused.ends_with(cycle),
                "{shape} {at}: {refused}"
            );
        }
    }
}

// spec: spec/08-modules.md §8.10.2 — PR1l controls: two modules that call
// each other by qualified symbols are refused with `b -> a -> b`, as before
// the change; a child that imports its parent is accepted at a start and at
// a typed turn in a parent that imports a module whose child imports it.
#[test]
fn qualified_calls_refuse_as_before_and_a_child_may_import_its_parent_neg() {
    for mode in [RunMode::Run, RunMode::Link, RunMode::Repl] {
        let refused = Project::new(&[
            ("a.cl", "(defn f [] (b/h))\n"),
            ("b.cl", "(defn h [] (a/f))\n"),
            ("user.cl", "(defn main [] (primitives/pure (a/f)))\n"),
        ])
        .start(mode, Cache::Off, 1)
        .expect_err("refused");
        assert!(
            refused.ends_with("circular dependency detected: b -> a -> b"),
            "{mode:?}: {refused}"
        );
        let child = Project::new(&[
            ("p.cl", "(mod c)\n(defn pf [] 3)\n"),
            ("p/c.cl", "(import [p [pf]])\n(defn k [] (pf))\n"),
            ("user.cl", "(defn main [] (primitives/pure (p.c/k)))\n"),
        ]);
        let value = child.start(mode, Cache::Off, 4);
        assert_eq!(value, Ok((mode != RunMode::Link).then_some(3)), "{mode:?}");
    }
    let root = tempfile::tempdir().unwrap();
    write(
        root.path(),
        &[
            ("p.cl", "(mod c)\n(defn pf [] 3)\n"),
            ("p/c.cl", "(import [p [pf]])\n(defn k [] (pf))\n"),
            ("y.cl", "(mod c)\n(defn yy [] 2)\n"),
            ("y/c.cl", "(import [p [pf]])\n(defn k [] (pf))\n"),
            ("user.cl", "(defn u [] (p.c/k))\n"),
        ],
    );
    let (mut s, refused) = start(root.path(), true);
    assert_eq!(refused, None);
    assert_eq!(answer(&mut s, "(u)"), Ok(3));
    assert_eq!(s.handle_mod("p"), None);
    // `y`'s child imports `p`: no wait of `p` returns to it.
    s.eval("(import [y [yy]])")
        .expect("a typed import of a module whose child imports the parent");
    assert_eq!(answer(&mut s, "(yy)"), Ok(2));
    s.shutdown();
}

// spec: spec/08-modules.md §8.10.2 — PR1l, the case left: `m` also calls
// `a/f`, and `a` and `b` call each other. The typed turn is refused for the
// cycle it closes, though the walk meets the other first; `prelude.cl` keeps
// its bytes.
#[test]
fn a_typed_turn_is_refused_for_its_own_cycle_beside_another() {
    let root = tempfile::tempdir().unwrap();
    write(
        root.path(),
        &[
            ("prelude.cl", "(defn pp [] 7)\n"),
            (
                "m.cl",
                &format!("{OPTS_OUT}(export [x [one]])\n(defn mm [] (a/f))\n"),
            ),
            ("x.cl", "(defn one [] 1)\n"),
            ("a.cl", "(defn f [] (b/h))\n"),
            ("b.cl", "(defn h [] (a/f))\n"),
            ("user.cl", "(defn u [] (pp))\n"),
        ],
    );
    let file = root.path().join("prelude.cl");
    let bytes = std::fs::read(&file).unwrap();
    let (mut s, refused) = start(root.path(), true);
    assert_eq!(refused, None);
    assert_eq!(s.handle_mod("prelude"), None);
    let error = s
        .eval("(import [m [mm]])")
        .map(|_| ())
        .expect_err("the turn is refused");
    s.shutdown();
    assert!(
        error
            .to_string()
            .ends_with("circular dependency detected: x -> prelude -> m -> x"),
        "{error}"
    );
    assert_eq!(std::fs::read(&file).unwrap(), bytes);
}
