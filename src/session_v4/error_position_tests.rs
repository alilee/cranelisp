//! An error's position is fixed in the text it counts from, whichever route
//! it leaves by (`design/int/s130-src-defects.md` §17.7, rows 4 to 10).
//!
//! Each text has a non-ASCII character before the fault, so a byte span
//! differs from the expected one; its ASCII twin expects the same numbers.

use std::path::Path;

use super::*;
use cranelisp_types::{CranelispError, ModuleFullPath, Span};

/// The two spellings of each fixture.
const TWINS: [&str; 2] = ["é", "e"];

fn session(root: &Path, run_mode: RunMode, no_cache: bool) -> CompilerSession {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: usize::from(!no_cache),
            run_mode,
        },
        root.to_path_buf(),
        "user",
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s
}

fn write(root: &Path, file: &str, text: &str) -> std::path::PathBuf {
    let path = root.join(file);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, text).unwrap();
    path
}

/// A module whose body names an undefined variable at scalars `26..33`.
fn bad(character: &str) -> String {
    format!("(defn bad [] (let [s \"{character}\"] missing))\n")
}

/// Assert that `error` is fixed at scalars `at` in `file`, and that no other
/// numeric span stands in its text.
fn assert_at(error: &CranelispError, at: &str, file: Option<&Path>) {
    let text = error.to_string();
    assert!(error.location().line_col().is_some(), "unfixed: {text}");
    assert_eq!(error.location().file(), file, "{text}");
    assert_eq!(spans_in(&text), vec![at; spans_in(&text).len()], "{text}");
    assert!(!spans_in(&text).is_empty(), "{text}");
}

/// The numeric spans a text presents.
fn spans_in(text: &str) -> Vec<&str> {
    text.split(|c: char| c.is_whitespace() || c == ':')
        .filter(|word| {
            word.split_once("..").is_some_and(|(start, end)| {
                start.parse::<u32>().is_ok() && end.parse::<u32>().is_ok()
            })
        })
        .collect()
}

fn refused<T>(outcome: Result<T, CranelispError>) -> CranelispError {
    match outcome {
        Ok(_) => panic!("the fixture is refused"),
        Err(error) => error,
    }
}

// spec: repl/spec/05-error-presentation.md §5.1 — row 4: the three production
// file readers answer a reader's error located in their file.
#[test]
fn a_reader_error_is_located_in_the_file_that_was_read() {
    for character in TWINS {
        let root = tempfile::tempdir().unwrap();
        let broken = format!(";{character}\n(defn x [] 1");
        let file = write(root.path(), "m.cl", &broken);

        let (_, saved) = SavedText::read(&file).read.unwrap();
        assert_at(&refused(saved), "3..15", Some(&file));

        let mut s = session(root.path(), RunMode::Repl, true);
        let imported = refused(s.eval("(import [m [x]])"));
        assert_at(&imported, "3..15", Some(&file));
        s.shutdown();

        let mut s = session(root.path(), RunMode::Run, true);
        let entry = root.path().join("user.cl");
        let started = refused(s.register_module_with_source("user", &broken, &entry));
        assert_at(&started, "3..15", Some(&entry));
        s.shutdown();
    }
}

// spec: repl/spec/05-error-presentation.md §5.1; spec/08-modules.md §8.2.2 — two
// inline bodies of one name (DU1): refused at the second form, in the entry's
// file, an imported one or a child's, at the top level or at a depth.
#[test]
fn two_inline_bodies_are_located_at_the_second_in_every_file() {
    let entries = [
        ("user.cl", None),
        ("lib.cl", Some("(import [lib [x]])\n")),
        ("user/jj.cl", Some("(mod jj)\n")),
    ];
    let shapes = [
        ("(mod aa 1)\n(mod aa 2)", "14..24"),
        ("(mod bb (mod aa 1)\n(mod aa 2))", "22..32"),
    ];
    for character in TWINS {
        for (named, entry) in entries {
            for (bodies, at) in shapes {
                let root = tempfile::tempdir().unwrap();
                let text = format!(";{character}\n{bodies}\n");
                let file = write(root.path(), named, &text);
                if let Some(entry) = entry {
                    write(root.path(), "user.cl", entry);
                }
                let mut s = session(root.path(), RunMode::Run, true);
                let started = s.register_module("user");
                let started = started.and_then(|()| s.wait_inmem_complete().map_err(Into::into));
                let error = refused(started);
                let message = error.to_string();
                assert!(message.contains("duplicate definition"), "{message}");
                assert_at(&error, at, Some(&file));
                let start = &error.location().line_col().unwrap().start;
                assert_eq!((start.line, start.col), (3, 1), "{named}: {message}");
                assert_eq!(std::fs::read_to_string(&file).unwrap(), text);
                s.shutdown();
            }
        }
    }
}

// spec: repl/spec/05-error-presentation.md §5.1 — row 7: each entry that takes
// a prompt input answers scalars of that input, and no file.
#[test]
fn each_prompt_entry_locates_its_errors_in_its_input() {
    for character in TWINS {
        let root = tempfile::tempdir().unwrap();
        let mut s = session(root.path(), RunMode::Repl, true);
        s.eval("(defmacro one [x] x)").unwrap();

        let undefined = format!("(begin \"{character}\" missing)");
        assert_at(&refused(s.eval(&undefined)), "11..18", None);
        let unclosed = format!("(begin \"{character}\"");
        assert_at(&refused(s.eval(&unclosed)), "0..10", None);

        let mistyped = format!("(primitives/add-i64 \"{character}\" missing)");
        assert_at(&refused(s.typecheck_only(&mistyped)), "24..31", None);

        let macro_call = format!("(begin \"{character}\" (one 1 2))");
        let expansion = refused(s.expand_form_sexp(&macro_call));
        assert_at(&expansion, "11..20", None);
        assert_at(&refused(s.eval(&macro_call)), "11..20", None);

        let measured = s.handle_time(&format!("\"{character}\" (defn d [] 1)"));
        assert_eq!(spans_in(&measured), ["4..17"], "{measured}");
        s.shutdown();
    }
}

// spec: repl/spec/05-error-presentation.md §5.1 — row 7: a failed import shows
// the module's span, not the turn's count of it, with the module unloaded.
#[test]
fn a_failed_import_keeps_its_modules_position_after_the_module_is_gone() {
    for character in TWINS {
        let root = tempfile::tempdir().unwrap();
        let file = write(root.path(), "m.cl", &bad(character));
        let mut s = session(root.path(), RunMode::Repl, true);
        let error = refused(s.eval("(import [m [bad]])"));
        assert_at(&error, "26..33", Some(&file));
        let m = ModuleFullPath::from("m");
        assert!(!s.loaded_modules().contains(&m), "the turn unloaded `m`");
        assert!(s.shared.scheduler.source_text(&m).is_none());
        s.shutdown();
    }
}

// spec: repl/spec/05-error-presentation.md §5.1 — row 7: an import refused by
// a failed ancestor, a rebuilt module held for one, and a dependent the hold
// refuses each show one position, the ancestor's (§17.9 row 2).
#[test]
fn a_refusal_by_a_failed_ancestor_shows_one_position() {
    for character in TWINS {
        let root = tempfile::tempdir().unwrap();
        let file = write(root.path(), "p.cl", &format!("(mod c)\n{}", bad(character)));
        write(root.path(), "p/c.cl", "(defn f [] 1)\n");
        let x_file = write(root.path(), "x.cl", "(defn y [] 1)\n");
        let mut s = session(root.path(), RunMode::Repl, true);
        assert_at(
            &refused(s.eval("(import [p.c [f]])")),
            "34..41",
            Some(&file),
        );

        s.eval("(import [x [y]])").unwrap();
        let x = ModuleFullPath::from("x");
        std::fs::write(&x_file, "(defn y [] (p.c/f))\n").unwrap();
        let x_held = format!("{} is refused", x_file.display());
        let notices = s.run_reload_plan(vec![(x.clone(), x_file)]);
        let notice = notices
            .iter()
            .find_map(|outcome| outcome.notice().filter(|text| text.contains("missing")))
            .expect("the save is refused by `p`");
        assert_eq!(spans_in(&notice), ["34..41"], "{notice}");
        let held = s.shared.scheduler.module_failure(&x).expect("`x` is held");
        let held = CranelispError::from(held);
        assert_eq!(spans_in(&held.to_string()), ["34..41"], "{held}");
        assert_at(&held, "34..41", Some(&file));
        assert!(held.message().contains(&x_held), "{held}");

        let dependent = refused(s.eval("(x/y)"));
        assert_eq!(spans_in(&dependent.to_string()), ["34..41"], "{dependent}");
        assert_at(&dependent, "34..41", Some(&file));
        assert!(dependent.message().contains(&x_held), "{dependent}");
        s.shutdown();
    }
}

// spec: repl/spec/05-error-presentation.md §5.1 — an error keeps the position
// of the version it describes when its file is saved again.
#[test]
fn a_recorded_error_keeps_its_position_when_its_file_changes() {
    let root = tempfile::tempdir().unwrap();
    let file = write(root.path(), "m.cl", &bad("é"));
    let mut s = session(root.path(), RunMode::Repl, true);
    let m = ModuleFullPath::from("m");
    let loaded = s
        .load_module_by_reference(&m)
        .map_err(|failed| failed.error);
    std::fs::write(&file, format!(";;𝄞\n{}", bad("é"))).unwrap();
    assert_at(&refused(loaded), "26..33", Some(&file));
    let outcomes = s.run_reload_plan(vec![(m.clone(), file.clone())]);
    let notice = outcomes[0].notice().expect("the save fails too");
    assert_eq!(spans_in(&notice), ["30..37"], "{notice}");
    s.shutdown();
}

/// A project whose cache holds `P`, whose stored second import alias is
/// rewritten to repeat the first: the entry still validates, and restoring
/// its session environment refuses the second import, at scalars `33..42`.
fn cached_project_with_clashing_aliases(root: &Path, character: &str) -> std::path::PathBuf {
    write(root, "a.cl", "(defn f [] 1)\n");
    write(root, "b.cl", "(defn g [] 2)\n");
    let file = write(
        root,
        "P.cl",
        &format!(";{character}\n(import [(a qa) []])\n(import [(b qb) []])\n(defn x [] 1)\n"),
    );
    let mut warm = session(root, RunMode::Repl, false);
    warm.eval("(import [P [x]])").unwrap();
    warm.wait_object_complete().unwrap();
    warm.shutdown();
    let meta = root.join(".cranelisp-cache/P.meta.json");
    let stored = std::fs::read_to_string(&meta).unwrap();
    let edited = stored.replace("\"qb\"", "\"qa\"");
    assert_ne!(edited, stored, "precondition: the stored alias is edited");
    std::fs::write(&meta, edited).unwrap();
    file
}

// spec: repl/spec/05-error-presentation.md §5.1 — row 6: a restore's
// environment refusal is fixed against the restored text, as recorded and as
// returned to a loader whose own text differs.
#[test]
fn a_restores_refusal_is_located_in_the_restored_text() {
    for character in TWINS {
        let root = tempfile::tempdir().unwrap();
        let file = cached_project_with_clashing_aliases(root.path(), character);
        let mut s = session(root.path(), RunMode::Repl, false);
        let p = ModuleFullPath::from("P");
        let returned = s.with_eval_compiler(&ModuleFullPath::from("user"), |ctx| {
            crate::process_form::drive_module_dep(
                ctx,
                &ModuleFullPath::from("user"),
                &p,
                Span::SYNTHETIC,
            )
        });
        let returned = refused(returned);
        let recorded = s
            .shared
            .scheduler
            .failure_location(&p)
            .expect("the restore failed `P`");
        for location in [returned.location(), &recorded] {
            assert_eq!(location.file(), Some(file.as_path()), "{returned}");
            let range = location.line_col().expect("fixed");
            assert_eq!((range.start.line, range.start.col), (3, 10), "{returned}");
        }
        assert_at(&returned, "33..42", Some(&file));
        s.shutdown();
    }
}

// spec: repl/spec/05-error-presentation.md §5.1 — row 6: a restored module
// holds the text its restore validated, in every mode.
#[test]
fn a_restored_module_holds_its_text() {
    let root = tempfile::tempdir().unwrap();
    let source = ";é\n(defn x [] 1)\n";
    write(root.path(), "P.cl", source);
    write(
        root.path(),
        "user.cl",
        "(import [P [x]])\n(defn y [] (x))\n",
    );
    let p = ModuleFullPath::from("P");
    for run_mode in [RunMode::Run, RunMode::Run, RunMode::Repl] {
        let mut s = session(root.path(), run_mode, false);
        s.register_module("user").unwrap();
        s.wait_object_complete().unwrap();
        let text = s.shared.scheduler.source_text(&p).expect("held");
        assert_eq!(text.as_str(), source);
        s.shutdown();
    }
    let mut s = session(root.path(), RunMode::Run, false);
    s.register_module("user").unwrap();
    assert!(s.shared.scheduler.is_cached_module(&p), "`P` was restored");
    s.shutdown();
}

// spec: repl/spec/05-error-presentation.md §5.5 — row 10: the `main` gate's
// refusal and the `discover-tests` refusal carry their module's position.
#[test]
fn the_batch_gates_locate_their_refusals_in_the_module_they_name() {
    for character in TWINS {
        for (body, refusal) in [
            ("(defn main [] 1)", "main"),
            (
                "(defn main [] (primitives/pure (primitives/vec-len (primitives/discover-tests []))))",
                "discover-tests",
            ),
        ] {
            let root = tempfile::tempdir().unwrap();
            let file = write(root.path(), "user.cl", &format!(";{character}\n{body}\n"));
            let mut s = session(root.path(), RunMode::Run, true);
            s.register_module("user").unwrap();
            let Err(super::BatchError::Compiler(error)) = s.trampoline("user") else {
                panic!("{body}: refused");
            };
            assert!(error.to_string().contains(refusal), "{error}");
            assert_at(&error, &format!("3..{}", 3 + body.len()), Some(&file));
            s.shutdown();
        }
    }
}

// spec: repl/spec/05-error-presentation.md §5.1 — row 10: a platform refusal
// is located in the declaring file; the library stays in the message.
#[test]
fn a_platform_refusal_names_the_declaring_file() {
    let root = tempfile::tempdir().unwrap();
    let library = format!("platforms/junk{}", std::env::consts::DLL_SUFFIX);
    let library = write(root.path(), &library, "not a library");
    let file = write(root.path(), "user.cl", ";é\n(platform junk)\n");
    let mut s = session(root.path(), RunMode::Run, true);
    let error = refused(s.register_module("user"));
    assert_eq!(error.location().file(), Some(file.as_path()), "{error}");
    let range = error.location().line_col().expect("fixed");
    assert_eq!((range.start.line, range.start.col), (2, 1), "{error}");
    let named = library.display().to_string();
    assert!(error.to_string().contains(&named), "{error}");
    s.shutdown();
}

// spec: repl/spec/05-error-presentation.md §5.1 — `/run-tests` on a failed
// module prints the failure with its position.
#[test]
fn run_tests_on_a_failed_module_prints_its_position() {
    let root = tempfile::tempdir().unwrap();
    write(root.path(), "m.cl", &bad("é"));
    let mut s = session(root.path(), RunMode::Repl, true);
    let m = ModuleFullPath::from("m");
    let _ = s.with_eval_compiler(&ModuleFullPath::from("user"), |ctx| {
        crate::process_form::drive_module_dep(
            ctx,
            &ModuleFullPath::from("user"),
            &m,
            Span::SYNTHETIC,
        )
    });
    let answer = s.handle_run_tests("m");
    assert_eq!(spans_in(&answer), ["26..33"], "{answer}");
    s.shutdown();
}

/// The refusal of one callable more than `module`'s slot table holds.
fn exhausted_slots(module: &ModuleFullPath) -> cranelisp_types::GotExhausted {
    let mut table = SessionSymbolTable::new_with_params(module.clone());
    let scheme = cranelisp_types::Scheme {
        type_vars: Vec::new(),
        constraints: Default::default(),
        ty: cranelisp_types::Type::Int,
    };
    for index in 0..=cranelisp_types::GOT_TABLE_SIZE {
        let installed = table.install_extern(
            cranelisp_types::Symbol::from(format!("f{index}")),
            scheme.clone(),
            Vec::new(),
            None,
            0,
            None,
            cranelisp_types::Visibility::Private,
        );
        match installed {
            Ok(_) => {}
            Err(cranelisp_types::LifecycleError::SlotMint(
                cranelisp_types::SlotMintError::Exhausted(exhausted),
            )) => return exhausted,
            Err(other) => panic!("{other}"),
        }
    }
    panic!("the slot table never filled")
}

// spec: repl/spec/05-error-presentation.md §5.5 — design/int/s130-src-defects.md
// §17.9 row 1: a failed module's chained error states one position, the inner
// error's, and the inner error's category word.
#[test]
fn a_chained_failure_states_one_position() {
    let p = ModuleFullPath::from("p");
    let message = || "the fault".to_string();
    let location = || cranelisp_types::ErrorLocation::from_span(Span::new(3, 8));
    let located = [
        (
            "parse error: the fault",
            CranelispError::ParseError {
                message: message(),
                location: location(),
            },
        ),
        (
            "type error: the fault",
            CranelispError::TypeError {
                message: message(),
                location: location(),
            },
        ),
        (
            "codegen error: the fault",
            CranelispError::CodegenError {
                message: message(),
                location: location(),
            },
        ),
        (
            "macro error: the fault",
            CranelispError::MacroError {
                message: message(),
                location: location(),
            },
        ),
        (
            "failed: the fault",
            CranelispError::ModuleError {
                message: message(),
                location: location(),
            },
        ),
        (
            "has no free slot",
            CranelispError::ModuleCapacity {
                exhausted: exhausted_slots(&p),
                location: location(),
            },
        ),
    ];
    for (text, inner) in located {
        let chained = settle::chained_failure(&p, &inner);
        let again = settle::chained_failure(&ModuleFullPath::from("q"), &chained);
        for error in [chained, again] {
            let shown = error.to_string();
            assert_eq!(shown.matches(" at ").count(), 1, "{shown}");
            assert!(
                shown.starts_with("module error at 3..8: module '"),
                "{shown}"
            );
            assert!(shown.contains("module 'p' failed: "), "{shown}");
            assert!(shown.contains(text), "{shown}");
            assert_eq!(error.span(), Span::new(3, 8));
        }
    }
}
