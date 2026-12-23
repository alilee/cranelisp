//! No source module is named `platform`: what each route says of one
//! (`design/int/s130-src-defects.md` §19.4, rows 2, 3, 4 and 6).

use std::path::{Path, PathBuf};

use super::*;
use crate::repl::commands::ModReport;
use cranelisp_types::{CranelispError, ModuleFullPath, Span};

fn open(root: &Path, entry: &str, no_cache: bool) -> Result<CompilerSession, CranelispError> {
    open_in(root, entry, no_cache, RunMode::Repl)
}

fn open_in(
    root: &Path,
    entry: &str,
    no_cache: bool,
    run_mode: RunMode,
) -> Result<CompilerSession, CranelispError> {
    CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode,
        },
        root.to_path_buf(),
        entry,
    )
}

fn prompt(root: &Path) -> CompilerSession {
    let mut s = open(root, "user", true).expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s
}

/// Write `platform.cl`, which declares `x`, and `platform/x.cl`.
fn write_platform_sources(root: &Path, child: &str) -> PathBuf {
    let file = root.join("platform.cl");
    std::fs::write(&file, format!("(mod {child})\n(defn f [] 1)\n")).unwrap();
    std::fs::create_dir_all(root.join("platform")).unwrap();
    std::fs::write(root.join(format!("platform/{child}.cl")), "(defn f [] 5)\n").unwrap();
    file
}

/// Assert that `text` is the refusal of the file `file`.
fn assert_names_the_rule(text: &str, file: &Path) {
    assert!(text.contains(&file.display().to_string()), "{text}");
    assert!(
        text.contains("`platform` is a reserved word and cannot name a module"),
        "{text}"
    );
}

// spec: spec/08-modules.md §8.1.2 — row 2: an entry named `platform` is
// refused in every mode, with or without its file, before the session makes a
// cache directory; `platform_x` is an ordinary entry.
#[test]
fn an_entry_named_platform_opens_no_session() {
    for run_mode in [RunMode::Run, RunMode::Link, RunMode::Repl] {
        for with_file in [true, false] {
            let root = tempfile::tempdir().unwrap();
            let file = root.path().join("platform.cl");
            if with_file {
                std::fs::write(&file, "(defn main [] (primitives/pure 0))\n").unwrap();
            }
            let Err(error) = open_in(root.path(), "platform", false, run_mode) else {
                panic!("{run_mode:?}, file {with_file}: the entry must be refused");
            };
            let text = error.to_string();
            assert_names_the_rule(&text, &file);
            let (said, unsaid) = if with_file {
                ("rename that file", "choose another entry name")
            } else {
                ("choose another entry name", "rename")
            };
            assert!(text.contains(said) && !text.contains(unsaid), "{text}");
            assert_eq!(error.span(), Span::SYNTHETIC);
            assert_eq!(error.location().file(), Some(file.as_path()));
            let made: Vec<_> = std::fs::read_dir(root.path())
                .unwrap()
                .map(|entry| entry.unwrap().file_name())
                .filter(|name| name != "platform.cl")
                .collect();
            assert!(made.is_empty(), "{run_mode:?}: {made:?}");
        }
    }
    let root = tempfile::tempdir().unwrap();
    open(root.path(), "platform_x", false)
        .unwrap_or_else(|e| panic!("`platform_x` is a legal name: {e}"))
        .shutdown();
}

// spec: spec/08-modules.md §8.1.2 — row 3: an import, an export and a
// qualified reference of a source module under `platform` are each refused
// where they are written, naming the file, and load nothing; with no file the
// module is not found.
#[test]
fn a_request_for_a_source_module_named_platform_is_refused_where_it_is_written() {
    for (form, module) in [
        ("(import [platform [f]])", "platform"),
        ("(export [platform [f]])", "platform"),
        ("(platform/f)", "platform"),
        ("(import [platform.x [f]])", "platform.x"),
        ("(platform.x/f)", "platform.x"),
    ] {
        let root = tempfile::tempdir().unwrap();
        let mut s = prompt(root.path());
        let absent = s.eval(form).map(|_| ()).expect_err(form).to_string();
        assert!(absent.contains("not found"), "{form}: {absent}");
        assert!(!absent.contains("reserved"), "{form}: {absent}");

        let file = write_platform_sources(root.path(), "x");
        let error = s.eval(form).map(|_| ()).expect_err(form);
        assert_names_the_rule(&error.to_string(), &file);
        assert!(
            error.to_string().contains(&format!("'{module}'")),
            "{error}"
        );
        let at = error.span();
        assert!(
            form[at.start as usize..at.end as usize].contains(module),
            "{form}: {error}"
        );
        for path in ["platform", "platform.x"] {
            assert!(
                !s.shared
                    .symbol_tables
                    .contains_key(&ModuleFullPath::from(path)),
                "{form}: {path} has a table"
            );
        }
        let mapped = s.shared.file_to_module.lock().unwrap();
        assert!(mapped.is_empty(), "{form}: {mapped:?}");
        drop(mapped);
        s.shutdown();
    }
}

// spec: spec/08-modules.md §8.1.2 — row 3: a name no module declares, and a
// directory `platform` with no `platform.cl`, are refused by the same rule.
#[test]
fn a_file_under_a_directory_named_platform_is_refused_by_the_rule() {
    for (form, file) in [
        ("(import [platform.x [f]])", "platform/x.cl"),
        ("(import [m.platform [f]])", "m/platform.cl"),
        ("(import [m.platform.x [f]])", "m/platform/x.cl"),
    ] {
        let root = tempfile::tempdir().unwrap();
        let file = root.path().join(file);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, "(defn f [] 5)\n").unwrap();
        std::fs::write(root.path().join("m.cl"), "(defn g [] 1)\n").unwrap();
        let mut s = prompt(root.path());
        let error = s.eval(form).map(|_| ()).expect_err(form);
        assert_names_the_rule(&error.to_string(), &file);
        s.shutdown();
    }
}

// spec: spec/08-modules.md §8.1.2, §8.9.3 — row 4: source files at a loaded
// platform's path change nothing: the import reads the platform.
#[test]
fn a_loaded_platform_is_read_beside_source_files_of_its_path() {
    let target = Path::new(env!("CARGO_MANIFEST_DIR")).join("target/debug");
    if crate::platform::resolve_platform_path("stdio", &target, &[], &[target.clone()]).is_none() {
        eprintln!("skipping test: stdio platform DLL not built");
        return;
    }
    let root = tempfile::tempdir().unwrap();
    write_platform_sources(root.path(), "stdio");
    let mut s = prompt(root.path());
    s.set_platform_dirs(vec![target]);
    s.eval("(platform stdio)").expect("the platform loads");
    s.eval("(import [platform.stdio [print]])")
        .expect("the import reads the platform");
    assert!(s.eval("(import [platform.stdio [f]])").is_err());
    s.shutdown();
}

// spec: spec/08-modules.md §8.1.2; repl/spec/03-slash-commands.md §3.9 —
// row 6: the module-name commands print the refusal when the file exists, and
// `/mod` leaves the current module.
#[test]
fn the_module_commands_print_the_refusal() {
    let root = tempfile::tempdir().unwrap();
    let mut s = prompt(root.path());
    let before = s.current_module_path();
    let Some(ModReport::Refused(absent)) = s.handle_mod("platform") else {
        panic!("`/mod` of no module is refused");
    };
    assert_eq!(absent, "Module 'platform' not found.");

    let file = write_platform_sources(root.path(), "x");
    for name in ["platform", "platform.x"] {
        let Some(ModReport::Refused(report)) = s.handle_mod(name) else {
            panic!("`/mod {name}` is refused");
        };
        assert_names_the_rule(&report, &file);
        assert_names_the_rule(&s.handle_exports(name), &file);
        assert_names_the_rule(&s.handle_doc(name), &file);
    }
    assert_eq!(s.current_module_path(), before);
    s.shutdown();
}
