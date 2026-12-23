//! The module argument of `/mod`, `/exports` and `/doc`
//! (`design/int/int.md` §8.5.2, module evidence; S130 cells C15, C19, C23,
//! C24). Each command reads its name from the top level through the current
//! module's explicit aliases and `super`, and loads a module not yet loaded.

use super::*;
use crate::session_v4::{RunMode, SessionSettings};
use cranelisp_types::CodegenBehaviour;
use std::path::Path;

fn session(root: &Path, files: &[(&str, &str)]) -> CompilerSession {
    for (path, source) in files {
        let path = root.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, source).unwrap();
    }
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        "user",
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s
}

const CHILD: (&str, &str) = ("user/q.cl", ";; child preamble\n(defn child-only [] 11)\n");
const TOP: (&str, &str) = ("q.cl", ";; top preamble\n(defn top-only [] 99)\n");

fn loaded(s: &CompilerSession) -> Vec<String> {
    let mut modules: Vec<String> = s.loaded_modules().iter().map(|m| m.to_string()).collect();
    modules.sort();
    modules
}

fn refused(report: Option<ModReport>) -> String {
    match report {
        Some(ModReport::Refused(refusal)) => refusal,
        other => panic!("expected a refusal, got {other:?}"),
    }
}

// spec: repl/spec/03-slash-commands.md §3.5, §3.9; repl/spec/17-embedded-agent.md
// §17.5.1 — beside `(mod q)` in `user` with only the child on disk, `q` names
// no module to any command; `user.q` names the child.
#[test]
fn declared_childs_short_name_is_no_module_name() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(root.path(), &[CHILD]);
    s.eval("(mod q)").unwrap();
    assert_eq!(s.handle_doc("q"), "error: Module 'q' not found");
    assert_eq!(s.handle_exports("q"), "Module 'q' not found");
    let refusal = refused(s.handle_mod("q"));
    assert!(refusal.contains("'q' not found"), "{refusal}");
    assert_eq!(s.current_module_path(), ModuleFullPath::from("user"));

    assert!(s.handle_doc("user.q").contains("child preamble"));
    let exports = s.handle_exports("user.q");
    assert!(exports.contains("child-only"), "{exports}");
    assert_eq!(s.handle_mod("user.q"), None);
    assert_eq!(s.current_module_path(), ModuleFullPath::from("user.q"));
    s.shutdown();
}

// spec: repl/spec/03-slash-commands.md §3.5, §3.9 — with a top-level `q` and a
// declared `user.q`, `q` is the top-level module to all three commands.
#[test]
fn declared_childs_short_name_is_the_top_level_module() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(root.path(), &[CHILD, TOP]);
    s.eval("(mod q)").unwrap();
    assert!(s.handle_doc("q").contains("top preamble"));
    let exports = s.handle_exports("q");
    assert!(
        exports.contains("top-only") && !exports.contains("child-only"),
        "{exports}"
    );
    assert_eq!(s.handle_mod("q"), None);
    assert_eq!(s.current_module_path(), ModuleFullPath::from("q"));
    s.shutdown();
}

// spec: repl/spec/17-embedded-agent.md §17.5.1; repl/spec/03-slash-commands.md
// §3.5 — `/doc` and `/exports` load an unloaded file-backed module and answer
// it.
#[test]
fn doc_and_exports_load_an_unloaded_module() {
    for command in ["/doc", "/exports"] {
        let root = tempfile::tempdir().unwrap();
        let mut s = session(root.path(), &[TOP]);
        assert!(!loaded(&s).contains(&"q".to_string()));
        let answer = match command {
            "/doc" => s.handle_doc("q"),
            _ => s.handle_exports("q"),
        };
        let expected = if command == "/doc" {
            "top preamble"
        } else {
            "top-only"
        };
        assert!(answer.contains(expected), "{command}: {answer}");
        assert!(loaded(&s).contains(&"q".to_string()), "{command} loads q");
        s.shutdown();
    }
}

// spec: design/int/int.md §8.5.2 (Failure) — a file that fails to compile is
// reported by `/doc` and `/exports`, leaves no table and leaves the session
// unlocked; `/mod`'s failed load locks (control).
#[test]
fn doc_and_exports_failed_load_reports_and_does_not_lock() {
    for command in ["/doc", "/exports", "/mod"] {
        let root = tempfile::tempdir().unwrap();
        let mut s = session(
            root.path(),
            &[("bad.cl", "(defn broken [] (undefined-thing))\n")],
        );
        let before = loaded(&s);
        let answer = match command {
            "/doc" => s.handle_doc("bad"),
            "/exports" => s.handle_exports("bad"),
            _ => refused(s.handle_mod("bad")),
        };
        assert!(answer.contains("undefined-thing"), "{command}: {answer}");
        assert!(
            !s.shared
                .symbol_tables
                .contains_key(&ModuleFullPath::from("bad")),
            "{command} leaves no table"
        );
        if command == "/mod" {
            assert!(!s.failed_modules.is_empty(), "control: `/mod` locks");
        } else {
            assert!(s.failed_modules.is_empty(), "{command} does not lock");
            assert_eq!(loaded(&s), before, "{command} discards what it loaded");
        }
        s.shutdown();
    }
}

// spec: repl/spec/17-embedded-agent.md §17.5.1 — a loaded module with no
// preamble answers a line that is not "not found"; for a definition and a
// module of one name, the definition answers.
#[test]
fn doc_of_a_module_without_preamble_and_of_a_shared_name() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(root.path(), &[("np.cl", "(defn g [] 1)\n"), TOP]);
    s.eval("(np/g)").unwrap();
    assert_eq!(s.handle_doc("np"), "np (module): no preamble");
    assert_eq!(s.handle_doc("nosuch"), "error: Module 'nosuch' not found");
    s.eval("(defn q \"the definition\" [] 1)").unwrap();
    let doc = s.handle_doc("q");
    assert!(
        doc.contains("the definition") && !doc.contains("top preamble"),
        "{doc}"
    );
    s.shutdown();
}

// spec: spec/08-modules.md §8.3.8; repl/spec/03-slash-commands.md §3.9 — in
// `a.b`, `super` names `a` to all three commands; in a top-level module it
// names no module, also beside a top-level `super.cl`, and nothing loads.
#[test]
fn super_names_the_parent_and_in_a_top_level_module_no_module() {
    let root = tempfile::tempdir().unwrap();
    let files = [
        ("a.cl", ";; parent preamble\n(mod b)\n(defn f [] 7)\n"),
        ("a/b.cl", "(defn g [] 11)\n"),
        ("super.cl", ";; rival preamble\n(defn f [] 42)\n"),
    ];
    let mut s = session(root.path(), &files);
    assert_eq!(s.handle_mod("a.b"), None);
    assert!(s.handle_doc("super").contains("parent preamble"));
    assert!(s.handle_exports("super").contains('f'));
    let sig = s.handle_sig("super/f");
    assert!(!sig.contains("error"), "the negative leg: {sig}");
    assert_eq!(s.handle_mod("super"), None);
    assert_eq!(s.current_module_path(), ModuleFullPath::from("a"));

    assert_eq!(s.handle_mod("user"), None);
    let before = loaded(&s);
    assert_eq!(s.handle_doc("super"), "error: Module 'super' not found");
    assert_eq!(s.handle_exports("super"), "Module 'super' not found");
    assert!(refused(s.handle_mod("super")).contains("'super' not found"));
    let source = s.handle_source("super/f");
    assert!(source.contains("unknown module 'super'"), "{source}");
    let sig = s.handle_sig("super/f");
    assert_eq!(sig, "error: unknown module 'super'");
    assert_eq!(s.current_module_path(), ModuleFullPath::from("user"));
    assert_eq!(loaded(&s), before, "nothing loads");
    s.shutdown();
}

// spec: repl/spec/03-slash-commands.md §3.5, §3.9; repl/spec/17-embedded-agent.md
// §17.5.1 — an import alias `p` of `user.q` is that module to all three
// commands, and `p.r` names `user.q.r`; an undeclared name is not found.
#[test]
fn import_alias_is_a_module_name() {
    let files = [
        (
            "user/q.cl",
            ";; child preamble\n(mod r)\n(defn child-only [] 11)\n",
        ),
        ("user/q/r.cl", "(defn r-only [] 12)\n"),
    ];
    let root = tempfile::tempdir().unwrap();
    let mut s = session(root.path(), &files);
    s.eval("(mod q)").unwrap();
    s.eval("(import [(user.q p) []])").unwrap();
    assert!(s.handle_doc("p").contains("child preamble"));
    assert!(s.handle_exports("p").contains("child-only"));
    assert!(s.handle_exports("p.r").contains("r-only"));
    assert_eq!(s.handle_mod("p"), None);
    assert_eq!(s.current_module_path(), ModuleFullPath::from("user.q"));
    assert_eq!(s.handle_mod("user"), None);
    assert_eq!(s.handle_mod("p.r"), None);
    assert_eq!(s.current_module_path(), ModuleFullPath::from("user.q.r"));
    assert!(!root.path().join("p.cl").exists());
    assert!(refused(s.handle_mod("absent")).contains("'absent' not found"));
    s.shutdown();
}
