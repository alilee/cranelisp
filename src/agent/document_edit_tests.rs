//! An agent's document edit through a session
//! (`design/int/s130-src-defects.md` §20.7, row 13, and §22.5, step 1, with
//! the functions that can be documented, §22.2). The
//! writer alone is in `save/document_edit/tests.rs`.

use std::path::Path;

use super::stub::StubModel;
use super::types::{AgentLink, AgentState, ConsentReader, ToolCallRequest};
use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
use cranelisp_types::{CodegenBehaviour, CranelispError, ModuleFullPath};

/// A consent line the edit may take; `asked` records that it did.
struct Yes {
    asked: bool,
}

impl ConsentReader for Yes {
    fn read_consent_line(&mut self) -> Option<String> {
        self.asked = true;
        Some("y".to_string())
    }
}

/// What one document edit answered.
struct Edit {
    shown: String,
    output: String,
    asked: bool,
}

/// A prompt on `user` over `root`, with an agent.
fn session(root: &Path, auto_accept: bool) -> CompilerSession {
    prompt(root, auto_accept, true)
}

fn prompt(root: &Path, auto_accept: bool, no_cache: bool) -> CompilerSession {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache,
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
    s.register_module("user")
        .and_then(|()| s.wait_inmem_complete().map_err(CranelispError::from))
        .expect("`user` loads");
    s.mark_entry_eval_owned();
    s.agent = Some(AgentState::new(
        AgentLink::Active {
            model: Box::new(StubModel::new(Vec::new())),
            provider: "stub",
            model_id: None,
        },
        auto_accept,
    ));
    s
}

fn edit(s: &mut CompilerSession, tool: &str, argument: &str) -> Edit {
    let call = ToolCallRequest {
        id: "d1".to_string(),
        name: tool.to_string(),
        argument: argument.to_string(),
        question: None,
    };
    let mut shown = Vec::new();
    let mut consent = Yes { asked: false };
    let result = s.run_pull(&call, &mut shown, &mut consent);
    Edit {
        shown: String::from_utf8(shown).unwrap(),
        output: result.output,
        asked: consent.asked,
    }
}

fn preamble(s: &CompilerSession, module: &str) -> Option<String> {
    s.shared
        .symbol_tables
        .get(&ModuleFullPath::from(module))
        .and_then(|table| table.module_preamble.clone())
}

// spec: repl/spec/17-embedded-agent.md §17.5.2 (Current-module target), §17.15.2; ACT-1147 —
// design/int/s130-src-defects.md §20.7 row 13: a preamble edit of a module that
// is not current is refused before anything is shown or asked, and changes
// nothing; the current module's is recorded in its table and its file.
#[test]
fn a_preamble_edit_is_refused_outside_the_current_module() {
    const GHOST: &str = ";; Ghost notes.\n\n(defn f [] 7)\n";
    const USER: &str = "(defn u [] 1)\n";
    for loaded in [false, true] {
        for auto_accept in [false, true] {
            let leg = format!("loaded={loaded}, --yes={auto_accept}");
            let root = tempfile::tempdir().unwrap();
            std::fs::write(root.path().join("ghost.cl"), GHOST).unwrap();
            std::fs::write(root.path().join("user.cl"), USER).unwrap();
            let mut s = session(root.path(), auto_accept);
            if loaded {
                let ghost = ModuleFullPath::from("ghost");
                assert!(s.load_module_by_reference(&ghost).is_ok(), "{leg}");
            }
            let before = preamble(&s, "ghost");
            assert_eq!(before.is_some(), loaded, "{leg}: precondition");

            let refused = edit(&mut s, "set-preamble", "ghost New notes.");
            assert!(
                refused.output.contains(
                    "cannot record `ghost`'s preamble: only the current module's can be \
                     recorded, and that is `user`; enter `ghost` with /mod first"
                ),
                "{leg}: {}",
                refused.output
            );
            assert_eq!(
                refused.shown,
                format!("{}\n", refused.output),
                "{leg}: nothing is shown but the refusal"
            );
            assert!(!refused.asked, "{leg}: no question is asked");
            assert_eq!(
                s.shared
                    .symbol_tables
                    .contains_key(&ModuleFullPath::from("ghost")),
                loaded,
                "{leg}: no table is added"
            );
            assert_eq!(preamble(&s, "ghost"), before, "{leg}");
            let file = |name: &str| std::fs::read_to_string(root.path().join(name)).unwrap();
            assert_eq!(
                (file("ghost.cl"), file("user.cl")),
                (GHOST.into(), USER.into())
            );

            let recorded = edit(&mut s, "set-preamble", "user New notes.");
            assert!(
                recorded.output.contains("recorded user's preamble"),
                "{leg}: {}",
                recorded.output
            );
            assert_eq!(recorded.asked, !auto_accept, "{leg}");
            assert_eq!(preamble(&s, "user").as_deref(), Some("New notes."), "{leg}");
            assert!(file("user.cl").starts_with(";; New notes.\n"), "{leg}");
            s.shutdown();
        }
    }
}

/// `qa`'s file of evidence delta §13.34, and a function with a docstring and a
/// comment inside it.
const DOCUMENT: &str = "\
;; Old module notes.

;; Keep before a.
(defn a \"Old a notes.\" [] 1) ; Keep trailing a.

;; Keep between forms.
(defn b
  []
  2)
(defn c ; Keep before the docstring.
  \"Old c notes.\" ; Keep after it.
  [] 3)
;; Keep after c.
";

fn user() -> ModuleFullPath {
    ModuleFullPath::from("user")
}

fn docstring(s: &CompilerSession, function: &str) -> Option<String> {
    let table = s.shared.symbol_tables.get(&user()).unwrap();
    table
        .get(function)
        .and_then(cranelisp_types::Binding::callable)
        .and_then(|callable| callable.docstring.clone())
}

fn read(root: &Path) -> String {
    std::fs::read_to_string(root.join("user.cl")).unwrap()
}

/// Make every save of `user.cl` fail, until [`unblock_saves`].
fn block_saves() {
    crate::source_file::hook::fail_writes_of("user.cl");
}

/// Enter a form whose save fails, and take the error the prompt would show.
fn enter_unsaved(s: &mut CompilerSession, form: &str) {
    s.eval(form).unwrap();
    assert!(s.take_save_error().is_some(), "{form} is not saved");
}

fn unblock_saves() {
    crate::source_file::hook::clear();
}

// spec: repl/spec/17-embedded-agent.md §17.15.2; spec/08-modules.md §8.16.5 —
// row 1: an edit changes its own block, and every byte before and after it
// stays, whatever the file's ending and its trailing spaces.
#[test]
fn an_edit_keeps_every_byte_outside_its_block() {
    let unended = DOCUMENT.strip_suffix('\n').unwrap().to_string();
    let spaced = DOCUMENT.replace("\n", "  \n");
    for source in [DOCUMENT, &unended, &spaced] {
        for (tool, target, old, new) in [
            (
                "set-preamble",
                "user",
                source.lines().next().unwrap(),
                ";; New notes.",
            ),
            ("set-doc", "a", "\"Old a notes.\"", "\"New notes.\""),
            ("set-doc", "b", "(defn b", "(defn b \"New notes.\""),
            ("set-doc", "c", "\"Old c notes.\"", "\"New notes.\""),
        ] {
            let root = tempfile::tempdir().unwrap();
            std::fs::write(root.path().join("user.cl"), source).unwrap();
            let mut s = session(root.path(), true);
            let recorded = edit(&mut s, tool, &format!("{target} New notes."));
            assert!(
                recorded.output.starts_with("recorded "),
                "{target}: {}",
                recorded.output
            );
            assert_eq!(
                read(root.path()),
                source.replacen(old, new, 1),
                "{target} in {source:?}"
            );
            let held = match tool {
                "set-preamble" => preamble(&s, "user"),
                _ => docstring(&s, target),
            };
            assert_eq!(held.as_deref(), Some("New notes."), "{target}");
            s.shutdown();
        }
    }
}

// spec: repl/spec/14-file-watching.md §14.2; repl/spec/17-embedded-agent.md
// §17.15.2 — row 3: the session's own edits are no change to the watcher, and
// a reload reads them back from the file.
#[test]
fn edits_in_a_row_are_the_files_after_a_reload() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("user.cl"), DOCUMENT).unwrap();
    let mut s = session(root.path(), true);
    s.init_watcher();
    for (tool, argument) in [
        ("set-preamble", "user New module notes."),
        ("set-doc", "b New b notes."),
    ] {
        let recorded = edit(&mut s, tool, argument);
        assert!(recorded.output.starts_with("recorded "), "{argument}");
    }
    let polled = |s: &mut CompilerSession, until: fn(&[String]) -> bool| {
        let mut notices = Vec::new();
        for _ in 0..100 {
            notices.extend(s.poll_watcher());
            if until(&notices) {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        notices
    };
    let own = polled(&mut s, |notices| !notices.is_empty());
    assert_eq!(own, Vec::<String>::new(), "the session's own writes");

    let held = |s: &CompilerSession| (preamble(s, "user"), docstring(s, "b"), docstring(s, "c"));
    let expected = (
        Some("New module notes.".to_string()),
        Some("New b notes.".to_string()),
        Some("Old c notes.".to_string()),
    );
    assert_eq!(held(&s), expected);
    let saved = format!("{};; A user's comment.\n", read(root.path()));
    std::fs::write(root.path().join("user.cl"), saved).unwrap();
    let reloaded = polled(&mut s, |notices| !notices.is_empty());
    assert!(!reloaded.is_empty(), "control: a user's save is reported");
    assert_eq!(held(&s), expected, "{reloaded:?}");
    s.shutdown();
}

// spec: repl/spec/17-embedded-agent.md §17.15.2, §17.15.4 — row 4: an edit the
// file does not take is reported as not saved, names the file, and changes
// nothing in the session.
#[test]
fn an_edit_whose_save_fails_changes_nothing() {
    for (tool, target) in [("set-preamble", "user"), ("set-doc", "a")] {
        for changed_unseen in [false, true] {
            let leg = format!("{tool}, changed unseen={changed_unseen}");
            let root = tempfile::tempdir().unwrap();
            std::fs::write(root.path().join("user.cl"), DOCUMENT).unwrap();
            let mut s = prompt(root.path(), true, false);
            let on_disk = if changed_unseen {
                let saved = format!("{DOCUMENT}(defn d [] 4)\n");
                std::fs::write(root.path().join("user.cl"), &saved).unwrap();
                saved
            } else {
                block_saves();
                DOCUMENT.to_string()
            };
            let standing = |s: &CompilerSession| {
                (
                    preamble(s, "user"),
                    docstring(s, "a"),
                    s.shared.cache.agreement(&user()),
                    s.shared.cache.loaded_source(&user()),
                    s.shared.recorded_source(&root.path().join("user.cl")),
                )
            };
            let before = standing(&s);
            let refused = edit(&mut s, tool, &format!("{target} New notes."));
            assert!(
                refused
                    .output
                    .contains("was not recorded: could not save user.cl: "),
                "{leg}: {}",
                refused.output
            );
            assert!(!refused.shown.contains("recorded user's"), "{leg}");
            assert!(!refused.shown.contains("recorded a's"), "{leg}");
            assert_eq!(standing(&s), before, "{leg}");
            assert_eq!(read(root.path()), on_disk, "{leg}");
            s.shutdown();
        }
    }
}

// spec: repl/spec/17-embedded-agent.md §17.15.4 — row 5: a function that a
// macro call made, and one whose last save failed, have no form of their own
// in the file, so neither can be documented there.
#[test]
fn a_function_with_no_form_in_the_file_is_refused() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(
        root.path().join("user.cl"),
        "(defmacro defk [n] `(defn ~n [] 5))\n(defk made)\n(defn old [] 1)\n",
    )
    .unwrap();
    let mut s = session(root.path(), true);
    block_saves();
    enter_unsaved(&mut s, "(defn unsaved [] 6)");
    enter_unsaved(&mut s, "(defn old [] 2)");
    unblock_saves();
    let before = read(root.path());
    for function in ["made", "unsaved", "old"] {
        let refused = edit(&mut s, "set-doc", &format!("{function} New notes."));
        assert!(
            refused.output.contains("user.cl") && refused.output.contains("no form of its own"),
            "{function}: {}",
            refused.output
        );
        assert_eq!(docstring(&s, function), None, "{function}");
        assert_eq!(read(root.path()), before, "{function}");
    }
    s.shutdown();
}

// spec: design/int/s125-binary-clean.md §4.3 — row 6: an edit of a module
// behind its file saves the edit alone and leaves the module marked behind;
// the next definition saves everything.
#[test]
fn a_module_behind_its_file_stays_behind_after_an_edit() {
    use crate::session_setup::FileAgreement;
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("user.cl"), DOCUMENT).unwrap();
    let mut s = prompt(root.path(), true, false);
    let agreement = |s: &CompilerSession| s.shared.cache.agreement(&user());
    assert_eq!(agreement(&s), FileAgreement::Agrees, "control");
    block_saves();
    enter_unsaved(&mut s, "(defn unsaved [] 6)");
    unblock_saves();
    assert_eq!(agreement(&s), FileAgreement::Diverged, "precondition");

    let recorded = edit(&mut s, "set-preamble", "user New notes.");
    assert_eq!(recorded.output, "recorded user's preamble");
    assert_eq!(
        read(root.path()),
        DOCUMENT.replace("Old module notes.", "New notes.")
    );
    assert_eq!(agreement(&s), FileAgreement::Diverged);

    s.eval("(defn next [] 7)").unwrap();
    let saved = read(root.path());
    assert!(saved.starts_with(";; New notes.\n"), "{saved}");
    assert!(saved.contains("(defn unsaved [] 6)"), "{saved}");
    assert!(saved.contains("(defn next [] 7)"), "{saved}");
    assert_eq!(agreement(&s), FileAgreement::Agrees);
    s.shutdown();
}

// spec: spec/08-modules.md §8.2; repl/spec/17-embedded-agent.md §17.15.2 —
// row 7: a file that held a submodule's body takes an edit, and the body, in
// the submodule's own file, keeps its text.
#[test]
fn a_file_with_an_inline_module_takes_an_edit() {
    const INLINE: &str = "(mod child\n  ;; Keep.\n  (defn h [] 2))\n(defn g [] 41)\n";
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("user.cl"), INLINE).unwrap();
    let mut s = session(root.path(), true);
    for argument in ["user New notes.", "g New g."] {
        let tool = if argument.starts_with("user") {
            "set-preamble"
        } else {
            "set-doc"
        };
        let recorded = edit(&mut s, tool, argument);
        assert!(
            recorded.output.starts_with("recorded "),
            "{}",
            recorded.output
        );
    }
    assert_eq!(
        read(root.path()),
        format!(
            ";; New notes.\n\n{}",
            "(mod child)\n(defn g \"New g.\" [] 41)\n"
        )
    );
    assert_eq!(
        std::fs::read_to_string(root.path().join("user/child.cl")).unwrap(),
        "\n  ;; Keep.\n  (defn h [] 2)"
    );
    s.shutdown();
}

/// A function with a docstring, one without and a polymorphic one, each with
/// a comment and a hand-made line break inside.
const COMMENTED: &str = "\
(defn f \"Old.\" [] ; KEEP-F
  1)
(defn b [] ; KEEP-B
  2)
(defn idf \"Old.\" [x] ; KEEP-IDF
  x)
";

/// Each function of [`COMMENTED`], with its text after `set-doc … New.`.
const DOCUMENTED: [(&str, &str); 3] = [
    ("f", "(defn f \"New.\" [] ; KEEP-F\n  1)"),
    ("b", "(defn b \"New.\" [] ; KEEP-B\n  2)"),
    ("idf", "(defn idf \"New.\" [x] ; KEEP-IDF\n  x)"),
];

fn commented(root: &Path) -> CompilerSession {
    std::fs::write(root.join("user.cl"), COMMENTED).unwrap();
    session(root, true)
}

fn set_doc(s: &mut CompilerSession, function: &str) {
    let recorded = edit(s, "set-doc", &format!("{function} New."));
    assert_eq!(
        recorded.output,
        format!("recorded {function}'s docstring"),
        "precondition"
    );
}

/// What `/source function` shows the agent.
fn source(s: &mut CompilerSession, function: &str) -> String {
    edit(s, "source", function).output
}

// spec: repl/spec/17-embedded-agent.md §17.15.2; spec/08-modules.md §8.16.5 —
// row 9: the save after a docstring edit writes the function as the edit left
// it, its comment and its layout included, and `/source` shows the docstring
// recorded.
#[test]
fn the_save_after_a_docstring_edit_keeps_the_functions_text() {
    let mut failures = Vec::new();
    for (function, text) in DOCUMENTED {
        let root = tempfile::tempdir().unwrap();
        let mut s = commented(root.path());
        let recorded = edit(&mut s, "set-doc", &format!("{function} New.")).output;
        if !read(root.path()).contains(text) {
            failures.push(format!("{function}: the edit: {recorded}"));
            continue;
        }
        let shown = source(&mut s, function);
        if !shown.contains("New.") || shown.contains("Old.") {
            failures.push(format!("{function}: /source shows {shown}"));
        }
        s.eval("(defn next [] 3)").unwrap();
        let saved = read(root.path());
        assert!(saved.contains("(defn next [] 3)"), "{function}: {saved}");
        if !saved.contains(text) {
            failures.push(format!("{function}: the next save wrote {saved}"));
        }
        s.shutdown();
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

// Row 9, for a module behind its file by another definition: the edited
// function is written with its text by the save that heals the module.
#[test]
fn a_healing_save_keeps_the_text_of_an_edited_function() {
    let root = tempfile::tempdir().unwrap();
    let mut s = commented(root.path());
    block_saves();
    enter_unsaved(&mut s, "(defn unsaved [] 6)");
    unblock_saves();
    set_doc(&mut s, "f");
    assert!(!read(root.path()).contains("unsaved"), "precondition");
    s.eval("(defn next [] 3)").unwrap();
    let saved = read(root.path());
    assert!(saved.contains("(defn unsaved [] 6)"), "{saved}");
    assert!(saved.contains(DOCUMENTED[0].1), "{saved}");
    s.shutdown();
}

// Row 9, for the function itself typed again with another comment while no
// save could be made: the session's text takes the edit, not the file's.
#[test]
fn an_edit_keeps_a_comment_only_the_session_holds() {
    let root = tempfile::tempdir().unwrap();
    let mut s = commented(root.path());
    block_saves();
    enter_unsaved(&mut s, "(defn f \"Old.\" [] ; KEEP-NEWER\n  1)");
    unblock_saves();
    set_doc(&mut s, "f");
    assert!(
        read(root.path()).contains(DOCUMENTED[0].1),
        "the file's own form takes the edit"
    );
    s.eval("(defn next [] 3)").unwrap();
    let saved = read(root.path());
    assert!(
        saved.contains("(defn f \"New.\" [] ; KEEP-NEWER\n  1)"),
        "{saved}"
    );
    s.shutdown();
}

// Row 9: a refused edit leaves the function's recorded text as it was.
#[test]
fn a_refused_docstring_edit_keeps_the_recorded_text() {
    let root = tempfile::tempdir().unwrap();
    let mut s = commented(root.path());
    let before = source(&mut s, "f");
    assert!(before.contains("Old."), "precondition: {before}");
    block_saves();
    let refused = edit(&mut s, "set-doc", "f New.");
    assert!(refused.output.contains("was not recorded"), "precondition");
    assert_eq!(source(&mut s, "f"), before);
    s.shutdown();
}

// Row 9's controls, each silent before the fix and after it: a definition
// with no edit before it, and one after a preamble edit, keep every comment.
#[test]
fn a_save_with_no_docstring_edit_before_it_keeps_the_functions_text() {
    for preamble in [false, true] {
        let root = tempfile::tempdir().unwrap();
        let mut s = commented(root.path());
        if preamble {
            let recorded = edit(&mut s, "set-preamble", "user Notes.");
            assert_eq!(recorded.output, "recorded user's preamble");
        }
        s.eval("(defn next [] 3)").unwrap();
        let saved = read(root.path());
        for function in COMMENTED.split_inclusive(")\n") {
            assert!(
                saved.contains(function.trim_end()),
                "preamble={preamble}: {saved}"
            );
        }
        assert_eq!(saved.starts_with(";; Notes.\n"), preamble, "{saved}");
        s.shutdown();
    }
}

// spec: repl/spec/17-embedded-agent.md §17.15.4 — every function a save writes
// can be documented, a polymorphic one and a constrained one included, and a
// new session reads the docstring back. A type, its constructor and a macro
// are refused as no functions.
#[test]
fn every_written_function_can_be_documented() {
    const SOURCE: &str = "\
(deftrait Sized (size [self] primitives/Int))
(deftype Color Red)
(defmacro m [x] x)
(defn idf [x] x)
(defn bounded [x] (size x))
(defn int [:primitives/Int x] x)
";
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("user.cl"), SOURCE).unwrap();
    let mut s = session(root.path(), true);
    let mut failures = Vec::new();
    for function in ["idf", "bounded", "int"] {
        let recorded = edit(&mut s, "set-doc", &format!("{function} New notes.")).output;
        if recorded != format!("recorded {function}'s docstring")
            || docstring(&s, function).as_deref() != Some("New notes.")
        {
            failures.push(recorded);
        }
    }
    let before = read(root.path());
    for other in ["Color", "Red", "m", "Sized", "size"] {
        let refused = edit(&mut s, "set-doc", &format!("{other} New notes.")).output;
        if !refused.contains("only function definitions persist a docstring") {
            failures.push(format!("{other}: {refused}"));
        }
    }
    assert_eq!(read(root.path()), before, "a refusal writes nothing");
    s.shutdown();
    let mut reopened = session(root.path(), true);
    for function in ["idf", "bounded", "int"] {
        if docstring(&reopened, function).as_deref() != Some("New notes.") {
            failures.push(format!("{function}: lost by the next session"));
        }
    }
    reopened.shutdown();
    assert!(failures.is_empty(), "{failures:#?}");
}

// Row 5 with no file yet: the text the session would write is what the edit
// is made in, so a function keeps its comment there, and one a macro call
// made is refused.
#[test]
fn an_edit_with_no_file_is_made_in_the_text_a_save_writes() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(root.path(), true);
    block_saves();
    enter_unsaved(&mut s, "(defmacro defk [n] `(defn ~n [] 5))");
    enter_unsaved(&mut s, "(defk made)");
    enter_unsaved(&mut s, "(defn f [] ; KEEP-F\n  1)");
    unblock_saves();
    assert!(!root.path().join("user.cl").exists(), "precondition");

    let refused = edit(&mut s, "set-doc", "made New.");
    assert!(
        refused.output.contains("no form of its own"),
        "{}",
        refused.output
    );
    assert_eq!(docstring(&s, "made"), None);
    assert!(!root.path().join("user.cl").exists(), "nothing is written");

    set_doc(&mut s, "f");
    let saved = read(root.path());
    assert!(
        saved.contains("(defn f \"New.\" [] ; KEEP-F\n  1)"),
        "{saved}"
    );
    assert!(saved.contains("(defk made)"), "{saved}");
    s.shutdown();
}

/// A function's docstring as its declaration holds it, whether it is written
/// with one signature or several.
fn declared_docstring(s: &CompilerSession, function: &str) -> Option<String> {
    let table = s.shared.symbol_tables.get(&user()).unwrap();
    match &table.get(function)?.declaration {
        cranelisp_types::Decl::Overloaded(family) => family.docstring.clone(),
        _ => table.get(function)?.callable()?.docstring.clone(),
    }
}

// spec: repl/spec/17-embedded-agent.md §17.15.2, §17.15.3; repl/spec/15-session-persistence.md
// §15.1 — a function written with several signatures takes a docstring as any
// function does, with one there before and with none: in the file, where every
// other byte stays, in the session, after the next definition's save, and
// after a restart. Each signature still answers.
#[test]
fn a_function_with_several_signatures_is_documented() {
    for old in ["\"Old.\"", ""] {
        let source = format!(
            "(defn f {old} ; Keep.\n  ([:primitives/Int x] x)\n  ([:primitives/Bool x] 9))\n"
        );
        let documented = match old {
            "" => source.replacen("(defn f", "(defn f \"New notes.\"", 1),
            old => source.replacen(old, "\"New notes.\"", 1),
        };
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("user.cl"), &source).unwrap();
        let mut s = session(root.path(), true);
        let recorded = edit(&mut s, "set-doc", "f New notes.");
        assert_eq!(recorded.output, "recorded f's docstring", "{old:?}");
        assert_eq!(read(root.path()), documented, "{old:?}");
        let held = |s: &CompilerSession| declared_docstring(s, "f");
        assert_eq!(held(&s).as_deref(), Some("New notes."), "{old:?}");

        s.eval("(defn next [] 7)").unwrap();
        let saved = read(root.path());
        assert!(
            saved.contains("New notes.") && !saved.contains("Old."),
            "{saved}"
        );
        s.shutdown();
        let mut s = session(root.path(), true);
        assert_eq!(
            held(&s).as_deref(),
            Some("New notes."),
            "{old:?}: restarted"
        );
        for (call, value) in [("(f 4)", 4), ("(f true)", 9)] {
            let mut result = s.eval(call).unwrap().expect("a value");
            assert_eq!(result.value(), value, "{old:?}: {call}");
            result.release_program_result();
        }
        s.shutdown();
    }
}
