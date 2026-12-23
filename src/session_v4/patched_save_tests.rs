//! The session rows of `design/int/s130-src-defects.md` §22.5, step 2: a
//! definition at the prompt is saved into the file's own text, and every byte
//! the turn did not change stays.

use std::os::unix::fs::PermissionsExt;

use super::cached_start_tests::{Cache, answer, close, prompt};
use super::*;

/// The ruling's file (REPL §15.4).
const RULING: &str = ";; My module.\n\n;; Doubles a number. Keep this note.\n(defn twice [x]\n  (primitives/add-i64 x x)) ; trailing note\n\n;; final note\n";
/// `qa`'s file of evidence delta §13.34.
const QA_FILE: &str = ";; My module.\n\n; ABOVE\n(defn a [] 1) ; BESIDE\n\n; BETWEEN\n(defn b []\n  ; INNER\n  2)\n\n; LAST\n";
const B: &str = "(defn b []\n  ; INNER\n  2)";

struct Project {
    root: tempfile::TempDir,
    s: Option<CompilerSession>,
    cache: Cache,
}

impl Project {
    fn new(user: &str, files: &[(&str, &str)]) -> Self {
        Self::with_cache(user, files, Cache::Off)
    }

    fn with_cache(user: &str, files: &[(&str, &str)], cache: Cache) -> Self {
        let root = tempfile::tempdir().unwrap();
        let mut p = Project {
            root,
            s: None,
            cache,
        };
        p.write("user.cl", user);
        for (file, text) in files {
            p.write(file, text);
        }
        p.s = Some(prompt(p.root.path(), cache));
        p
    }

    fn write(&self, name: &str, text: &str) {
        let path = self.root.path().join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    fn read(&self, name: &str) -> String {
        std::fs::read_to_string(self.root.path().join(name)).unwrap()
    }

    fn session(&mut self) -> &mut CompilerSession {
        self.s.as_mut().unwrap()
    }

    /// A turn whose save must not fail.
    fn turn(&mut self, source: &str) -> Result<i64, String> {
        let answer = answer(self.session(), source);
        let error = self.session().take_save_error();
        assert_eq!(error, None, "{source}");
        answer
    }

    /// A turn whose save fails, with the error.
    fn unsaved(&mut self, source: &str) -> String {
        let _ = answer(self.session(), source);
        self.session().take_save_error().expect(source)
    }

    /// `source` entered at the prompt as the read loop admits it.
    fn entered(&mut self, source: &str) {
        match self.session().process_commands(source, &mut Vec::new()) {
            CommandResult::Compile(text) => {
                self.turn(&text).unwrap();
            }
            CommandResult::Final(refusal) => panic!("{source}: {refusal}"),
            _ => {}
        }
    }

    /// `text` saved to `file`, and `module` reloaded from it, as a poll does.
    fn save(&mut self, module: &str, file: &str, text: &str) {
        self.write(file, text);
        let file = self.root.path().join(file);
        self.session()
            .reload_roots(vec![(ModuleFullPath::from(module), file)]);
    }

    /// A turn whose answer and save error do not matter.
    fn any(&mut self, source: &str) {
        let _ = self.session().eval(source);
        let _ = self.session().take_save_error();
    }

    /// The session ends and the next one starts from the files.
    fn restart(&mut self) {
        close(self.s.take().unwrap());
        self.s = Some(prompt(self.root.path(), self.cache));
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        if let Some(mut s) = self.s.take() {
            // A session left locked has a failed module to wait for.
            let _ = s.wait_object_complete();
            s.shutdown();
        }
    }
}

/// `user.cl` holding `original` after `turns`, each saved; then a new session
/// answers `expression` with `value`.
fn saved(original: &str, files: &[(&str, &str)], turns: &[&str], check: (&str, i64)) -> String {
    let mut p = Project::new(original, files);
    for turn in turns {
        p.turn(turn).unwrap();
    }
    let text = p.read("user.cl");
    p.restart();
    assert_eq!(
        p.turn(check.0),
        Ok(check.1),
        "after a restart over {text:?}"
    );
    text
}

// spec: repl/spec/15-session-persistence.md §15.4 — row 11: the ruling's own
// example keeps every byte and adds the definition at the end.
#[test]
fn the_rulings_file_keeps_its_text() {
    let text = saved(RULING, &[], &["(defn three [] 3)"], ("(three)", 3));
    assert_eq!(text, format!("{RULING}\n(defn three [] 3)\n"));
}

// spec: repl/spec/15-session-persistence.md §15.4, §15.6 — row 12: the
// comments above, beside and below a redefined form stay; the one inside it
// is replaced.
#[test]
fn a_redefinition_replaces_only_its_form() {
    let original = "(defn a [] 1)\n; ABOVE\n(defn b []\n  ; INNER\n  2) ; BESIDE\n; BELOW\n";
    let text = saved(original, &[], &["(defn b [] ; NEW\n  3)"], ("(b)", 3));
    assert_eq!(
        text,
        "(defn a [] 1)\n; ABOVE\n(defn b [] ; NEW\n  3) ; BESIDE\n; BELOW\n"
    );
    // Twin: a result that also took the comment above is not this one.
    assert!(text.contains("; ABOVE\n(defn b []"), "{text}");
    let text = saved(QA_FILE, &[], &["(defn b [] ; NEW\n  3)"], ("(b)", 3));
    assert_eq!(text, QA_FILE.replace(B, "(defn b [] ; NEW\n  3)"));
}

// spec: repl/spec/15-session-persistence.md §15.2.1, §15.6 — row 13: the same
// definition typed again replaces the saved form with the text as typed;
// typed again with the same bytes, the file is unchanged.
#[test]
fn the_same_definition_typed_again_is_saved_as_typed() {
    for typed in [
        "(defn b []\n    ; INNER\n    2)",
        "(defn b [] ; OTHER\n  2)",
        "(defn b [] 2)",
    ] {
        let text = saved(QA_FILE, &[], &[typed], ("(b)", 2));
        assert_eq!(text, QA_FILE.replace(B, typed), "{typed}");
    }
    assert_eq!(saved(QA_FILE, &[], &[B], ("(b)", 2)), QA_FILE);
}

// spec: repl/spec/15-session-persistence.md §15.4 rule 1 — row 13, the
// session legs: a definition in a `begin` that answers a value, and one
// before a member that fails, each keep the comment typed inside them.
#[test]
fn a_definition_in_a_begin_keeps_its_typed_text() {
    let typed = "(defn b [] ; WHY\n  3)";
    let text = saved(QA_FILE, &[], &[&format!("(begin {typed} 5)")], ("(b)", 3));
    assert_eq!(text, QA_FILE.replace(B, typed));

    let mut p = Project::new(QA_FILE, &[]);
    let refused = answer(p.session(), &format!("(begin {typed} (nope))"));
    assert!(refused.is_err(), "{refused:?}");
    let _ = p.session().take_save_error();
    if p.turn("(b)") == Ok(3) {
        assert_eq!(p.read("user.cl"), QA_FILE.replace(B, typed));
    } else {
        assert_eq!(p.read("user.cl"), QA_FILE, "nothing was published");
    }
}

// spec: repl/spec/15-session-persistence.md §15.4 — row 14: forms the session
// does not hold stay in the file after a save of something else.
#[test]
fn forms_the_session_does_not_hold_stay() {
    for original in [
        "(import [m [f]])\n(import [m [f]])\n",
        "(mod nested)\n(mod nested)\n",
        "(defmacro nothing [] `(begin))\n(nothing)\n",
    ] {
        let text = saved(
            original,
            &[
                ("m.cl", "(defn f [] 7)\n"),
                ("user/nested.cl", "(defn c [] 5)\n"),
            ],
            &["(defn added [] 9)"],
            ("(added)", 9),
        );
        assert_eq!(text, format!("{original}\n(defn added [] 9)\n"));
    }
}

// spec: repl/spec/15-session-persistence.md §15.4; spec/09-macros.md §9.6.1 —
// row 15: a macro call that takes over a written name is added, and that form
// alone goes; the comments and forms on both sides stay.
#[test]
fn a_macro_call_takes_over_a_written_name() {
    let original = ";; takeover\n\n; ABOVE\n(defn f [] 1) ; BESIDE\n; BELOW\n(defmacro make [] `(defn f [] 2))\n";
    let text = saved(original, &[], &["(make)"], ("(f)", 2));
    assert_eq!(
        text,
        format!("{}\n(make)\n", original.replace("(defn f [] 1)", ""))
    );
}

// spec: repl/spec/15-session-persistence.md §15.6 — row 16: an `impl` and a
// macro call typed again in another spelling are replaced in place, once.
#[test]
fn a_respelled_impl_and_call_are_replaced_in_place() {
    let original = "(deftype Token MkToken)\n(deftrait G (g [self] primitives/Int))\n(impl G Token (defn g [self] 8)) ; KEEP\n(defn z [] 0)\n";
    let typed = "(impl user/G Token (defn g [self] 9))";
    let text = saved(original, &[], &[typed], ("(g MkToken)", 9));
    assert_eq!(
        text,
        original.replace("(impl G Token (defn g [self] 8))", typed)
    );

    let original = "(defmacro mk [n] `(defn v [] ~n))\n(mk 10) ; KEEP\n(defn z [] 0)\n";
    let text = saved(original, &[], &["(user/mk 10)"], ("(v)", 10));
    assert_eq!(text, original.replace("(mk 10)", "(user/mk 10)"));
}

// spec: repl/spec/15-session-persistence.md §15.4 rule 2 — row 17: a function
// redefined to use a later macro moves just after it, with its comment lines
// and its trailing comment; a neighbour's comment does not move.
#[test]
fn a_function_moves_after_the_later_macro_it_uses() {
    let original = "(defn e [] 0)\n; FC\n(defn f [] 1) ; FT\n\n; N\n(defmacro two [] `2)\n";
    let text = saved(original, &[], &["(defn f [] (two))"], ("(f)", 2));
    assert_eq!(
        text,
        "(defn e [] 0)\n\n\n; N\n(defmacro two [] `2)\n; FC\n(defn f [] (two)) ; FT\n"
    );
    // An earlier macro: in place.
    let original = "(defmacro two [] `2)\n; FC\n(defn f [] 1) ; FT\n";
    let text = saved(original, &[], &["(defn f [] (two))"], ("(f)", 2));
    assert_eq!(text, original.replace("(defn f [] 1)", "(defn f [] (two))"));
    // The macro new as well: both at the end, in order.
    let original = "(defn e [] 0)\n(defn f [] 1)\n";
    let text = saved(
        original,
        &[],
        &["(defmacro two [] `2) (defn f [] (two))"],
        ("(f)", 2),
    );
    assert_eq!(
        text,
        "(defn e [] 0)\n\n(defmacro two [] `2)\n\n(defn f [] (two))\n"
    );
}

const M: (&str, &str) = ("m.cl", "(mod child)\n(defn f [] 7)\n");
const N: (&str, &str) = ("n.cl", "(defn g [] 8)\n");
const M_CHILD: (&str, &str) = ("m/child.cl", "(defn x [] 1)\n");
const A: (&str, &str) = ("a.cl", "(mod child)\n(mod b)\n");
const A_CHILD: (&str, &str) = ("a/child.cl", "(defn x [] 2)\n");
const A_B: (&str, &str) = ("a/b.cl", "(defn y [] 3)\n");
const X: (&str, &str) = ("x.cl", "(mod b)\n");
const X_B: (&str, &str) = ("x/b.cl", "(defn y [] 4)\n");

// spec: repl/spec/15-session-persistence.md §15.4 rule 4 — row 18: a
// structural form typed at the prompt goes with its section among the forms
// that open the file, by each line of the placement table.
#[test]
fn a_structural_form_goes_with_its_section() {
    let files = [M, N, M_CHILD];
    // After the last of its kind among the opening forms.
    let text = saved(
        "(import [m [f]])\n\n(defn d [] 1)\n",
        &files,
        &["(import [n [g]])"],
        ("(g)", 8),
    );
    assert_eq!(
        text,
        "(import [m [f]])\n(import [n [g]])\n\n(defn d [] 1)\n"
    );
    // After the last form of an earlier section.
    let text = saved(
        "(mod nested)\n\n(defn d [] 1)\n",
        &[M, N, M_CHILD, ("user/nested.cl", "(defn c [] 5)\n")],
        &["(import [m [f]])"],
        ("(f)", 7),
    );
    assert_eq!(text, "(mod nested)\n(import [m [f]])\n\n(defn d [] 1)\n");
    // Before the first form, and before the comment lines above it.
    let text = saved(
        ";; P\n\n; C\n(defn d [] 1)\n",
        &files,
        &["(import [m [f]])"],
        ("(f)", 7),
    );
    assert_eq!(text, ";; P\n\n(import [m [f]])\n\n; C\n(defn d [] 1)\n");
    // The preamble stays above a form added below it (row 21).
    let text = saved(
        ";; P\n(defn d [] 1)\n",
        &files,
        &["(import [m [f]])"],
        ("(f)", 7),
    );
    assert_eq!(text, ";; P\n(import [m [f]])\n\n(defn d [] 1)\n");
    // An import of two modules stays whole when one is imported again.
    let original = "(import [m [f] n [g]])\n\n(defn d [] 1)\n";
    let text = saved(original, &files, &["(import [m [f]])"], ("(f)", 7));
    assert_eq!(text, original);
}

// spec: repl/spec/15-session-persistence.md §15.4 rule 4; spec/08-modules.md
// §8.11.2.1 — row 18 (a) to (c): with imports below a definition, a form goes
// to the top unless that place would change what an alias refers to.
#[test]
fn a_structural_form_below_definitions_keeps_every_alias() {
    let files = [M, N, M_CHILD, A, A_CHILD, A_B, X, X_B];
    // (a) A plain import, and one with an unrelated alias: the top.
    let original = "(defn d [] 1)\n(import [(m a) []])\n";
    let text = saved(original, &files, &["(import [n [g]])"], ("(g)", 8));
    assert_eq!(text, format!("(import [n [g]])\n\n{original}"));
    let text = saved(original, &files, &["(import [(n q) []])"], ("(q/g)", 8));
    assert_eq!(text, format!("(import [(n q) []])\n\n{original}"));
    // (b) A path the older alias leads: after it.
    let text = saved(
        original,
        &files,
        &["(import [(a.child c) []])"],
        ("(c/x)", 1),
    );
    assert_eq!(text, format!("{original}(import [(a.child c) []])\n"));
    // An alias that would capture the older form's path: after it.
    let original = "(defn d [] 1)\n(import [(a.b c) []])\n";
    let text = saved(original, &files, &["(import [(x a) []])"], ("(c/y)", 3));
    assert_eq!(text, format!("{original}(import [(x a) []])\n"));
    // (c) Two mounts: the same.
    let original = "(defn d [] 1)\n(export [(m a) []])\n";
    let text = saved(
        original,
        &files,
        &["(export [(a.child c) []])"],
        ("(user.c/x)", 1),
    );
    assert_eq!(text, format!("{original}(export [(a.child c) []])\n"));
    // A mount over an import below: the top.
    let original = "(defn d [] 1)\n(import [(m a) []])\n";
    let text = saved(
        original,
        &files,
        &["(export [(a.child c) []])"],
        ("(user.c/x)", 1),
    );
    assert_eq!(text, format!("(export [(a.child c) []])\n\n{original}"));
}

// spec: repl/spec/15-session-persistence.md §15.4 — row 19: a form added
// after one that another form follows on its line goes directly after it.
#[test]
fn a_form_added_beside_another_form_on_its_line() {
    let text = saved(
        "(import [m [f]]) (defn d []\n  1)\n",
        &[M, N, M_CHILD],
        &["(import [n [g]])"],
        ("(d)", 1),
    );
    assert_eq!(
        text,
        "(import [m [f]])\n(import [n [g]]) (defn d []\n  1)\n"
    );
}

// spec: repl/spec/15-session-persistence.md §15.4 — row 20: layout the save
// must not normalise.
#[test]
fn layout_is_kept_around_an_edit() {
    for (original, expected) in [
        (
            ";; HEAD\n\n(defn old [] 1)",
            ";; HEAD\n\n(defn old [] 1)\n\n(defn added [] 9)\n",
        ),
        (
            "(defn old [] 1)\n; LAST",
            "(defn old [] 1)\n; LAST\n\n(defn added [] 9)\n",
        ),
        (
            ";; HEAD  \n\n(defn old [] 1)  \n; LAST   \n",
            ";; HEAD  \n\n(defn old [] 1)  \n; LAST   \n\n(defn added [] 9)\n",
        ),
        (
            ";; HEAD\n\n\t(defn old []\n\t1)\n\t; LAST\n",
            ";; HEAD\n\n\t(defn old []\n\t1)\n\t; LAST\n\n(defn added [] 9)\n",
        ),
        (
            ";; HEAD\r\n\r\n(defn old [] 1)\r\n; LAST\r\n",
            ";; HEAD\r\n\r\n(defn old [] 1)\r\n; LAST\r\n\r\n(defn added [] 9)\r\n",
        ),
        (
            ";; café\n\n(defn text [] \"é雪\")\n; 保持\n(defn old [] 1)\n",
            ";; café\n\n(defn text [] \"é雪\")\n; 保持\n(defn old [] 1)\n\n(defn added [] 9)\n",
        ),
        ("", "(defn added [] 9)\n"),
        ("; ONE\n", "; ONE\n\n(defn added [] 9)\n"),
    ] {
        let text = saved(original, &[], &["(defn added [] 9)"], ("(added)", 9));
        assert_eq!(text, expected, "{original:?}");
    }
    // Non-ASCII text before a form that is replaced.
    let original = ";; café\n\n(defn text [] \"é雪\")\n; 保持\n(defn old [] 1) ; ✓\n";
    let text = saved(original, &[], &["(defn old [] 2)"], ("(old)", 2));
    assert_eq!(text, original.replace("(defn old [] 1)", "(defn old [] 2)"));
}

// spec: repl/spec/15-session-persistence.md §15.4; spec/08-modules.md §8.16 —
// row 21: a removal from the first line that leaves a comment there is not
// read as the preamble.
#[test]
fn a_comment_left_on_the_first_line_is_not_a_preamble() {
    let original = "(defn f [] 1) ; NEXT\n(defmacro make [] `(defn f [] 2))\n";
    let text = saved(original, &[], &["(make)"], ("(f)", 2));
    assert_eq!(
        text,
        "\n ; NEXT\n(defmacro make [] `(defn f [] 2))\n\n(make)\n"
    );
    let original = "(defn f [] 1)\n; N\n(defmacro two [] `2)\n";
    let text = saved(original, &[], &["(defn f [] (two))"], ("(f)", 2));
    assert_eq!(text, "\n; N\n(defmacro two [] `2)\n(defn f [] (two))\n");
}

// spec: repl/spec/15-session-persistence.md §15.4 — row 22: an old file's
// `begin` stays: a new definition leaves it whole, a member redefined is
// replaced inside it, and a member taken over by a call goes from it.
#[test]
fn a_begin_in_the_file_stays() {
    let original = "(begin ; IN\n  (defn a [] 1)\n  ; BETWEEN\n  (begin (defn b [] 2) ; X\n    (defn c [] 3)))\n";
    let text = saved(original, &[], &["(defn added [] 9)"], ("(c)", 3));
    assert_eq!(text, format!("{original}\n(defn added [] 9)\n"));
    let text = saved(original, &[], &["(defn b [] 20)"], ("(b)", 20));
    assert_eq!(text, original.replace("(defn b [] 2)", "(defn b [] 20)"));
    let original =
        "(defmacro make [] `(defn a [] 9))\n(begin (defn a [] 1)\n  ; KEEP\n  (defn b [] 2))\n";
    let text = saved(original, &[], &["(make)"], ("(a)", 9));
    assert_eq!(
        text,
        format!("{}\n(make)\n", original.replace("(defn a [] 1)", ""))
    );
}

/// `dir` made read-only, then writable again by the guard.
struct ReadOnly(std::path::PathBuf);

impl ReadOnly {
    fn new(dir: &std::path::Path) -> Self {
        std::fs::set_permissions(dir, std::fs::Permissions::from_mode(0o555)).unwrap();
        ReadOnly(dir.to_path_buf())
    }
}

impl Drop for ReadOnly {
    fn drop(&mut self) {
        let _ = std::fs::set_permissions(&self.0, std::fs::Permissions::from_mode(0o755));
    }
}

// spec: repl/spec/15-session-persistence.md §15.1 — row 24: after a failed
// save, the next definition writes both, and a call respelled while saves
// fail stands once.
#[test]
fn a_failed_save_is_written_with_the_next() {
    let mut p = Project::new(QA_FILE, &[]);
    {
        let _guard = ReadOnly::new(p.root.path());
        let error = p.unsaved("(defn unsaved [] 7)");
        assert!(error.contains("failed to save"), "{error}");
    }
    assert_eq!(p.read("user.cl"), QA_FILE, "the failed save wrote nothing");
    p.turn("(defn next [] 8)").unwrap();
    assert_eq!(
        p.read("user.cl"),
        format!("{QA_FILE}\n(defn unsaved [] 7)\n\n(defn next [] 8)\n")
    );

    let original = "(defmacro mk [n] `(defn v [] ~n))\n(mk 1) ; KEEP\n";
    let mut p = Project::new(original, &[]);
    {
        let _guard = ReadOnly::new(p.root.path());
        p.unsaved("(user/mk 1)");
    }
    p.turn("(defn z [] 0)").unwrap();
    assert_eq!(
        p.read("user.cl"),
        format!(
            "{}\n(defn z [] 0)\n",
            original.replace("(mk 1)", "(user/mk 1)")
        )
    );
    p.restart();
    assert_eq!(p.turn("(v)"), Ok(1));
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.4 —
// row 25, as restated against §35: a file read with an inline `mod` body is
// cut, and a definition is saved into the cut text.
#[test]
fn a_file_cut_of_its_inline_body_takes_a_definition() {
    let original = "(mod nested (defn child [] 5))\n; KEEP\n(defn old [] 1)\n";
    let text = saved(
        original,
        &[],
        &["(defn added [] 9)"],
        ("(user.nested/child)", 5),
    );
    assert_eq!(
        text,
        "(mod nested)\n; KEEP\n(defn old [] 1)\n\n(defn added [] 9)\n"
    );
}

// spec: repl/spec/15-session-persistence.md §15.4 — row 26: a module compiled
// fresh and one restored from the cache, each entered with `/mod`, give the
// same file after the same turns.
#[test]
fn a_restored_module_saves_as_a_fresh_one() {
    let mut texts = Vec::new();
    for restored in [false, true] {
        let mut p = Project::with_cache("(import [m [a]])\n", &[("m.cl", QA_FILE)], Cache::On);
        if restored {
            p.restart();
        }
        p.entered("/mod m");
        p.turn("(defn added [] 9)").unwrap();
        p.turn("(defn b [] ; NEW\n  3)").unwrap();
        texts.push(p.read("m.cl"));
    }
    assert_eq!(texts[0], texts[1]);
    assert_eq!(
        texts[0],
        format!(
            "{}\n(defn added [] 9)\n",
            QA_FILE.replace(B, "(defn b [] ; NEW\n  3)")
        )
    );
}

// spec: repl/spec/15-session-persistence.md §15.1 — row 27: no file yet, the
// whole text; a file that exists and cannot be read is written over from the
// held text, with the definition (§32, row 4).
#[test]
fn no_file_gives_the_whole_text_and_an_unreadable_one_is_written_over() {
    let root = tempfile::tempdir().unwrap();
    let mut s = prompt(root.path(), Cache::Off);
    answer(&mut s, "(defn a [] 1)").unwrap();
    assert_eq!(s.take_save_error(), None);
    close(s);
    assert_eq!(
        std::fs::read_to_string(root.path().join("user.cl")).unwrap(),
        "(defn a [] 1)\n"
    );

    let mut p = Project::new(QA_FILE, &[]);
    let file = p.root.path().join("user.cl");
    std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0o000)).unwrap();
    p.turn("(defn added [] 9)").unwrap();
    assert_eq!(p.read("user.cl"), format!("{QA_FILE}\n(defn added [] 9)\n"));
}

// spec: repl/spec/15-session-persistence.md §15.4; design/int/int.md §7.6.5 —
// row 28: a save with nothing to change does not write the file, and the
// module agrees with it.
#[test]
fn a_save_with_nothing_to_change_does_not_write() {
    let mut p = Project::with_cache(QA_FILE, &[], Cache::On);
    let file = p.root.path().join("user.cl");
    let before = std::fs::metadata(&file).unwrap().modified().unwrap();
    std::thread::sleep(std::time::Duration::from_millis(20));
    p.turn(B).unwrap();
    assert_eq!(
        std::fs::metadata(&file).unwrap().modified().unwrap(),
        before
    );
    assert_eq!(p.read("user.cl"), QA_FILE);
    let agreement = p
        .session()
        .shared
        .cache
        .agreement(&ModuleFullPath::from("user"));
    assert_eq!(agreement, crate::session_setup::FileAgreement::Agrees);
}

/// A prompt over `root` with `workers` priority workers, as `prompt` starts one.
fn prompt_with(root: &std::path::Path, workers: usize) -> CompilerSession {
    let mut s =
        super::cached_start_tests::session_with_workers(root, RunMode::Repl, Cache::On, workers);
    s.register_module("user").unwrap();
    s.wait_inmem_complete().unwrap();
    s.mark_entry_eval_owned();
    s
}

// spec: spec/09-macros.md §9.6.1; repl/spec/15-session-persistence.md §15.4 —
// review e0fbc29c: a call in the file whose macro now also defines a written
// name takes that name over. The written form goes, every byte around it
// stays, the call stands once in either spelling, and the file restarts, with
// one worker and with four.
#[test]
fn a_call_in_the_file_that_takes_over_a_written_name() {
    let original = "(defn f [] 1) ; KEEP-F\n(defmacro mk [] `(defn g [] 2))\n(mk) ; KEEP-CALL\n";
    let new_mk = "(defmacro mk [] `(begin (defn f [] 3) (defn g [] 4)))";
    for workers in [1, 4] {
        for call in ["(mk)", "(user/mk)"] {
            let root = tempfile::tempdir().unwrap();
            std::fs::write(root.path().join("user.cl"), original).unwrap();
            let mut s = prompt_with(root.path(), workers);
            answer(&mut s, &format!("(begin {new_mk} {call})")).unwrap();
            assert_eq!(s.take_save_error(), None, "{call} {workers}");
            assert_eq!(answer(&mut s, "(f)"), Ok(3));
            close(s);
            let saved = std::fs::read_to_string(root.path().join("user.cl")).unwrap();
            assert_eq!(
                saved,
                format!("\n ; KEEP-F\n{new_mk}\n{call} ; KEEP-CALL\n"),
                "{call} {workers}"
            );
            for _ in 0..2 {
                let mut s = prompt_with(root.path(), workers);
                assert_eq!(answer(&mut s, "(f)"), Ok(3), "{call} {workers}");
                assert_eq!(answer(&mut s, "(g)"), Ok(4), "{call} {workers}");
                close(s);
            }
        }
    }
}

// spec: repl/spec/15-session-persistence.md §15.4 — design §22.4 *As built*
// item 1: a definition typed again unchanged names nothing as replaced, so a
// duplicate of its live form that would leave the file is refused.
#[test]
fn an_unchanged_definition_lets_no_duplicate_of_it_leave() {
    let mut p = Project::new("(defn a [] 1)\n(defn b [] 2)\n", &[]);
    // The save fails, so the records keep what the turn replaced.
    {
        let _guard = ReadOnly::new(p.root.path());
        p.unsaved("(defn a [] 1) (defn c [] 3)");
    }
    let user = ModuleFullPath::from("user");
    let s = p.session();
    let table = s.shared.symbol_tables.get(&user).unwrap().clone();
    let refusal = crate::save::check_saved(
        &table,
        s.shared.introspection.as_ref(),
        &user,
        "(defn a [] 1)\n(defn a [] 1)\n(defn b [] 2)\n(defn c [] 3)\n",
        "(defn a [] 1)\n(defn b [] 2)\n(defn c [] 3)\n",
    );
    assert!(
        refusal
            .as_ref()
            .is_err_and(|r| r.contains("nothing recorded")),
        "{refusal:?}"
    );
}

/// The file `original` at one and four workers: each turn of `turns` is
/// answered (or refused, when it begins with `!`), then the file must be
/// `expected`, and both restarts must answer each of `values`.
fn takeover(original: &str, turns: &[&str], expected: &str, values: &[(&str, i64)]) {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("user.cl"), original).unwrap();
        let mut s = prompt_with(root.path(), workers);
        for turn in turns {
            match turn.strip_prefix('!') {
                Some(refused) => assert!(s.eval(refused).is_err(), "{refused} {workers}"),
                None => {
                    s.eval(turn)
                        .unwrap_or_else(|e| panic!("{turn} {workers}: {e:?}"));
                }
            }
            assert_eq!(s.take_save_error(), None, "{turn} {workers}");
        }
        close(s);
        let saved = std::fs::read_to_string(root.path().join("user.cl")).unwrap();
        assert_eq!(saved, expected, "{workers}");
        for _ in 0..2 {
            let mut s = prompt_with(root.path(), workers);
            for (expr, value) in values {
                assert_eq!(answer(&mut s, expr), Ok(*value), "{expr} {workers}");
            }
            close(s);
        }
    }
}

// spec: spec/09-macros.md §9.12.1; repl/spec/15-session-persistence.md §15.4 —
// design §22.4 *Takeovers that involve macros*, row 29 (SG1): a written macro
// a call takes over stays where it stands before the call, so the forms
// between keep using it; standing after the call, it goes.
#[test]
fn a_call_takes_over_a_written_macro() {
    let entered = "(begin (defmacro mk [] '(begin (defmacro k [] '3) (defn g [] 4))) (mk))";
    let new_mk = "(defmacro mk [] '(begin (defmacro k [] '3) (defn g [] 4)))";
    let before = "(defmacro k [] '1)\n(defn first [] (k))\n";
    takeover(
        &format!("{before}(defmacro mk [] '(defn g [] 2))\n(mk)\n"),
        &[entered],
        &format!("{before}{new_mk}\n(mk)\n"),
        &[("(first)", 1), ("(g)", 4), ("(k)", 3)],
    );
    takeover(
        &format!("(defmacro mk [] '(defn g [] 2))\n(mk)\n{before}"),
        &[entered],
        &format!("{new_mk}\n(mk)\n\n(defn first [] (k))\n"),
        &[("(first)", 3), ("(g)", 4), ("(k)", 3)],
    );
}

// spec: spec/09-macros.md §9.12.1; repl/spec/15-session-persistence.md §15.4 —
// row 30 (SG2): a file that redefines a macro in source order saves.
#[test]
fn a_macro_redefined_in_source_order_saves() {
    let original =
        "(defmacro k [] '1)\n(defn first [] (k))\n(defmacro k [] '2)\n(defn second [] (k))\n";
    takeover(
        original,
        &["(defn fresh [] 7)"],
        &format!("{original}\n(defn fresh [] 7)\n"),
        &[("(first)", 1), ("(second)", 2), ("(fresh)", 7)],
    );
}

// spec: spec/09-macros.md §9.6.1 — row 31 (GM1): a re-entry refused by §9.6.1
// leaves the backing file unchanged, and a later save writes the file's
// macro, so a restart keeps every name the file's call defines.
#[test]
fn a_refused_reentry_writes_nothing() {
    let original = "(defmacro mk [] `(begin (defn f [] 3) (defn g [] 4)))\n(mk)\n";
    takeover(
        original,
        &["!(begin (defmacro mk [] `(defn g [] 2)) (mk))"],
        original,
        &[],
    );
    takeover(
        original,
        &[
            "!(begin (defmacro mk [] `(defn g [] 2)) (mk))",
            "(defn fresh [] 7)",
        ],
        &format!("{original}\n(defn fresh [] 7)\n"),
        &[("(f)", 3), ("(g)", 4), ("(fresh)", 7)],
    );
}

/// `design/int/s130-src-defects.md` §32's error words for `unsaved`.
fn owed_error(p: &Project, file: &str, reason: &str, unsaved: &str, pronoun: &str) -> String {
    format!(
        "failed to save {}: {reason}; {unsaved}; until saved, a reload from an existing backing \
         file or a restart loses {pronoun}.",
        p.root.path().join(file).display()
    )
}

const DENIED: &str = "Permission denied (os error 13)";

// spec: repl/spec/15-session-persistence.md §15.1 — §32 row 1: while the
// directory cannot be written, every turn tries the write and its error
// counts everything owed; once it can, an expression writes both.
#[test]
fn every_turn_tries_what_is_owed() {
    let original = ";; kept\n(defn old [] 1)\n";
    let mut p = Project::new(original, &[]);
    {
        let _guard = ReadOnly::new(p.root.path());
        for (turn, unsaved, pronoun) in [
            ("(defn k [] 7)", "the definition is not saved", "it"),
            ("(defn j [] 8)", "the definitions are not saved", "them"),
            ("1", "the definitions are not saved", "them"),
        ] {
            let error = p.unsaved(turn);
            assert_eq!(
                error,
                owed_error(&p, "user.cl", DENIED, unsaved, pronoun),
                "{turn}"
            );
        }
    }
    p.turn("2").unwrap();
    assert_eq!(
        p.read("user.cl"),
        format!("{original}\n(defn k [] 7)\n\n(defn j [] 8)\n")
    );
    p.turn("3").unwrap();
}

// spec: repl/spec/14-file-watching.md §14.9 — §32 row 3: a deleted file comes
// back after the next turn, byte for byte, and with a definition added first
// it has it, its comments kept. Row 10's control: with every file in place a
// turn writes none.
#[test]
fn a_deleted_file_comes_back_after_any_turn() {
    let original = ";; kept\n(defn old [] 1) ; beside\n";
    let other = ";; other\n(defn h [] 2)\n";
    let mut p = Project::new(&format!("(import [m [h]])\n{original}"), &[("m.cl", other)]);
    let user = p.read("user.cl");
    let modified = |p: &Project, f: &str| {
        std::fs::metadata(p.root.path().join(f))
            .unwrap()
            .modified()
            .unwrap()
    };
    let before = (modified(&p, "user.cl"), modified(&p, "m.cl"));
    p.turn("1").unwrap();
    assert_eq!(before, (modified(&p, "user.cl"), modified(&p, "m.cl")));
    for file in ["user.cl", "m.cl"] {
        std::fs::remove_file(p.root.path().join(file)).unwrap();
    }
    p.turn("1").unwrap();
    assert_eq!(
        (p.read("user.cl"), p.read("m.cl")),
        (user.clone(), other.to_string())
    );
    p.turn("(defn k [] 7)").unwrap();
    std::fs::remove_file(p.root.path().join("user.cl")).unwrap();
    p.turn("1").unwrap();
    assert_eq!(p.read("user.cl"), format!("{user}\n(defn k [] 7)\n"));
}

// spec: repl/spec/14-file-watching.md §14.9 — §32 row 4: a file that cannot be
// opened is no change and no lock, and is replaced after the next turn; one
// that is not text is the user's save, and its bytes stay.
#[test]
fn an_unopenable_file_is_replaced_and_one_not_text_stays() {
    let original = ";; kept\n(defn old [] 1)\n";
    let mut p = Project::new(original, &[]);
    let path = p.root.path().join("user.cl");
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0)).unwrap();
    p.turn("1").unwrap();
    assert_eq!(p.read("user.cl"), original);
    std::fs::write(&path, b"\xff\xfe(defn").unwrap();
    p.session()
        .reload_roots(vec![(ModuleFullPath::from("user"), path.clone())]);
    for _ in 0..3 {
        p.any("1");
    }
    assert_eq!(std::fs::read(&path).unwrap(), b"\xff\xfe(defn");
}

// spec: repl/spec/14-file-watching.md §14.9 — §32 row 6: a file saved by the
// user while something is owed is the user's: its bytes win, and once it is
// loaded nothing is owed.
#[test]
fn an_unseen_save_wins_over_what_is_owed() {
    let mut p = Project::new("(defn old [] 1)\n", &[]);
    {
        let _guard = ReadOnly::new(p.root.path());
        p.unsaved("(defn k [] 7)");
    }
    p.write("user.cl", ";; mine\n(defn old [] 2)\n");
    p.any("1");
    assert_eq!(p.read("user.cl"), ";; mine\n(defn old [] 2)\n");
    p.save("user", "user.cl", ";; mine\n(defn old [] 2)\n");
    p.turn("2").unwrap();
    assert_eq!(p.read("user.cl"), ";; mine\n(defn old [] 2)\n");
}

// spec: repl/spec/14-file-watching.md §14.9 — §32 row 7: a module the program
// no longer uses is not written back when its file is deleted.
#[test]
fn a_file_no_longer_used_stays_deleted() {
    let mut p = Project::new(
        "(import [m [h]])\n(defn k [] (h))\n",
        &[("m.cl", "(defn h [] 2)\n")],
    );
    let m = p.root.path().join("m.cl");
    // Still imported: deleted, it comes back.
    std::fs::remove_file(&m).unwrap();
    p.turn("1").unwrap();
    assert_eq!(p.read("m.cl"), "(defn h [] 2)\n");
    p.save("user", "user.cl", "(defn k [] 3)\n");
    std::fs::remove_file(&m).unwrap();
    p.turn("1").unwrap();
    assert!(!m.exists());
}

// spec: repl/spec/14-file-watching.md §14.9; design §32 *A typed child's
// declaration* — row 11: a child typed while `user` waits on a broken `m.cl`
// is declared in `user.cl`, and a deleted `user.cl` comes back with it and
// its comments. With `user` failed on its own save, a file that parses gains
// the declaration and nothing else; one that does not refuses the form (§35
// row 6i). Either file deleted gives the last text that compiled, with what is
// owed.
#[test]
fn a_typed_childs_declaration_is_held() {
    let user = "(import [m [h]])\n;; kept\n(defn k [] (h))\n";
    let typed = "(mod jj (defn c [] 1))";
    let ill_typed = "(import [m [h]])\n;; broken\n(defn k [] (nope))\n";
    let unclosed = "(import [m [h]])\n;; broken\n(defn k [] (\n";
    for own in [None, Some(ill_typed), Some(unclosed)] {
        let mut p = Project::new(user, &[("m.cl", "(defn h [] 2)\n")]);
        match own {
            Some(broken) => p.save("user", "user.cl", broken),
            None => p.save("m", "m.cl", "(defn h [] (\n"),
        }
        assert!(p.session().is_locked());
        p.any(typed);
        let taken = own != Some(unclosed);
        let saved = p.read("user.cl");
        assert_eq!(saved.contains("(mod jj)"), taken, "{own:?}: {saved}");
        if let Some(broken) = own {
            assert_eq!(saved.replace("(mod jj)\n\n", ""), broken);
        }
        std::fs::remove_file(p.root.path().join("user.cl")).unwrap();
        p.any("1");
        let back = p.read("user.cl");
        assert!(back.contains(";; kept"), "{own:?}: {back}");
        assert_eq!(back.contains("(mod jj)"), taken, "{own:?}: {back}");
    }

    // The parent's write fails: the error counts the declaration, and once
    // it can be written the next turn writes it.
    let mut p = Project::new(user, &[("m.cl", "(defn h [] 2)\n")]);
    std::fs::create_dir(p.root.path().join("user")).unwrap();
    p.save("m", "m.cl", "(defn h [] (\n");
    {
        let _guard = ReadOnly::new(p.root.path());
        let _ = p.session().eval(typed);
        let error = p.session().take_save_error().unwrap_or_default();
        assert!(error.contains("the declaration is not saved"), "{error}");
    }
    p.any("1");
    assert!(p.read("user.cl").contains("(mod jj)"));
}

/// A prompt over `root` started as `main.rs` starts one, with `lib` as its
/// library directories: a failed start is recovered and locks the session.
fn recovered(
    root: &std::path::Path,
    workers: usize,
    lib: Vec<std::path::PathBuf>,
) -> CompilerSession {
    let mut s =
        super::cached_start_tests::session_with_workers(root, RunMode::Repl, Cache::Off, workers);
    s.set_lib_dirs(lib);
    let started = s.register_module("user");
    let started = started.and_then(|()| s.wait_inmem_complete().map_err(Into::into));
    if let Err(error) = started {
        s.recover_startup_failure("user", &error);
    }
    s.mark_entry_eval_owned();
    s
}

/// `text` saved to `file` of `root`, and `module` reloaded from it, as a poll
/// does; the notices.
fn saved_text(
    s: &mut CompilerSession,
    root: &std::path::Path,
    module: &str,
    file: &str,
    text: &str,
) -> Vec<String> {
    std::fs::write(root.join(file), text).unwrap();
    s.reload_roots(vec![(ModuleFullPath::from(module), root.join(file))])
}

// spec: repl/spec/14-file-watching.md §14.9 — review d4260a87 R1: an entry
// that never compiled and cannot be opened is not written over, though a
// typed child's declaration is owed to it.
#[test]
fn an_unopenable_entry_that_never_compiled_is_not_written_over() {
    let root = tempfile::tempdir().unwrap();
    let user = root.path().join("user.cl");
    std::fs::write(&user, "; private\n(defn a [] 1)\n").unwrap();
    std::fs::set_permissions(&user, std::fs::Permissions::from_mode(0o000)).unwrap();
    let mut s = recovered(root.path(), 1, Vec::new());
    let _ = s.eval("(mod jj (defn c [] 4))");
    let _ = s.take_save_error();
    s.settle_turn_files();
    let _ = s.take_save_error();
    std::fs::set_permissions(&user, std::fs::Permissions::from_mode(0o600)).unwrap();
    assert_eq!(
        std::fs::read_to_string(&user).unwrap(),
        "; private\n(defn a [] 1)\n"
    );
    s.shutdown();
}

// spec: repl/spec/15-session-persistence.md §15.1 — review d4260a87 R2: each
// module whose write fails is reported, not only the last.
#[test]
fn every_failed_save_is_reported() {
    let mut p = Project::new("(import [m [g]])\n", &[("m.cl", "(defn g [] 1)\n")]);
    let _guard = ReadOnly::new(p.root.path());
    let _ = p.unsaved("(defn k [] 7)");
    let _ = p.session().process_commands("/mod m", &mut Vec::new());
    let _ = p.session().take_save_error();
    for turn in ["(defn j [] 8)", "1"] {
        let error = p.unsaved(turn);
        assert!(
            error.contains(&format!("{}:", p.root.path().join("user.cl").display()))
                && error.contains(&format!("{}:", p.root.path().join("m.cl").display())),
            "{turn}: {error}"
        );
    }
}

// spec: repl/spec/14-file-watching.md §14.9 — review d4260a87 R3: a library
// directory inside the project keeps the library's exemption: its deleted
// file is not written back.
#[test]
fn a_library_file_inside_the_project_stays_deleted() {
    let root = tempfile::tempdir().unwrap();
    std::fs::create_dir(root.path().join("lib")).unwrap();
    std::fs::write(root.path().join("user.cl"), "(import [m [g]])\n").unwrap();
    std::fs::write(root.path().join("lib/m.cl"), "(defn g [] 1)\n").unwrap();
    let mut s = recovered(root.path(), 1, vec![root.path().join("lib")]);
    std::fs::remove_file(root.path().join("lib/m.cl")).unwrap();
    assert_eq!(answer(&mut s, "1"), Ok(1));
    assert_eq!(s.take_save_error(), None);
    assert!(!root.path().join("lib/m.cl").exists());
    s.shutdown();
}

// spec: repl/spec/15-session-persistence.md §15.1 — qa §13.166 (A): a
// definition owed while its module comes to wait on a broken one is kept,
// and written once the file can be.
#[test]
fn a_waiting_modules_owed_definition_is_kept() {
    let mut p = Project::new(
        "(import [m [h]])\n(defn old [] (h))\n",
        &[("m.cl", "(defn h [] 1)\n")],
    );
    {
        let _guard = ReadOnly::new(p.root.path());
        let _ = p.unsaved("(defn k [] 7)");
        p.save("m", "m.cl", "(defn h [] (missing))\n");
        p.any("818181");
    }
    p.any("919191");
    assert!(
        p.read("user.cl").contains("(defn k [] 7)"),
        "{}",
        p.read("user.cl")
    );
    p.save("m", "m.cl", "(defn h [] 1)\n");
    let _ = p.session().poll_watcher();
    assert_eq!(answer(p.session(), "(k)"), Ok(7));
}

// spec: repl/spec/15-session-persistence.md §15.1 — qa §13.166 (A), row 9:
// one failed write is told once in a turn, though a poll follows the step.
#[test]
fn a_failed_write_is_told_once_a_turn() {
    let mut p = Project::new(
        "(import [m [h]])\n(defn old [] (h))\n",
        &[("m.cl", "(defn h [] 1)\n")],
    );
    p.session().init_watcher();
    assert!(p.session().watcher.is_some());
    let _guard = ReadOnly::new(p.root.path());
    let _ = p.unsaved("(defn k [] 7)");
    p.session().settle_turn_files();
    let _ = p.session().poll_watcher();
    // Turns that do not reach eval, each followed by its poll, the first of
    // which finds a save: each turn's try is told once.
    std::fs::write(p.root.path().join("m.cl"), "(defn h [] 2)\n").unwrap();
    for _ in 0..200 {
        p.session().settle_turn_files();
        assert!(p.session().take_save_error().is_some());
        let notices = p.session().poll_watcher();
        assert_eq!(p.session().take_save_error(), None);
        if !notices.is_empty() {
            return;
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    panic!("the save was never reloaded");
}

// spec: repl/spec/14-file-watching.md §14.9 — qa §13.166 (B), row 8: an entry
// waiting since the start whose file is deleted opens empty with one notice
// once its dependency is mended; also with the dependency saved broken once
// more first; with one worker and with four.
#[test]
fn a_waiting_entry_whose_file_is_gone_opens_empty() {
    for workers in [1, 4] {
        for again in [false, true] {
            let root = tempfile::tempdir().unwrap();
            let r = root.path();
            std::fs::write(r.join("user.cl"), "(import [m [h]])\n(defn k [] (h))\n").unwrap();
            std::fs::write(r.join("m.cl"), "(defn h []").unwrap();
            let mut s = recovered(r, workers, Vec::new());
            assert!(s.is_locked());
            let mut notices = Vec::new();
            if again {
                notices.extend(saved_text(&mut s, r, "m", "m.cl", "(defn h [] 1 "));
            }
            std::fs::remove_file(r.join("user.cl")).unwrap();
            s.settle_turn_files();
            let _ = s.take_save_error();
            notices.extend(saved_text(&mut s, r, "m", "m.cl", "(defn h [] 1)\n"));
            let leg = format!("workers={workers} again={again}: {notices:?}");
            assert!(!s.is_locked(), "{leg}");
            let told = notices
                .iter()
                .filter(|n| n.contains("user.cl is missing and never compiled; nothing was kept"))
                .count();
            assert_eq!(told, 1, "{leg}");
            assert!(answer(&mut s, "(k)").is_err(), "{leg}");
            assert_eq!(answer(&mut s, "1"), Ok(1), "{leg}");
            assert!(!r.join("user.cl").exists(), "{leg}");
            s.shutdown();
        }
    }
}

// spec: repl/spec/15-session-persistence.md §15.1 — review 0ee5cede V1: a
// file the session saved at the prompt is its accepted text, so a definition
// owed when the module comes to wait is still written whole.
#[test]
fn a_prompt_save_is_accepted_text() {
    let mut p = Project::new("(import [m [h]])\n", &[("m.cl", "(defn h [] 1)\n")]);
    p.turn("(defn saved [] 5)").unwrap();
    {
        let _guard = ReadOnly::new(p.root.path());
        let _ = p.unsaved("(defn owed [] 7)");
        p.save("m", "m.cl", "(defn h [] (missing))\n");
        p.any("1");
    }
    p.any("1");
    assert!(
        p.read("user.cl").contains("(defn owed [] 7)"),
        "{}",
        p.read("user.cl")
    );
    p.save("m", "m.cl", "(defn h [] 1)\n");
    let _ = p.session().poll_watcher();
    assert_eq!(answer(p.session(), "(owed)"), Ok(7));
}

// spec: repl/spec/14-file-watching.md §14.9 — review 0ee5cede V2: a broken
// dependency whose file is deleted is dropped once nothing imports it, and
// the lock goes; with one worker and with four.
#[test]
fn a_deleted_broken_module_nothing_imports_is_dropped() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        std::fs::write(r.join("user.cl"), "(import [m [h]])\n").unwrap();
        std::fs::write(r.join("m.cl"), "(defn h []").unwrap();
        let mut s = recovered(r, workers, Vec::new());
        assert!(s.is_locked());
        std::fs::remove_file(r.join("m.cl")).unwrap();
        let notices = saved_text(&mut s, r, "user", "user.cl", "(defn own [] 3)\n");
        assert!(!s.is_locked(), "workers={workers}: {notices:?}");
        assert_eq!(answer(&mut s, "(own)"), Ok(3), "workers={workers}");
        s.shutdown();
    }
}

const CY_X: &str = "(import [y [yy]])\n(defn g [a] (yy))\n";
const CY_ENTRY: &str = "(import [x [g]])\n(defn k [] (g 4))\n";

/// A session over `files` whose `y.cl` (or, for three members, `z.cl`) then
/// closes a cycle through `x`: at the start, or by a save.
fn cycle_closed(
    r: &std::path::Path,
    size: usize,
    startup: bool,
    workers: usize,
) -> CompilerSession {
    let (y, z) = match size {
        2 => ("(defn yy [] 2)\n", None),
        _ => (
            "(import [z [zz]])\n(defn yy [] (zz))\n",
            Some("(defn zz [] 2)\n"),
        ),
    };
    let (closing, closed) = match size {
        2 => ("y.cl", "(import [x [g]])\n(defn yy [] 2)\n"),
        _ => ("z.cl", "(import [x [g]])\n(defn zz [] 2)\n"),
    };
    std::fs::write(r.join("user.cl"), CY_ENTRY).unwrap();
    std::fs::write(r.join("x.cl"), CY_X).unwrap();
    std::fs::write(r.join("y.cl"), y).unwrap();
    if let Some(z) = z {
        std::fs::write(r.join("z.cl"), z).unwrap();
    }
    if startup {
        std::fs::write(r.join(closing), closed).unwrap();
    }
    let mut s = recovered(r, workers, Vec::new());
    if !startup {
        assert_eq!(answer(&mut s, "(k)"), Ok(2));
        let module = closing.trim_end_matches(".cl");
        let _ = saved_text(&mut s, r, module, closing, closed);
    }
    s
}

// spec: repl/spec/14-file-watching.md §14.5; spec/08-modules.md §8.10.2 —
// §25.3 row 3: a cycle the entry only uses is reported and locked at its
// member `x.cl`, never at `user.cl`, after a save and after a start, and the
// lock gives the cycle and its remedy.
#[test]
fn a_cycle_is_named_by_its_member() {
    for startup in [false, true] {
        let root = tempfile::tempdir().unwrap();
        let mut s = cycle_closed(root.path(), 2, startup, 1);
        let failed: Vec<&ModuleFullPath> = s.failed_modules.keys().collect();
        assert_eq!(failed, [&ModuleFullPath::from("x")], "startup={startup}");
        assert_eq!(
            s.session_lock_refusal().unwrap_or_default(),
            "Cannot evaluate: the session is locked while these files have errors:\n  x.cl — is on \
             the cycle x -> y -> x, which cannot compile; save x.cl or y.cl so that the cycle is gone",
            "startup={startup}"
        );
        s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.5; spec/08-modules.md §8.10.2 —
// §25.3 row 4: a save of any member that ends the cycle releases the lock,
// for two members and three, after a save and after a start; at a start every
// member's file is watched.
#[test]
fn a_save_of_any_member_ends_the_cycle() {
    for size in [2, 3] {
        let members: &[(&str, &str)] = match size {
            2 => &[("x", "(defn g [a] 2)\n"), ("y", "(defn yy [] 2)\n")],
            _ => &[
                ("x", "(defn g [a] 2)\n"),
                ("y", "(defn yy [] 2)\n"),
                ("z", "(defn zz [] 2)\n"),
            ],
        };
        for startup in [false, true] {
            for (member, fixed) in members {
                let root = tempfile::tempdir().unwrap();
                let r = root.path();
                let mut s = cycle_closed(r, size, startup, 1);
                let leg = format!("size={size} startup={startup} mend={member}");
                assert!(s.is_locked(), "{leg}");
                let watched = s.shared.file_to_module.lock().unwrap().clone();
                for (other, _) in members {
                    let file = r.join(format!("{other}.cl")).canonicalize().unwrap();
                    assert!(watched.contains_key(&file), "{leg}: {other}.cl unwatched");
                    let recorded = s.shared.recorded_sources.get(&file).is_some();
                    assert!(recorded, "{leg}: a save of {other}.cl is no change");
                }
                let notices = saved_text(&mut s, r, member, &format!("{member}.cl"), fixed);
                assert!(!s.is_locked(), "{leg}: {notices:?}");
                assert_eq!(answer(&mut s, "(k)"), Ok(2), "{leg}");
                s.shutdown();
            }
        }
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — review d3257f1a: at a start, a
// cycle's members found in a library directory are watched at the files they
// resolve to, so a save of either ends the cycle.
#[test]
fn a_library_cycles_members_are_watched_where_they_are() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        std::fs::create_dir(r.join("lib")).unwrap();
        std::fs::write(r.join("user.cl"), CY_ENTRY).unwrap();
        std::fs::write(r.join("lib/x.cl"), CY_X).unwrap();
        std::fs::write(r.join("lib/y.cl"), "(import [x [g]])\n(defn yy [] 2)\n").unwrap();
        let mut s = recovered(r, workers, vec![r.join("lib")]);
        assert!(s.is_locked(), "workers={workers}");
        let watched = s.shared.file_to_module.lock().unwrap().clone();
        for member in ["x", "y"] {
            let file = r.join(format!("lib/{member}.cl")).canonicalize().unwrap();
            assert!(
                watched.contains_key(&file),
                "workers={workers}: {member} unwatched"
            );
            assert!(
                s.shared.recorded_sources.get(&file).is_some(),
                "workers={workers}: a save of lib/{member}.cl is no change"
            );
        }
        s.shutdown();
    }
}

/// Poll `s` until a poll has notices, as the read loop polls after each
/// turn; the notices, or none after two seconds.
fn polled(s: &mut CompilerSession) -> Vec<String> {
    for _ in 0..200 {
        let notices = s.poll_watcher();
        if !notices.is_empty() {
            return notices;
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    Vec::new()
}

const ASKS_M: &str = "(import [m [h]])\n(defn k [] (h))\n";
const LOCKED: &str = "Cannot evaluate: the session is locked while these files have errors:\n  ";

/// A watched session over `r` whose `user.cl` is then saved importing `m`,
/// which has no file.
fn asking_for_m(r: &std::path::Path, workers: usize) -> CompilerSession {
    std::fs::write(r.join("user.cl"), "(defn old [] 1)\n").unwrap();
    let mut s = recovered(r, workers, Vec::new());
    s.init_watcher();
    assert!(s.watcher.is_some());
    let _ = saved_text(&mut s, r, "user", "user.cl", ASKS_M);
    s
}

// spec: repl/spec/14-file-watching.md §14.5 — §32 V3a: a module that failed
// because a file it imports is missing says so, and is tried again when that
// file appears; its own file is not touched, and a restart opens.
#[test]
fn a_missing_import_that_appears_releases_the_lock() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        let mut s = asking_for_m(r, workers);
        assert_eq!(
            s.session_lock_refusal().unwrap_or_default(),
            format!(
                "{LOCKED}user.cl — imports m, whose file m.cl is missing; make it, or remove the import"
            ),
            "workers={workers}"
        );
        std::fs::write(r.join("m.cl"), "(defn h [] 2)\n").unwrap();
        let notices = polled(&mut s);
        assert!(!s.is_locked(), "workers={workers}: {notices:?}");
        assert_eq!(answer(&mut s, "(k)"), Ok(2), "workers={workers}");
        assert_eq!(std::fs::read_to_string(r.join("user.cl")).unwrap(), ASKS_M);
        close(s);
        let mut s = recovered(r, workers, Vec::new());
        assert_eq!(answer(&mut s, "(k)"), Ok(2), "workers={workers}: restart");
        s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — §32 V3b: the missing file made
// broken moves the lock to it; mended, the lock goes.
#[test]
fn a_missing_import_that_appears_broken_takes_the_lock() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        let mut s = asking_for_m(r, workers);
        std::fs::write(r.join("m.cl"), "(defn h [] (\n").unwrap();
        let notices = polled(&mut s);
        let lock = s.session_lock_refusal().unwrap_or_default();
        assert!(
            lock.contains("m.cl — does not compile"),
            "workers={workers}: {notices:?} {lock}"
        );
        assert!(!lock.contains("user.cl"), "workers={workers}: {lock}");
        std::fs::write(r.join("m.cl"), "(defn h [] 2)\n").unwrap();
        let notices = polled(&mut s);
        assert!(!s.is_locked(), "workers={workers}: {notices:?}");
        assert_eq!(answer(&mut s, "(k)"), Ok(2), "workers={workers}");
        s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — §32 V3c: a file nothing asked
// for that appears is no change; the parent saved again releases.
#[test]
fn a_file_nothing_asked_for_is_no_change() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        let mut s = asking_for_m(r, workers);
        let lock = s.session_lock_refusal();
        std::fs::write(r.join("n.cl"), "(defn z [] 1)\n").unwrap();
        let notices = polled(&mut s);
        assert!(notices.is_empty(), "workers={workers}: {notices:?}");
        assert_eq!(s.session_lock_refusal(), lock, "workers={workers}");
        let _ = saved_text(&mut s, r, "user", "user.cl", "(defn k [] 2)\n");
        assert!(!s.is_locked(), "workers={workers}");
        s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9 — §32 V3d: a broken
// dependency whose file is deleted while still imported locks naming its
// missing file; made again, the lock goes.
#[test]
fn a_deleted_dependency_still_imported_is_named_missing() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        std::fs::write(r.join("user.cl"), "(import [m [h]])\n").unwrap();
        std::fs::write(r.join("m.cl"), "(defn h []").unwrap();
        let mut s = recovered(r, workers, Vec::new());
        s.init_watcher();
        std::fs::remove_file(r.join("m.cl")).unwrap();
        let _ = saved_text(
            &mut s,
            r,
            "user",
            "user.cl",
            "(import [m [h]])\n(defn own [] 3)\n",
        );
        let lock = s.session_lock_refusal().unwrap_or_default();
        assert!(
            lock.contains(
                "m.cl — is missing and still imported by user.cl; make it, or remove the import"
            ),
            "workers={workers}: {lock}"
        );
        std::fs::write(r.join("m.cl"), "(defn h [] 1)\n").unwrap();
        let notices = polled(&mut s);
        assert!(!s.is_locked(), "workers={workers}: {notices:?}");
        assert_eq!(answer(&mut s, "(own)"), Ok(3), "workers={workers}");
        s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.1, §14.5 — §32 V3a, second leg: no
// folder is watched for a missing file, so one that appears in a folder with
// no loaded source is not seen; the parent saved again releases.
#[test]
fn a_missing_import_in_an_unwatched_folder_waits_for_the_parent() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        std::fs::write(r.join("user.cl"), "(defn old [] 1)\n").unwrap();
        std::fs::create_dir(r.join("sub")).unwrap();
        std::fs::write(r.join("sub.cl"), "(mod c)\n").unwrap();
        let mut s = recovered(r, workers, Vec::new());
        s.init_watcher();
        let asks = "(import [sub.c [h]])\n(defn k [] (h))\n";
        let _ = saved_text(&mut s, r, "user", "user.cl", asks);
        assert!(s.is_locked(), "workers={workers}");
        std::fs::write(r.join("sub/c.cl"), "(defn h [] 2)\n").unwrap();
        let notices = polled(&mut s);
        assert!(
            s.is_locked(),
            "workers={workers}: seen in an unwatched folder: {notices:?}"
        );
        let _ = saved_text(&mut s, r, "user", "user.cl", asks);
        assert!(!s.is_locked(), "workers={workers}");
        assert_eq!(answer(&mut s, "(k)"), Ok(2), "workers={workers}");
        s.shutdown();
    }
}

/// A start over `r` with each of a fresh and a cached session, as `main.rs`
/// starts one, answers `source` with `value` (§32 W rows: both restarts).
fn restarts_answer(
    r: &std::path::Path,
    workers: usize,
    lib: &[std::path::PathBuf],
    source: &str,
    value: i64,
) {
    for (cache, leg) in [(Cache::On, "fresh"), (Cache::On, "cached")] {
        let mut s =
            super::cached_start_tests::session_with_workers(r, RunMode::Repl, cache, workers);
        s.set_lib_dirs(lib.to_vec());
        let started = s.register_module("user");
        let started = started.and_then(|()| s.wait_inmem_complete().map_err(Into::into));
        if let Err(error) = started {
            s.recover_startup_failure("user", &error);
        }
        s.mark_entry_eval_owned();
        assert_eq!(
            answer(&mut s, source),
            Ok(value),
            "workers={workers}: {leg} restart"
        );
        close(s);
    }
}

/// A watched session over `r`, started from `user` with `files` written, with
/// `lib` as its library folders.
fn watched(
    r: &std::path::Path,
    workers: usize,
    lib: Vec<std::path::PathBuf>,
    user: &str,
    files: &[(&str, &str)],
) -> CompilerSession {
    std::fs::write(r.join("user.cl"), user).unwrap();
    for (file, text) in files {
        if let Some(parent) = r.join(file).parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::write(r.join(file), text).unwrap();
    }
    let mut s = recovered(r, workers, lib);
    s.init_watcher();
    assert!(s.watcher.is_some());
    s
}

// spec: repl/spec/14-file-watching.md §14.5 — §32 W1: two modules ask for
// the same missing file; when it appears, both are tried again.
#[test]
fn w1_every_asker_of_a_missing_file_is_tried_again() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        let user =
            "(import [a [ka]])\n(import [b [kb]])\n(defn k [] (primitives/add-i64 (ka) (kb)))\n";
        let files = [("a.cl", "(defn ka [] 5)\n"), ("b.cl", "(defn kb [] 5)\n")];
        let mut s = watched(r, workers, Vec::new(), user, &files);
        assert_eq!(answer(&mut s, "(k)"), Ok(10), "workers={workers}");
        let _ = saved_text(
            &mut s,
            r,
            "a",
            "a.cl",
            "(import [m [h]])\n(defn ka [] (h))\n",
        );
        let _ = saved_text(
            &mut s,
            r,
            "b",
            "b.cl",
            "(import [m [h]])\n(defn kb [] (h))\n",
        );
        assert!(s.is_locked(), "workers={workers}");
        std::fs::write(r.join("m.cl"), "(defn h [] 1)\n").unwrap();
        let notices = polled(&mut s);
        assert!(
            !s.is_locked(),
            "workers={workers}: {notices:?} {:?}",
            s.session_lock_refusal()
        );
        assert_eq!(answer(&mut s, "(k)"), Ok(2), "workers={workers}");
        close(s);
        restarts_answer(r, workers, &[], "(k)", 2);
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — §32 W2: a mount loads its
// target whatever its names, and a qualified reference loads its module;
// each is a request, tried again when its file appears.
#[test]
fn w2_a_mount_and_a_reference_ask_for_their_modules() {
    for workers in [1, 4] {
        for asks in [
            "(export [(m mm) []])\n(defn k [] (mm/h))\n",
            "(defn k [] (m/h))\n",
        ] {
            let root = tempfile::tempdir().unwrap();
            let r = root.path();
            let mut s = watched(r, workers, Vec::new(), "(defn old [] 1)\n", &[]);
            let _ = saved_text(&mut s, r, "user", "user.cl", asks);
            assert!(s.is_locked(), "workers={workers} {asks}");
            std::fs::write(r.join("m.cl"), "(defn h [] 2)\n").unwrap();
            let notices = polled(&mut s);
            assert!(!s.is_locked(), "workers={workers} {asks}: {notices:?}");
            assert_eq!(answer(&mut s, "(k)"), Ok(2), "workers={workers} {asks}");
            close(s);
            restarts_answer(r, workers, &[], "(k)", 2);
        }
    }
}

// spec: repl/spec/14-file-watching.md §14.5; spec/08-modules.md §8.4.4 — §32
// W2 control: a mount alone loads nothing, so it is no request: with its file
// missing it locks nothing, and a failure of its module's own is not taken
// for a missing file.
#[test]
fn w2_a_mount_alone_is_no_request() {
    for workers in [1, 4] {
        for (asks, locked) in [
            ("(export [(m mm) []])\n(defn k [] 1)\n", false),
            ("(export [(m mm) []])\n(defn k [] (nope))\n", true),
        ] {
            let root = tempfile::tempdir().unwrap();
            let r = root.path();
            let mut s = watched(r, workers, Vec::new(), "(defn old [] 1)\n", &[]);
            let _ = saved_text(&mut s, r, "user", "user.cl", asks);
            let lock = s.session_lock_refusal();
            match locked {
                false => assert_eq!(lock, None, "workers={workers}"),
                true => assert_eq!(
                    lock.unwrap_or_default(),
                    format!(
                        "{LOCKED}user.cl — does not compile; fix it and save a version that compiles"
                    ),
                    "workers={workers}"
                ),
            }
            let requests = s.asked_files.get(&ModuleFullPath::from("user"));
            assert!(
                requests.is_none_or(Vec::is_empty),
                "workers={workers}: {requests:?}"
            );
            s.shutdown();
        }
    }
}

// spec: repl/spec/14-file-watching.md §14.5; spec/08-modules.md §8.2.5 — §32
// W3: a missing file is asked for at each place the search would find it; one
// made in a watched library folder is seen, and an earlier tier's file shadows
// a later one's.
#[test]
fn w3_each_tier_is_asked_and_the_earlier_one_wins() {
    for workers in [1, 4] {
        for root_too in [false, true] {
            let root = tempfile::tempdir().unwrap();
            let r = root.path();
            let lib = vec![r.join("lib")];
            let user = "(import [l [g]])\n(defn old [] (g))\n";
            let mut s = watched(
                r,
                workers,
                lib.clone(),
                user,
                &[("lib/l.cl", "(defn g [] 1)\n")],
            );
            let _ = saved_text(
                &mut s,
                r,
                "user",
                "user.cl",
                "(import [l [g]])\n(import [m [h]])\n(defn k [] (h))\n",
            );
            assert!(s.is_locked(), "workers={workers}");
            if root_too {
                std::fs::write(r.join("m.cl"), "(defn h [] 2)\n").unwrap();
            }
            std::fs::write(r.join("lib/m.cl"), "(defn h [] 3)\n").unwrap();
            let notices = polled(&mut s);
            assert!(
                !s.is_locked(),
                "workers={workers} root_too={root_too}: {notices:?}"
            );
            let value = if root_too { 2 } else { 3 };
            assert_eq!(
                answer(&mut s, "(k)"),
                Ok(value),
                "workers={workers} root_too={root_too}"
            );
            close(s);
            restarts_answer(r, workers, &lib, "(k)", value);
        }
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — §32 W4: a module `/mod` loads
// that fails on a missing import is tried again when the file appears.
#[test]
fn w4_a_module_mod_loads_asks_for_its_missing_import() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        let files = [("a.cl", "(import [m [h]])\n(defn k [] (h))\n")];
        let mut s = watched(r, workers, Vec::new(), "(defn old [] 1)\n", &files);
        let _ = s.process_commands("/mod a", &mut Vec::new());
        assert!(s.is_locked(), "workers={workers}");
        let lock = s.session_lock_refusal().unwrap_or_default();
        assert!(
            lock.contains("imports m, whose file m.cl is missing"),
            "workers={workers}: {lock}"
        );
        std::fs::write(r.join("m.cl"), "(defn h [] 2)\n").unwrap();
        let notices = polled(&mut s);
        assert!(!s.is_locked(), "workers={workers}: {notices:?}");
        assert_eq!(answer(&mut s, "(a/k)"), Ok(2), "workers={workers}");
        s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — §32 W5: an asker's requests are
// those of its last failed text; a file only an earlier text asked for is no
// change.
#[test]
fn w5_an_askers_requests_are_its_last_texts() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        let mut s = watched(r, workers, Vec::new(), "(defn old [] 1)\n", &[]);
        let _ = saved_text(&mut s, r, "user", "user.cl", ASKS_M);
        let asks_n = "(import [n [h]])\n(defn k [] (h))\n";
        let _ = saved_text(&mut s, r, "user", "user.cl", asks_n);
        let lock = s.session_lock_refusal();
        std::fs::write(r.join("m.cl"), "(defn h [] 1)\n").unwrap();
        let notices = polled(&mut s);
        assert!(notices.is_empty(), "workers={workers}: {notices:?}");
        assert_eq!(s.session_lock_refusal(), lock, "workers={workers}");
        std::fs::write(r.join("n.cl"), "(defn h [] 2)\n").unwrap();
        let notices = polled(&mut s);
        assert!(!s.is_locked(), "workers={workers}: {notices:?}");
        assert_eq!(answer(&mut s, "(k)"), Ok(2), "workers={workers}");
        close(s);
        restarts_answer(r, workers, &[], "(k)", 2);
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — §32 W6: the lock's words name
// the form that asked.
#[test]
fn w6_the_lock_names_the_form_that_asked() {
    let cases = [
        (
            "(export [m [h]])\n",
            "exports m, whose file m.cl is missing; make it, or remove the export",
        ),
        (
            "(export [(m mm) []])\n(defn k [] (mm/h))\n",
            "refers to m, whose file m.cl is missing; make it, or remove the reference",
        ),
        (
            "(export [(m mm) [h]])\n",
            "mounts m as mm, whose file m.cl is missing; make it, or remove the mount",
        ),
        (
            "(mod m)\n",
            "declares `(mod m)`, whose file m.cl is missing; make it, or remove the declaration",
        ),
        (
            "(defn k [] (m/h))\n",
            "refers to m, whose file m.cl is missing; make it, or remove the reference",
        ),
        (
            "(import [m [h]])\n",
            "imports m, whose file m.cl is missing; make it, or remove the import",
        ),
    ];
    for workers in [1, 4] {
        for (asks, words) in cases {
            let root = tempfile::tempdir().unwrap();
            let r = root.path();
            let mut s = watched(r, workers, Vec::new(), "(defn old [] 1)\n", &[]);
            let _ = saved_text(&mut s, r, "user", "user.cl", asks);
            assert_eq!(
                s.session_lock_refusal().unwrap_or_default(),
                format!("{LOCKED}user.cl — {words}"),
                "workers={workers}"
            );
            s.shutdown();
        }
    }
}

// spec: repl/spec/14-file-watching.md §14.5; spec/08-modules.md §8.4.4 — §32
// X1: a reference through another module's mount asks for the mount's
// target, as the loader does.
#[test]
fn x1_a_reference_through_a_mount_asks_for_its_target() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        let files = [("a.cl", "(export [(m mm) []])\n")];
        let user = "(defn old [] 1)\n";
        let mut s = watched(r, workers, Vec::new(), user, &files);
        let notices = saved_text(&mut s, r, "user", "user.cl", "(defn k [] (a.mm/h))\n");
        // The error names the path as written, and the module it reached.
        let written = "module 'm' referenced by 'a.mm/...' not found (referenced by 'user')";
        assert!(
            notices.concat().contains(written),
            "workers={workers}: {notices:?}"
        );
        assert_eq!(
            s.session_lock_refusal().unwrap_or_default(),
            format!(
                "{LOCKED}user.cl — refers to m, whose file m.cl is missing; make it, or remove the reference"
            ),
            "workers={workers}"
        );
        std::fs::write(r.join("m.cl"), "(defn h [] 2)\n").unwrap();
        let notices = polled(&mut s);
        assert!(!s.is_locked(), "workers={workers}: {notices:?}");
        assert_eq!(answer(&mut s, "(k)"), Ok(2), "workers={workers}");
        close(s);
        restarts_answer(r, workers, &[], "(k)", 2);
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — §32 X2: a failed attempt
// replaces its module's requests, a parse failure's with none.
#[test]
fn x2_a_text_that_does_not_parse_asks_for_nothing() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        let mut s = watched(r, workers, Vec::new(), "(defn old [] 1)\n", &[]);
        let _ = saved_text(&mut s, r, "user", "user.cl", ASKS_M);
        let _ = saved_text(&mut s, r, "user", "user.cl", "(");
        let lock = s.session_lock_refusal();
        assert!(lock.is_some(), "workers={workers}");
        for file in ["m.cl", "n.cl"] {
            std::fs::write(r.join(file), "(defn h [] 1)\n").unwrap();
            let notices = polled(&mut s);
            assert!(notices.is_empty(), "workers={workers} {file}: {notices:?}");
            assert_eq!(s.session_lock_refusal(), lock, "workers={workers} {file}");
        }
        s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — §32 X3: with two missing
// modules, each appearance tries the module again, and the lock moves to the
// one still missing.
#[test]
fn x3_two_missing_modules_are_met_in_turn() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        let mut s = watched(r, workers, Vec::new(), "(defn old [] 1)\n", &[]);
        let asks = "(import [m [h]])\n(import [n [g]])\n(defn k [] (primitives/add-i64 (h) (g)))\n";
        let _ = saved_text(&mut s, r, "user", "user.cl", asks);
        let lock = s.session_lock_refusal().unwrap_or_default();
        assert!(
            lock.contains("m.cl is missing"),
            "workers={workers}: {lock}"
        );
        std::fs::write(r.join("m.cl"), "(defn h [] 1)\n").unwrap();
        let notices = polled(&mut s);
        let lock = s.session_lock_refusal().unwrap_or_default();
        assert!(
            lock.contains("imports n, whose file n.cl is missing"),
            "workers={workers}: {notices:?} {lock}"
        );
        std::fs::write(r.join("n.cl"), "(defn g [] 1)\n").unwrap();
        let notices = polled(&mut s);
        assert!(!s.is_locked(), "workers={workers}: {notices:?}");
        assert_eq!(answer(&mut s, "(k)"), Ok(2), "workers={workers}");
        s.shutdown();
    }
}

/// A watched session over `r` whose entry imports `sub`, which declares `c`:
/// with `c.cl` missing, `sub` stands failed at the start on its missing child,
/// whatever the workers (§32 V4a; `qa`'s V4d shape).
fn sub_failed(r: &std::path::Path, workers: usize) -> CompilerSession {
    std::fs::create_dir(r.join("sub")).unwrap();
    let user = "(import [sub [z]])\n(defn k [] (z))\n";
    let s = watched(
        r,
        workers,
        Vec::new(),
        user,
        &[("sub.cl", "(mod c)\n(defn z [] 2)\n")],
    );
    let lock = s.session_lock_refusal().unwrap_or_default();
    let words = "sub.cl — declares `(mod c)`, whose file c.cl is missing";
    assert!(lock.contains(words), "workers={workers}: {lock}");
    s
}

/// A watched session over `r` whose entry imports `sub.c`, started whole so
/// `sub` has a table and its start's order cannot vary; then `sub/c.cl` is
/// deleted and `sub` is put in the failed state as `cause`, with its request
/// for `c` and `user` waiting on it: only the V4 rule could try it (§32 V4b,
/// V4c).
fn sub_put_failed(r: &std::path::Path, workers: usize, cause: FailureCause) -> CompilerSession {
    std::fs::create_dir(r.join("sub")).unwrap();
    let user = "(import [sub.c [h]])\n(defn k [] (h))\n";
    let files = [("sub.cl", "(mod c)\n"), ("sub/c.cl", "(defn h [] 1)\n")];
    let mut s = watched(r, workers, Vec::new(), user, &files);
    assert_eq!(answer(&mut s, "(k)"), Ok(1), "workers={workers}");
    std::fs::remove_file(r.join("sub/c.cl")).unwrap();
    let sub = ModuleFullPath::from("sub");
    let file = r.join("sub.cl");
    s.failed_modules
        .insert(sub.clone(), FailedModule { file, cause });
    let request = crate::scheduler::MissingRequest {
        module: ModuleFullPath::from("sub.c"),
        kind: crate::scheduler::RequestKind::Child(cranelisp_types::ModuleName::from("c")),
    };
    let user = ModuleFullPath::from("user");
    s.failure_dependencies
        .entry(user)
        .or_default()
        .insert(sub.clone());
    s.asked_files
        .insert(sub, vec![(request, vec![r.join("sub/c.cl")])]);
    s
}

// spec: repl/spec/14-file-watching.md §14.5 — §32 V4a: a save tries each
// module it reaches that stands failed on a missing file which is now there.
#[test]
fn v4a_a_save_tries_a_reached_module_whose_missing_file_is_there() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        let mut s = sub_failed(r, workers);
        std::fs::write(r.join("sub/c.cl"), "(defn h [] 1)\n").unwrap();
        let user = std::fs::read_to_string(r.join("user.cl")).unwrap();
        let notices = saved_text(&mut s, r, "user", "user.cl", &user);
        assert!(
            !s.is_locked(),
            "workers={workers}: {notices:?} {:?}",
            s.session_lock_refusal()
        );
        assert_eq!(answer(&mut s, "(k)"), Ok(2), "workers={workers}");
        s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — §32 V4b and V4c, controls: a
// reached module whose missing file is still missing, or which failed on its
// own text, is not tried by another's save; its lock stays.
#[test]
fn v4b_v4c_a_save_does_not_try_a_reached_module_that_would_fail_again() {
    for workers in [1, 4] {
        for own in [false, true] {
            let root = tempfile::tempdir().unwrap();
            let r = root.path();
            let cause = match own {
                true => FailureCause::FailedSource,
                false => FailureCause::Missing {
                    module: ModuleFullPath::from("sub.c"),
                    file: r.join("sub/c.cl"),
                    asked: Asked::By(crate::scheduler::RequestKind::Child("c".into())),
                },
            };
            let mut s = sub_put_failed(r, workers, cause);
            let user = std::fs::read_to_string(r.join("user.cl")).unwrap();
            let notices = saved_text(&mut s, r, "user", "user.cl", &user);
            assert!(
                !notices.iter().any(|notice| notice.contains("sub.cl")),
                "workers={workers} own={own}: {notices:?}"
            );
            let lock = s.session_lock_refusal().unwrap_or_default();
            let words = if own {
                "sub.cl — does not compile"
            } else {
                "sub.cl — declares `(mod c)`, whose file c.cl is missing"
            };
            assert!(lock.contains(words), "workers={workers} own={own}: {lock}");
            s.shutdown();
        }
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — §32, *The mount's words*: a
// plain reference to a missing module that another module mounts takes the
// reference's words.
#[test]
fn w6_a_plain_reference_is_named_a_reference_while_another_module_mounts_it() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        let files = [("a.cl", "(export [(m mm) []])\n(defn z [] 1)\n")];
        let mut s = watched(r, workers, Vec::new(), "(defn old [] (a/z))\n", &files);
        let _ = saved_text(
            &mut s,
            r,
            "user",
            "user.cl",
            "(defn old [] (a/z))\n(defn k [] (m/h))\n",
        );
        assert_eq!(
            s.session_lock_refusal().unwrap_or_default(),
            format!(
                "{LOCKED}user.cl — refers to m, whose file m.cl is missing; make it, or remove the reference"
            ),
            "workers={workers}"
        );
        s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — §32 V4b, a module failed at the
// start with no table (accepted D, evidence delta §13.172): another module's
// save tries it through the loader, which prints its error again; the lock
// is unchanged.
#[test]
fn v4b_a_module_failed_at_the_start_is_tried_again_by_the_loader() {
    for workers in [1, 4] {
        let root = tempfile::tempdir().unwrap();
        let r = root.path();
        let mut s = sub_failed(r, workers);
        let lock = s.session_lock_refusal();
        let user = std::fs::read_to_string(r.join("user.cl")).unwrap();
        let notices = saved_text(&mut s, r, "user", "user.cl", &user).concat();
        let again = "[errors: sub.cl]";
        let error = "submodule 'sub.c' not found (declared by 'sub')";
        assert!(
            notices.contains(again) && notices.contains(error),
            "workers={workers}: {notices}"
        );
        assert_eq!(s.session_lock_refusal(), lock, "workers={workers}");
        s.shutdown();
    }
}
