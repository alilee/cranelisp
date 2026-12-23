//! The writer of a document edit and its check, on text alone
//! (`design/int/s130-src-defects.md` §22.5, rows 2 and 8). The edit through a
//! session is in `agent/document_edit_tests.rs`.

use super::*;

const SOURCE: &str = "\
;; Old notes.

;; Keep before a.
(defn a \"Old a.\" [] 1) ; Keep trailing a.
(defn b
  []
  2)
";

fn user() -> ModuleFullPath {
    ModuleFullPath::from("user")
}

fn preamble(text: Option<&str>) -> DocumentEdit {
    DocumentEdit::Preamble(text.map(str::to_string))
}

fn docstring(symbol: &str, text: &str) -> DocumentEdit {
    DocumentEdit::Docstring {
        symbol: Symbol::from(symbol),
        text: text.to_string(),
    }
}

fn edited(old: &str, edit: &DocumentEdit) -> Result<String, String> {
    edited_source(old, edit, &user(), None)
}

// spec: spec/08-modules.md §8.16.5 — row 2: a preamble set on a file with none
// goes at its first byte, with a blank line below it unless one is there.
#[test]
fn a_preamble_is_put_above_a_file_that_has_none() {
    for (old, new) in [
        ("(defn a [] 1)\n", ";; New.\n\n(defn a [] 1)\n"),
        ("\n(defn a [] 1)\n", ";; New.\n\n(defn a [] 1)\n"),
        ("  \n;; Note.\n", ";; New.\n  \n;; Note.\n"),
        ("", ";; New.\n"),
    ] {
        assert_eq!(
            edited(old, &preamble(Some("New."))).as_deref(),
            Ok(new),
            "{old:?}"
        );
    }
}

// spec: spec/08-modules.md §8.16.5 — row 2: clearing removes the block and
// keeps the blank line below it, so the comment under that is no preamble.
#[test]
fn a_cleared_preamble_leaves_the_rest_of_the_file() {
    let cleared = edited(SOURCE, &preamble(None)).unwrap();
    assert_eq!(cleared, SOURCE.strip_prefix(";; Old notes.\n").unwrap());
    assert_eq!(capture_module_preamble(&cleared), None);
}

// A block is replaced whole, whatever its markers, its line endings and the
// text right under it; a blank line of the new text is a bare marker.
#[test]
fn a_preamble_block_is_replaced_whole() {
    for (old, new) in [
        (
            "; One.\n;;\n  ;;; Two.\n(defn a [] 1)\n",
            ";; New.\n;;\n;; More.\n(defn a [] 1)\n",
        ),
        (
            ";; One.\r\n\r\n(defn a [] 1)\r\n",
            ";; New.\n;;\n;; More.\r\n\r\n(defn a [] 1)\r\n",
        ),
        (";; One.", ";; New.\n;;\n;; More."),
    ] {
        assert_eq!(
            edited(old, &preamble(Some("New.\n\nMore."))).as_deref(),
            Ok(new),
            "{old:?}"
        );
    }
}

// A docstring holds what its text holds, quotes and line ends included.
#[test]
fn a_docstring_is_written_as_a_literal() {
    let text = "Says \"a\\b\".\nTwice.";
    let new = edited(SOURCE, &docstring("b", text)).unwrap();
    let form = function_form(&parse(&new).unwrap(), &Symbol::from("b"), &user()).unwrap();
    assert!(
        matches!(&form, Sexp::List(children, _)
            if matches!(&children[2], Sexp::Str(doc, _) if doc == text)),
        "{new}"
    );
    assert!(new.ends_with("\n  []\n  2)\n"), "{new}");
}

// A function inside a `begin` of an old file is edited where it stands.
#[test]
fn a_docstring_is_put_inside_a_begin() {
    assert_eq!(
        edited(
            "(begin ; Keep.\n  (defn a [] 1)\n  (defn b [] 2))\n",
            &docstring("b", "New.")
        )
        .as_deref(),
        Ok("(begin ; Keep.\n  (defn a [] 1)\n  (defn b \"New.\" [] 2))\n")
    );
}

// Row 5, on text: a function with no form of its own, and one whose form is
// not the one the session holds, are refused; a form that differs in its
// docstring alone is the session's.
#[test]
fn a_function_the_file_does_not_hold_is_refused() {
    let edit = docstring("b", "New.");
    let form = |text: &str| parse(text).unwrap().remove(0);
    let missing = edited("(defk b)\n", &edit).unwrap_err();
    assert!(missing.contains("no form of its own"), "{missing}");
    for (authored, accepted) in [
        ("(defn b [] 2)", true),
        ("(defn b \"Other.\" [] 2)", true),
        ("(defn b [] 3)", false),
        ("(defk b)", false),
    ] {
        let outcome = edited_source(SOURCE, &edit, &user(), Some(&form(authored)));
        assert_eq!(outcome.is_ok(), accepted, "{authored}: {outcome:?}");
    }
}

// spec: spec/08-modules.md §8.16.5; repl/spec/17-embedded-agent.md §17.15.2 —
// row 8: the check accepts the edit as made, and refuses a result that loses
// or changes a form, gives another preamble, or drops a comment outside the
// edited span, for each kind of edit.
#[test]
fn the_check_refuses_every_other_change() {
    for (edit, right) in [
        (
            preamble(Some("New.")),
            SOURCE.replace(";; Old notes.", ";; New."),
        ),
        (
            preamble(None),
            SOURCE.strip_prefix(";; Old notes.\n").unwrap().to_string(),
        ),
        (
            docstring("a", "New."),
            SOURCE.replace("\"Old a.\"", "\"New.\""),
        ),
        (
            docstring("b", "New."),
            SOURCE.replace("(defn b\n", "(defn b \"New.\"\n"),
        ),
    ] {
        let verdict = |new: &str| check(SOURCE, new, &edit, &user());
        assert_eq!(verdict(&right), Ok(()), "{edit:?}");
        for (what, from, to, reason) in [
            ("a lost form", "(defn b", "#_(defn b", "forms"),
            ("a changed form", "  2)", "  3)", "forms"),
            ("a dropped comment", ";; Keep before a.\n", "", "outside"),
            ("a dropped comment", " ; Keep trailing a.", "", "outside"),
            ("a dropped line", "  []\n  2)", "  [] 2)", "outside"),
        ] {
            let wrong = match what {
                // The form and its text go together.
                "a lost form" => right[..right.find(from).unwrap()].to_string(),
                _ => right.replace(from, to),
            };
            assert_ne!(wrong, right, "{edit:?}: {what}");
            let refusal = verdict(&wrong).expect_err(what);
            assert!(refusal.contains(reason), "{edit:?}: {what}: {refusal}");
        }
        let wrong = format!(";; Wrong.\n{right}");
        let refusal = verdict(&wrong).expect_err("a wrong preamble");
        assert!(refusal.contains("preamble"), "{edit:?}: {refusal}");
    }
}

// spec: spec/08-modules.md §8.16.5; repl/spec/17-embedded-agent.md §17.15.2 —
// row 8: a result that differs from the edit only in the docstring's literal
// is refused. The rest of the file is as it was, so no other comparison
// refuses it.
#[test]
fn the_check_refuses_another_docstring() {
    for (symbol, from, to) in [
        ("a", "\"Old a.\"", "\"New.\""),
        ("b", "(defn b\n", "(defn b \"New.\"\n"),
    ] {
        let edit = docstring(symbol, "New.");
        let right = SOURCE.replace(from, to);
        assert_eq!(check(SOURCE, &right, &edit, &user()), Ok(()), "{symbol}");
        let wrong = right.replace("\"New.\"", "\"Wrong.\"");
        assert_ne!(wrong, right, "{symbol}");
        let refusal = check(SOURCE, &wrong, &edit, &user()).expect_err(symbol);
        assert!(refusal.contains("forms"), "{symbol}: {refusal}");
    }
}
