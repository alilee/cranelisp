//! The rows of `design/int/s130-src-defects.md` §35 that a text or one file
//! shows. `session_v4::inline_file_tests` holds those that need a session.

use super::*;

fn m(name: &str) -> ModuleFullPath {
    ModuleFullPath::from(name)
}

fn taken(text: &str) -> (String, Vec<(String, String)>) {
    let extracted = extract_inline(&m("p"), text)
        .unwrap()
        .expect("an inline form");
    let children = extracted
        .children
        .into_iter()
        .map(|(child, text)| (child.to_string(), text))
        .collect();
    (extracted.text, children)
}

fn child(module: &str, text: &str) -> (String, String) {
    (module.to_string(), text.to_string())
}

// spec: spec/08-modules.md §8.2.2, §8.2.3 — rows 1 and 3: every byte outside the
// body stays, the head as written, and the body goes whole, comments and layout
// included.
#[test]
fn a_body_is_taken_out_and_every_other_byte_kept() {
    let body = "\n  ;; before\n  (defn c [] 4)\n\n  ;; between\n  (defn d [] \")\")\n  ;; after\n";
    let text =
        format!(";; α\n( mod-  jj{body}) ; tail\n(mod kk)\n(mod ll (defn e [] 5))\n(defn k [] 1)");
    assert_eq!(
        taken(&text),
        (
            ";; α\n( mod-  jj) ; tail\n(mod kk)\n(mod ll)\n(defn k [] 1)".to_string(),
            vec![child("p.jj", body), child("p.ll", "(defn e [] 5)")],
        )
    );
}

// spec: spec/08-modules.md §8.2.5 — row 4: each depth has its own text, a parent
// before its children, and none holds an inline form.
#[test]
fn a_nested_body_is_taken_out_at_every_depth() {
    let text =
        "(mod ii ; i\n(mod jj (mod kk (defn c [] 4)))\n(defn b [] 2))\n(mod zz (defn z [] 1))\n";
    let (cut, children) = taken(text);
    assert_eq!(cut, "(mod ii)\n(mod zz)\n");
    assert_eq!(
        children,
        [
            child("p.ii", "; i\n(mod jj)\n(defn b [] 2)"),
            child("p.ii.jj", "(mod kk)"),
            child("p.ii.jj.kk", "(defn c [] 4)"),
            child("p.zz", "(defn z [] 1)"),
        ]
    );
    for (module, text) in children {
        assert_eq!(extract_inline(&m(&module), &text), Ok(None));
    }
}

// spec: spec/08-modules.md §8.2.2, §8.2.6 — a text with nothing to take out is
// left as it is: no inline form, one that is no module name, one that does not
// parse, or one in a `begin`, which its unit refuses (§5.13.2; §35 row 6k).
#[test]
fn a_text_with_no_body_to_take_is_left() {
    for text in [
        "",
        "(mod jj)\n(mod- kk)\n",
        "(defn model [] 1)\n",
        "(mod a/b (defn c [] 4))",
        "(mod jj (defn c [] 4)",
        "(begin (defn a [] 1) (mod jj (defn c [] 4)))",
        "(begin (mod jj 1) (mod jj 2))",
    ] {
        assert_eq!(extract_inline(&m("p"), text), Ok(None), "{text}");
    }
}

// spec: spec/08-modules.md §8.2.2 — row 14, Q-0087 rule 5: two bodies of one
// name, at the top level or at a depth, are a duplicate
// definition at the second form.
#[test]
fn two_bodies_of_one_name_are_a_duplicate() {
    for (text, child, at) in [
        (
            "(mod jj (defn c [] 4))\n(mod jj (defn c [] 5))\n",
            "p.jj",
            23,
        ),
        ("(mod ii (mod jj 1) (mod jj 2))", "p.ii.jj", 19),
    ] {
        let duplicate = extract_inline(&m("p"), text).unwrap_err();
        assert_eq!(duplicate.child, m(child), "{text}");
        assert_eq!(duplicate.span.start, at, "{text}");
        assert!(
            duplicate
                .error(None)
                .message()
                .contains("duplicate definition")
        );
    }
}

/// A project directory with `files`, `p.cl` among them.
struct Project(tempfile::TempDir);

impl Project {
    fn new(files: &[(&str, &str)]) -> Self {
        let project = Project(tempfile::tempdir().unwrap());
        for (file, text) in files {
            let path = project.file(file);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        project
    }

    fn file(&self, name: &str) -> PathBuf {
        self.0.path().join(name)
    }

    fn read(&self, name: &str) -> Option<String> {
        std::fs::read_to_string(self.file(name)).ok()
    }

    fn settle(&self) -> Result<Settled, CranelispError> {
        let file = self.file("p.cl");
        let text = std::fs::read_to_string(&file).unwrap();
        settle(self.0.path(), &[], &m("p"), &file, text)
    }

    /// Whether `name` cannot be written while `attempt` runs.
    fn read_only<T>(&self, name: &str, attempt: impl FnOnce(&Self) -> T) -> T {
        use std::os::unix::fs::PermissionsExt;
        let set = |mode| {
            let mode = std::fs::Permissions::from_mode(mode);
            std::fs::set_permissions(self.file(name), mode).unwrap();
        };
        set(0o444);
        let outcome = attempt(self);
        set(0o644);
        outcome
    }
}

// spec: spec/08-modules.md §8.2.2 — rows 1 and 2: a child's file that is missing
// or has any other text, comments and layout included, or does not parse, holds
// the body afterwards; one with the body's text exactly is not written. Cut
// once, the parent asks for nothing again.
#[test]
fn a_childs_file_holds_the_body_unless_it_has_its_text() {
    let body = "(defn c [] 4)";
    for (held, written) in [
        (None, true),
        (Some("(defn c [] 3)\n"), true),
        (Some("(defn c [] 4"), true),
        (Some("(defn c [] 4)\n(defn d [] 5)\n"), true),
        (Some(";; mine\n(defn c\n  [] 4) ; four\n"), true),
        (Some(body), false),
    ] {
        let then = body;
        let mut files = vec![("p.cl", "(mod jj (defn c [] 4))\n(defn k [] 1)\n")];
        files.extend(held.map(|text| ("p/jj.cl", text)));
        let project = Project::new(&files);
        let settled = project.settle().unwrap();
        assert_eq!(settled.written.len(), usize::from(written), "{held:?}");
        assert_eq!(project.read("p/jj.cl").as_deref(), Some(then), "{held:?}");
        assert_eq!(project.read("p.cl").unwrap(), settled.text);
        assert_eq!(settled.text, "(mod jj)\n(defn k [] 1)\n");

        std::fs::write(project.file("p/jj.cl"), "(defn c [] 8)\n").unwrap();
        let again = project.settle().unwrap();
        assert_eq!(again.written.len(), 0);
        assert_eq!(project.read("p/jj.cl").unwrap(), "(defn c [] 8)\n");
    }
}

// spec: spec/08-modules.md §8.2.2 — row 13: when the second child's file cannot
// be written, the first is as it was, whether it was there or not, and the error
// names the second.
#[test]
fn a_child_file_that_cannot_be_written_changes_no_other() {
    let source = "(mod aa (defn c [] 4))\n(mod bb (defn c [] 5))\n";
    for first in [None, Some("; mine\n(defn c [] 3)\n")] {
        let mut files = vec![("p.cl", source), ("p/bb.cl", "(defn c [] 3)\n")];
        files.extend(first.map(|text| ("p/aa.cl", text)));
        let project = Project::new(&files);
        let error = project.read_only("p/bb.cl", Project::settle).unwrap_err();
        assert!(error.message().contains("the file of 'p.bb'"), "{error}");
        assert!(error.message().contains("p/bb.cl"), "{error}");
        assert_eq!(project.read("p/aa.cl").as_deref(), first);
        assert_eq!(project.read("p/bb.cl").unwrap(), "(defn c [] 3)\n");
        assert_eq!(project.read("p.cl").unwrap(), source);
    }
}

// spec: spec/08-modules.md §8.2.2 — row 13: a parent's file that cannot be
// written is accepted where the child's file has the body's text, and is an
// error where it would be replaced, comments and layout included, and then no
// file has changed.
#[test]
fn a_parent_file_that_cannot_be_written_is_an_error_after_a_replacement() {
    let source = "(mod aa (defn c [] 4))\n";
    for (held, accepted) in [
        (None, true),
        (Some("(defn c [] 4)"), true),
        (Some("; mine\n(defn c [] 4)\n"), false),
        (Some("; mine\n(defn c [] 3)\n"), false),
    ] {
        let mut files = vec![("p.cl", source)];
        files.extend(held.map(|text| ("p/aa.cl", text)));
        let project = Project::new(&files);
        let outcome = project.read_only("p.cl", Project::settle);
        assert_eq!(project.read("p.cl").unwrap(), source);
        match outcome {
            Ok(settled) => {
                assert!(accepted, "{held:?}");
                assert_eq!(settled.state, FileState::of_source(source));
                assert_eq!(settled.text, "(mod aa)\n");
                let kept = held.unwrap_or("(defn c [] 4)");
                assert_eq!(project.read("p/aa.cl").as_deref(), Some(kept));
            }
            Err(error) => {
                assert!(!accepted, "{held:?}: {error}");
                assert!(error.message().contains("the file of 'p'"), "{error}");
                assert_eq!(project.read("p/aa.cl").as_deref(), held);
            }
        }
    }
}
