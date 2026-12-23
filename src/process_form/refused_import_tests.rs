//! The rows of `design/int/s130-src-defects.md` §24: an `import` or `export`
//! form of several modules that is refused leaves nothing of any of them.

use std::path::{Path, PathBuf};

use super::dependency::{BlockAction, handle_import};
use super::{FormKind, classify_form};
use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
use cranelisp_types::{CodegenBehaviour, ModuleFullPath, Symbol};

const A: (&str, &str) = ("a", "(defn a1 [] 11)\n(defn a2 [] 12)\n");
const B: (&str, &str) = ("b", "(defn b1 [] 13)\n");

/// Whether the form's first module is compiled in this session or restored.
#[derive(Debug, Clone, Copy, PartialEq)]
enum First {
    Fresh,
    Cached,
}
const FIRST: [First; 2] = [First::Fresh, First::Cached];

struct World {
    root: tempfile::TempDir,
    s: CompilerSession,
}

fn open(root: &Path) -> CompilerSession {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: false,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 1,
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        "user",
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    let _ = s.register_module("user");
    s.mark_entry_eval_owned();
    s
}

fn user() -> ModuleFullPath {
    ModuleFullPath::from("user")
}

/// What `user` holds of any form, in one value that compares whole.
#[derive(Debug, PartialEq, Default)]
struct Held {
    names: Vec<String>,
    aliases: Vec<String>,
    dependencies: Vec<String>,
    imports: usize,
    exports: usize,
}

impl World {
    fn new(files: &[(&str, &str)], first: First) -> Self {
        let root = tempfile::tempdir().unwrap();
        for (module, source) in files {
            std::fs::write(root.path().join(format!("{module}.cl")), source).unwrap();
        }
        if first == First::Cached {
            let mut warm = open(root.path());
            answer(&mut warm, "(a/a1)").unwrap();
            warm.wait_object_complete().unwrap();
            warm.shutdown();
        }
        let s = open(root.path());
        World { root, s }
    }

    fn user_file(&self) -> PathBuf {
        self.root.path().join("user.cl")
    }

    fn held(&self) -> Held {
        let table = self.s.shared.symbol_tables.get(&user()).unwrap();
        let names = ["a1", "a2", "x", "b1"]
            .into_iter()
            .filter(|name| !table.name_candidates(&Symbol::from(*name)).is_empty())
            .map(String::from)
            .collect();
        let dependencies = table
            .lookup_dependencies()
            .map(ToString::to_string)
            .filter(|module| ["a", "b"].contains(&module.as_str()))
            .collect();
        let mut aliases: Vec<String> = self
            .s
            .shared
            .module_aliases
            .iter()
            .map(|entry| entry.key().to_string())
            .filter(|key| key.starts_with("user."))
            .collect();
        aliases.sort();
        Held {
            names,
            aliases,
            dependencies,
            imports: table.imports.len(),
            exports: table.exports.len(),
        }
    }

    fn refused(&mut self, form: &str) -> String {
        match self.s.eval(form) {
            Ok(_) => panic!("{form} is accepted"),
            Err(error) => error.to_string(),
        }
    }
}

fn answer(s: &mut CompilerSession, source: &str) -> Result<i64, String> {
    match s.eval(source) {
        Ok(Some(mut result)) => {
            let value = result.value();
            result.release_program_result();
            Ok(value)
        }
        Ok(None) => Err(format!("{source}: no result")),
        Err(error) => Err(error.to_string()),
    }
}

/// Each refused form, its modules, and a word of its refusal.
const REFUSED: [(&str, &str, &str, &str); 8] = [
    (
        "(import [a [*] b [*]])",
        "(defn a1 [] 11)\n(defn x [] 1)\n",
        "(defn b1 [] 13)\n(defn x [] 2)\n",
        "overlap",
    ),
    ("(import [a [a1] nope [*]])", A.1, B.1, "nope"),
    ("(import [a [a1] b [nosuch]])", A.1, B.1, "nosuch"),
    ("(import [(a al) [a1] b [nosuch]])", A.1, B.1, "nosuch"),
    (
        "(import [a [a1] b [*]])",
        A.1,
        "(defn b1 [] (primitives/add-i64 true 1))\n",
        "mismatch",
    ),
    ("(import [a [a1] b [*]])", A.1, "(defn b1 []\n", "parse"),
    ("(export [(a al) [a1] b [nosuch]])", A.1, B.1, "nosuch"),
    ("(import [(a al) [] (b al) []])", A.1, B.1, "already"),
];

// spec: repl/spec/15-session-persistence.md §15.4 (all-or-nothing commit);
// spec/08-modules.md §8.5.4 edge 5 — rows 1 and 2: a refused form leaves no
// name of either module, no alias, no lookup dependency and no recorded
// import. `(a/a1)` is asked first: it loads `a` again where the refused turn
// discarded it, which a name left in `user` would then reach.
#[test]
fn a_refused_form_leaves_nothing_of_its_modules() {
    let mut faults = Vec::new();
    for first in FIRST {
        for (form, a, b, word) in REFUSED {
            let mut w = World::new(&[("a", a), ("b", b)], first);
            let error = w.refused(form);
            assert!(error.contains(word), "{form} {first:?}: {error}");
            let held = w.held();
            if held != Held::default() {
                faults.push(format!("{form} {first:?}: {held:?}"));
            }
            answer(&mut w.s, "(a/a1)").unwrap();
            let restored = w.s.shared.scheduler.is_cached_module(&"a".into());
            assert_eq!(restored, first == First::Cached, "{form}: precondition");
            for gone in ["(a1)", "(b1)", "(al/a1)"] {
                if let Ok(value) = answer(&mut w.s, gone) {
                    faults.push(format!("{form} {first:?}: {gone} answers {value}"));
                }
            }
            w.s.shutdown();
        }
    }
    assert!(faults.is_empty(), "{faults:#?}");
}

// spec: repl/spec/15-session-persistence.md §15.4 — row 3: an attempt that
// finds its second module not loaded ends with nothing written, and the retry
// writes both.
#[test]
fn an_attempt_that_waits_on_its_second_module_writes_nothing() {
    for first in FIRST {
        let mut w = World::new(&[A, B], first);
        answer(&mut w.s, "(a/a1)").unwrap();
        let before = w.held();
        let form = "(import [(a al) [a1] b [b1]])";
        let sexp = cranelisp_frontend::parse(form).unwrap().remove(0);
        let module = user();
        let waited_on =
            w.s.with_eval_compiler(&module, |ctx| {
                let FormKind::Import(specs) = classify_form(&sexp, &module)? else {
                    panic!("{form} is an import");
                };
                let declared = crate::imports::SpecResolver::of(std::iter::empty(), &specs, &[]);
                Ok::<_, cranelisp_types::CranelispError>(
                    match handle_import(ctx, &module, specs, &declared)? {
                        BlockAction::Block { dep_module } => Some(dep_module),
                        BlockAction::Continue => None,
                    },
                )
            })
            .unwrap();
        assert_eq!(waited_on, Some(ModuleFullPath::from("b")), "{first:?}");
        assert_eq!(w.held(), before, "{first:?}");
        w.s.eval(form).unwrap();
        for (source, value) in [("(a1)", 11), ("(al/a1)", 11), ("(b1)", 13)] {
            assert_eq!(answer(&mut w.s, source), Ok(value), "{first:?}: {source}");
        }
        w.s.shutdown();
    }
}

// spec: spec/08-modules.md §8.6.4 — row 4: a clash between two modules of one
// form is refused at the second module's place, and so is one with a name held
// before. The text names the spelling and both declarations.
#[test]
fn a_clash_is_refused_at_the_second_module_of_the_form() {
    let a = ("a", "(defn a1 [] 11)\n(defn x [] 1)\n");
    let b = ("b", "(defn b1 [] 13)\n(defn x [] 2)\n");
    let text = "`x` names two declarations whose types overlap: \
                a/x :(Fn [] primitives/Int) and b/x :(Fn [] primitives/Int); \
                a module may not hold both under one name";
    for first in FIRST {
        for (held, form) in [
            (None, "(import [a [x] b [x]])"),
            (Some("(import [a [x]])"), "(import [a [a1] b [x]])"),
        ] {
            let mut w = World::new(&[a, b], first);
            if let Some(held) = held {
                w.s.eval(held).unwrap();
            }
            let before = w.held();
            let Err(error) = w.s.eval(form) else {
                panic!("{form} is accepted");
            };
            assert!(error.to_string().contains(text), "{first:?}: {error}");
            let start = error.location().span.start as usize;
            assert!(form[start..].starts_with("b ["), "{first:?}: {error}");
            assert_eq!(w.held(), before, "{first:?}: {form}");
            w.s.shutdown();
        }
    }
}

// spec: repl/spec/15-session-persistence.md §15.4 — row 5: a name `user` had
// from the first module before the refused form stays.
#[test]
fn a_name_held_before_a_refused_form_stays() {
    for first in FIRST {
        let mut w = World::new(&[A, B], first);
        w.s.eval("(import [a [a1]])").unwrap();
        let before = w.held();
        w.refused("(import [a [a1 a2] b [nosuch]])");
        assert_eq!(w.held(), before, "{first:?}");
        assert_eq!(answer(&mut w.s, "(a1)"), Ok(11), "{first:?}");
        w.s.shutdown();
    }
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.4 — rows 6 and 7: after
// a refusal a definition that uses the first module's name is refused and
// writes no file, so the next start is clean; and the form put right is
// accepted, with one import for each module in the file.
#[test]
fn a_refused_form_poisons_no_file_and_can_be_put_right() {
    for first in FIRST {
        let mut w = World::new(&[A, B], first);
        w.refused("(import [a [a1] b [nosuch]])");
        answer(&mut w.s, "(a/a1)").unwrap();
        let error = w.refused("(defn q [] (a1))");
        assert!(
            error.contains("undefined variable: a1"),
            "{first:?}: {error}"
        );
        assert!(!w.user_file().exists(), "{first:?}");
        w.s.shutdown();
        w.s = open(w.root.path());
        assert!(!w.s.is_locked(), "{first:?}");

        w.refused("(import [a [a1] b [nosuch]])");
        w.s.eval("(import [a [a1] b [b1]])").unwrap();
        assert_eq!(answer(&mut w.s, "(a1)"), Ok(11), "{first:?}");
        assert_eq!(answer(&mut w.s, "(b1)"), Ok(13), "{first:?}");
        let saved = std::fs::read_to_string(w.user_file()).unwrap();
        for module in ["a [a1]", "b [b1]"] {
            assert_eq!(saved.matches(module).count(), 1, "{first:?}: {saved}");
        }
        assert_eq!(w.held().imports, 2, "{first:?}");
        w.s.shutdown();
    }
}

// spec: repl/spec/15-session-persistence.md §15.4 — row 8: a name can be judged
// only when every module is loaded, so a missing second module is reported
// before the first module's clash with a name `user` holds.
#[test]
fn a_missing_second_module_is_reported_before_the_firsts_clash() {
    for first in FIRST {
        let mut w = World::new(&[A, ("c", "(defn a1 [] 99)\n")], first);
        w.s.eval("(import [c [a1]])").unwrap();
        let error = w.refused("(import [a [a1] nope [*]])");
        assert!(
            error.contains("nope") && !error.contains("overlap"),
            "{first:?}: {error}"
        );
        assert_eq!(answer(&mut w.s, "(a1)"), Ok(99), "{first:?}");
        let error = w.refused("(import [a [a1]])");
        assert!(error.contains("overlap"), "control {first:?}: {error}");
        w.s.shutdown();
    }
}

// spec: spec/08-modules.md §8.3.6, §8.3.7, §8.4 — row 10, controls: accepted
// forms of several specs.
#[test]
fn accepted_forms_of_several_specs_bring_every_one() {
    for first in FIRST {
        for (form, answers) in [
            (
                "(import [a [a1] b [b1]])",
                &[("(a1)", 11), ("(b1)", 13)][..],
            ),
            ("(import [a [a1] a [a2]])", &[("(a1)", 11), ("(a2)", 12)]),
            ("(import [(a al) []])", &[("(al/a1)", 11)]),
            ("(import [a []])", &[("(a/a1)", 11)]),
            (
                "(export [(a al) [a1] b [b1]])",
                &[("(al/a1)", 11), ("(b1)", 13)],
            ),
        ] {
            let mut w = World::new(&[A, B], first);
            w.s.eval(form).unwrap();
            for (source, value) in answers {
                assert_eq!(
                    answer(&mut w.s, source),
                    Ok(*value),
                    "{form} {first:?}: {source}"
                );
            }
            w.s.shutdown();
        }
    }
}
