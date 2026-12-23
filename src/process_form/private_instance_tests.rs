//! The rows IN3 to IN6 of `design/typecheck/monomorphisation.md` §3.6.1: an
//! instance is private to the module that demanded it, so no import or export
//! carries one, and nothing that reaches one by its key needs it public.
//! `--run` and `--link` are held end to end by the IM1 and IN1 cells.

use std::path::Path;

use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
use cranelisp_types::{CodegenBehaviour, ModuleFullPath, Visibility};

/// Whether `name` is an instance's key. It and the expression wrapper are the
/// only names in a module's table that begin so.
fn is_instance(name: &str) -> bool {
    name.starts_with('(') && name != cranelisp_types::EXPRESSION_WRAPPER
}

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

impl World {
    fn new(files: &[(&str, &str)]) -> Self {
        let root = tempfile::tempdir().unwrap();
        for (module, source) in files {
            std::fs::write(root.path().join(format!("{module}.cl")), source).unwrap();
        }
        let s = open(root.path());
        World { root, s }
    }

    /// Start again, every module but `user` restored from the cache. `user`
    /// starts empty.
    fn restart(&mut self, before: impl FnOnce(&Path)) {
        self.s.wait_object_complete().unwrap();
        self.s.shutdown();
        let _ = std::fs::remove_file(self.root.path().join("user.cl"));
        before(self.root.path());
        self.s = open(self.root.path());
    }

    fn cached(&self, module: &str) -> bool {
        self.s.shared.scheduler.is_cached_module(&module.into())
    }

    fn answer(&mut self, source: &str) -> Result<i64, String> {
        match self.s.eval(source) {
            Ok(Some(mut result)) => {
                let value = result.value();
                result.release_program_result();
                Ok(value)
            }
            Ok(None) => Ok(0),
            Err(error) => Err(error.to_string()),
        }
    }

    /// The instances `module`'s table holds, with the visibility of each.
    fn instances(&self, module: &str) -> Vec<(String, Visibility)> {
        let table = self
            .s
            .shared
            .symbol_tables
            .get(&ModuleFullPath::from(module))
            .unwrap();
        table
            .all_symbols()
            .filter(|(name, _)| is_instance(name.as_ref()))
            .map(|(name, binding)| (name.to_string(), binding.visibility))
            .collect()
    }

    /// The instance keys among the names `module` holds or exposes.
    fn instance_names(&self, module: &str) -> Vec<String> {
        let table = self
            .s
            .shared
            .symbol_tables
            .get(&ModuleFullPath::from(module))
            .unwrap();
        table
            .all_name_candidates()
            .map(|(name, _)| name.to_string())
            .filter(|name| is_instance(name))
            .collect()
    }
}

const GEN: (&str, &str) = ("tr", "(defn gen [x] 1)\n");
const A: (&str, &str) = ("a", "(defn a1 [] (primitives/add-i64 (tr/gen 1) 10))\n");
const B: (&str, &str) = ("b", "(defn b1 [] (primitives/add-i64 (tr/gen 2) 12))\n");
const WILD: &str = "(import [a [*] b [*]])";
const SUM: &str = "(primitives/add-i64 (a1) (b1))";

/// A program in which modules that use one template meet in an import: its
/// name, its files and the import.
type Program = (
    &'static str,
    [(&'static str, &'static str); 3],
    &'static str,
);

const PROGRAMS: [Program; 5] = [
    ("a function", [GEN, A, B], WILD),
    (
        "a constructor",
        [
            ("tr", "(deftype (Opt a) Nn (Sm [:a v]))\n"),
            (
                "a",
                "(import [tr [Sm]])\n(defn a1 [] (let [v (Sm 1)] 11))\n",
            ),
            (
                "b",
                "(import [tr [Sm]])\n(defn b1 [] (let [v (Sm 1)] 13))\n",
            ),
        ],
        WILD,
    ),
    (
        "a clause of a family",
        [("tr", "(defn gen ([x] 1) ([x y] 2))\n"), A, B],
        WILD,
    ),
    (
        "the template's module and its user",
        [("tr", "(defn gen [x] 1)\n(defn own [] (gen 1))\n"), A, B],
        "(import [tr [*] a [*] b [b1]])",
    ),
    (
        "a module that exports another's names",
        [
            GEN,
            (
                "a",
                "(export [b [*]])\n(defn a1 [] (primitives/add-i64 (tr/gen 1) 10))\n",
            ),
            B,
        ],
        WILD,
    ),
];

// spec: spec/08-modules.md §8.3, §8.6.4 — row IN3: modules that use one
// template at one type are imported together, the importer's names hold no
// instance, and each twin that uses a result at a wrong type is refused for
// that. Fresh and from the cache.
#[test]
fn modules_that_share_an_instance_are_imported_together() {
    let mut faults = Vec::new();
    for (name, files, import) in PROGRAMS {
        let mut w = World::new(&files);
        for cached in [false, true] {
            let leg = format!("{name}, cached={cached}");
            if cached {
                w.restart(|_| {});
            }
            if let Err(error) = w.answer(import) {
                faults.push(format!("{leg}: {error}"));
                continue;
            }
            assert_eq!(w.cached("a"), cached, "{leg}: precondition");
            assert_eq!(w.answer(SUM), Ok(24), "{leg}");
            let wrong = w.answer("(primitives/str-len (a1))").unwrap_err();
            assert!(wrong.contains("mismatch"), "{leg}: {wrong}");
            assert_eq!(w.instance_names("user"), Vec::<String>::new(), "{leg}");
            let held = w.instances("a");
            assert!(!held.is_empty(), "{leg}: precondition: an instance");
            assert!(
                held.iter().all(|(_, seen)| *seen == Visibility::Private),
                "{leg}: {held:?}"
            );
        }
        w.s.shutdown();
    }
    assert!(faults.is_empty(), "{faults:#?}");
}

// spec: repl/spec/17-embedded-agent.md §17.5.2 — row IN3: the agent's list of
// a module's exports holds its own names and no instance.
#[cfg(feature = "agent")]
#[test]
fn the_agents_list_of_exports_holds_no_instance() {
    let mut w = World::new(&[GEN, A]);
    assert_eq!(w.answer("(a/a1)"), Ok(11));
    let context = w.s.harvest_context(&["a".to_string()], 4000);
    let exports = context
        .split_once("== module a exports ==\n")
        .and_then(|(_, rest)| rest.lines().next());
    assert_eq!(exports, Some("a1"), "{context}");
    w.s.shutdown();
}

// spec: spec/08-modules.md §8.6.4 — row IN4: two modules that each define a
// public function of one name at overlapping types are still refused.
#[test]
fn two_definitions_of_one_name_are_still_refused() {
    let mut w = World::new(&[
        ("a", "(defn g [x] 1)\n(defn a1 [] (g 1))\n"),
        ("b", "(defn g [x] 2)\n(defn b1 [] (g 1))\n"),
    ]);
    let error = w.answer(WILD).unwrap_err();
    assert!(
        error.contains("`g` names two declarations whose types overlap"),
        "{error}"
    );
    w.s.shutdown();
}

// spec: spec/08-modules.md §8.3; repl/spec/15-session-persistence.md §15.1 —
// row IN5: at the prompt the second import is a later turn, and the template
// redefined there answers with its new body.
#[test]
fn a_later_turns_import_and_a_redefined_template_answer() {
    let mut w = World::new(&[GEN, A, B]);
    for cached in [false, true] {
        if cached {
            w.restart(|_| {});
        }
        w.answer("(import [a [*]])").unwrap();
        w.answer("(import [b [*]])").unwrap();
        assert_eq!(w.answer(SUM), Ok(24), "cached={cached}");
        w.answer("(defn gen [x] 1)").unwrap();
        assert_eq!(w.answer("(gen 1)"), Ok(1), "cached={cached}");
        w.answer("(defn gen [x] 2)").unwrap();
        assert_eq!(w.answer("(gen 1)"), Ok(2), "cached={cached}");
        assert_eq!(w.answer(SUM), Ok(24), "cached={cached}: tr's own");
    }
    w.s.shutdown();
}

/// Put every instance of `module`'s stored table back to public, and its
/// schema to `schema` if one is given.
fn store_public_instances(root: &Path, module: &str, schema: Option<u32>) {
    let path = root
        .join(".cranelisp-cache")
        .join(format!("{module}.meta.json"));
    let mut meta: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
    let mut instances = 0;
    for (name, entry) in meta["symbols"].as_object_mut().unwrap() {
        if is_instance(name) {
            assert_eq!(entry["binding"]["visibility"], "Private", "{name}");
            entry["binding"]["visibility"] = "Public".into();
            instances += 1;
        }
    }
    assert!(instances > 0, "precondition: {module} stores an instance");
    if let Some(schema) = schema {
        meta["schema_version"] = schema.into();
    }
    std::fs::write(&path, meta.to_string()).unwrap();
}

/// The last schema whose tables hold public instances.
const PUBLIC_INSTANCE_SCHEMA: u32 = 49;

// spec: spec/08-modules.md §8.3; design/int/int.md §7 — row IN5: a table stored
// by the schema that held public instances is refused as stale and
// compiled again. Control: the same table under this schema is read, and then
// the import is refused, so the instances are what the step guards against.
#[test]
fn a_stored_table_with_public_instances_is_stale() {
    for schema in [Some(PUBLIC_INSTANCE_SCHEMA), None] {
        let mut w = World::new(&[GEN, A, B]);
        w.answer(WILD).unwrap();
        w.restart(|root| {
            for module in ["a", "b"] {
                store_public_instances(root, module, schema);
            }
        });
        let import = w.answer(WILD);
        match schema {
            Some(_) => {
                assert_eq!(import, Ok(0));
                assert!(!w.cached("a"), "a is compiled again");
                assert_eq!(w.answer(SUM), Ok(24));
            }
            None => assert!(import.unwrap_err().contains("overlap"), "control"),
        }
        w.s.shutdown();
    }
}

// spec: spec/09-macros.md §9.1, spec/08-modules.md §8.3 — row IN6: a public
// macro whose clause calls a generic function of a third module answers in a
// second module, fresh, from the cache, and with only its user changed. The
// instance stays private in the macro's module.
#[test]
fn a_public_macros_clause_reaches_its_private_instance() {
    const USER: &str = "(import [mac [m]])\n(defn u [] (m))\n";
    let mut w = World::new(&[
        ("dep", "(defn- own [x] x)\n(defn id [x] (own x))\n"),
        (
            "mac",
            "(import [dep [id]])\n(defmacro m [] (id (macros/SexpInt 24)))\n",
        ),
        ("c", USER),
    ]);
    assert_eq!(w.answer("(c/u)"), Ok(24));
    let held = w.instances("mac");
    assert!(!held.is_empty(), "precondition: an instance");
    assert!(
        held.iter().all(|(_, seen)| *seen == Visibility::Private),
        "{held:?}"
    );

    w.restart(|_| {});
    assert_eq!(w.answer("(c/u)"), Ok(24), "cached");
    assert!(w.cached("c"), "cached");

    let changed = USER.replace("(m)", "(primitives/add-i64 (m) 1)");
    w.restart(|root| std::fs::write(root.join("c.cl"), changed).unwrap());
    assert_eq!(w.answer("(c/u)"), Ok(25), "the user changed");
    assert!(w.cached("mac") && !w.cached("c"), "the user changed");
    assert_eq!(w.answer("(import [mac [*] dep [*]])"), Ok(0), "by wildcard");
    w.s.shutdown();
}
