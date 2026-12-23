//! The rows of `design/int/s130-src-defects.md` §31: the compiler keeps the
//! prompt's expression wrapper and a macro's clauses under names no program
//! can write, so every name a program writes is its own. `--run` and `--link`
//! are held end to end by the XN1 and XN2 cells.

use std::path::Path;

use cranelisp_types::{EXPRESSION_WRAPPER, ModuleFullPath, macro_clause_name};

use super::macro_clause::{
    AT_CHECKED_CLAUSES, MacroCheckpoint, MacroClauseEnv, compile_macro_checkpoint,
};
use crate::session_v4::CompilerSession;
use crate::session_v4::cached_start_tests::{Cache, answer, close, prompt};

const USER: &str = "user";

/// Every name `module`'s table holds.
fn names(s: &CompilerSession, module: &str) -> Vec<String> {
    s.shared
        .symbol_tables
        .get(&ModuleFullPath::from(module))
        .unwrap()
        .all_symbols()
        .map(|(name, _)| name.to_string())
        .collect()
}

fn file(root: &Path) -> String {
    std::fs::read_to_string(root.join("user.cl")).unwrap_or_default()
}

// spec: spec/01-lexical.md §1.4.1; repl/spec/15-session-persistence.md §15.4 —
// row 1: a program's own `__expr` is kept beside the expressions entered after
// it, is saved, and answers after a restart.
#[test]
fn a_programs_own_function_outlives_the_expressions_after_it() {
    let root = tempfile::tempdir().unwrap();
    let mut s = prompt(root.path(), Cache::On);
    for turn in [
        "(defn __expr [x] (primitives/add-i64 x 1))",
        "(defn u [] (__expr 5))",
    ] {
        assert_eq!(answer(&mut s, turn), Ok(0), "{turn}");
    }
    assert!(file(root.path()).contains("(defn __expr "));
    for leg in ["entered", "restarted"] {
        assert_eq!(answer(&mut s, "(__expr 1)"), Ok(2), "{leg}");
        assert_eq!(answer(&mut s, "41"), Ok(41), "{leg}");
        assert_eq!(answer(&mut s, "(u)"), Ok(6), "{leg}");
        assert!(
            names(&s, USER).contains(&EXPRESSION_WRAPPER.to_string()),
            "{leg}"
        );
        close(s);
        s = prompt(root.path(), Cache::On);
    }
    s.shutdown();
}

// spec: repl/spec/18-redefinition.md §18.1; repl/spec/15-session-persistence.md
// §15.2.1 — row 2: a program's own `__macro_f` is redefined as any function
// is: refused with a caller of its old type, replaced at the same type.
#[test]
fn a_programs_own_macro_like_name_is_checked_when_redefined() {
    let root = tempfile::tempdir().unwrap();
    let mut s = prompt(root.path(), Cache::On);
    answer(&mut s, "(defn __macro_f [] 1)").unwrap();
    answer(&mut s, "(defn u [] (primitives/add-i64 (__macro_f) 1))").unwrap();
    let before = file(root.path());
    let refusal = answer(&mut s, "(defn __macro_f [] \"s\")").unwrap_err();
    assert!(
        refusal.contains("blocking dependents") && refusal.contains("user/u"),
        "{refusal}"
    );
    assert_eq!(answer(&mut s, "(u)"), Ok(2));
    assert_eq!(file(root.path()), before);
    close(s);

    let mut s = prompt(root.path(), Cache::On);
    assert_eq!(answer(&mut s, "(u)"), Ok(2), "restarted");
    answer(&mut s, "(defn __macro_f [] 3)").unwrap();
    assert_eq!(answer(&mut s, "(u)"), Ok(4), "the same type");
    close(s);
}

// spec: spec/09-macros.md §9.1 — row 2: a function named as clause 0 of macro
// `m` once was, entered before and after the macro, is beside it and not in it.
#[test]
fn a_programs_own_clause_like_name_stands_beside_the_macro() {
    const MACRO: &str = "(defmacro m [x] x)";
    const FUNCTION: &str = "(defn __macro_m_clause_0 [] 9)";
    for turns in [[MACRO, FUNCTION], [FUNCTION, MACRO]] {
        let root = tempfile::tempdir().unwrap();
        let mut s = prompt(root.path(), Cache::On);
        for turn in turns {
            answer(&mut s, turn).unwrap();
        }
        for leg in ["entered", "restarted"] {
            assert_eq!(answer(&mut s, "(__macro_m_clause_0)"), Ok(9), "{leg}");
            assert_eq!(answer(&mut s, "(m 3)"), Ok(3), "{leg}");
            close(s);
            s = prompt(root.path(), Cache::On);
        }
        s.shutdown();
    }
}

// spec: repl/spec/03-slash-commands.md §3.3, §3.5; repl/spec/05-error-presentation.md
// §5.1 — row 3: no listing, saved file or error shows a name of the compiler's.
#[test]
fn no_text_shows_a_name_of_the_compilers() {
    let root = tempfile::tempdir().unwrap();
    let mut s = prompt(root.path(), Cache::On);
    answer(&mut s, "(defmacro m [x] x)").unwrap();
    answer(&mut s, "(defn __expr [] 1)").unwrap();
    assert_eq!(answer(&mut s, "(m 3)"), Ok(3));
    assert!(names(&s, USER).contains(&EXPRESSION_WRAPPER.to_string()));
    for (what, text) in [
        ("/list", s.handle_list("")),
        ("/exports", s.handle_exports(USER)),
        ("the file", file(root.path())),
    ] {
        assert!(
            !text.contains(EXPRESSION_WRAPPER) && !text.contains("(macro "),
            "{what}: {text}"
        );
        assert!(
            text.contains("__expr"),
            "{what} shows the program's: {text}"
        );
    }
    answer(&mut s, "(deftrait Zed (zed [] self))").unwrap();
    assert_eq!(
        answer(&mut s, "(zed)").unwrap_err(),
        "type error at 0..5: ambiguous type: the return-type-polymorphic call to `zed` \
         selects no impl — no argument, annotation, or context pins its return type; add a \
         `:Type` annotation to disambiguate (spec §3.11)"
    );
    assert_eq!(
        answer(&mut s, "(defmacro bad [] (helper))").unwrap_err(),
        "type error at 18..24: macro `bad`: undefined variable: helper — macro expansion may not reference \
         same-module non-macro definitions; define `helper` in a dependency module (or import it)"
    );
    close(s);
}

// spec: spec/08-modules.md §8.3 — a module where an expression was entered
// exports no wrapper: two of them are imported together by wildcard.
#[test]
fn an_expression_entered_in_a_module_is_not_imported_from_it() {
    let root = tempfile::tempdir().unwrap();
    for (module, source) in [("a", "(defn fa [] 1)\n"), ("b", "(defn fb [] 2)\n")] {
        std::fs::write(root.path().join(format!("{module}.cl")), source).unwrap();
    }
    let mut s = prompt(root.path(), Cache::On);
    for module in ["a", "b"] {
        assert_eq!(s.handle_mod(module), None);
        assert_eq!(answer(&mut s, "3"), Ok(3));
        assert!(names(&s, module).contains(&EXPRESSION_WRAPPER.to_string()));
    }
    assert_eq!(s.handle_mod(USER), None);
    answer(&mut s, "(import [a [*] b [*]])").unwrap();
    assert_eq!(
        answer(&mut s, "(primitives/add-i64 (fa) (fb))"),
        Ok(3),
        "the wrapper of each module is its own"
    );
    s.shutdown();
}

// spec: repl/spec/18-redefinition.md §18.1 — row 5: expressions of alternating
// type, and a macro given another body, take no new slot for
// what the compiler keeps.
#[test]
fn a_hundred_expressions_take_one_slot() {
    let root = tempfile::tempdir().unwrap();
    let mut s = prompt(root.path(), Cache::On);
    let slot = |s: &mut CompilerSession, name: &str| {
        s.eval(&format!("(defn {name} [] 1)")).unwrap();
        let table = s.shared.symbol_tables.get(USER).unwrap();
        assert!(table.retired_slots().is_empty(), "{name}");
        table.get(name).unwrap().callable_got_slot().unwrap()
    };
    s.eval("1").unwrap();
    let first = slot(&mut s, "a");
    for turn in 0..100 {
        s.eval(if turn % 2 == 0 { "\"s\"" } else { "1" }).unwrap();
    }
    assert_eq!(slot(&mut s, "b"), first + 1);
    s.eval("(defmacro m [] `1)").unwrap();
    let macro_first = slot(&mut s, "c");
    for clause in ["[] `2", "[] `\"s\"", "[] (quote x)"] {
        s.eval(&format!("(defmacro m {clause})")).unwrap();
    }
    assert_eq!(slot(&mut s, "d"), macro_first + 1);
    s.shutdown();
}

/// The schema of the last commit whose tables hold the two old names.
const OLD_NAME_SCHEMA: u32 = 44;

// spec: design/int/int.md §7 — row 6: a table stored by the schema that held
// the old names is refused as stale and its module compiled from source.
// Control: the same table under this schema is read, names and all.
#[test]
fn a_stored_table_with_the_old_names_is_stale() {
    use cranelisp_backend::cache::manifest::{hash_source, read_manifest, write_manifest};
    const OLD: [&str; 2] = ["__expr", "__macro_m_clause_0"];
    const SOURCE: &str = "(defn f [] 7)\n";
    for schema in [Some(OLD_NAME_SCHEMA), None] {
        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("b.cl");
        let holding: String = OLD.map(|old| format!("(defn {old} [] 1)\n")).concat();
        std::fs::write(&path, format!("{SOURCE}{holding}")).unwrap();
        let mut s = prompt(root.path(), Cache::On);
        assert_eq!(answer(&mut s, "(b/f)"), Ok(7));
        close(s);

        // The table holds names its file does not give, as an old one did.
        std::fs::write(&path, SOURCE).unwrap();
        let cache = root.path().join(".cranelisp-cache");
        let mut manifest = read_manifest(&cache).unwrap();
        manifest.modules.get_mut("b").unwrap().source_hash = hash_source(SOURCE);
        write_manifest(&cache, &manifest).unwrap();
        if let Some(schema) = schema {
            let path = cache.join("b.meta.json");
            let mut meta: serde_json::Value =
                serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
            meta["schema_version"] = schema.into();
            std::fs::write(&path, meta.to_string()).unwrap();
        }

        let mut s = prompt(root.path(), Cache::On);
        assert_eq!(answer(&mut s, "(b/f)"), Ok(7), "{schema:?}");
        let read = schema.is_none();
        assert_eq!(
            s.shared.scheduler.is_cached_module(&"b".into()),
            read,
            "{schema:?}"
        );
        for old in OLD {
            assert_eq!(names(&s, "b").contains(&old.to_string()), read, "{old}");
        }
        s.shutdown();
    }
}

/// Compile and publish the macro `source` writes as its form's checkpoint
/// does. The second result is every name the table its clauses were checked
/// in holds, or `None` if no clause was checked.
fn checkpoint(s: &CompilerSession, source: &str) -> (Result<(), String>, Option<Vec<String>>) {
    let [form] = &cranelisp_frontend::parse(source).unwrap()[..] else {
        panic!("one form");
    };
    let info = cranelisp_frontend::parse_defmacro(form).unwrap();
    let shared = &s.shared;
    let empty = crate::scheduler::SourceContinuation::source(Vec::new());
    let readiness = shared.scheduler.readiness_observation();
    let attempt = super::ExpandedPrefix::resuming(&empty, readiness).attempt;
    let env = MacroClauseEnv {
        symbol_tables: &shared.symbol_tables,
        module_aliases: &shared.module_aliases,
        prelude_fallback: &shared.prelude_fallback,
        shared_state: Some(shared),
        registration: None,
    };
    let seen = std::rc::Rc::new(std::cell::RefCell::new(None));
    let held = std::rc::Rc::clone(&seen);
    AT_CHECKED_CLAUSES.set(Some(Box::new(move |table| {
        let names = table.all_symbols().map(|(name, _)| name.to_string());
        *held.borrow_mut() = Some(names.collect());
    })));
    let result = compile_macro_checkpoint(&env, &USER.into(), &info, form, None, &attempt, None);
    AT_CHECKED_CLAUSES.set(None);
    let result = match result {
        Ok(MacroCheckpoint::Published) => Ok(()),
        Ok(_) => Err("not published".to_string()),
        Err(error) => Err(error.to_string()),
    };
    (result, seen.take())
}

const TWO_CLAUSES: &str = "(defmacro two ([] `20) ([x] `(primitives/add-i64 ~x 1)))";

// spec: spec/09-macros.md §9.1, §9.5 — row 7, row DN6 of
// `design/frontend/binder-head-reject.md` §7: each clause is checked under its
// own name and answers for its own arity, beside a program's own function of
// the name every built clause starts with.
#[test]
fn each_clause_answers_under_its_position() {
    const OWN: &str = "(defn macro-clause [] 9)";
    for turns in [[OWN, TWO_CLAUSES], [TWO_CLAUSES, OWN]] {
        let root = tempfile::tempdir().unwrap();
        let mut s = prompt(root.path(), Cache::On);
        for turn in turns {
            answer(&mut s, turn).unwrap();
        }
        let (published, checked) = checkpoint(&s, TWO_CLAUSES);
        assert_eq!(published, Ok(()));
        let mut checked = checked.unwrap();
        checked.retain(|name| name.contains("macro"));
        checked.sort();
        assert_eq!(
            checked,
            [0, 1].map(|index| macro_clause_name("two", index).to_string())
        );
        for leg in ["entered", "restarted"] {
            assert_eq!(answer(&mut s, "(two)"), Ok(20), "{leg}");
            assert_eq!(answer(&mut s, "(two 4)"), Ok(5), "{leg}");
            assert_eq!(answer(&mut s, "(macro-clause)"), Ok(9), "{leg}");
            let held = names(&s, USER);
            assert!(!held.iter().any(|n| n.starts_with("(macro ")), "{held:?}");
            close(s);
            s = prompt(root.path(), Cache::On);
        }
        s.shutdown();
    }
}
