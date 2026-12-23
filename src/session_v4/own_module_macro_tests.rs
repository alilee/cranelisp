//! The rows of `design/int/s130-src-defects.md` §34 (MC1): the prompt refuses
//! a macro that uses its own module's non-macro definitions while it expands,
//! as a file does, at its `defmacro`; generated code stays accepted.

use std::path::Path;

use super::cached_start_tests::{Cache, answer, close, prompt, session};
use super::*;

const IMPORT: &str = "(import [macros [*]])\n";
const H: &str = "(defn h [x] :macros/Sexp x)\n";
const REST: &str = "macro expansion may not reference same-module non-macro definitions";

/// The refusal of `name`, as the checkpoint words it.
fn refusal(head: &str, name: &str) -> String {
    format!("macro `m`: {head} — {REST}; define `{name}` in a dependency module (or import it)")
}

/// A prompt over `user.cl` holding `text`.
fn at(root: &Path, text: &str) -> CompilerSession {
    std::fs::write(root.join("user.cl"), text).unwrap();
    prompt(root, Cache::On)
}

/// The error of a start over `user.cl` holding `text`, as `--run` meets it.
fn file_error(text: &str) -> String {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("user.cl"), text).unwrap();
    let mut s = session(root.path(), RunMode::Repl, Cache::Off);
    let started = s.register_module("user");
    let started = started.and_then(|()| s.wait_inmem_complete().map_err(Into::into));
    s.shutdown();
    started.expect_err("the file does not compile").to_string()
}

// spec: spec/09-macros.md §9.3.4 — §34 row 1: `h` is accepted; `m`, whose
// body calls `h`, is refused at its `defmacro` with the text a file gives,
// naming `m` and `h`, and is not saved; the next starts are clean.
#[test]
fn a_macro_calling_its_modules_function_is_refused_as_in_a_file() {
    let root = tempfile::tempdir().unwrap();
    let mut s = at(root.path(), IMPORT);
    assert_eq!(answer(&mut s, H), Ok(0));
    let typed = "(defmacro m [a] (h a))";
    let error = answer(&mut s, typed).expect_err("m is refused");
    let expected = refusal("undefined variable: h", "h");
    assert!(error.contains(&expected), "{error}");
    let file = file_error(&format!("{IMPORT}{H}{typed}\n"));
    let message = |text: &str| text[text.find("macro `m`").unwrap_or(0)..].to_string();
    assert_eq!(message(&error), message(&file), "prompt against file");
    assert!(answer(&mut s, "(m 3)").is_err(), "m is undefined");
    let saved = std::fs::read_to_string(root.path().join("user.cl")).unwrap();
    assert!(
        saved.contains("(defn h") && !saved.contains("defmacro"),
        "{saved}"
    );
    close(s);
    for cache in [Cache::On, Cache::Off] {
        let mut s = prompt(root.path(), cache);
        assert!(!s.is_locked());
        assert!(answer(&mut s, "(h (SexpInt 1))").is_ok(), "{cache:?}");
        close(s);
    }
}

/// `before` entered, then `typed`: the refusal, and the file's bytes before
/// and after it.
fn refused_after(before: &[&str], typed: &str) -> (String, String, String) {
    let root = tempfile::tempdir().unwrap();
    let mut s = at(root.path(), IMPORT);
    for form in before {
        assert_eq!(answer(&mut s, form).map(|_| ()), Ok(()), "{form}");
    }
    let held = std::fs::read_to_string(root.path().join("user.cl")).unwrap();
    let error = answer(&mut s, typed)
        .err()
        .unwrap_or_else(|| format!("accepted: {typed}"));
    let after = std::fs::read_to_string(root.path().join("user.cl")).unwrap();
    close(s);
    (error, held, after)
}

// spec: spec/09-macros.md §9.3.4 — §34 row 2: each other use of the module's
// own definitions is refused at the `defmacro`, and the file keeps its bytes:
// a function as a value, by its full name, generic; a constructor, a pattern,
// a type in an annotation, a field accessor of an own type; an own trait's
// method on an imported type.
#[test]
fn each_use_of_the_modules_own_definitions_is_refused() {
    const BX: &str = "(deftype Bx [:macros/Sexp val])";
    const SH: [&str; 2] = [
        "(deftrait Sh (sh [x] macros/Sexp))",
        "(impl Sh macros/Sexp (defn sh [x] x))",
    ];
    let legs: Vec<(Vec<&str>, &str, String)> = vec![
        (
            vec![H],
            "(defmacro m [a] (let [f h] (f a)))",
            refusal("undefined variable: h", "h"),
        ),
        (
            vec![H],
            "(defmacro m [a] (user/h a))",
            refusal("undefined variable: h", "h"),
        ),
        (
            vec!["(defn g [x] x)"],
            "(defmacro m [a] (g a))",
            refusal("undefined variable: g", "g"),
        ),
        (
            vec![BX],
            "(defmacro m [a] (Bx.val (Bx a)))",
            refusal("undefined variable: Bx.val", "Bx.val"),
        ),
        (
            vec![BX],
            "(defmacro m [a] (match (Bx a) [(Bx v) v]))",
            refusal("unknown type `Bx`", "Bx"),
        ),
        (
            vec![BX],
            "(defmacro m [a] (let [f (fn [b] (Bx.val b))] a))",
            refusal("unknown type `Bx`", "Bx"),
        ),
        (
            SH.to_vec(),
            "(defmacro m [a] (sh a))",
            refusal("no impl of trait user/Sh for type macros/Sexp", "sh"),
        ),
    ];
    let mut wrong = Vec::new();
    for (before, typed, expected) in legs {
        let (error, held, after) = refused_after(&before, typed);
        if !error.contains(&expected) || !error.contains(REST) || held != after {
            wrong.push(format!("{typed}: {error}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

// spec: spec/09-macros.md §9.3.4 — §34 row 2: a refused new body leaves the
// earlier `m` live, and the file's bytes unchanged.
#[test]
fn a_refused_body_keeps_the_earlier_macro() {
    let root = tempfile::tempdir().unwrap();
    let mut s = at(root.path(), IMPORT);
    assert_eq!(answer(&mut s, "(defmacro m [a] a)"), Ok(0));
    assert_eq!(answer(&mut s, H), Ok(0));
    let held = std::fs::read_to_string(root.path().join("user.cl")).unwrap();
    let error = answer(&mut s, "(defmacro m [a] (h a))").expect_err("refused");
    assert!(
        error.contains(&refusal("undefined variable: h", "h")),
        "{error}"
    );
    assert_eq!(answer(&mut s, "(m 3)"), Ok(3));
    let after = std::fs::read_to_string(root.path().join("user.cl")).unwrap();
    assert_eq!(after, held);
    close(s);
}

// spec: spec/09-macros.md §9.3.4 — §34 row 3: generated code and names that
// are not the module's stay accepted: a template naming an own function,
// before and after it; a parameter or a `let` with an own function's name;
// and each again after a restart.
#[test]
fn generated_code_and_shadowed_names_are_accepted() {
    const HI: &str = "(defn hi [x] x)";
    let legs: [(&[&str], &str, &str); 4] = [
        (&[HI], "(defmacro m [a] `(hi ~a))", "(m 3)"),
        (&[], "(defmacro m [a] `(hi ~a))", "(m 3)"),
        (&[H], "(defmacro m [h] h)", "(m 3)"),
        (&[H], "(defmacro m [a] (let [h a] h))", "(m 3)"),
    ];
    let mut wrong = Vec::new();
    for (before, typed, call) in legs {
        let root = tempfile::tempdir().unwrap();
        let mut s = at(root.path(), IMPORT);
        for form in before {
            assert_eq!(answer(&mut s, form), Ok(0), "{form}");
        }
        let accepted = answer(&mut s, typed);
        if before.is_empty() {
            assert_eq!(answer(&mut s, HI), Ok(0));
        }
        let value = answer(&mut s, call);
        close(s);
        let mut s = prompt(root.path(), Cache::On);
        let restarted = answer(&mut s, call);
        close(s);
        if accepted != Ok(0) || value != Ok(3) || restarted != Ok(3) {
            wrong.push(format!("{typed}: {accepted:?} {value:?} {restarted:?}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

// spec: spec/09-macros.md §9.3.4 — §34 row 5: in a module entered by `/mod`
// the macro is refused the same, and that module's file keeps its bytes.
#[test]
fn a_module_entered_by_mod_refuses_it_too() {
    let root = tempfile::tempdir().unwrap();
    std::fs::create_dir(root.path().join("user")).unwrap();
    let aa = format!("{IMPORT}{H}");
    std::fs::write(root.path().join("user/aa.cl"), &aa).unwrap();
    let mut s = at(root.path(), "(mod aa)\n");
    let _ = s.handle_mod("user.aa");
    assert_eq!(s.current_repl_module.as_ref(), "user.aa");
    assert!(
        answer(&mut s, "(h (SexpInt 1))").is_ok(),
        "h is defined here"
    );
    let error = answer(&mut s, "(defmacro m [a] (h a))").expect_err("refused");
    assert!(
        error.contains(&refusal("undefined variable: h", "h")),
        "{error}"
    );
    let after = std::fs::read_to_string(root.path().join("user/aa.cl")).unwrap();
    assert_eq!(after, aa);
    close(s);
}

// spec: spec/09-macros.md §9.3.4 — §34 row 3: an imported generic helper used
// at a type of `macros` is accepted, though its instance is stored in the
// macro's module; also after a restart.
#[test]
fn an_imported_generic_helper_is_accepted() {
    let root = tempfile::tempdir().unwrap();
    std::fs::create_dir(root.path().join("user")).unwrap();
    std::fs::write(root.path().join("user/lib.cl"), "(defn idg [x] x)\n").unwrap();
    let mut s = at(
        root.path(),
        &format!("(mod lib)\n{IMPORT}(import [user.lib [idg]])\n"),
    );
    assert_eq!(answer(&mut s, "(defmacro m [a] (idg a))"), Ok(0));
    assert_eq!(answer(&mut s, "(m 3)"), Ok(3));
    close(s);
    let mut s = prompt(root.path(), Cache::On);
    assert_eq!(answer(&mut s, "(m 3)"), Ok(3));
    close(s);
}

// spec: spec/09-macros.md §9.3.4 — §34 row 2: an own `impl` of an imported
// generic trait, reached through its method, is refused naming the authored
// trait, type and method, never an internal instance.
#[test]
fn an_own_impl_of_an_imported_generic_trait_is_named_as_written() {
    let root = tempfile::tempdir().unwrap();
    std::fs::create_dir(root.path().join("user")).unwrap();
    let lib =
        format!("{IMPORT}(deftype (Box a) (Bx [:a v]))\n(deftrait G (gg [self] primitives/Int))\n");
    std::fs::write(root.path().join("user/lib.cl"), lib).unwrap();
    let mut s = at(
        root.path(),
        &format!("(mod lib)\n{IMPORT}(import [user.lib [*]])\n"),
    );
    let implemented = answer(&mut s, "(impl G (Box a) (defn gg [b] 1))");
    assert_eq!(implemented.map(|_| ()), Ok(()));
    let typed = "(defmacro m [a] (let [n (gg (Bx a))] a))";
    let error = answer(&mut s, typed).expect_err("refused");
    let expected = refusal("no impl of trait user.lib/G for type user.lib/Box", "gg");
    assert!(error.contains(&expected), "{error}");
    close(s);
}
