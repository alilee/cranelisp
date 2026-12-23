// Stamping as an expansion returns (`design/int/expansion-qualification-scope.md`
// §5.2, rows 1 and 2 through a session; the caller-text cases E1–E5 of §2.7):
// a template's own symbol carries `Module` of its macro's module, and the
// caller's text keeps its scope. Expansions are read back with each `Module`
// symbol marked `name@module`.

use crate::session_v4::{CompilerSession, RunMode, SessionSettings};

const HOME: &str = "\
(import [primitives [add-i64]])
(defmacro pass [x] x)
(defmacro inc [x] `(add-i64 ~x 1))
(defmacro rebuild [x] (match x [(macros/SexpSym s) (macros/SexpSym s) _ x]))
(defmacro construct [x] `(~(macros/SexpSym \"add-i64\") ~x))
(defmacro inner [y] `(add-i64 ~y 1))
(defmacro outer [x] `(b/inner ~x))
";

/// A second home whose template passes its own symbol through `b`'s macro.
const OTHER: &str = "(defmacro wrap [] '(b/pass seven))\n";

fn marked(sexp: &cranelisp_types::Sexp) -> String {
    use cranelisp_types::{ReferenceScope, Sexp};
    match sexp {
        Sexp::Symbol(name, _, ReferenceScope::Module(module)) => format!("{name}@{module}"),
        Sexp::List(children, _) => {
            format!(
                "({})",
                children.iter().map(marked).collect::<Vec<_>>().join(" ")
            )
        }
        other => other.format_flat(),
    }
}

/// The flat expansion of each form, through one session whose home module is
/// [`HOME`].
fn expansions(forms: &[&str]) -> Vec<String> {
    let dir = tempfile::tempdir().unwrap();
    let settings = SessionSettings {
        no_color: true,
        no_cache: true,
        codegen_behaviour: cranelisp_types::CodegenBehaviour::InMemoryAndObject,
        priority_workers: 1,
        nice_workers: 0,
        run_mode: RunMode::Repl,
    };
    let mut session = CompilerSession::new(settings, dir.path().to_path_buf(), "user").unwrap();
    session.set_lib_dirs(Vec::new());
    session
        .register_module_with_source("b", HOME, &dir.path().join("b.cl"))
        .unwrap();
    session
        .register_module_with_source("h", OTHER, &dir.path().join("h.cl"))
        .unwrap();
    let flat = forms
        .iter()
        .map(|form| marked(&session.expand_form_sexp(form).unwrap()))
        .collect();
    session.shutdown();
    flat
}

// spec: spec/08-modules.md §8.6.1; expansion-qualification-scope.md §2.7 E1 —
// an argument the macro returns keeps the caller's scope.
#[test]
fn returned_argument_keeps_the_callers_scope() {
    assert_eq!(expansions(&["(b/pass (add-i64 1 2))"]), ["(add-i64 1 2)"]);
}

// spec: spec/09-macros.md §9.3.4; expansion-qualification-scope.md §2.7 E2 —
// the template's reference is stamped and the spliced argument spelled the
// same is not.
#[test]
fn template_reference_stamped_beside_the_callers_argument() {
    assert_eq!(
        expansions(&["(b/inc (add-i64 1 2))"]),
        ["(add-i64@b (add-i64 1 2) 1)"]
    );
}

// spec: expansion-qualification-scope.md §2.7 E3 — a symbol rebuilt around the
// argument's own string is the caller's.
#[test]
fn symbol_rebuilt_around_argument_string_keeps_the_callers_scope() {
    assert_eq!(expansions(&["(b/rebuild add-i64)"]), ["add-i64"]);
}

// spec: expansion-qualification-scope.md §2.7 E4 — a symbol the macro
// constructs is the macro's, even when an argument has its spelling.
#[test]
fn constructed_symbol_spelled_like_argument_is_stamped() {
    assert_eq!(
        expansions(&["(b/construct add-i64)"]),
        ["(add-i64@b add-i64)"]
    );
}

// spec: expansion-qualification-scope.md §2.7 E5 — caller text passed through
// an inner macro of the same home module keeps its scope; the inner
// template's reference is stamped.
#[test]
fn caller_text_keeps_its_scope_through_nested_home_macro() {
    assert_eq!(
        expansions(&["(b/outer (add-i64 1 2))"]),
        ["(add-i64@b (add-i64 1 2) 1)"]
    );
}

// spec: spec/09-macros.md §9.8; expansion-qualification-scope.md §5.2 — a
// template symbol passed through another module's macro keeps its own
// defining module.
#[test]
fn a_template_symbol_passed_through_an_inner_macro_keeps_its_module() {
    assert_eq!(expansions(&["(h/wrap)"]), ["seven@h"]);
}
