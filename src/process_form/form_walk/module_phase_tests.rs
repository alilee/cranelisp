//! Row 8 of `design/int/expansion-qualification-scope.md` §5.9: a
//! module-phase declaration in a macro's output is refused at the written
//! call (§5.5; language §2.1, §8.12.1), at the prompt and from a file.

use std::path::Path;

use cranelisp_types::{CodegenBehaviour, CranelispError, Span};

use crate::session_v4::{CompilerSession, RunMode, SessionSettings};

const DECLARATIONS: [(&str, &str); 5] = [
    ("import", "(import [h [seven]])"),
    ("export", "(export [h [seven]])"),
    ("mod", "(mod child)"),
    ("mod-", "(mod- child)"),
    ("platform", "(platform stdio)"),
];

fn repl_session(root: &Path) -> CompilerSession {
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

/// The macros under test: `mm` emits `declaration`, alone or beside a `defn`
/// in a nested `begin`; through an inner macro `inn` when `inner`.
fn macros(declaration: &str, nested: bool, inner: bool) -> String {
    let emitted = if nested {
        format!("(begin (defn emitted [] 7) (begin {declaration}))")
    } else {
        declaration.to_string()
    };
    if inner {
        format!("(defmacro inn [] '{emitted})\n(defmacro mm [] '(inn))")
    } else {
        format!("(defmacro mm [] '{emitted})")
    }
}

/// The refusal names the declaration's head, the macro whose output held it
/// and the written call's macro, and cites the rule.
fn assert_refusal(label: &str, error: &CranelispError, head: &str, inner: bool) {
    let text = error.to_string();
    let named = format!("`({head} ");
    let source = if inner { "user/inn" } else { "user/mm" };
    assert!(
        text.contains("module-phase declaration")
            && text.contains(&named)
            && text.contains(source)
            && text.contains("user/mm")
            && text.contains("§8.12.1"),
        "{label}: refused as a module-phase declaration in a macro's output: {text}"
    );
}

// spec: language §2.1, §8.12.1; design/int/expansion-qualification-scope.md
// §5.5 — at the prompt, every head, alone and inside a nested emitted
// `begin`, directly and through an inner macro, is refused at the written
// call, and nothing the call emitted is defined.
#[test]
fn an_emitted_module_phase_declaration_is_refused_at_the_prompt() {
    for (head, declaration) in DECLARATIONS {
        for nested in [false, true] {
            for inner in [false, true] {
                let label = format!("{head}, nested={nested}, inner={inner}");
                let root = tempfile::tempdir().unwrap();
                let mut s = repl_session(root.path());
                for line in macros(declaration, nested, inner).lines() {
                    s.eval(line)
                        .unwrap_or_else(|e| panic!("{label}: `{line}` evaluates: {e}"));
                }
                let error = s
                    .eval("(mm)")
                    .err()
                    .unwrap_or_else(|| panic!("{label}: (mm) is refused"));
                assert_refusal(&label, &error, head, inner);
                assert_eq!(
                    error.span(),
                    Span::new(0, 4),
                    "{label}: located at the written call: {error}"
                );
                assert!(
                    s.eval("(emitted)").is_err(),
                    "{label}: nothing the call emitted is built"
                );
                assert!(!s.is_locked(), "{label}: the session is unlocked");
                s.shutdown();
            }
        }
    }
}

// spec: language §2.1, §8.12.1; design/int/expansion-qualification-scope.md
// §5.5 — from a file, the same refusal, in place of the top-level expression
// refusal the emitted form used to meet.
#[test]
fn an_emitted_module_phase_declaration_is_refused_from_a_file() {
    for (head, declaration) in DECLARATIONS {
        for nested in [false, true] {
            for inner in [false, true] {
                let label = format!("{head}, nested={nested}, inner={inner}");
                let root = tempfile::tempdir().unwrap();
                let source = format!("{}\n(mm)\n", macros(declaration, nested, inner));
                let call = source.rfind("(mm)").unwrap() as u32;
                std::fs::write(root.path().join("user.cl"), source).unwrap();
                let mut s = repl_session(root.path());
                let started = s
                    .register_module("user")
                    .and_then(|_| s.wait_inmem_complete().map_err(CranelispError::from));
                let error = started
                    .err()
                    .unwrap_or_else(|| panic!("{label}: the load is refused"));
                assert_refusal(&label, &error, head, inner);
                assert!(
                    !error.to_string().contains("top-level expression"),
                    "{label}: not the expression refusal: {error}"
                );
                assert_eq!(
                    error.span(),
                    Span::new(call, call + 4),
                    "{label}: located at the written call: {error}"
                );
                s.shutdown();
            }
        }
    }
}

// spec: design/int/expansion-qualification-scope.md §5.5, *Not covered* —
// negative leg: `import` as an ordinary symbol argument of an emitted call is
// no declaration, and the call is built. (It is quoted data: language §2.9
// reserves `import`, so no definition may carry the name.)
#[test]
fn an_emitted_call_with_an_import_argument_is_not_refused() {
    let root = tempfile::tempdir().unwrap();
    let mut s = repl_session(root.path());
    for line in ["(defn f [x] 7)", "(defmacro mm [] '(f (quote import)))"] {
        s.eval(line)
            .unwrap_or_else(|e| panic!("`{line}` evaluates: {e}"));
    }
    let value = s
        .eval("(mm)")
        .unwrap_or_else(|e| panic!("(mm) is built: {e}"))
        .map(|result| result.value());
    assert_eq!(value, Some(7));
    s.shutdown();
}

/// A module `h` that defines `begin`, which language §2.9 does not reserve,
/// so the rewrite turns its emitted `(begin … (import 7))` into the call
/// `(h/begin …)` for a caller that does not, and only the clause's own output
/// still shows the declaration (§5.5, *Placement against today's rewrite*).
/// `h` cannot define `import` itself: the frontend refuses every §2.9
/// reserved word as a definition name, which closed the original bypass
/// through `(defn import …)`.
const DEFINES_BEGIN: &str = "\
(defn begin [x] x)
(defmacro mm [] '(begin (defn emitted [] 7) (import 7)))
(defmacro nested [] '(begin (defn emitted [] 7) (begin (import 7))))
(defmacro mi [] '(import 7))
(defmacro qq [] '(h/import 7))
";

// spec: language §2.1, §8.12.1; design/int/expansion-qualification-scope.md
// §5.5 — a foreign macro's emitted declaration is refused, though the
// rewrite has made the `begin` holding it an ordinary call, at the prompt and
// from a file; alone, as a member, and in a nested `begin`.
#[test]
fn a_foreign_macros_emitted_declaration_is_refused_though_the_rewrite_hides_its_begin() {
    for call in ["(h/mm)", "(h/nested)", "(h/mi)"] {
        for from_file in [false, true] {
            let label = format!("{call}, from_file={from_file}");
            let root = tempfile::tempdir().unwrap();
            std::fs::write(root.path().join("h.cl"), DEFINES_BEGIN).unwrap();
            let mut s = repl_session(root.path());
            let error = if from_file {
                std::fs::write(root.path().join("user.cl"), format!("{call}\n")).unwrap();
                s.register_module("user")
                    .and_then(|_| s.wait_inmem_complete().map_err(CranelispError::from))
                    .err()
            } else {
                s.eval(call).err()
            };
            let error = error.unwrap_or_else(|| panic!("{label}: the call is refused"));
            let text = error.to_string();
            assert!(
                text.contains("module-phase declaration `(import 7)`")
                    && text.contains(&format!("`h/{}`", &call[3..call.len() - 1])),
                "{label}: refused as an emitted declaration: {text}"
            );
            assert_eq!(
                error.span(),
                Span::new(0, call.len() as u32),
                "{label}: located at the written call: {error}"
            );
            if !from_file {
                assert!(s.eval("(emitted)").is_err(), "{label}: nothing is built");
            }
            s.shutdown();
        }
    }
}

// spec: design/int/expansion-qualification-scope.md §5.5 — negative leg: a
// template that writes the qualified head `h/import` itself is no
// declaration; only the clause's own spelling is read. Nothing can be named
// `import` (§2.9), so the call fails as an ordinary reference, not as this
// refusal.
#[test]
fn a_template_written_qualified_head_is_no_declaration() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("h.cl"), DEFINES_BEGIN).unwrap();
    let mut s = repl_session(root.path());
    let Err(error) = s.eval("(h/qq)") else {
        panic!("h/import names nothing");
    };
    assert!(
        !error.to_string().contains("module-phase declaration"),
        "an ordinary reference: {error}"
    );
    s.shutdown();
}
