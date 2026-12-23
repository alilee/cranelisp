//! The `/expand` display of `design/int/expansion-qualification-scope.md`
//! §5.11 (REPL §11.1): what is a reference is decided by position.

use crate::session_v4::{CompilerSession, RunMode, SessionSettings};

const HOME: &str = "\
(defn seven [] 7)
(defn begin [] 1)
(deftrait Tr (tr [self] primitives/Int))
(defn two [] 2)
(defmacro mk [] '(seven))
(defmacro quoted [] '(quote seven))
(defmacro as-value [] '(f begin))
(defmacro as-head [] '(begin (seven)))
(defmacro tyvar [] '(fn [:a x] x))
(defmacro selfie [] '(fn [:self x] x))
(defmacro bound [] '(fn [:Tr :tr x] x))
(defmacro absent [] '(zork))
(defmacro trait [] '(deftrait Fresh (fresh [x] primitives/Int)))
(defmacro annotated [] '(quasiquote :primitives/Int (unquote seven)))
";

/// Each expansion's display, through one session whose module `h` is
/// [`HOME`] and whose `user` defines its own `seven`.
fn displayed(forms: &[&str]) -> Vec<String> {
    let dir = tempfile::tempdir().unwrap();
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: cranelisp_types::CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        dir.path().to_path_buf(),
        "user",
    )
    .unwrap();
    s.set_lib_dirs(Vec::new());
    s.register_module_with_source("h", HOME, &dir.path().join("h.cl"))
        .unwrap();
    s.eval("(defn seven [] 3)").unwrap();
    let shown = forms.iter().map(|form| s.handle_expand(form)).collect();
    s.shutdown();
    shown
}

// spec: repl/spec/11-macro-introspection.md §11.1;
// design/int/expansion-qualification-scope.md §5.11 — a template reference
// prints its full name at its module beside the caller's own `seven`; quoted
// data prints as written; `begin` is syntax only at a list's head.
#[test]
fn a_reference_is_decided_by_position() {
    assert_eq!(
        displayed(&["(h/mk)", "(h/quoted)", "(h/as-value)", "(h/as-head)"]),
        [
            "(h/seven)",
            "(quote seven)",
            "(\n  ; read in module h\n  f h/begin)",
            "(begin (h/seven))",
        ]
    );
}

// spec: §5.11, type positions — a type variable and `self` print as written,
// a lowercase name in a stacked run is a trait reference, and a name with no
// answer prints the comment.
#[test]
fn type_positions_follow_the_frontends_reading() {
    let shown = displayed(&["(h/tyvar)", "(h/selfie)", "(h/bound)", "(h/absent)"]);
    assert_eq!(shown[0], "(fn [:a x] x)");
    assert_eq!(shown[1], "(fn [:self x] x)");
    assert!(
        shown[2].starts_with("(fn [:h/Tr :") && !shown[2].contains(":tr x"),
        "a stacked run's lowercase name is read as a trait: {}",
        shown[2]
    );
    assert_eq!(shown[3], "(\n  ; read in module h\n  zork)");
}

// spec: §5.11 — the syntax heads are language §2.9's reserved words and the
// frontend's other list heads; the pinned list holds every reserved word.
#[test]
fn the_syntax_heads_hold_every_reserved_word() {
    let spec = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("spec/02-grammar.md"),
    )
    .unwrap_or_default();
    let section = spec
        .split("reserved_word =")
        .nth(1)
        .and_then(|rest| rest.split("```").next())
        .expect("§2.9 lists the reserved words");
    for word in section.split('|').map(|w| w.trim().trim_matches('\'')) {
        assert!(
            super::SYNTAX_HEADS.contains(&word),
            "{word} is a syntax head"
        );
    }
}

// spec: repl/spec/11-macro-introspection.md §11.1; §5.11, *Binders and
// declaration slots* — a template's `deftrait` name and method names are
// declarations and print as written.
#[test]
fn declaration_slots_print_as_written() {
    assert_eq!(
        displayed(&["(h/trait)"]),
        ["(deftrait Fresh (fresh [x] primitives/Int))"]
    );
}

// spec: spec/09-macros.md §9.4.2; §5.11 — an annotated quasiquote template
// keeps its live unquote: the unquoted `seven` is a reference.
#[test]
fn an_annotated_quasiquote_keeps_its_live_unquote() {
    assert_eq!(
        displayed(&["(h/annotated)"]),
        ["(quasiquote :primitives/Int (unquote h/seven))"]
    );
}
