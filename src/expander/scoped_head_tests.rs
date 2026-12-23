// Module row 6 of `design/int/expansion-qualification-scope.md` §5.9: a
// macro head is recognised at its scope's module (§5.3), with access judged
// from the module being compiled (spec §9.3.4).

use cranelisp_types::{FQSymbol, ModuleFullPath, ReferenceScope, Symbol};

use crate::session_v4::{CompilerSession, RunMode, SessionSettings};

const HOME: &str = "\
(defmacro hm [] '7)
(defmacro- hp [] '8)
";

/// Recognise each `(name, scope)` from `user`, through one session whose
/// module `h` is [`HOME`].
fn recognised(heads: &[(&str, ReferenceScope)]) -> Vec<Result<Option<FQSymbol>, String>> {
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
    let user = s.current_module_path();
    let found = heads
        .iter()
        .map(|(name, scope)| {
            super::recognize_scoped_macro_head(
                &s.shared.symbol_tables,
                &s.shared.module_aliases,
                &s.shared.prelude_fallback,
                &user,
                (name, scope),
                cranelisp_types::Span::SYNTHETIC,
            )
            .map_err(|error| error.to_string())
        })
        .collect();
    s.shutdown();
    found
}

fn at_h() -> ReferenceScope {
    ReferenceScope::Module(ModuleFullPath::from("h"))
}

// spec: spec/09-macros.md §9.8, §9.3.4; §5.9 row 6 — a scoped head resolves
// at its module: `hm` read at `h` is `h/hm`; the same spelling read at the
// caller, which does not import it, is no macro.
#[test]
fn a_scoped_head_resolves_at_its_module() {
    let found = recognised(&[("hm", at_h()), ("hm", ReferenceScope::Enclosing)]);
    assert_eq!(
        found,
        [
            Ok(Some(FQSymbol {
                module: ModuleFullPath::from("h"),
                symbol: Symbol::from("hm"),
            })),
            Ok(None),
        ]
    );
}

// spec: spec/09-macros.md §9.3.4; §5.9 row 6 — access is judged from the
// caller: `h`'s private macro read at `h` is refused outside `h`'s subtree;
// `super` in the top-level module `h` names no module.
#[test]
fn a_private_scoped_head_and_a_top_level_super_are_refused_neg() {
    let found = recognised(&[("hp", at_h()), ("super/hm", at_h())]);
    assert!(
        matches!(&found[0], Err(text) if text.contains("hp") && text.contains("private")),
        "{found:?}"
    );
    assert!(
        matches!(&found[1], Err(text) if text.contains("super")),
        "{found:?}"
    );
}

const SHIELD_HOME: &str = "\
(defmacro helper [] '7)
(defmacro outer [] '(helper))
(defmacro own [] '(let [helper 1] (helper)))
(defmacro unwrap [q] (match q [(macros/SexpList l) (match l [(macros/SCons hd tl) (match tl [(macros/SCons inner rest) inner _ q]) _ q]) _ q]))
(defmacro mk16 [] '(let [x 7] (unwrap (quote x))))
";

/// A session whose module `h` is [`SHIELD_HOME`], with `user`'s own macro
/// `mm`.
fn shield_session(root: &std::path::Path) -> CompilerSession {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: cranelisp_types::CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        "user",
    )
    .unwrap();
    s.set_lib_dirs(Vec::new());
    s.register_module_with_source("h", SHIELD_HOME, &root.join("h.cl"))
        .unwrap();
    s.eval("(defmacro mm [] '9)").unwrap();
    s
}

// spec: spec/09-macros.md §9.8; design/int/expansion-qualification-scope.md
// §5.3, *A local shields a head only if it binds it* — a caller's local does
// not shield a template's head: `h`'s `helper` expands under the caller's
// `helper`; a template's own local shields its own head; a caller's local
// still shields the caller's head.
#[test]
fn a_head_is_shielded_only_by_a_binder_of_its_own_expansion() {
    let root = tempfile::tempdir().unwrap();
    let s = shield_session(root.path());
    let flat = |form: &str| s.expand_form_sexp(form).unwrap().format_flat();
    assert_eq!(flat("(let [helper 1] (h/outer))"), "(let [helper 1] 7)");
    assert_eq!(flat("(h/own)"), "(let [helper 1] (helper))");
    assert_eq!(flat("(let [mm 1] (mm))"), "(let [mm 1] (mm))");
    let mut s = s;
    s.shutdown();
}

// spec: spec/09-macros.md §9.8; §5.4, *Binding identity survives until the
// fixed point* — `review`'s `unwrap` case: an outer template's `x`, quoted and
// returned unquoted by an inner macro, still reads the outer template's `let`
// at the prompt, and `/expand` shows it unqualified.
#[test]
fn a_quoted_template_reference_returned_by_an_inner_macro_keeps_its_binder() {
    let root = tempfile::tempdir().unwrap();
    let mut s = shield_session(root.path());
    let value = s.eval("(h/mk16)").map(|r| r.map(|r| r.value()));
    assert_eq!(value.map_err(|e| e.to_string()), Ok(Some(7)));
    assert_eq!(s.handle_expand("(h/mk16)"), "(let [x 7] x)");
    s.shutdown();
}

/// The flat expansion of each form at a prompt that defines the macros `m`
/// (to `5`) and `t` (to `Int`).
fn quasiquote_expansions(forms: &[&str]) -> Vec<String> {
    let root = tempfile::tempdir().unwrap();
    let mut s = shield_session(root.path());
    s.eval("(defmacro m [] '5)").unwrap();
    s.eval("(defmacro t [] 'Int)").unwrap();
    let flat = forms
        .iter()
        .map(|form| s.expand_form_sexp(form).unwrap().format_flat())
        .collect();
    s.shutdown();
    flat
}

// spec: spec/09-macros.md §9.4.2; design/int/int.md §6.6 — a live unquote in
// either half of an annotated form inside a quasiquote expands its macro
// call; under a nested quasiquote it stays held.
#[test]
fn a_live_unquote_in_an_annotated_form_expands() {
    let flat = quasiquote_expansions(&["`(:Int ~(m))", "`(f : ~(t) x)", "`(:Int `~(m))"]);
    let expanded = [
        !flat[0].contains("(m)") && flat[0].contains('5'),
        !flat[1].contains("(t)") && flat[1].contains("Int"),
        flat[2].contains("(m)"),
    ];
    assert_eq!(expanded, [true, true, true], "{flat:?}");
}
