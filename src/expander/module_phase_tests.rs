// Row 8 of `design/int/expansion-qualification-scope.md` §5.9, the expander's
// part: `invoke_recognized` reads a module-phase declaration from the
// clause's own output, before the cross-module rewrite (§5.5), and a call in
// expression position whose output holds one is refused at its call span.

use cranelisp_types::{CranelispError, Sexp, Span};

use super::{OneStep, expand_one_step, expand_sexp_recursive};
use crate::session_v4::{CompilerSession, ReadOnlyMacroResolver, RunMode, SessionSettings};

/// `h` defines `begin`, which language §2.9 does not reserve, so the rewrite
/// makes its emitted `(begin … (import 7))` the call `(h/begin …)` for a caller
/// that does not: only the clause's own output still shows the declaration.
/// (`h` cannot define `import` itself: the frontend refuses every §2.9
/// reserved word as a definition name, which is what closed the original
/// bypass through `(defn import …)`.)
const HOME: &str = "\
(defn begin [x] x)
(defmacro mm [] '(begin (defn emitted [] 7) (import 7)))
(defmacro mi [] '(import 7))
(defmacro qq [] '(h/import 7))
(defmacro bb [] '(begin (begin (mod q))))
(defmacro pass [x] x)
(defmacro neg [a] `(f ~a))
";

fn session() -> (CompilerSession, tempfile::TempDir) {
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
        .register_module_with_source("h", HOME, &dir.path().join("h.cl"))
        .unwrap();
    (session, dir)
}

fn parse(text: &str) -> Sexp {
    cranelisp_frontend::parse(text).unwrap().remove(0)
}

/// Each call's step: its output and the declaration found, both flat.
fn steps(calls: &[&str]) -> Vec<(String, Option<String>)> {
    let (mut s, _dir) = session();
    let found = calls
        .iter()
        .map(|call| {
            let mut resolver = ReadOnlyMacroResolver {
                symbol_tables: &s.shared.symbol_tables,
                module_aliases: &s.shared.module_aliases,
                prelude_fallback: &s.shared.prelude_fallback,
                current_module: s.current_module_path(),
                expansion_ids: Default::default(),
            };
            match expand_one_step(parse(call), &mut resolver, None) {
                Ok(OneStep::Call {
                    output,
                    declaration,
                    ..
                }) => (output.format_flat(), declaration.map(|d| d.format_flat())),
                Ok(OneStep::Expanded(_)) => panic!("{call} is a call"),
                Err(error) => panic!("{call}: {error}"),
            }
        })
        .collect();
    s.shutdown();
    found
}

// spec: language §2.1, §8.12.1; design/int/expansion-qualification-scope.md
// §5.5 — the finding is the clause's spelling: `(import 7)`, a member of an
// emitted `begin`; a declaration alone; a nested `begin`'s member; a caller's declaration passed
// through. A template's own `(h/import 7)` is none, and so is `import` as an
// argument symbol.
#[test]
fn the_declaration_is_read_from_the_clauses_own_output() {
    let found = steps(&[
        "(h/mm)",
        "(h/mi)",
        "(h/qq)",
        "(h/bb)",
        "(h/pass (import x))",
        "(h/neg import)",
    ]);
    let declarations: Vec<Option<&str>> = found.iter().map(|(_, d)| d.as_deref()).collect();
    assert_eq!(
        declarations,
        [
            Some("(import 7)"),
            Some("(import 7)"),
            None,
            Some("(mod q)"),
            Some("(import x)"),
            None
        ]
    );
    assert_eq!(
        found[0].0, "(begin (defn emitted [] 7) (import 7))",
        "the output is the clause's own spelling"
    );
    assert_eq!(found[2].0, "(h/import 7)");
}

fn assert_refused_at(error: &CranelispError, span: Span) {
    let text = error.to_string();
    assert!(
        text.contains("module-phase declaration `(import 7)`") && text.contains("`h/mi`"),
        "{text}"
    );
    assert_eq!(error.span(), span, "{text}");
}

// spec: design/int/expansion-qualification-scope.md §5.5, *A call expanded by
// `expand_scoped`* — in expression position the call is refused at its own
// span, and `/expand` reports the same refusal; a member of an emitted
// `begin` is refused too.
#[test]
fn a_call_in_expression_position_emitting_a_declaration_is_refused() {
    let (mut s, _dir) = session();
    let mut resolver = ReadOnlyMacroResolver {
        symbol_tables: &s.shared.symbol_tables,
        module_aliases: &s.shared.module_aliases,
        prelude_fallback: &s.shared.prelude_fallback,
        current_module: s.current_module_path(),
        expansion_ids: Default::default(),
    };
    let error = expand_sexp_recursive(parse("(f (h/mi))"), &mut resolver, 0, None)
        .expect_err("the nested call is refused");
    assert_refused_at(&error, Span::new(3, 9));
    let expanded = s.expand_form_sexp("(h/mi)").expect_err("/expand refuses");
    assert_refused_at(&expanded, Span::new(0, 6));
    let grouped = s.expand_form_sexp("(h/mm)").expect_err("/expand refuses");
    assert!(
        grouped.to_string().contains("`h/mm`") && grouped.span() == Span::new(0, 6),
        "{grouped}"
    );
    let control = s.expand_form_sexp("(f (h/qq))").expect("an ordinary call");
    assert_eq!(control.format_flat(), "(f (h/import 7))");
    s.shutdown();
}
