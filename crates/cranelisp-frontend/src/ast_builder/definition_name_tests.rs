//! A definition's name is one that source can spell
//! (`design/frontend/binder-head-reject.md` §7, rows DN1 to DN4).

use super::*;

/// The one form `source` reads as, with every symbol `from` renamed `to` by
/// hand, as a macro can name it. Returns the first renamed symbol's span.
fn form_renamed(source: &str, from: &str, to: &str) -> (Sexp, Span) {
    fn rename(sexp: &mut Sexp, from: &str, to: &str, found: &mut Option<Span>) {
        match sexp {
            Sexp::Symbol(name, span, _) if name == from => {
                *name = to.to_string();
                found.get_or_insert(*span);
            }
            Sexp::List(items, _) | Sexp::Bracket(items, _) => {
                for item in items {
                    rename(item, from, to, found);
                }
            }
            Sexp::Annotated {
                annotation,
                subject,
                ..
            } => {
                rename(annotation, from, to, found);
                rename(subject, from, to, found);
            }
            _ => {}
        }
    }
    let mut forms = crate::reader::parse(source).unwrap();
    assert_eq!(forms.len(), 1, "{source}");
    let mut form = forms.remove(0);
    let mut found = None;
    rename(&mut form, from, to, &mut found);
    (
        form,
        found.unwrap_or_else(|| panic!("no `{from}` in {source}")),
    )
}

fn refusal(shown: &str) -> String {
    format!(
        "`{shown}` is not a valid name for a definition: a name starts with a letter or `_` and \
         goes on with letters, digits, `_`, `-`, `?` or `!`, or it is an operator such as `+` or \
         `->`"
    )
}

// spec: 01-lexical.md §1.4.9 (DN1) — every definition head refuses a name
// source cannot spell, at the name; the same form with a spellable name builds
#[test]
fn every_definition_head_refuses_an_unspellable_name() {
    for (site, source) in [
        ("function", "(defn qr [] 1)"),
        ("private function", "(defn- qr [] 1)"),
        ("function of several arities", "(defn qr ([] 1) ([x] x))"),
        ("impl method", "(impl Show Int (defn qr [x] x))"),
        ("type", "(deftype Qr [:Int n])"),
        ("type with parameters", "(deftype (Qr a) [:a n])"),
        ("constructor", "(deftype T Other Qr)"),
        ("constructor with fields", "(deftype T (Qr [:Int n]))"),
        ("product field", "(deftype T [:Int qr])"),
        ("sum payload label", "(deftype T (C [:Int qr]))"),
        ("trait", "(deftrait Qr (m [self] self))"),
        ("trait with a variable", "(deftrait (Qr f) (m [self] self))"),
        ("trait method", "(deftrait T (qr [self] self))"),
        ("macro", "(defmacro qr [x] x)"),
        ("private macro", "(defmacro- qr [x] x)"),
    ] {
        let (from, to) = if source.contains("Qr") {
            ("Qr", "Q$r")
        } else {
            ("qr", "q$r")
        };
        let (form, span) = form_renamed(source, from, to);
        let err = build_form(&form).expect_err(&format!("{site}: `{to}` must be refused"));
        assert_eq!(err.message(), refusal(to), "{site}");
        assert_eq!(err.span(), span, "{site}");

        let (control, _) = form_renamed(source, from, from);
        build_form(&control).unwrap_or_else(|e| panic!("{site}: {source}: {e:?}"));
    }
}

// spec: 01-lexical.md §1.4.1, §1.4.2, §1.4.9 (DN2) — the test of a name alone.
// The compiler's own two names are among the refused (row XN-1)
#[test]
fn a_definition_name_is_what_the_reader_reads_whole_as_one_unmarked_symbol() {
    let span = Span::new(3, 10);
    for name in [
        "foo",
        "_x",
        "a->b",
        "do!",
        "foo__auto_1000012",
        "foo__auto_3f09c1d2a7be_0",
        "macro-clause",
    ] {
        assert_eq!(
            spelled_definition_name(name),
            Some(SymbolSpelling::Word),
            "{name:?}"
        );
        assert!(
            reject_invalid_definition_name(name, span).is_ok(),
            "{name:?}"
        );
    }
    for name in ["+", "->>", "!=", "/"] {
        assert_eq!(
            spelled_definition_name(name),
            Some(SymbolSpelling::Operator),
            "{name:?}"
        );
        assert!(
            reject_invalid_definition_name(name, span).is_ok(),
            "{name:?}"
        );
    }
    let clause = cranelisp_types::macro_clause_name("m", 0);
    for name in [
        "",
        "q$r",
        "$q",
        "x#",
        "%1",
        "%",
        "&x",
        "& x",
        "a b",
        " a",
        "a ",
        "a;",
        ";",
        "a->",
        "-3",
        "+a",
        "3",
        "true",
        "é",
        "aé",
        "'a",
        "\"a\"",
        "(",
        "foo/",
        "/bar",
        "a.",
        "(expression)",
        "(macro m 0)",
        cranelisp_types::EXPRESSION_WRAPPER,
        clause.as_ref(),
    ] {
        assert_eq!(spelled_definition_name(name), None, "{name:?}");
        let err = reject_invalid_definition_name(name, span).expect_err(name);
        assert_eq!(err.message(), refusal(name), "{name:?}");
        assert_eq!(err.span(), span, "{name:?}");
    }
}

// spec: 01-lexical.md §1.4.9 — the refusal shows a control character escaped,
// and a qualified or dotted name keeps its own refusal
#[test]
fn the_refusal_escapes_control_characters_and_follows_the_qualified_reject() {
    let span = Span::new(3, 10);
    let err = reject_invalid_definition_name("a\nb\u{1b}c", span).unwrap_err();
    assert_eq!(err.message(), refusal("a\\nb\\u{1b}c"));
    for name in ["a/b", "a.b", "a$/b"] {
        assert_eq!(
            reject_invalid_definition_name(name, span)
                .unwrap_err()
                .message(),
            reject_qualified_binder_head(name, span)
                .unwrap_err()
                .message(),
            "{name}"
        );
    }
}

// spec: 01-lexical.md §1.4.9 (DN3) — the rule is about a definition's name: a
// local binder a macro named `q$r` still builds
#[test]
fn a_local_binder_is_not_held_to_the_definition_rule() {
    for source in [
        "(defn f [qr] qr)",
        "(defn f [:Int qr] qr)",
        "(defn f [] (let [qr 1] qr))",
        "(defn f [x] (match x [qr qr]))",
        "(defn f [x] (match x [(Some qr) qr None 0]))",
        "(defn f [] (fn [qr] qr))",
    ] {
        // The reference in the body is renamed too.
        let (form, _) = form_renamed(source, "qr", "q$r");
        build_form(&form).unwrap_or_else(|e| panic!("{source}: {e:?}"));
    }
}

/// The form a quasiquote's lowering evaluates to, for the constructors these
/// tests' templates use.
fn evaluate_lowered(sexp: &Sexp) -> Sexp {
    fn elements(list: &Sexp) -> Vec<Sexp> {
        match list {
            Sexp::List(items, _) => {
                assert!(
                    matches!(&items[0], Sexp::Symbol(head, _, _) if head == "macros/SCons"),
                    "{list:?}"
                );
                let mut all = vec![evaluate_lowered(&items[1])];
                all.extend(elements(&items[2]));
                all
            }
            Sexp::Symbol(nil, _, _) if nil == "macros/SNil" => Vec::new(),
            other => panic!("not a lowered list: {other:?}"),
        }
    }
    let Sexp::List(items, span) = sexp else {
        panic!("not a lowered form: {sexp:?}");
    };
    let Sexp::Symbol(constructor, _, _) = &items[0] else {
        panic!("not a constructor: {sexp:?}");
    };
    match (constructor.as_str(), &items[1]) {
        ("macros/SexpList", list) => Sexp::List(elements(list), *span),
        ("macros/SexpBracket", list) => Sexp::Bracket(elements(list), *span),
        ("macros/SexpInt", literal) => literal.clone(),
        ("macros/SexpSym", Sexp::Str(name, _)) => {
            Sexp::Symbol(name.clone(), *span, ReferenceScope::Enclosing)
        }
        ("macros/SexpSym", Sexp::List(concat, _)) => {
            let [_, Sexp::Str(start, _), Sexp::Symbol(call, _, _)] = &concat[..] else {
                panic!("not a generated name: {concat:?}");
            };
            assert_eq!(call, "call");
            let name = format!("{start}3f09c1d2a7be_0");
            Sexp::Symbol(name, *span, ReferenceScope::Enclosing)
        }
        other => panic!("unexpected constructor: {other:?}"),
    }
}

// spec: 01-lexical.md §1.4.9, 09-macros.md §9.8.1 (DN4) — a marked symbol at a
// written head is no name; the same head in a template is refused outside a
// macro's clause, and in one gives a name
#[test]
fn a_marked_symbol_is_a_name_only_through_a_template() {
    for (source, name) in [
        ("(defn $q [] 1)", "$q"),
        ("(defn x# [] 1)", "x#"),
        ("(defn %1 [] 1)", "%1"),
        ("(defn &x [] 1)", "&x"),
        ("(defmacro $q [] 1)", "$q"),
    ] {
        let form = crate::reader::parse(source).unwrap().remove(0);
        let err = build_form(&form).expect_err(source);
        assert_eq!(err.message(), refusal(name), "{source}");
    }

    let template = "`(defn x# [] 1)";
    let at = template.find("x#").unwrap() as u32;
    let template = crate::reader::parse(template).unwrap();
    let err = crate::build_forms(&template).expect_err("no macro call names it");
    assert_eq!(err.span(), Span::new(at, at + 2));
    assert!(err.message().contains("defmacro"), "{}", err.message());

    let lowered = crate::quasiquote::expand_clause(&template[0], "call").unwrap();
    build_form(&evaluate_lowered(&lowered)).expect("a macro's generated name is a name");
}

// spec: 01-lexical.md §1.4.9, 05-definitions.md §5.2.1 (DN9) — an unspellable
// name at a head with a case rule is refused by name, not by the case rule; a
// spellable one keeps the case rule's text, and an impl's trait is a reference
#[test]
fn the_name_is_refused_before_the_case_rule() {
    let mut wrong = Vec::new();
    let mut check = |source: &str, from: &str, to: &str, expected: &str| {
        let (form, span) = form_renamed(source, from, to);
        let err = build_form(&form).expect_err(source);
        if err.message() != expected || err.span() != span {
            wrong.push(format!(
                "{source} with `{to}`: {} at {}",
                err.message(),
                err.span()
            ));
        }
    };
    for (source, case_rule) in [
        ("(deftype q A)", "expected type name or (Name params...)"),
        ("(deftype Q q)", "expected constructor definition"),
        (
            "(deftrait q (m [self] self))",
            "trait name must start with uppercase",
        ),
        (
            "(deftrait (q f) (m [self] self))",
            "trait name must start with uppercase",
        ),
    ] {
        check(&source.replace('q', "$q"), "$q", "$q", &refusal("$q"));
        check(source, "q", "q$r", &refusal("q$r"));
        check(source, "q", "q", case_rule);
    }
    for source in ["(impl $q Int)", "(impl ($q f) Int)"] {
        let form = crate::reader::parse(source).unwrap().remove(0);
        let err = build_form(&form).expect_err(source);
        assert_eq!(
            err.message(),
            "trait name must start with uppercase",
            "{source}"
        );
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}
