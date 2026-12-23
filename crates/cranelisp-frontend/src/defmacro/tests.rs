use super::*;
use cranelisp_types::ReferenceScope;

/// Helper: parse source text into a single Sexp.
fn parse_one(src: &str) -> Sexp {
    let sexps = crate::reader::parse(src).expect("parse failed");
    assert_eq!(sexps.len(), 1, "expected exactly one sexp");
    sexps.into_iter().next().unwrap()
}

/// Helper: check if a Sexp is a list whose head symbol matches `name`.
fn is_list_headed_by(sexp: &Sexp, name: &str) -> bool {
    matches!(sexp, Sexp::List(ch, _) if !ch.is_empty()
            && matches!(&ch[0], Sexp::Symbol(s, _, _) if s == name))
}

/// Helper: recursively check if a symbol appears anywhere in a Sexp tree.
fn contains_symbol(sexp: &Sexp, name: &str) -> bool {
    match sexp {
        Sexp::Symbol(s, _, _) => s == name,
        Sexp::List(children, _) | Sexp::Bracket(children, _) => {
            children.iter().any(|c| contains_symbol(c, name))
        }
        _ => false,
    }
}

// -- is_defmacro --

// spec: 09-macros.md section 9.2.1 -- defmacro detection
#[test]
fn is_defmacro_positive() {
    let sexp = parse_one("(defmacro foo [x] x)");
    assert!(is_defmacro(&sexp));
}

// spec: 09-macros.md section 9.2.1 -- defmacro- detection
#[test]
fn is_defmacro_private_positive() {
    let sexp = parse_one("(defmacro- foo [x] x)");
    assert!(is_defmacro(&sexp));
}

// spec: 09-macros.md section 9.2.1 -- non-defmacro detection
#[test]
fn is_defmacro_negative() {
    let sexp = parse_one("(defn foo [x] x)");
    assert!(!is_defmacro(&sexp));
}

#[test]
fn is_defmacro_negative_atom() {
    let sexp = parse_one("42");
    assert!(!is_defmacro(&sexp));
}

// -- is_begin --

// spec: 09-macros.md section 9.6 -- begin detection
#[test]
fn is_begin_positive() {
    let sexp = parse_one("(begin 1 2 3)");
    assert!(is_begin(&sexp));
}

// spec: 09-macros.md section 9.6 -- non-begin detection
#[test]
fn is_begin_negative() {
    let sexp = parse_one("(defn foo [] 1)");
    assert!(!is_begin(&sexp));
}

// -- flatten_begin --

// spec: 09-macros.md section 9.6 -- begin flattening
#[test]
fn flatten_begin_extracts_forms() {
    let sexp = parse_one("(begin 1 2 3)");
    let forms = flatten_begin(sexp);
    assert_eq!(forms.len(), 3);
    assert!(matches!(&forms[0], Sexp::Int(1, _)));
    assert!(matches!(&forms[1], Sexp::Int(2, _)));
    assert!(matches!(&forms[2], Sexp::Int(3, _)));
}

// spec: 09-macros.md section 9.6 -- nested begin flattening
#[test]
fn flatten_begin_nested() {
    let sexp = parse_one("(begin 1 (begin 2 3) 4)");
    let forms = flatten_begin(sexp);
    assert_eq!(forms.len(), 4);
}

// spec: 09-macros.md section 9.6 -- non-begin passthrough
#[test]
fn flatten_begin_non_begin() {
    let sexp = parse_one("42");
    let forms = flatten_begin(sexp);
    assert_eq!(forms.len(), 1);
    assert!(matches!(&forms[0], Sexp::Int(42, _)));
}

// -- parse_defmacro --

// spec: 09-macros.md section 9.2.1 -- single-clause parse
#[test]
fn parse_single_clause() {
    let sexp = parse_one("(defmacro my-if [c t e] `(if ~c ~t ~e))");
    let info = parse_defmacro(&sexp).unwrap();
    assert_eq!(info.name.as_ref(), "my-if");
    assert!(!info.is_private);
    assert!(info.docstring.is_none());
    assert_eq!(info.clauses.len(), 1);
    assert_eq!(info.clauses[0].fixed_params.len(), 3);
    assert!(info.clauses[0].rest_param.is_none());
}

// spec: 09-macros.md section 9.2.6 -- multi-clause parse
#[test]
fn parse_multi_clause() {
    // Note: reimplemented reader parses `&rest` as a single symbol "&rest"
    let sexp = parse_one("(defmacro cond ([x] x) ([x body &rest] `(if ~x ~body (cond ~@rest))))");
    let info = parse_defmacro(&sexp).unwrap();
    assert_eq!(info.name.as_ref(), "cond");
    assert_eq!(info.clauses.len(), 2);
    // First clause: 1 fixed param, no rest
    assert_eq!(info.clauses[0].fixed_params.len(), 1);
    assert!(info.clauses[0].rest_param.is_none());
    // Second clause: 2 fixed params + rest
    assert_eq!(info.clauses[1].fixed_params.len(), 2);
    assert!(info.clauses[1].rest_param.is_some());
}

// spec: 09-macros.md section 9.2.2 -- rest parameter parse (no space)
#[test]
fn parse_rest_param() {
    // Reader parses `&args` as a single symbol "&args"
    let sexp = parse_one("(defmacro my-add [&args] `(+ ~@args))");
    let info = parse_defmacro(&sexp).unwrap();
    assert_eq!(info.clauses[0].fixed_params.len(), 0);
    assert_eq!(
        info.clauses[0].rest_param.as_ref().unwrap().as_ref(),
        "args"
    );
}

// spec: 09-macros.md section 9.2.2 -- rest parameter parse (with space)
#[test]
fn parse_rest_param_with_space() {
    // Reader now accepts `& args` (with space) — Clojure convention
    let sexp = parse_one("(defmacro my-add [& args] `(+ ~@args))");
    let info = parse_defmacro(&sexp).unwrap();
    assert_eq!(info.clauses[0].fixed_params.len(), 0);
    assert_eq!(
        info.clauses[0].rest_param.as_ref().unwrap().as_ref(),
        "args"
    );
}

// spec: 09-macros.md section 9.2.3 -- variadic multi-clause with & rest (with space)
#[test]
fn parse_multi_clause_rest_with_space() {
    let sexp =
        parse_one("(defmacro my-cond ([x] x) ([x body & rest] `(if ~x ~body (my-cond ~@rest))))");
    let info = parse_defmacro(&sexp).unwrap();
    assert_eq!(info.clauses.len(), 2);
    assert_eq!(info.clauses[1].fixed_params.len(), 2);
    assert!(info.clauses[1].rest_param.is_some());
    assert_eq!(
        info.clauses[1].rest_param.as_ref().unwrap().as_ref(),
        "rest"
    );
}

// spec: 09-macros.md section 9.2.4 -- docstring extraction
#[test]
fn parse_docstring() {
    // Note: reimplemented reader parses `&elems` as a single symbol "&elems"
    let sexp = parse_one("(defmacro list \"Construct a list\" [&elems] `Nil)");
    let info = parse_defmacro(&sexp).unwrap();
    assert_eq!(info.docstring.as_deref(), Some("Construct a list"));
}

// spec: 09-macros.md section 9.2.1 -- private macro
#[test]
fn parse_private_macro() {
    let sexp = parse_one("(defmacro- internal [x] x)");
    let info = parse_defmacro(&sexp).unwrap();
    assert!(info.is_private);
}

// spec: 09-macros.md section 9.2.7 -- bracket destructure parameter
#[test]
fn parse_bracket_destructure() {
    let sexp = parse_one("(defmacro my-let [[name expr] body] `(let [~name ~expr] ~body))");
    let info = parse_defmacro(&sexp).unwrap();
    assert_eq!(info.clauses[0].fixed_params.len(), 2);
    match &info.clauses[0].fixed_params[0] {
        MacroParam::Bracket { fixed, rest } => {
            assert_eq!(fixed.len(), 2);
            assert_eq!(fixed[0].as_ref(), "name");
            assert_eq!(fixed[1].as_ref(), "expr");
            assert!(rest.is_none());
        }
        _ => panic!("expected bracket param"),
    }
    match &info.clauses[0].fixed_params[1] {
        MacroParam::Name(n) => assert_eq!(n.as_ref(), "body"),
        _ => panic!("expected name param"),
    }
}

// -- clause shape: one body, rest last and at most once (§9.2.1, §9.2.2) --

/// The span of the first occurrence of `needle` in `src`, as the reader assigns it.
fn span_of(src: &str, needle: &str) -> (u32, u32) {
    let start = src.find(needle).expect("needle in source") as u32;
    (start, start + needle.len() as u32)
}

fn shape_error_span(src: &str) -> (u32, u32) {
    let e = parse_defmacro(&parse_one(src)).expect_err(src);
    (e.span().start, e.span().end)
}

// spec: 09-macros.md §9.2.1 — the shorthand clause has exactly one body
#[test]
fn shorthand_form_after_body_rejects_at_that_form() {
    let src = "(defmacro m [] 1 2)";
    assert_eq!(shape_error_span(src), span_of(src, "2"));
    let info = parse_defmacro(&parse_one("(defmacro m [x] x)")).unwrap();
    assert!(matches!(&info.clauses[0].body_sexp, Sexp::Symbol(s, _, _) if s == "x"));
}

// spec: 09-macros.md §9.2.2 — a rest parameter is last, at top level and in a
// bracket pattern alike
#[test]
fn rest_parameter_placements_accepted() {
    for src in [
        "(defmacro m [& r] r)",
        "(defmacro m [x & r] r)",
        "(defmacro m [[a & r] b] b)",
        "(defmacro m [[a & r] & s] s)",
    ] {
        let info = parse_defmacro(&parse_one(src)).unwrap_or_else(|e| panic!("{src}: {e:?}"));
        assert_eq!(info.clauses.len(), 1, "{src}");
    }
    let info = parse_defmacro(&parse_one("(defmacro m [[a & r] & s] s)")).unwrap();
    let clause = &info.clauses[0];
    assert_eq!(clause.rest_param.as_ref().map(|s| s.as_ref()), Some("s"));
    assert!(matches!(&clause.fixed_params[..],
        [MacroParam::Bracket { fixed, rest: Some(r) }] if fixed.len() == 1 && r.as_ref() == "r"));
}

// spec: 09-macros.md §9.2.2 — an item after the rest parameter rejects at that item
#[test]
fn item_after_rest_parameter_rejects_at_that_item() {
    for (src, item) in [
        ("(defmacro m [& r x] x)", "x]"),
        ("(defmacro m [& r & s] s)", "& s"),
        ("(defmacro m [[& r a]] a)", "a]"),
        ("(defmacro m [[& r & s]] s)", "& s"),
        ("(defmacro m [&r [a]] a)", "[a]"),
    ] {
        let (start, _) = span_of(src, item);
        assert_eq!(shape_error_span(src).0, start, "{src}");
    }
}

// spec: 09-macros.md §9.2.1 (S124-Q2) — a rest parameter binds a symbol only;
// the reader rejects `&` before a bracket, at the `&`
#[test]
fn rest_parameter_before_bracket_rejects_at_the_ampersand() {
    let src = "(defmacro m [& [a b]] (quote 7))";
    let e = crate::reader::parse(src).expect_err(src);
    assert_eq!(e.span().start, span_of(src, "&").0);
}

// -- synthesize_macro_clause_defn --

/// Every `Sexp::Annotated` node in `sexp` whose annotation is `macros/Sexp`.
fn sexp_annotations(sexp: &Sexp) -> Vec<&Sexp> {
    let mut found = Vec::new();
    let mut stack = vec![sexp];
    while let Some(node) = stack.pop() {
        match node {
            Sexp::Annotated {
                annotation,
                subject,
                ..
            } => {
                if matches!(annotation.as_ref(), Sexp::Symbol(s, _, _) if s == "macros/Sexp") {
                    found.push(node);
                }
                stack.push(subject);
            }
            Sexp::List(items, _) | Sexp::Bracket(items, _) => stack.extend(items),
            _ => {}
        }
    }
    found
}

// spec: 09-macros.md §9.2.3, §9.9.1 (S124-Q3) — every clause shape constrains
// its body to `Sexp` with one annotation located at the body
#[test]
fn every_clause_shape_annotates_its_body_at_the_body_span() {
    for src in [
        "(defmacro m [] 42)",
        "(defmacro m [& r] 42)",
        "(defmacro m [x] 42)",
        "(defmacro m [[a] & r] 42)",
    ] {
        let info = parse_defmacro(&parse_one(src)).unwrap();
        let clause = &info.clauses[0];
        let defn = ClauseForm::of(clause, info.span).form;
        let found = sexp_annotations(&defn);
        assert_eq!(found.len(), 1, "{src}: {defn:?}");
        let Sexp::Annotated { subject, span, .. } = found[0] else {
            unreachable!()
        };
        let body = span_of(src, "42");
        assert_eq!((span.start, span.end), body, "{src}");
        assert!(matches!(subject.as_ref(), Sexp::Int(42, _)), "{src}");
    }
}

// spec: 09-macros.md section 9.2 -- synthesized defn structure
#[test]
fn synthesize_simple_clause() {
    let clause = MacroClause {
        fixed_params: vec![MacroParam::Name("a".into()), MacroParam::Name("b".into())],
        rest_param: None,
        body_sexp: Sexp::Symbol("a".to_string(), Span::SYNTHETIC, ReferenceScope::Enclosing),
    };
    let result = ClauseForm::of(&clause, Span::SYNTHETIC).form;

    // Should be (defn- macro-clause [...] (match ...))
    assert!(is_list_headed_by(&result, "defn-"));
    // Check function name
    if let Sexp::List(ch, _) = &result {
        assert!(matches!(&ch[1], Sexp::Symbol(s, _, _) if s == "macro-clause"));
        // Should have nested match chain with macros/SCons patterns
        assert!(contains_symbol(&result, "macros/SCons"));
        assert!(contains_symbol(&result, "match"));
    }
}

// spec: 01-lexical.md §1.4.9, 09-macros.md §9.2, §9.2.3 (DN5) — a finished
// clause is one private function under the caller's key, whatever its macro is
// called, and takes the arguments and the call's identity whether or not it
// holds an `x#`
#[test]
fn a_finished_clause_has_its_key_and_both_parameters() {
    for name in ["m", "->", "/"] {
        let src = format!("(defmacro {name} ([] '1) ([x] `(let [x# ~x] x#)))");
        let info = parse_defmacro(&parse_one(&src)).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert_eq!(info.name.as_ref(), name);
        for (index, clause) in info.clauses.iter().enumerate() {
            let key = cranelisp_types::macro_clause_name(name, index);
            let defn = synthesize_macro_clause_defn(key.clone(), clause, info.span)
                .unwrap_or_else(|e| panic!("{name}: {e:?}"));
            assert_eq!(defn.name, key);
            assert_eq!(defn.visibility, cranelisp_types::Visibility::Private);
            assert_eq!(defn.span, info.span);
            let params: Vec<_> = defn.params().iter().map(|(p, _)| p.as_ref()).collect();
            assert_eq!(params, ["clause0-args", "clause0-call"], "{key}");
            assert!(defn.params().iter().all(|(_, ty)| ty.is_some()), "{key}");
        }
    }
}

// spec: 09-macros.md §9.9.1 — an error in a clause's body is refused at its own
// span
#[test]
fn a_clause_that_does_not_build_is_refused_in_its_body() {
    for (src, at) in [
        ("(defmacro m [] (if 1 2))", "(if 1 2)"),
        ("(defmacro m [] (fn [u] `x#))", "x#"),
    ] {
        let info = parse_defmacro(&parse_one(src)).unwrap();
        let err =
            synthesize_macro_clause_defn("m".into(), &info.clauses[0], info.span).expect_err(src);
        assert_eq!(
            (err.span().start, err.span().end),
            span_of(src, at),
            "{src}"
        );
    }
}

/// The generated names of `src`'s first clause, in order: the text each starts
/// with, and the local that ends it.
fn generated_names(src: &str) -> Vec<(String, String)> {
    fn walk(sexp: &Sexp, out: &mut Vec<(String, String)>) {
        let (Sexp::List(items, _) | Sexp::Bracket(items, _)) = sexp else {
            if let Sexp::Annotated { subject, .. } = sexp {
                walk(subject, out);
            }
            return;
        };
        if let [
            Sexp::Symbol(concat, _, _),
            Sexp::Str(start, _),
            Sexp::Symbol(call, _, _),
        ] = &items[..]
            && concat == "primitives/str-concat"
        {
            out.push((start.clone(), call.clone()));
        }
        items.iter().for_each(|item| walk(item, out));
    }
    let info = parse_defmacro(&parse_one(src)).unwrap();
    let lowered = ClauseForm::of(&info.clauses[0], info.span)
        .lowered()
        .unwrap();
    let mut names = Vec::new();
    walk(&lowered, &mut names);
    names
}

// spec: 09-macros.md §9.8.1 (AG1) — in one clause, one `x#` of one template
// gives one name, and another symbol or another template gives another; the
// clause synthesised again gives the same
#[test]
fn a_generated_name_belongs_to_one_template_of_one_call() {
    let src = "(defmacro m [v] (f `(let [x# ~v y# 1] x#) 'x# `x# `(a ~(g `x#))))";
    let names = generated_names(src);
    let starts: Vec<_> = names.iter().map(|(start, _)| start.as_str()).collect();
    assert_eq!(
        starts,
        [
            "x__auto_0_",
            "y__auto_0_",
            "x__auto_0_",
            "x__auto_1_",
            "x__auto_3_"
        ]
    );
    assert!(
        names.iter().all(|(_, call)| call == "clause0-call"),
        "{names:?}"
    );
    generated_names("(defmacro other [] `z#)");
    assert_eq!(generated_names(src), names);
}

// spec: 09-macros.md §9.8.1 (AG1) — the local a name reads is the clause's
// second parameter, and is no name the clause holds
#[test]
fn a_generated_name_reads_the_clauses_own_parameter() {
    for (src, call) in [
        ("(defmacro m [x] `x#)", "clause0-call"),
        (
            "(defmacro m [clause0-call] `(x# ~clause0-call))",
            "clause1-call",
        ),
        ("(defmacro m [] (let [clause0-call 1] `x#))", "clause1-call"),
    ] {
        assert_eq!(
            generated_names(src),
            [("x__auto_0_".into(), call.into())],
            "{src}"
        );
        let info = parse_defmacro(&parse_one(src)).unwrap();
        let defn = synthesize_macro_clause_defn("m".into(), &info.clauses[0], info.span).unwrap();
        assert_eq!(defn.params()[1].0.as_ref(), call, "{src}");
    }
}

// spec: 09-macros.md section 9.2 -- zero-arg clause
#[test]
fn synthesize_zero_arg_clause() {
    let clause = MacroClause {
        fixed_params: vec![],
        rest_param: None,
        body_sexp: Sexp::Int(42, Span::SYNTHETIC),
    };
    let result = ClauseForm::of(&clause, Span::SYNTHETIC).form;

    // Should be (defn- macro-clause [...] :macros/Sexp 42)
    assert!(is_list_headed_by(&result, "defn-"));
    // No match chain: the body is the annotated literal itself
    let Sexp::List(ch, _) = &result else {
        panic!("expected synthesized defn list")
    };
    assert!(matches!(&ch[3], Sexp::Annotated { subject, .. }
        if matches!(subject.as_ref(), Sexp::Int(42, _))));
}

// spec: 09-macros.md section 9.2.2 -- rest param in synthesized defn
#[test]
fn synthesize_rest_param_clause() {
    let clause = MacroClause {
        fixed_params: vec![MacroParam::Name("x".into())],
        rest_param: Some("rest".into()),
        body_sexp: Sexp::Symbol("x".to_string(), Span::SYNTHETIC, ReferenceScope::Enclosing),
    };
    let result = ClauseForm::of(&clause, Span::SYNTHETIC).form;

    // The match chain should bind rest directly as the tail
    assert!(contains_symbol(&result, "rest"));
    assert!(contains_symbol(&result, "macros/SCons"));
}

// spec: 09-macros.md section 9.2.7 -- bracket destructure in synthesized defn
#[test]
fn synthesize_bracket_destructure_clause() {
    let clause = MacroClause {
        fixed_params: vec![
            MacroParam::Bracket {
                fixed: vec!["x".into(), "y".into()],
                rest: None,
            },
            MacroParam::Name("body".into()),
        ],
        rest_param: None,
        body_sexp: Sexp::Symbol(
            "body".to_string(),
            Span::SYNTHETIC,
            ReferenceScope::Enclosing,
        ),
    };
    let result = ClauseForm::of(&clause, Span::SYNTHETIC).form;

    // Should contain SexpBracket pattern for bracket destructuring
    assert!(contains_symbol(&result, "macros/SexpBracket"));
    assert!(contains_symbol(&result, "macros/SCons"));
}

// -- The clause's own locals (design/frontend/defmacro-synthesis.md §2.4) --

/// The clause shapes: no parameter, fixed, a rest, and a bracket first, last
/// and twice, with and without its own rest. Each body uses its parameters.
const CLAUSE_SHAPES: &[&str] = &[
    "(defmacro m [] 1)",
    "(defmacro m [& r] r)",
    "(defmacro m [x] x)",
    "(defmacro m [x y z] (f x y z))",
    "(defmacro m [x y & r] (f x y r))",
    "(defmacro m [[a b] y z] (f a b y z))",
    "(defmacro m [x y [a b]] (f x y a b))",
    "(defmacro m [[a b & q] y z] (f a b q y z))",
    "(defmacro m [x [a b & q] & r] (f x a b q r))",
    "(defmacro m [[a b c] [d e g] z] (f a b c d e g z))",
    "(defmacro m [[a b & p] [d e & q] & r] (f a b p d e q r))",
    "(defmacro m [[& p] [] z] (f p z))",
    "(defmacro m [clause0-args clause0-tail-0 [clause0-bracket-1 b]] (f clause0-args))",
    "(defmacro m [x y [a b]] (let [clause0-tail-1 x clause0-items-1 y] (f a b)))",
    "(defmacro m [x [a b c] z] (quote (clause0-inner-tail-1 clause0-bracket-2 clause1-args)))",
    "(defmacro m [clause0-call [a b]] (f clause0-call a b))",
    "(defmacro m [clause1-tail-0 y] (f clause0-tail-0 clause1-tail-0 y))",
    "(defmacro m [__args__ y] __args__)",
    "(defmacro m [x __t0__] __t0__)",
    "(defmacro m [__t1__ y] __t1__)",
    "(defmacro m [__inner_t1__ [a b]] __inner_t1__)",
    "(defmacro m [__bracket_1___items__ [a b]] __bracket_1___items__)",
];

/// `(defmacro m [N [a b]] N)` with the parameter `N` named by hand, as a macro
/// can name it (XN4).
fn forged_clause(name: &str) -> DefmacroInfo {
    let mut info = parse_defmacro(&parse_one("(defmacro m [N [a b]] N)")).unwrap();
    let clause = &mut info.clauses[0];
    clause.fixed_params[0] = MacroParam::Name(name.into());
    clause.body_sexp = Sexp::Symbol(name.to_string(), Span::SYNTHETIC, ReferenceScope::Enclosing);
    info
}

/// Every symbol the clause's parameters and body hold.
fn clause_symbols(info: &DefmacroInfo) -> Vec<String> {
    fn walk(sexp: &Sexp, out: &mut Vec<String>) {
        match sexp {
            Sexp::Symbol(name, _, _) => out.push(name.clone()),
            Sexp::List(items, _) | Sexp::Bracket(items, _) => {
                items.iter().for_each(|item| walk(item, out));
            }
            Sexp::Annotated {
                annotation,
                subject,
                ..
            } => {
                walk(annotation, out);
                walk(subject, out);
            }
            _ => {}
        }
    }
    let mut out = written_names(info);
    walk(&info.clauses[0].body_sexp, &mut out);
    out
}

/// The parameter names `info`'s first clause writes.
fn written_names(info: &DefmacroInfo) -> Vec<String> {
    let clause = &info.clauses[0];
    let mut names: Vec<String> = clause.rest_param.iter().map(|r| r.to_string()).collect();
    for param in &clause.fixed_params {
        match param {
            MacroParam::Name(name) => names.push(name.to_string()),
            MacroParam::Bracket { fixed, rest } => {
                names.extend(fixed.iter().chain(rest).map(|n| n.to_string()));
            }
        }
    }
    names
}

/// The clause's chain, outermost match first: what each match opens, and the
/// names its first arm binds.
fn match_chain(defn: &Sexp) -> Vec<(String, Vec<String>)> {
    fn text(sexp: &Sexp) -> String {
        match sexp {
            Sexp::Symbol(name, _, _) => name.clone(),
            other => panic!("expected a symbol, got {other:?}"),
        }
    }
    let Sexp::List(items, _) = defn else {
        panic!("expected a list, got {defn:?}");
    };
    let mut steps = Vec::new();
    let mut at = &items[3];
    while let Sexp::List(form, _) = at {
        assert_eq!(text(&form[0]), "match");
        let Sexp::Bracket(arms, _) = &form[2] else {
            panic!("expected arms, got {:?}", form[2]);
        };
        let bound = match &arms[0] {
            Sexp::List(pattern, _) => pattern[1..].iter().map(text).collect(),
            variable => vec![text(variable)],
        };
        steps.push((text(&form[1]), bound));
        at = &arms[1];
    }
    assert!(
        matches!(at, Sexp::Annotated { .. }),
        "ends in the body: {at:?}"
    );
    steps
}

/// What the clause's two parameters are called.
fn clause_parameters(defn: &Sexp) -> Vec<String> {
    let Sexp::List(items, _) = defn else {
        panic!("expected a list, got {defn:?}");
    };
    let Sexp::Bracket(params, _) = &items[2] else {
        panic!("expected parameters, got {:?}", items[2]);
    };
    assert_eq!(params.len(), 2, "{params:?}");
    params
        .iter()
        .map(|param| match param {
            Sexp::Annotated { subject, .. } => subject.format_flat(),
            other => panic!("expected an annotated parameter, got {other:?}"),
        })
        .collect()
}

// spec: 09-macros.md §9.2.2 (CL1) — every name a clause binds is one of the
// program's, or occurs nowhere in its parameters and body, whether written there
// or built by a macro (XN4)
#[test]
fn a_clause_binds_only_the_programs_names_and_names_it_does_not_hold() {
    let forged = [
        "(clause bracket 1)",
        "(clause args)",
        "__bracket_1__",
        "clause0-bracket-1",
    ];
    let shapes = CLAUSE_SHAPES
        .iter()
        .map(|src| (src.to_string(), parse_defmacro(&parse_one(src)).unwrap()))
        .chain(forged.map(|name| (format!("forged `{name}`"), forged_clause(name))));
    for (src, info) in shapes {
        let written = written_names(&info);
        let held = clause_symbols(&info);
        let defn = ClauseForm::of(&info.clauses[0], info.span).form;
        let mut bound = clause_parameters(&defn);
        bound.extend(match_chain(&defn).into_iter().flat_map(|(_, names)| names));
        for name in &bound {
            assert!(
                written.contains(name) || !held.contains(name),
                "{src}: the clause binds `{name}`, which its parameters or body hold"
            );
        }
        for name in &written {
            assert_eq!(
                bound.iter().filter(|b| *b == name).count(),
                1,
                "{src}: `{name}` is bound once"
            );
        }
        synthesize_macro_clause_defn("m".into(), &info.clauses[0], info.span)
            .unwrap_or_else(|e| panic!("{src}: {e:?}"));
    }
}

// spec: 09-macros.md §9.2.2 (CL1) — the locals take the smallest n for which
// no symbol of the clause begins with the literal text `clause<n>-`
#[test]
fn a_clause_takes_the_smallest_prefix_no_symbol_begins_with() {
    for (src, args) in [
        ("(defmacro m [x] x)", "clause0-args"),
        ("(defmacro m [clause00-args] clause00-args)", "clause0-args"),
        ("(defmacro m [clause+0-a] clause+0-a)", "clause0-args"),
        ("(defmacro m [clause0args] clause0args)", "clause0-args"),
        ("(defmacro m [clause0-] 1)", "clause1-args"),
        ("(defmacro m [clause01-a clause0-a] 1)", "clause1-args"),
        ("(defmacro m [clause0-a] (quote clause1-b))", "clause2-args"),
    ] {
        let info = parse_defmacro(&parse_one(src)).unwrap();
        let defn = ClauseForm::of(&info.clauses[0], info.span).form;
        assert_eq!(clause_parameters(&defn)[0], args, "{src}");
    }
}

// spec: 09-macros.md §9.2.2 (CL1) — a clause's locals depend on its text
// alone: the same clause synthesised twice, with others between, binds the same
#[test]
fn a_clause_synthesised_twice_binds_the_same_locals() {
    let locals = |src: &str| {
        let info = parse_defmacro(&parse_one(src)).unwrap();
        let defn = ClauseForm::of(&info.clauses[0], info.span).form;
        let mut bound = clause_parameters(&defn);
        bound.extend(match_chain(&defn).into_iter().flat_map(|(_, names)| names));
        bound
    };
    let src = "(defmacro m [x [a b] & r] (f x a b r))";
    let first = locals(src);
    for other in CLAUSE_SHAPES {
        locals(other);
    }
    assert_eq!(locals(src), first);
}

// spec: 09-macros.md §9.2.2, §9.2.7 (CL2) — each match opens the local the
// chain bound for it: no step rebinds a local that is still to be opened
#[test]
fn a_clause_opens_each_local_as_the_chain_bound_it() {
    for src in CLAUSE_SHAPES {
        let info = parse_defmacro(&parse_one(src)).unwrap();
        let written = written_names(&info);
        let defn = ClauseForm::of(&info.clauses[0], info.span).form;
        let steps = match_chain(&defn);
        let mut scope = clause_parameters(&defn);
        for (index, (opened, bound)) in steps.iter().enumerate() {
            assert!(scope.contains(opened), "{src}: `{opened}` is bound");
            scope.retain(|name| name != opened);
            let opened_later = |name: &String| steps[index + 1..].iter().any(|(o, _)| o == name);
            for (place, name) in bound.iter().enumerate() {
                assert!(
                    !bound[..place].contains(name),
                    "{src}: `{name}` is bound twice by one pattern"
                );
                assert!(
                    !(scope.contains(name) && (written.contains(name) || opened_later(name))),
                    "{src}: step {index} rebinds the live `{name}`"
                );
                scope.push(name.clone());
            }
        }
    }
}

// -- Type annotation in synthesized param --

// spec: 01-lexical §1.4.5; 09-macros §§9.1–9.2 — a synthesized typed
// macro parameter uses the same structural annotation as parsed source.
#[test]
fn synthesize_has_slist_sexp_annotation() {
    let clause = MacroClause {
        fixed_params: vec![MacroParam::Name("x".into())],
        rest_param: None,
        body_sexp: Sexp::Symbol("x".to_string(), Span::SYNTHETIC, ReferenceScope::Enclosing),
    };
    let result = ClauseForm::of(&clause, Span::SYNTHETIC).form;

    // The param bracket contains the reader-folded annotation shape, with
    // the FQ element type required for cross-module resolution.
    let Sexp::List(defn, _) = result else {
        panic!("expected synthesized defn list");
    };
    let Sexp::Bracket(params, _) = &defn[2] else {
        panic!("expected synthesized parameter bracket");
    };
    assert_eq!(params.len(), 2);
    assert!(matches!(&params[1], Sexp::Annotated { annotation, .. }
        if matches!(annotation.as_ref(), Sexp::Symbol(ty, _, _) if ty == "primitives/String")));
    let Sexp::Annotated {
        annotation,
        subject,
        ..
    } = &params[0]
    else {
        panic!("expected structural parameter annotation");
    };
    assert!(matches!(
        annotation.as_ref(),
        Sexp::List(items, _) if matches!(items.as_slice(),
            [Sexp::Symbol(list, _, _), Sexp::Symbol(element, _, _)]
                if list == "macros/SList" && element == "macros/Sexp")
    ));
    assert!(matches!(subject.as_ref(), Sexp::Symbol(name, _, _) if name == "clause0-args"));
}

// -------------------------------------------------------------------
// Rendered-diagnostic tier (FIXME 0500)
//
// `parse_defmacro` emits ParseError diagnostics for malformed defmacro
// forms. This tier guards the P6 class (0485): a real source span, the
// defmacro requirement named, and NO Debug-format struct dump in the
// user-facing text. Submodule × scenario-class per METHOD §2.2.
// spec: repl/spec.md §"Self-documenting REPL" — no opaque errors.
// -------------------------------------------------------------------
mod rendered_diagnostics {
    use super::*;

    const SYNTHETIC_SPAN_BASE: u32 = 1_000_000;

    fn err(src: &str) -> cranelisp_types::CranelispError {
        let sexp = parse_one(src);
        parse_defmacro(&sexp).expect_err("expected a defmacro error")
    }

    fn assert_real_span(e: &cranelisp_types::CranelispError, src: &str) {
        let s = e.span();
        assert!(
            s.start < SYNTHETIC_SPAN_BASE && s.end < SYNTHETIC_SPAN_BASE,
            "defmacro diagnostic carries a synthetic span {s}: {}",
            e.message(),
        );
        assert!(
            s.end as usize <= src.len(),
            "defmacro span {s} exceeds source length {} for {src:?}",
            src.len(),
        );
    }

    fn assert_no_debug_artifacts(e: &cranelisp_types::CranelispError) {
        let m = e.message();
        assert!(
            !m.contains("Span {"),
            "message leaks a Debug span struct: {m}"
        );
        assert!(
            !m.contains("Sexp::"),
            "message leaks a Debug Sexp variant: {m}"
        );
        assert!(
            !m.contains("ErrorLocation"),
            "message leaks ErrorLocation: {m}"
        );
    }

    // -- positive: too-few-forms names the defmacro requirement --

    // spec: 07-macros §7.1 — defmacro requires a name and clause.
    #[test]
    fn defmacro_too_few_names_requirement_with_real_span() {
        let e = err("(defmacro)");
        assert!(e.message().contains("defmacro"), "got: {}", e.message());
        assert_real_span(&e, "(defmacro)");
        assert_no_debug_artifacts(&e);
    }

    // -- edge: non-symbol name is diagnosed --

    // spec: 07-macros §7.1 — defmacro name must be a symbol.
    #[test]
    fn defmacro_non_symbol_name_is_diagnosed_cleanly() {
        let e = err("(defmacro 5 [] 1)");
        assert!(
            e.message().contains("name must be a symbol"),
            "got: {}",
            e.message(),
        );
        assert_real_span(&e, "(defmacro 5 [] 1)");
        assert_no_debug_artifacts(&e);
    }

    // -- negative: no internal artifacts leak across a spread of shapes --

    #[test]
    fn no_defmacro_diagnostic_leaks_debug_or_synthetic_span() {
        for src in ["(defmacro)", "(defmacro foo)", "(defmacro 5 [] 1)"] {
            let e = err(src);
            assert_no_debug_artifacts(&e);
            assert_real_span(&e, src);
        }
    }
}
