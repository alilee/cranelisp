use super::*;

/// Helper: parse a source string into a single Sexp.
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

// -- Integer literal expansion --

// spec: 09-macros.md section 9.4.2 -- integer literal in quasiquote
#[test]
fn expand_qq_integer() {
    let sexp = parse_one("`42");
    let result = expand_quasiquotes(&sexp).unwrap();
    assert!(is_list_headed_by(&result, "macros/SexpInt"));
    if let Sexp::List(ch, _) = &result {
        assert!(matches!(&ch[1], Sexp::Int(42, _)));
    }
}

// -- String literal expansion --

// spec: 09-macros.md section 9.4.2 -- string literal in quasiquote
#[test]
fn expand_qq_string() {
    let sexp = parse_one("`\"hello\"");
    let result = expand_quasiquotes(&sexp).unwrap();
    assert!(is_list_headed_by(&result, "macros/SexpStr"));
    if let Sexp::List(ch, _) = &result {
        assert!(matches!(&ch[1], Sexp::Str(s, _) if s == "hello"));
    }
}

// -- Symbol expansion --

// spec: 09-macros.md section 9.4.2 -- symbol in quasiquote
#[test]
fn expand_qq_symbol() {
    let sexp = parse_one("`foo");
    let result = expand_quasiquotes(&sexp).unwrap();
    assert!(is_list_headed_by(&result, "macros/SexpSym"));
    if let Sexp::List(ch, _) = &result {
        assert!(matches!(&ch[1], Sexp::Str(s, _) if s == "foo"));
    }
}

// -- Unquote pass-through --

// spec: 09-macros.md section 9.4.2 -- unquote evaluates expr
#[test]
fn expand_qq_unquote() {
    let sexp = parse_one("`~x");
    let result = expand_quasiquotes(&sexp).unwrap();
    // ~x should pass through as a bare symbol reference
    assert!(matches!(&result, Sexp::Symbol(s, _, _) if s == "x"));
}

// -- List expansion (nested SCons/SNil) --

// spec: 09-macros.md section 9.4.2 -- list in quasiquote
#[test]
fn expand_qq_list() {
    let sexp = parse_one("`(a b)");
    let result = expand_quasiquotes(&sexp).unwrap();
    // Should be (macros/SexpList (macros/SCons <a> (macros/SCons <b> macros/SNil)))
    assert!(is_list_headed_by(&result, "macros/SexpList"));
    assert!(contains_symbol(&result, "macros/SCons"));
    assert!(contains_symbol(&result, "macros/SNil"));
}

// -- Bracket expansion --

// spec: 09-macros.md section 9.4.2 -- bracket in quasiquote
#[test]
fn expand_qq_bracket() {
    let sexp = parse_one("`[a b]");
    let result = expand_quasiquotes(&sexp).unwrap();
    // Should be (macros/SexpBracket (macros/SCons <a> (macros/SCons <b> macros/SNil)))
    assert!(is_list_headed_by(&result, "macros/SexpBracket"));
    assert!(contains_symbol(&result, "macros/SCons"));
}

// -- Float and Bool expansion --

// spec: 09-macros.md section 9.4.2 -- float literal in quasiquote
#[test]
fn expand_qq_float() {
    let sexp = parse_one("`3.14");
    let result = expand_quasiquotes(&sexp).unwrap();
    assert!(is_list_headed_by(&result, "macros/SexpFloat"));
}

// spec: 09-macros.md section 9.4.2 -- boolean literal in quasiquote
#[test]
fn expand_qq_bool() {
    let sexp = parse_one("`true");
    let result = expand_quasiquotes(&sexp).unwrap();
    assert!(is_list_headed_by(&result, "macros/SexpBool"));
}

// -- Generated names --

// spec: 09-macros.md §9.8.1 (AG1) — `x#` under a nested quasiquote or a plain
// quote stays as written
#[test]
fn x_hash_outside_the_outer_template_stays_as_written() {
    for src in ["``x#", "'x#"] {
        let lowered = expand_quasiquotes(&parse_one(src)).unwrap();
        assert!(contains_string(&lowered, "x#"), "{src}: {lowered:?}");
    }
}

// -- Nested quasiquote (depth > 0) --

// spec: 09-macros.md section 9.4.2 -- nested quasiquote increments depth
#[test]
fn expand_qq_nested() {
    // ``~x should produce (SexpList (SCons (SexpSym "quasiquote") (SCons (SexpList ...) SNil)))
    // The inner quasiquote form is structurally quoted, not expanded
    let sexp = parse_one("``~x");
    let result = expand_quasiquotes(&sexp).unwrap();
    // The result should contain "quasiquote" as a quoted symbol
    assert!(contains_symbol(&result, "macros/SexpSym"));
    // And the inner ~x should NOT have been passed through
    // (it should be quoted as a list with "unquote" head)
}

// -- Quote expansion --

// spec: 09-macros.md section 9.4.2 -- quote is pure structural quotation
#[test]
fn expand_quote_basic() {
    let sexp = parse_one("'(a b)");
    let result = expand_quasiquotes(&sexp).unwrap();
    assert!(is_list_headed_by(&result, "macros/SexpList"));
    assert!(contains_symbol(&result, "macros/SCons"));
}

// spec: 09-macros.md §9.4.1–§9.4.2 — the shared closed quote-head
// classifier preserves the frontend fold's exact family boundary.
#[test]
fn shared_quote_head_classifier_preserves_all_frontend_branches() {
    let quote = expand_quasiquotes(&parse_one("'x")).unwrap();
    assert!(is_list_headed_by(&quote, "macros/SexpSym"));

    let quasiquote = expand_quasiquotes(&parse_one("`~x")).unwrap();
    assert!(matches!(quasiquote, Sexp::Symbol(ref name, _, _) if name == "x"));

    for source in ["~x", "~@xs"] {
        let input = parse_one(source);
        assert_eq!(
            expand_quasiquotes(&input).unwrap(),
            input,
            "standalone unquote forms must recurse unchanged to the AST backstop"
        );
    }

    for source in ["(macros/quote x)", "(quote x y)"] {
        let input = parse_one(source);
        assert_eq!(
            expand_quasiquotes(&input).unwrap(),
            input,
            "qualified and wrong-arity heads are ordinary lists: {source}"
        );
    }
}

// spec: 09-macros.md §9.4.2 — quote inside a quasiquote template is
// structural data, not a nested request for pure quote expansion.
#[test]
fn quote_inside_quasiquote_remains_structural() {
    let result = expand_quasiquotes(&parse_one("`(quote x)")).unwrap();
    assert!(is_list_headed_by(&result, "macros/SexpList"));
    assert!(contains_string(&result, "quote"));
    assert!(contains_string(&result, "x"));
}

// -- Unquote splicing --

// spec: 09-macros.md section 9.4.2 -- unquote-splicing in list
#[test]
fn expand_qq_splice_in_list() {
    let sexp = parse_one("`(a ~@xs b)");
    let result = expand_quasiquotes(&sexp).unwrap();
    // Should contain sconcat call for splicing
    assert!(contains_symbol(&result, "macros/sconcat"));
    assert!(is_list_headed_by(&result, "macros/SexpList"));
}

// -- Splicing at top level is an error --

// spec: 09-macros.md section 9.4.2 -- unquote-splicing at top level
#[test]
fn expand_qq_splice_top_level_error() {
    let sexp = parse_one("`~@xs");
    let result = expand_quasiquotes(&sexp);
    assert!(result.is_err(), "~@ at top level should be an error");
}

// -- Empty list --

// spec: 09-macros.md section 9.4.2 -- empty list in quasiquote
#[test]
fn expand_qq_empty_list() {
    let sexp = parse_one("`()");
    let result = expand_quasiquotes(&sexp).unwrap();
    assert!(is_list_headed_by(&result, "macros/SexpList"));
    assert!(contains_symbol(&result, "macros/SNil"));
}

// spec: 09-macros §9.4 — quote and quasiquote preserve annotated forms as
// `SexpAnnotated` with two recursively quoted halves.
#[test]
fn quote_and_quasiquote_preserve_annotated_node_shape() {
    for source in ["':Int 5", "`:Int 5"] {
        let result = expand_quasiquotes(&parse_one(source)).unwrap();
        assert!(
            contains_symbol(&result, "macros/SexpAnnotated"),
            "{source}: {result:?}"
        );
    }
}

// spec: 09-macros §9.4 — unquote-splicing cannot occupy the single
// annotation half of an annotated form.
#[test]
fn annotation_half_splice_is_rejected_in_quasiquote() {
    let err = expand_quasiquotes(&parse_one("`:~@xs value"))
        .expect_err("splice cannot stand as one annotation half");
    assert!(err.message().contains("unquote-splicing"));
}

// spec: 09-macros §9.4 — unquote-splicing cannot occupy the single
// subject half of an annotated form.
#[test]
fn annotation_subject_splice_is_rejected_in_quasiquote() {
    let err = expand_quasiquotes(&parse_one("`:Int ~@xs"))
        .expect_err("splice cannot stand as the annotated subject");
    assert!(err.message().contains("unquote-splicing"));
}

// spec: 09-macros §9.4 — unquote is permitted in either half of an
// annotated quasiquote form.
#[test]
fn unquote_is_processed_in_both_annotated_halves() {
    for source in ["`:~ty value", "`:Int ~value"] {
        let expanded = expand_quasiquotes(&parse_one(source)).unwrap();
        assert!(contains_symbol(&expanded, "macros/SexpAnnotated"));
    }
}

// -- Helpers for tests --

fn contains_string(sexp: &Sexp, expected: &str) -> bool {
    match sexp {
        Sexp::Str(value, _) => value == expected,
        Sexp::List(children, _) | Sexp::Bracket(children, _) => children
            .iter()
            .any(|child| contains_string(child, expected)),
        Sexp::Annotated {
            annotation,
            subject,
            ..
        } => contains_string(annotation, expected) || contains_string(subject, expected),
        _ => false,
    }
}

/// The quote fold's two bounds (spec appendix C §C.7; row NL-1;
/// `design/frontend/quasiquote-fold.md` §8).
mod nesting {
    use super::*;
    use crate::COMPILATION_NESTING_LIMIT as LIMIT;
    use crate::nesting::on_compile_stack;

    /// The depth of a tree in the levels the AST build's gate counts.
    fn depth(sexp: &Sexp) -> usize {
        match sexp {
            Sexp::List(items, _) | Sexp::Bracket(items, _) => {
                1 + items.iter().map(depth).max().unwrap_or(0)
            }
            Sexp::Annotated {
                annotation,
                subject,
                ..
            } => 1 + depth(annotation).max(depth(subject)),
            _ => 0,
        }
    }

    fn assert_refused_at(err: &CranelispError, at: Span) {
        let message = err.to_string();
        assert!(
            message.contains("nesting limit") && message.contains(&LIMIT.to_string()),
            "the refusal names the limit and its value: {message}"
        );
        assert_eq!(err.location().span, at, "{message}");
    }

    fn flat_quoted_list(elements: usize) -> String {
        format!("'({})", vec!["a"; elements].join(" "))
    }

    fn nested_quoted_list(levels: usize) -> String {
        format!("'{}a{}", "(a ".repeat(levels), ")".repeat(levels))
    }

    // spec: appendix-c-nfr §C.7 — a flat quoted list of n elements lowers
    // n + 2 deep; the lowering emits up to the limit and refuses past it,
    // located at the quote.
    #[test]
    fn flat_quoted_list_is_bounded_by_its_emitted_depth() {
        on_compile_stack(|| {
            let at_limit = parse_one(&flat_quoted_list(LIMIT - 2));
            assert_eq!(depth(&expand_quasiquotes(&at_limit).unwrap()), LIMIT);
            let past = parse_one(&flat_quoted_list(LIMIT - 1));
            let err = expand_quasiquotes(&past).expect_err("one level past the limit");
            assert_refused_at(&err, past.span());
        });
    }

    // spec: appendix-c-nfr §C.7 — a written level of quoted nesting costs
    // three emitted levels: the container and two cons cells. The innermost
    // `(a a)` lowers four deep.
    #[test]
    fn nested_quoted_list_costs_three_levels_a_level() {
        on_compile_stack(|| {
            let levels = (LIMIT - 1) / 3;
            let at_limit = parse_one(&nested_quoted_list(levels));
            assert_eq!(
                depth(&expand_quasiquotes(&at_limit).unwrap()),
                3 * levels + 1
            );
            let past = parse_one(&nested_quoted_list(levels + 1));
            let err = expand_quasiquotes(&past).expect_err("past the limit");
            assert_refused_at(&err, past.span());
        });
    }

    // spec: appendix-c-nfr §C.7 — a refusal far past the limit does not
    // build, walk or drop the deep tree: a flat list of 100,000 elements is
    // the same located refusal on a test thread's stack.
    #[test]
    fn long_flat_list_is_refused_without_building_its_chain() {
        on_compile_stack(|| {
            let past = parse_one(&flat_quoted_list(100_000));
            let err = expand_quasiquotes(&past).expect_err("far past the limit");
            assert_refused_at(&err, past.span());
            let qq = parse_one(&format!("`({})", vec!["a"; 100_000].join(" ")));
            let err = expand_quasiquotes(&qq).expect_err("far past the limit");
            assert_refused_at(&err, qq.span());
        });
    }

    /// `k` nested `let`s, each in the binding-value position of the next:
    /// two bracket levels a `let`, one built level.
    fn nested_lets(k: usize) -> String {
        format!("{}0{}", "(let [v ".repeat(k), "] 0)".repeat(k))
    }

    // spec: appendix-c-nfr §C.7 — an unquoted or spliced expression adds no
    // emitted depth (row NL-1). A quasiquote near the top of a form whose
    // unquoted code holds fixed-shape brackets close to the limit builds:
    // the descent holds its bracket nesting, the gate its built nesting.
    #[test]
    fn active_expression_with_fixed_shape_brackets_builds() {
        on_compile_stack(|| {
            // The innermost `let`'s binding vector sits at level 512 of the
            // written form; built, the innermost `let` is at level 260.
            for splice in ["~", "~@"] {
                let source = format!("`(a (b {splice}{}))", nested_lets(254));
                let form = parse_one(&source);
                if let Err(e) = crate::build_forms(std::slice::from_ref(&form)) {
                    panic!("`{splice}`: the gate builds it, so no walk refuses it: {e}");
                }
            }
        });
    }

    // spec: appendix-c-nfr §C.7 — what the lowering itself emits is still
    // bounded: an active expression ending a chain adds no level, and a chain
    // one element too long is refused at the quasiquote.
    #[test]
    fn chain_too_long_is_refused_beside_an_active_expression() {
        on_compile_stack(|| {
            let chain = |atoms: usize| parse_one(&format!("`({} ~x)", vec!["a"; atoms].join(" ")));
            // n elements lower n + 1 deep when the last is active.
            assert_eq!(
                depth(&expand_quasiquotes(&chain(LIMIT - 2)).unwrap()),
                LIMIT
            );
            let past = chain(LIMIT - 1);
            let err = expand_quasiquotes(&past).expect_err("one element too many");
            assert_refused_at(&err, past.span());
        });
    }

    // spec: appendix-c-nfr §C.7 — a generated name lowers one level deeper than
    // any other atom, and is counted so.
    #[test]
    fn a_generated_name_costs_two_levels() {
        on_compile_stack(|| {
            let list = |atoms: usize| parse_one(&format!("`({} x#)", vec!["a"; atoms].join(" ")));
            let at_limit = expand_clause(&list(LIMIT - 4), "call").unwrap();
            assert_eq!(depth(&at_limit), LIMIT);
            let past = list(LIMIT - 3);
            let err = expand_clause(&past, "call").expect_err("one element too many");
            assert_refused_at(&err, past.span());
        });
    }

    // spec: appendix-c-nfr §C.7 — the refusal is at the innermost written
    // container whose emitted depth passes the limit, not at the root.
    #[test]
    fn refusal_names_the_innermost_container_past_the_limit() {
        on_compile_stack(|| {
            let inner = flat_quoted_list(LIMIT).replacen('\'', "", 1);
            let source = format!("'(b {inner})");
            let form = parse_one(&source);
            let err = expand_quasiquotes(&form).expect_err("the inner list is past the limit");
            let inner_offset = source.find("(a").unwrap() as u32;
            assert_eq!(err.location().span.start, inner_offset);
            assert_refused_at(&err, Span::new(inner_offset, source.len() as u32 - 1));
        });
    }

    // spec: appendix-c-nfr §C.7 — the fold bounds its own descent through any
    // tree, including one no reader bounded.
    #[test]
    fn descent_through_unquoted_structure_is_bounded() {
        on_compile_stack(|| {
            let mut node = Sexp::Int(0, Span::new(1, 2));
            for i in 0..100_000u32 {
                node = Sexp::Bracket(vec![node], Span::new(10 + 2 * i, 11 + 2 * i));
            }
            let err = expand_quasiquotes(&node).expect_err("far past the limit");
            let message = err.to_string();
            assert!(message.contains("nesting limit"), "{message}");
            // Released iteratively so the test thread's stack is not the subject.
            while let Sexp::Bracket(mut items, _) = node {
                node = items.pop().unwrap();
            }
        });
    }

    // spec: appendix-c-nfr §C.7 — each lowered container carries the span of
    // the written list, vector or annotated form it replaces, and the root
    // carries the quote's; cons cells and atoms stay synthetic.
    #[test]
    fn lowered_containers_carry_their_written_span() {
        let source = "'(a [b] :T c)";
        let form = parse_one(source);
        let Sexp::List(quote_children, quote_span) = &form else {
            panic!("a quote form")
        };
        let Sexp::List(written, _) = &quote_children[1] else {
            panic!("a quoted list")
        };
        let lowered = expand_quasiquotes(&form).unwrap();
        assert_eq!(
            lowered.span(),
            *quote_span,
            "the root carries the quote's span"
        );

        let Sexp::List(root, _) = &lowered else {
            panic!("a container")
        };
        // (SexpList (SCons a (SCons [b] (SCons :T c SNil))))
        let mut cell = &root[1];
        let mut elements = Vec::new();
        while let Sexp::List(cons, span) = cell {
            assert!(span.start >= 1_000_000, "cons cells stay synthetic");
            elements.push(&cons[1]);
            cell = &cons[2];
        }
        assert_eq!(elements.len(), 3);
        assert!(
            elements[0].span().start >= 1_000_000,
            "atoms stay synthetic"
        );
        assert_eq!(
            elements[1].span(),
            written[1].span(),
            "the vector's container"
        );
        assert_eq!(
            elements[2].span(),
            written[2].span(),
            "the annotated form's container"
        );
        assert!(contains_symbol(elements[1], "macros/SexpBracket"));
        assert!(contains_symbol(elements[2], "macros/SexpAnnotated"));
    }
}

/// An active unquote or splice is lowered where it sits, so any quote it
/// holds must be lowered there too: no second pass over the output follows.
mod active_expression_quotes {
    use super::*;

    /// True when a quote-family head survives anywhere in the tree.
    fn holds_quote_head(sexp: &Sexp) -> bool {
        match sexp {
            Sexp::List(children, _) => {
                quote_head(children).is_some() || children.iter().any(holds_quote_head)
            }
            Sexp::Bracket(children, _) => children.iter().any(holds_quote_head),
            Sexp::Annotated {
                annotation,
                subject,
                ..
            } => holds_quote_head(annotation) || holds_quote_head(subject),
            _ => false,
        }
    }

    fn assert_lowered_once(source: &str) {
        let once = expand_quasiquotes(&parse_one(source)).unwrap();
        assert!(
            !holds_quote_head(&once),
            "`{source}`: the active expression's quote is lowered: {}",
            once.format_flat()
        );
        assert!(
            contains_string(&once, "b"),
            "`{source}`: the inner quote's symbol is present as data"
        );
        let twice = expand_quasiquotes(&once).unwrap();
        assert_eq!(twice, once, "`{source}`: a second call changes nothing");
    }

    // spec: 09-macros.md §9.4.4 — an unquoted expression holding a quote is
    // lowered in place and the result is a fixpoint.
    #[test]
    fn unquoted_quote_is_lowered() {
        assert_lowered_once("`(a ~'(b))");
    }

    // spec: 09-macros.md §9.4.4 — a spliced expression holding a quote is
    // lowered in place and the result is a fixpoint.
    #[test]
    fn spliced_quote_is_lowered() {
        assert_lowered_once("`(a ~@'(b))");
    }

    // spec: 09-macros.md §9.4.4 — a quasiquote inside an active unquote is
    // lowered with its own unquotes.
    #[test]
    fn unquoted_quasiquote_is_lowered() {
        assert_lowered_once("`(a ~`(b ~c))");
    }
}

/// Where an `x#` may stand (row AG2 of
/// `design/frontend/quasiquote-fold.md` §9.6).
mod generated_name_scope {
    use super::*;
    use crate::{build_form, build_forms, parse_defmacro, synthesize_macro_clause_defn};

    type Verdict = (&'static str, Result<(), CranelispError>);

    /// The two public entries, each asked of `form`.
    fn built(form: &Sexp) -> Vec<Verdict> {
        vec![
            ("build_form", build_form(form).map(drop)),
            (
                "build_forms",
                build_forms(std::slice::from_ref(form)).map(drop),
            ),
        ]
    }

    /// The two entries, and the synthesis of each clause of a `defmacro`.
    fn judged(form: &Sexp) -> Vec<Verdict> {
        let mut verdicts = built(form);
        let info = parse_defmacro(form).unwrap();
        let clauses = info
            .clauses
            .iter()
            .map(|clause| synthesize_macro_clause_defn("m".into(), clause, info.span))
            .try_for_each(|defn| defn.map(drop));
        verdicts.push(("clause", clauses));
        verdicts
    }

    /// `verdict` refuses `source` at its first `x#`, by name.
    fn assert_refused(source: &str, (entry, verdict): Verdict) {
        let Err(err) = verdict else {
            panic!("{entry}: {source}: accepted");
        };
        let start = source.find("x#").unwrap() as u32;
        assert_eq!(err.span(), Span::new(start, start + 2), "{entry}: {source}");
        assert!(
            err.message().contains("`x#`") && err.message().contains("defmacro"),
            "{entry}: {source}: {}",
            err.message()
        );
    }

    fn assert_accepted(source: &str, (entry, verdict): Verdict) {
        verdict.unwrap_or_else(|e| panic!("{entry}: {source}: {e}"));
    }

    // spec: 09-macros.md §9.8.1 (AG2) — outside a macro's body `x#` is refused
    // at the first one
    #[test]
    fn a_form_that_is_no_macro_refuses_a_generated_name() {
        for source in [
            "(defn f [] `(a x# y#))",
            "(defn f ([] 1) ([v] `x#))",
            "(impl T Int (defn m [self] `x#))",
            "(defn f [] `(a ~(g `x#)))",
            "(defn f [] `(a ~@(g `x#)))",
            "(defn f [] ``(a ~x#))",
        ] {
            for verdict in built(&parse_one(source)) {
                assert_refused(source, verdict);
            }
        }
        for source in ["`x#", "(g `[b x#])", ":T `(fn [x#] x#)"] {
            let verdict = build_forms(&[parse_one(source)]).map(drop);
            assert_refused(source, ("build_forms", verdict));
        }
    }

    // spec: 09-macros.md §9.8.1 (AG2) — a function in a macro's body may run
    // more than once in a call, so a template there refuses `x#`
    #[test]
    fn a_function_in_a_macros_body_refuses_a_generated_name() {
        for source in [
            "(defmacro m [] (let [k (fn [u] `x#)] (k 0)))",
            "(defmacro m [] (let [k (lambda [u] `x#)] (k 0)))",
            "(defmacro m [] (fn [u] (g `x#)))",
            "(defmacro m [] `(a ~(g (fn [u] `x#))))",
            "(defmacro m [] `(a ~@(g (fn [u] `x#))))",
            "(defmacro m [] (fn [u] `(a ~(g `x#))))",
            "(defmacro m ([] 1) ([v] (fn [u] `x#)))",
        ] {
            for verdict in judged(&parse_one(source)) {
                assert_refused(source, verdict);
            }
        }
    }

    // spec: 09-macros.md §9.8.1 (AG2) — accepted directly in a clause, where
    // the only `fn` around it is template text, and wherever `x#` is data
    #[test]
    fn a_generated_name_is_accepted_where_it_is_legal() {
        for body in [
            "`x#",
            "(g `(let [x# 1] x#) `x#)",
            "`(a ~(g `x#))",
            "`((fn [x#] x#) 7)",
            "`((lambda [x#] x#) 7)",
            "`(fn [a] ~(g `x#))",
            "(g (fn [u] u) `x#)",
            "(fn [u] ``x#)",
            "(fn [u] '(a x#))",
        ] {
            for source in [
                format!("(defmacro m [] {body})"),
                format!("(defmacro m ([] 1) ([v] {body}))"),
            ] {
                for verdict in judged(&parse_one(&source)) {
                    assert_accepted(&source, verdict);
                }
            }
        }
        for source in ["(defn f [] ``x#)", "(defn f [] '(a x#))"] {
            for verdict in built(&parse_one(source)) {
                assert_accepted(source, verdict);
            }
        }
    }

    // spec: 09-macros.md §9.4.4 (AG2b) — a built `defmacro` keeps each clause
    // as written; clause synthesis is what lowers it
    #[test]
    fn a_built_macro_holds_its_clauses_as_written() {
        let form = parse_one("(defmacro m ([] `(let [x# 1] x#)) ([v] '(a v)))");
        let entries = build_form(&form).unwrap();
        let [cranelisp_types::ParsedEntry::Macro { info }] = &entries[..] else {
            panic!("expected one macro, got {entries:?}");
        };
        assert_eq!(
            format!("{:?}", info.clauses),
            format!("{:?}", parse_defmacro(&form).unwrap().clauses)
        );
    }
}
