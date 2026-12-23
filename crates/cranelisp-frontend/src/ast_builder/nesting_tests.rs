//! The AST build's nesting gate (spec appendix C §C.7; row NL-1;
//! `design/frontend/ast-builder.md` §9), over every node kind the builder
//! recurses through.
//!
//! The fixtures are built as `Sexp` trees rather than read, because the
//! reader refuses the same depths first. Every node carries a distinct
//! non-empty span, so a refusal's location identifies the node it names.

use super::*;
use crate::COMPILATION_NESTING_LIMIT as LIMIT;
use crate::nesting::on_compile_stack;

/// Mints nodes with distinct written (non-empty) spans.
struct Src {
    next: u32,
}

impl Src {
    fn new() -> Self {
        Src { next: 1 }
    }
    fn span(&mut self) -> Span {
        self.next += 2;
        Span::new(self.next, self.next + 1)
    }
    fn sym(&mut self, name: &str) -> Sexp {
        Sexp::Symbol(name.to_string(), self.span(), ReferenceScope::Enclosing)
    }
    fn int(&mut self) -> Sexp {
        Sexp::Int(0, self.span())
    }
    fn list(&mut self, items: Vec<Sexp>) -> Sexp {
        Sexp::List(items, self.span())
    }
    fn bracket(&mut self, items: Vec<Sexp>) -> Sexp {
        Sexp::Bracket(items, self.span())
    }
    fn ann(&mut self, annotation: Sexp, subject: Sexp) -> Sexp {
        Sexp::Annotated {
            annotation: Box::new(annotation),
            subject: Box::new(subject),
            span: self.span(),
        }
    }
}

/// Adds one built level around its argument.
type Wrap = fn(&mut Src, Sexp) -> Sexp;

/// Wraps `leaf` `count` times; returns the tree and the span of the
/// innermost wrap, the deepest counted node.
fn nest(src: &mut Src, wrap: Wrap, leaf: Sexp, count: usize) -> (Sexp, Span) {
    let mut node = wrap(src, leaf);
    let innermost = node.span();
    for _ in 1..count {
        node = wrap(src, node);
    }
    (node, innermost)
}

// -- Expression wraps: each counted node is the wrap's root. --

fn application(s: &mut Src, x: Sexp) -> Sexp {
    let f = s.sym("f");
    s.list(vec![f, x])
}
fn vector(s: &mut Src, x: Sexp) -> Sexp {
    s.bracket(vec![x])
}
fn annotated_expr(s: &mut Src, x: Sexp) -> Sexp {
    let t = s.sym("Int");
    s.ann(t, x)
}
fn let_value(s: &mut Src, x: Sexp) -> Sexp {
    let (head, name, body) = (s.sym("let"), s.sym("v"), s.int());
    let bindings = s.bracket(vec![name, x]);
    s.list(vec![head, bindings, body])
}
fn let_body(s: &mut Src, x: Sexp) -> Sexp {
    let (head, name, value) = (s.sym("let"), s.sym("v"), s.int());
    let bindings = s.bracket(vec![name, value]);
    s.list(vec![head, bindings, x])
}
fn if_cond(s: &mut Src, x: Sexp) -> Sexp {
    let (head, a, b) = (s.sym("if"), s.int(), s.int());
    s.list(vec![head, x, a, b])
}
fn if_then(s: &mut Src, x: Sexp) -> Sexp {
    let (head, c, b) = (s.sym("if"), s.int(), s.int());
    s.list(vec![head, c, x, b])
}
fn if_else(s: &mut Src, x: Sexp) -> Sexp {
    let (head, c, a) = (s.sym("if"), s.int(), s.int());
    s.list(vec![head, c, a, x])
}
fn fn_body(s: &mut Src, x: Sexp) -> Sexp {
    let (head, p) = (s.sym("fn"), s.sym("p"));
    let params = s.bracket(vec![p]);
    s.list(vec![head, params, x])
}
fn match_scrutinee(s: &mut Src, x: Sexp) -> Sexp {
    let (head, wild, body) = (s.sym("match"), s.sym("_"), s.int());
    let arms = s.bracket(vec![wild, body]);
    s.list(vec![head, x, arms])
}
fn match_arm_body(s: &mut Src, x: Sexp) -> Sexp {
    let (head, scrutinee, wild) = (s.sym("match"), s.int(), s.sym("_"));
    let arms = s.bracket(vec![wild, x]);
    s.list(vec![head, scrutinee, arms])
}
fn trace(s: &mut Src, x: Sexp) -> Sexp {
    let head = s.sym("trace");
    s.list(vec![head, x])
}

// -- Type-expression wraps. --

fn type_application(s: &mut Src, x: Sexp) -> Sexp {
    let head = s.sym("Vec");
    s.list(vec![head, x])
}
fn fn_type_param(s: &mut Src, x: Sexp) -> Sexp {
    let (head, ret) = (s.sym("Fn"), s.sym("Int"));
    let params = s.bracket(vec![x]);
    s.list(vec![head, params, ret])
}
fn fn_type_return(s: &mut Src, x: Sexp) -> Sexp {
    let head = s.sym("Fn");
    let params = s.bracket(vec![]);
    s.list(vec![head, params, x])
}

const EXPRESSION_WRAPS: [(&str, Wrap); 13] = [
    ("application", application),
    ("vector literal", vector),
    ("annotated expression", annotated_expr),
    ("let binding value", let_value),
    ("let body", let_body),
    ("if condition", if_cond),
    ("if then", if_then),
    ("if else", if_else),
    ("fn body", fn_body),
    ("match scrutinee", match_scrutinee),
    ("match arm body", match_arm_body),
    ("trace", trace),
    ("application head", |s, x| {
        let arg = s.int();
        s.list(vec![x, arg])
    }),
];

const TYPE_WRAPS: [(&str, Wrap); 3] = [
    ("type application", type_application),
    ("Fn parameter type", fn_type_param),
    ("Fn return type", fn_type_return),
];

/// A case builds a form whose deepest counted node sits at `levels`, and
/// returns that node's span.
type Case = Box<dyn Fn(&mut Src, usize) -> (Sexp, Span) + Send>;

/// How a case's form enters the builder.
#[derive(Clone, Copy, Debug)]
enum Entry {
    Expr,
    Form,
    Forms,
    /// The form dispatch without the quote fold, whose bracket count would
    /// refuse first where a form holds fixed-shape brackets.
    Unfolded,
}

fn build(entry: Entry, form: &Sexp) -> Result<(), CranelispError> {
    match entry {
        Entry::Expr => build_expr(form).map(drop),
        Entry::Form => build_form(form).map(drop),
        Entry::Forms => build_forms(std::slice::from_ref(form)).map(drop),
        Entry::Unfolded => build_form_inner(form).map(drop),
    }
}

fn assert_nesting_refusal(err: &CranelispError, at: Span, what: &str) {
    let message = err.to_string();
    assert!(
        message.contains("nesting limit") && message.contains(&LIMIT.to_string()),
        "{what}: the refusal names the limit and its value, got: {message}"
    );
    assert_eq!(
        err.location().span,
        at,
        "{what}: the refusal is located at the node past the limit ({message})"
    );
}

/// The form at the limit builds; one level more is refused at the deepest
/// node.
fn assert_boundary(what: &'static str, entry: Entry, case: Case) {
    on_compile_stack(move || {
        let (at_limit, _) = case(&mut Src::new(), LIMIT);
        if let Err(e) = build(entry, &at_limit) {
            panic!("{what}: a form at the limit builds, got: {e}");
        }
        let (past, deepest) = case(&mut Src::new(), LIMIT + 1);
        let err = build(entry, &past).expect_err(what);
        assert_nesting_refusal(&err, deepest, what);
    });
}

/// An expression wrap nested from a `build_expr` root (level 1).
fn expression_case(wrap: Wrap) -> Case {
    Box::new(move |s, levels| {
        let leaf = s.int();
        nest(s, wrap, leaf, levels)
    })
}

/// A type wrap under a value annotation `:T 0`: the annotated form is
/// level 1, the type's root level 2.
fn type_case(wrap: Wrap) -> Case {
    Box::new(move |s, levels| {
        let leaf = s.sym("Int");
        let (ty, deepest) = nest(s, wrap, leaf, levels - 1);
        let value = s.int();
        (s.ann(ty, value), deepest)
    })
}

// spec: appendix-c-nfr §C.7 — every expression node kind the builder
// recurses through counts one level; the form at the limit builds and the
// next level is refused at that node.
#[test]
fn gate_counts_every_expression_node_kind() {
    for (what, wrap) in EXPRESSION_WRAPS {
        assert_boundary(what, Entry::Expr, expression_case(wrap));
    }
}

// spec: appendix-c-nfr §C.7 — type expressions count one level per list,
// below the annotated form that holds them.
#[test]
fn gate_counts_every_type_expression_kind() {
    for (what, wrap) in TYPE_WRAPS {
        assert_boundary(what, Entry::Expr, type_case(wrap));
    }
}

// spec: appendix-c-nfr §C.7 — a constructor pattern takes a level below its
// `match`; the arm vector holding it takes none.
#[test]
fn gate_counts_patterns() {
    let case: Case = Box::new(|s, levels| {
        let (ctor, binder) = (s.sym("Some"), s.sym("y"));
        let pattern = s.list(vec![ctor, binder]);
        let deepest = pattern.span();
        let (head, scrutinee, body) = (s.sym("match"), s.int(), s.int());
        let arms = s.bracket(vec![pattern, body]);
        let matched = s.list(vec![head, scrutinee, arms]);
        // `match` at levels - 1, its pattern at `levels`.
        let (form, _) = nest(s, application, matched, levels - 2);
        (form, deepest)
    });
    assert_boundary("constructor pattern", Entry::Expr, case);
}

// spec: appendix-c-nfr §C.7 — a parameter annotation's type is counted below
// the `fn` that declares it; the parameter vector takes no level.
#[test]
fn gate_counts_parameter_annotations() {
    let case: Case = Box::new(|s, levels| {
        let leaf = s.sym("Int");
        let (ty, deepest) = nest(s, type_application, leaf, levels - 1);
        let name = s.sym("p");
        let param = s.ann(ty, name);
        let (head, body) = (s.sym("fn"), s.int());
        let params = s.bracket(vec![param]);
        (s.list(vec![head, params, body]), deepest)
    });
    assert_boundary("parameter annotation", Entry::Expr, case);
}

// spec: appendix-c-nfr §C.7 — each top-level form is level 1 at `build_form`
// and `build_forms`, and what it holds is counted below it: a `defn` body, a
// `deftype` field type, an `impl` method body and a trait method's
// parameter type. The last three hold brackets the gate does not count, so
// through `build_form` the quote fold's bracket count refuses them first;
// they are driven through the dispatch alone.
#[test]
fn gate_counts_top_level_forms() {
    let defn_body = || -> Case {
        Box::new(|s, levels| {
            let leaf = s.int();
            let (body, deepest) = nest(s, application, leaf, levels - 1);
            let (head, name) = (s.sym("defn"), s.sym("g"));
            let params = s.bracket(vec![]);
            (s.list(vec![head, name, params, body]), deepest)
        })
    };
    let deftype_field: Case = Box::new(|s, levels| {
        let leaf = s.sym("Int");
        let (ty, deepest) = nest(s, type_application, leaf, levels - 1);
        let field = s.sym("f");
        let field = s.ann(ty, field);
        let fields = s.bracket(vec![field]);
        let ctor = s.sym("C");
        let ctor = s.list(vec![ctor, fields]);
        let (head, name) = (s.sym("deftype"), s.sym("T"));
        (s.list(vec![head, name, ctor]), deepest)
    });
    let impl_method: Case = Box::new(|s, levels| {
        let leaf = s.int();
        let (body, deepest) = nest(s, application, leaf, levels - 1);
        let (defn, name, x) = (s.sym("defn"), s.sym("show"), s.sym("x"));
        let params = s.bracket(vec![x]);
        let method = s.list(vec![defn, name, params, body]);
        let (head, tr, target) = (s.sym("impl"), s.sym("Display"), s.sym("Int"));
        (s.list(vec![head, tr, target, method]), deepest)
    });
    let trait_param: Case = Box::new(|s, levels| {
        let leaf = s.sym("Int");
        let (ty, deepest) = nest(s, type_application, leaf, levels - 1);
        let name = s.sym("x");
        let param = s.ann(ty, name);
        let params = s.bracket(vec![param]);
        let (method, ret) = (s.sym("show"), s.sym("String"));
        let sig = s.list(vec![method, params, ret]);
        let (head, name) = (s.sym("deftrait"), s.sym("Display"));
        (s.list(vec![head, name, sig]), deepest)
    });
    assert_boundary("defn body", Entry::Form, defn_body());
    assert_boundary("defn body through build_forms", Entry::Forms, defn_body());
    assert_boundary("deftype field type", Entry::Unfolded, deftype_field);
    assert_boundary("impl method body", Entry::Unfolded, impl_method);
    assert_boundary("trait method parameter type", Entry::Unfolded, trait_param);
    assert_boundary(
        "bare expression through build_forms",
        Entry::Forms,
        expression_case(application),
    );
}

// spec: appendix-c-nfr §C.7 — far past the limit the gate refuses at the
// first level past it and descends no further, so the refusal is the same
// located error and not a stack exhaustion.
#[test]
fn gate_refuses_far_past_the_limit_without_descending() {
    on_compile_stack(|| {
        let s = &mut Src::new();
        let leaf = s.int();
        // Built from the leaf outward; the wrap past the limit is the
        // 50,000 - 512th from the leaf.
        let mut node = leaf;
        let mut spans = Vec::new();
        for _ in 0..50_000 {
            node = application(s, node);
            spans.push(node.span());
        }
        let refused_at = spans[spans.len() - 1 - LIMIT];
        let err = build_expr(&node).expect_err("far past the limit is refused");
        assert_nesting_refusal(&err, refused_at, "50,000 levels");
    });
}

// spec: appendix-c-nfr §C.7 — the count belongs to one descent: a refusal
// leaves the thread's count as it found it, and sibling subtrees do not
// accumulate.
#[test]
fn gate_count_is_restored_after_refusal_and_between_siblings() {
    on_compile_stack(|| {
        let s = &mut Src::new();
        let leaf = s.int();
        let (past, _) = nest(s, application, leaf, LIMIT + 1);
        assert!(build_expr(&past).is_err());
        let leaf = s.int();
        let (at_limit, _) = nest(s, application, leaf, LIMIT);
        assert!(build_expr(&at_limit).is_ok(), "the count restarts at zero");

        // Two siblings each LIMIT - 1 deep under one application: level 1
        // plus LIMIT - 1 each, at the limit, whatever their number.
        let (l1, l2) = (s.int(), s.int());
        let (a, _) = nest(s, application, l1, LIMIT - 1);
        let (b, _) = nest(s, application, l2, LIMIT - 1);
        let f = s.sym("f");
        let siblings = s.list(vec![f, a, b]);
        assert!(build_expr(&siblings).is_ok(), "siblings do not accumulate");
    });
}

// spec: appendix-c-nfr §C.7 — a node a macro wrote has an empty span; the
// refusal names the innermost written node on the refused path, or carries
// the node's own empty span when nothing on the path was written.
#[test]
fn refusal_of_unwritten_nodes_names_the_innermost_written_ancestor() {
    on_compile_stack(|| {
        let synthetic = |x: Sexp| {
            Sexp::List(
                vec![
                    Sexp::Symbol("f".into(), Span::SYNTHETIC, ReferenceScope::Enclosing),
                    x,
                ],
                Span::SYNTHETIC,
            )
        };
        let mut node = Sexp::Int(0, Span::SYNTHETIC);
        for _ in 0..LIMIT {
            node = synthetic(node);
        }
        // Written root at level 1; everything below it unwritten.
        let s = &mut Src::new();
        let f = s.sym("f");
        let root = s.list(vec![f, node.clone()]);
        let err = build_expr(&root).expect_err("one past the limit");
        assert_nesting_refusal(&err, root.span(), "written root over macro-written body");

        let err = build_expr(&synthetic(node)).expect_err("one past the limit");
        assert_nesting_refusal(&err, Span::SYNTHETIC, "wholly macro-written form");
    });
}
