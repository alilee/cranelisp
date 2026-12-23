//! Reference scope through the builders (row MH-1;
//! `design/frontend/reference-scope.md` §6).
//!
//! A written symbol gets `ReferenceScope::Module` from the binary alone, so the
//! rows on written symbols build scoped `Sexp` by hand: a source is read, then every symbol in it is
//! given `Module(h)`. Each scoped row has an `Enclosing` twin, the same source
//! as read.

use super::*;
use cranelisp_types::TopLevel;

fn module_h() -> ReferenceScope {
    ReferenceScope::Module(ModuleFullPath::from("h"))
}

/// The one form of `src`, as read.
fn read(src: &str) -> Sexp {
    let mut forms = crate::reader::parse(src).expect("source reads");
    assert_eq!(forms.len(), 1, "one form in `{src}`");
    forms.remove(0)
}

/// `sexp` with every symbol given `scope`.
fn rescoped(sexp: &Sexp, scope: &ReferenceScope) -> Sexp {
    match sexp {
        Sexp::Symbol(name, span, _) => Sexp::Symbol(name.clone(), *span, scope.clone()),
        Sexp::List(items, span) => {
            Sexp::List(items.iter().map(|i| rescoped(i, scope)).collect(), *span)
        }
        Sexp::Bracket(items, span) => {
            Sexp::Bracket(items.iter().map(|i| rescoped(i, scope)).collect(), *span)
        }
        Sexp::Annotated {
            annotation,
            subject,
            span,
        } => Sexp::Annotated {
            annotation: Box::new(rescoped(annotation, scope)),
            subject: Box::new(rescoped(subject, scope)),
            span: *span,
        },
        other => other.clone(),
    }
}

/// The one form of `src`, every symbol scoped `Module(h)`.
fn scoped(src: &str) -> Sexp {
    rescoped(&read(src), &module_h())
}

/// Every symbol of `sexp` with its scope, in written order.
fn symbols(sexp: &Sexp) -> Vec<(String, ReferenceScope)> {
    let mut out = Vec::new();
    fn walk(sexp: &Sexp, out: &mut Vec<(String, ReferenceScope)>) {
        match sexp {
            Sexp::Symbol(name, _, scope) => out.push((name.clone(), scope.clone())),
            Sexp::List(items, _) | Sexp::Bracket(items, _) => {
                items.iter().for_each(|i| walk(i, out))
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
    walk(sexp, &mut out);
    out
}

/// How often `Module(h)` appears in a built value.
fn module_count(built: &impl std::fmt::Debug) -> usize {
    format!("{built:?}")
        .matches(&format!("{:?}", module_h()))
        .count()
}

/// A built value with every `Module(h)` read as `Enclosing`.
fn erased(built: &impl std::fmt::Debug) -> String {
    format!("{built:?}").replace(
        &format!("{:?}", module_h()),
        &format!("{:?}", ReferenceScope::Enclosing),
    )
}

fn form(sexp: &Sexp) -> Vec<ParsedEntry> {
    build_form(sexp).expect("form builds")
}

fn trait_impl(sexp: &Sexp) -> TraitImpl {
    match form(sexp).remove(0) {
        ParsedEntry::TraitImpl { impl_ } => impl_,
        other => panic!("expected TraitImpl, got {other:?}"),
    }
}

fn type_ref_scope(te: &TypeExpr) -> &ReferenceScope {
    match te {
        TypeExpr::Named(r) | TypeExpr::Applied(r, _) => &r.scope,
        other => panic!("expected a named or applied type, got {other:?}"),
    }
}

fn var_scope(expr: &Expr) -> &ReferenceScope {
    match expr {
        Expr::Var { scope, .. } => scope,
        other => panic!("expected Var, got {other:?}"),
    }
}

// spec: 09-macros §9.8 — the reader reads every symbol in its enclosing scope;
// no node built from source text carries `Module`.
#[test]
fn reader_produces_enclosing_symbols_only() {
    let source = read("(defn g [:Int n] `(f ~n 'q #(h %)))");
    assert!(
        symbols(&source)
            .iter()
            .all(|(_, s)| *s == ReferenceScope::Enclosing)
    );

    let built = form(&read(
        "(defn g [:(Option Int) n] (match n [None 0 (Some k) (+ k 1)]))",
    ));
    assert_eq!(module_count(&built), 0, "{built:?}");
}

/// Checks the scope of every symbol of `lowered`, and answers the qualified
/// names the compiler wrote there, sorted. A symbol of the program keeps its
/// source span; one of the compiler's has a synthetic span.
fn compiler_references(lowered: &Sexp) -> Vec<String> {
    fn walk(sexp: &Sexp, out: &mut Vec<String>) {
        match sexp {
            Sexp::Symbol(name, span, scope) => {
                let compilers = span.start >= 1_000_000;
                let expected = match name.split_once('/') {
                    Some((module, _)) if compilers => {
                        out.push(name.clone());
                        ReferenceScope::Module(ModuleFullPath::from(module))
                    }
                    _ => ReferenceScope::Enclosing,
                };
                assert_eq!(*scope, expected, "`{name}`, the compiler's: {compilers}");
            }
            Sexp::List(items, _) | Sexp::Bracket(items, _) => {
                items.iter().for_each(|i| walk(i, out))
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
    let mut names = Vec::new();
    walk(lowered, &mut names);
    names.sort();
    names.dedup();
    names
}

// spec: 08-modules §8.5, 09-macros §9.4.4 (RS1) — a reference the compiler
// writes is read at the module it names, so no alias of the program's redirects
// it; the program's own symbols, a constructor of `macros` included, are read
// where they stand
#[test]
fn the_compilers_references_are_read_at_the_module_they_name() {
    let data = [
        "macros/SCons",
        "macros/SNil",
        "macros/SexpAnnotated",
        "macros/SexpBool",
        "macros/SexpBracket",
        "macros/SexpFloat",
        "macros/SexpInt",
        "macros/SexpList",
        "macros/SexpStr",
        "macros/SexpSym",
    ];
    let quote = read("'(a 1 2.5 true \"s\" [b] :T c)");
    assert_eq!(
        compiler_references(&crate::quasiquote::expand_quasiquotes(&quote).unwrap()),
        data
    );

    let template = read("`(a 1 2.5 true \"s\" [~(macros/SexpInt 7)] :T c ~@d)");
    let mut with_splice = Vec::from(data);
    with_splice.push("macros/sconcat");
    assert_eq!(
        compiler_references(&crate::quasiquote::expand_quasiquotes(&template).unwrap()),
        with_splice
    );

    let written = read("(defmacro m [x [y & z] & r] (f (macros/SexpInt 7) `(x# ~x) y z r))");
    let info = crate::defmacro::parse_defmacro(&written).unwrap();
    let clause = crate::defmacro::ClauseForm::of(&info.clauses[0], info.span);
    assert_eq!(
        compiler_references(&clause.lowered().unwrap()),
        [
            "macros/SCons",
            "macros/SList",
            "macros/SNil",
            "macros/Sexp",
            "macros/SexpBracket",
            "macros/SexpInt",
            "macros/SexpList",
            "macros/SexpSym",
            "primitives/String",
            "primitives/str-concat",
        ]
    );
}

// spec: 09-macros §9.8 — a scoped symbol in expression position builds
// `Expr::Var` with its scope, alone and as a call head; a qualified one keeps
// its written module.
#[test]
fn expression_reference_carries_its_symbols_scope() {
    for name in ["f", "h/seven", "+"] {
        let built = build_expr(&scoped(name)).unwrap();
        assert_eq!(var_scope(&built), &module_h(), "`{name}`");
        assert!(matches!(&built, Expr::Var { name: n, .. } if n == name));
        assert_eq!(
            var_scope(&build_expr(&read(name)).unwrap()),
            &ReferenceScope::Enclosing
        );
    }
    match build_expr(&scoped("(h/seven f)")).unwrap() {
        Expr::Apply { callee, args, .. } => {
            assert_eq!(var_scope(&callee), &module_h());
            assert_eq!(var_scope(&args[0]), &module_h());
        }
        other => panic!("expected Apply, got {other:?}"),
    }
}

// spec: 09-macros §9.8, 06-patterns §6.2.1 — a constructor pattern's name is a
// reference and carries its scope; a pattern variable and `_` are not.
#[test]
fn constructor_pattern_carries_scope_and_binders_ignore_it() {
    let arms = match build_expr(&scoped("(match v [None 0 (Some x) x y 1 _ 2])")).unwrap() {
        Expr::Match { arms, .. } => arms,
        other => panic!("expected Match, got {other:?}"),
    };
    assert!(matches!(&arms[0].pattern,
        Pattern::Constructor { name, .. } if name.name == "None" && name.scope == module_h()));
    assert!(matches!(&arms[1].pattern,
        Pattern::Constructor { name, bindings, .. }
            if name.name == "Some" && name.scope == module_h() && bindings[0] == "x"));
    assert!(matches!(&arms[2].pattern, Pattern::Var { name, .. } if name == "y"));
    assert!(matches!(&arms[3].pattern, Pattern::Wildcard { .. }));
}

// spec: 09-macros §9.8 — every type name in a type position carries its
// symbol's scope: an annotation, an `Fn` type, an applied type and its
// arguments, a qualified name, a field type and an `impl` target.
#[test]
fn type_reference_carries_its_symbols_scope() {
    let te = build_type_expr(&scoped("(Fn [Int t/Box] (Option Int))")).unwrap();
    let TypeExpr::FnType(params, ret) = &te else {
        panic!("expected FnType, got {te:?}");
    };
    assert_eq!(type_ref_scope(&params[0]), &module_h());
    assert!(matches!(&params[1],
        TypeExpr::Named(r) if r.module.as_deref() == Some("t") && r.scope == module_h()));
    assert_eq!(type_ref_scope(ret), &module_h());
    assert!(matches!(&**ret,
        TypeExpr::Applied(_, args) if type_ref_scope(&args[0]) == &module_h()));

    match build_expr(&scoped("(g :Int x)")).unwrap() {
        Expr::Apply { args, .. } => match &args[0] {
            Expr::Annotate { annotation, .. } => {
                assert_eq!(type_ref_scope(annotation), &module_h())
            }
            other => panic!("expected Annotate, got {other:?}"),
        },
        other => panic!("expected Apply, got {other:?}"),
    }

    match form(&scoped("(deftype (B a) (B [:(Option Int) v]))")).remove(0) {
        ParsedEntry::TypeDef { constructors, .. } => {
            let field = &constructors[0].fields[0].type_expr;
            assert_eq!(type_ref_scope(field), &module_h());
            assert_eq!(module_count(field), 2, "head and argument: {field:?}");
        }
        other => panic!("expected TypeDef, got {other:?}"),
    }

    let imp = trait_impl(&scoped("(impl Show (Box Int) (defn show [s] s))"));
    assert_eq!(type_ref_scope(&imp.target), &module_h());
    assert!(matches!(&imp.target,
        TypeExpr::Applied(_, args) if type_ref_scope(&args[0]) == &module_h()));
    let imp = trait_impl(&scoped("(impl Show Int (defn show [s] s))"));
    assert_eq!(type_ref_scope(&imp.target), &module_h());
}

// spec: 09-macros §9.8, 03-types §3.3 — a type variable never carries a scope:
// `a` is a `TypeVar`, the head of `(f a)` is read in its enclosing scope,
// `self` is `SelfType` and `Fn` is still the function type.
#[test]
fn type_variables_and_type_syntax_ignore_the_scope() {
    assert!(matches!(build_type_expr(&scoped("a")).unwrap(), TypeExpr::TypeVar(a) if a == "a"));
    match build_type_expr(&scoped("(f a)")).unwrap() {
        TypeExpr::Applied(head, args) => {
            assert_eq!(head.name.as_ref(), "f");
            assert_eq!(head.scope, ReferenceScope::Enclosing);
            assert!(matches!(&args[0], TypeExpr::TypeVar(_)));
        }
        other => panic!("expected Applied, got {other:?}"),
    }
    assert!(matches!(
        build_type_expr(&scoped("self")).unwrap(),
        TypeExpr::SelfType
    ));
    assert!(matches!(
        build_type_expr(&scoped("(Fn [a] a)")).unwrap(),
        TypeExpr::FnType(..)
    ));
}

// spec: 09-macros §9.8 — a trait reference carries the trait name's scope: an
// `impl` head, an `impl` constraint, each bound of a stacked run with its
// argument, and a lowercase bound.
#[test]
fn trait_reference_carries_its_symbols_scope() {
    let imp = trait_impl(&scoped("(impl Show (Box :Eq a) (defn show [s] s))"));
    assert_eq!(imp.trait_name.scope, module_h());
    assert_eq!(imp.type_constraints[0].1.trait_ref.scope, module_h());
    let imp = trait_impl(&scoped("(impl (fmt/Functor f) Box (defn fmap [g x] x))"));
    assert_eq!(imp.trait_name.scope, module_h());
    assert_eq!(imp.trait_name.module.as_deref(), Some("fmt"));

    let params = match form(&scoped("(defn g [:Eq :(Lookup Int) x :eq :Show y] x)")).remove(0) {
        ParsedEntry::Def { variants, .. } => variants[0].params.clone(),
        other => panic!("expected Def, got {other:?}"),
    };
    for (_, annotation) in &params {
        let Some(TypeExpr::Bounds(bounds)) = annotation else {
            panic!("expected Bounds, got {annotation:?}");
        };
        assert!(
            bounds.iter().all(|b| b.trait_ref.scope == module_h()),
            "{bounds:?}"
        );
    }
    let Some(TypeExpr::Bounds(first)) = &params[0].1 else {
        unreachable!()
    };
    assert_eq!(type_ref_scope(&first[1].args[0]), &module_h());
}

// spec: 09-macros §9.8 — a syntax head is recognised by its spelling whatever
// its scope, and a scoped form equals its unscoped build except in its
// reference nodes.
#[test]
fn syntax_heads_and_binders_ignore_the_scope() {
    for src in [
        "(defn g [x] (if x (let [y 1] y) 0))",
        "(deftype (B a) None (Some [:a v]))",
        "(deftrait (Functor f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))",
        "(deftrait (Lookup [a]) (get [:a n s] Int))",
        "(impl Show Int (defn show [s] s))",
    ] {
        let unscoped = form(&read(src));
        let scoped_build = form(&scoped(src));
        assert_eq!(erased(&scoped_build), erased(&unscoped), "`{src}`");
    }
}

// spec: 09-macros §9.8 — erasure: a `defn` with a `let`, a `match` and an
// annotation, every symbol scoped, equals the `Enclosing` build except in its
// nine reference nodes. Binders, syntax heads and type variables are untouched.
#[test]
fn scope_reaches_reference_nodes_and_nothing_else() {
    let src = "(defn g [:Int n] (let [y (f n)] (match y [None 0 (Some z) (+ z n)])))";
    let unscoped = form(&read(src));
    let scoped_build = form(&scoped(src));
    assert_eq!(module_count(&unscoped), 0);
    // Int, f, n, y, None, Some, +, z, n.
    assert_eq!(module_count(&scoped_build), 9, "{scoped_build:?}");
    assert_eq!(erased(&scoped_build), erased(&unscoped));
}

// spec: 05-definitions §5 binder positions — a scoped qualified or dotted
// binder is refused as an unscoped one is.
#[test]
fn scoped_qualified_binder_refused_as_unscoped() {
    for src in ["(let [a/b 1] 1)", "(let [a.b 1] 1)", "(fn [m/x] 1)"] {
        let scoped_err = build_expr(&scoped(src)).expect_err(src);
        let unscoped_err = build_expr(&read(src)).expect_err(src);
        assert_eq!(scoped_err.message(), unscoped_err.message());
        assert_eq!(scoped_err.location().span, unscoped_err.location().span);
    }
}

// spec: 09-macros §9.4, §9.8 — quoted data lowers to the same data however its
// symbols are scoped; only an unquoted symbol keeps its scope.
#[test]
fn quoted_data_drops_the_scope() {
    for src in ["(quote (f x))", "`(f ~y z)"] {
        let unscoped = crate::quasiquote::expand_quasiquotes(&read(src)).unwrap();
        let scoped_lowering = crate::quasiquote::expand_quasiquotes(&scoped(src)).unwrap();
        assert_eq!(
            scoped_lowering.format_flat(),
            unscoped.format_flat(),
            "`{src}`"
        );
    }
    let quoted = crate::quasiquote::expand_quasiquotes(&scoped("(quote (f x))")).unwrap();
    assert_eq!(module_count(&quoted), 0, "{quoted:?}");
    let unquoted = crate::quasiquote::expand_quasiquotes(&scoped("`(f ~y z)")).unwrap();
    let kept: Vec<_> = symbols(&unquoted)
        .into_iter()
        .filter(|(_, s)| *s == module_h())
        .map(|(n, _)| n)
        .collect();
    assert_eq!(kept, ["y"]);
}

// spec: 09-macros §9.8 — clause synthesis copies a clause body's symbols with
// their scopes.
#[test]
fn defmacro_clause_synthesis_keeps_body_scopes() {
    let mut macro_form = read("(defmacro m [x] (f x q))");
    if let Sexp::List(items, _) = &mut macro_form {
        items[3] = rescoped(&items[3], &module_h());
    }
    let info = crate::defmacro::parse_defmacro(&macro_form).unwrap();
    let clause = crate::defmacro::ClauseForm::of(&info.clauses[0], info.span).form;
    let kept: Vec<_> = symbols(&clause)
        .into_iter()
        .filter(|(_, s)| *s == module_h())
        .map(|(n, _)| n)
        .collect();
    assert_eq!(kept, ["f", "x", "q"]);
}

// spec: 09-macros §9.8 — through the sequence entry too: a scoped top-level
// expression keeps its reference scopes.
#[test]
fn build_forms_carries_scopes() {
    let built = build_forms(&[scoped("(f x)")]).unwrap();
    match &built[..] {
        [TopLevel::Expr(Expr::Apply { callee, args, .. })] => {
            assert_eq!(var_scope(callee), &module_h());
            assert_eq!(var_scope(&args[0]), &module_h());
        }
        other => panic!("expected one Apply, got {other:?}"),
    }
}
