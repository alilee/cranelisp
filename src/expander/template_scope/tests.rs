// Module rows 3 to 5 of `design/int/expansion-qualification-scope.md` §5.9:
// the fixed-point pass of §5.4.
//
// Fixtures are written with a mark on each template symbol: `name!n` is
// `Module(m)` of expansion `n`, `name!ne` the same symbol already returned
// to `Enclosing`, a bare `name` is the caller's `Enclosing`.
// The result is read back in the same notation, `name!` for a symbol the pass
// leaves `Module`.

use std::collections::HashSet;

use cranelisp_types::{ModuleFullPath, ReferenceScope, Sexp};

use super::{ExpansionIds, pass_form, pass_group};

/// Parse `src`, stamp each marked symbol, and number it in the returned ids.
fn stamped(src: &str, ids: &mut ExpansionIds) -> Sexp {
    let mut form = cranelisp_frontend::parse(src).unwrap().remove(0);
    stamp(&mut form, ids);
    form
}

fn stamp(sexp: &mut Sexp, ids: &mut ExpansionIds) {
    match sexp {
        Sexp::Symbol(name, span, scope) => {
            if let Some((spelling, expansion)) = name.clone().split_once('!') {
                *name = spelling.to_string();
                *span = cranelisp_frontend::next_synthetic_span();
                // `name!ne` is stamped by expansion `n` and already cleared.
                let (expansion, cleared) = match expansion.strip_suffix('e') {
                    Some(expansion) => (expansion, true),
                    None => (expansion, false),
                };
                *scope = if cleared {
                    ReferenceScope::Enclosing
                } else {
                    ReferenceScope::Module(ModuleFullPath::from("m"))
                };
                ids.spans.insert(*span, expansion.parse().unwrap());
            }
        }
        Sexp::List(children, _) | Sexp::Bracket(children, _) => {
            children.iter_mut().for_each(|child| stamp(child, ids))
        }
        Sexp::Annotated {
            annotation,
            subject,
            ..
        } => {
            stamp(annotation, ids);
            stamp(subject, ids);
        }
        _ => {}
    }
}

fn marked(sexp: &Sexp) -> String {
    match sexp {
        Sexp::Symbol(name, _, ReferenceScope::Module(_)) => format!("{name}!"),
        Sexp::Symbol(name, _, ReferenceScope::Enclosing) => name.clone(),
        Sexp::List(children, _) => {
            format!(
                "({})",
                children.iter().map(marked).collect::<Vec<_>>().join(" ")
            )
        }
        Sexp::Bracket(children, _) => {
            format!(
                "[{}]",
                children.iter().map(marked).collect::<Vec<_>>().join(" ")
            )
        }
        Sexp::Annotated {
            annotation,
            subject,
            ..
        } => format!(":{} {}", marked(annotation), marked(subject)),
        other => other.format_flat(),
    }
}

/// One written form passed alone.
fn passed(src: &str) -> String {
    let mut ids = ExpansionIds::default();
    let mut form = stamped(src, &mut ids);
    pass_form(&mut form, &ids, &HashSet::new());
    marked(&form)
}

// spec: spec/09-macros.md §9.8; design/int/expansion-qualification-scope.md
// §5.9 row 3 — a template `let` name and its reads return to `Enclosing`,
// while the template's free name stays `Module`.
#[test]
fn a_template_let_name_and_its_reads_return_to_enclosing() {
    assert_eq!(passed("(let!1 [x!1 1] (f!1 x!1))"), "(let! [x 1] (f! x))");
}

// spec: spec/09-macros.md §9.8 (a same-spelled caller local does not
// capture); §5.9 row 3 — a template read under a caller binder of its
// spelling stays `Module`, and a caller body under a template binder stays
// the caller's.
#[test]
fn a_caller_binder_does_not_bind_a_template_read_nor_a_template_binder_a_caller_read() {
    assert_eq!(passed("(let [x 1] (g!1 x!1))"), "(let [x 1] (g! x!))");
    assert_eq!(passed("(let!1 [x!1 1] (g x))"), "(let! [x 1] (g x))");
}

// spec: spec/09-macros.md §9.8; §5.9 row 4 — two expansions of one macro,
// nested: the inner one's binder does not return the outer one's symbol.
#[test]
fn a_nested_expansions_binder_does_not_bind_the_outer_expansions_symbol() {
    assert_eq!(
        passed("(let!2 [x!2 1] (f!1 x!1 x!2))"),
        "(let! [x 1] (f! x! x))"
    );
}

// spec: §5.4 — every binder form returns its own expansion's reads: a `fn`
// and `defn` parameter, a `defn`'s own name in its body, a `match` variable.
#[test]
fn each_binder_form_binds_its_own_expansions_reads() {
    assert_eq!(passed("(fn!1 [y!1] (h!1 y!1))"), "(fn! [y] (h! y))");
    assert_eq!(
        passed("(defn!1 f!1 [y!1] (f!1 y!1 z!1))"),
        "(defn! f [y] (f y z!))"
    );
    assert_eq!(
        passed("(match!1 s!1 [(Some!1 v!1) v!1 _ none!1])"),
        "(match! s! [(Some! v) v _ none!])"
    );
}

// spec: §5.9 row 5 — `[:Tr :Tr2 t]` binds `t` under both annotation layers;
// the annotations themselves are references and stay `Module`.
#[test]
fn a_stacked_annotation_binds_its_innermost_symbol() {
    assert_eq!(
        passed("(fn!1 [:Tr!1 :Tr2!1 t!1] t!1)"),
        "(fn! [:Tr! :Tr2! t] t)"
    );
}

fn group(srcs: &[&str]) -> Vec<String> {
    let mut ids = ExpansionIds::default();
    let mut forms: Vec<Sexp> = srcs.iter().map(|src| stamped(src, &mut ids)).collect();
    pass_group(&mut forms, &ids, &HashSet::new());
    forms.iter().map(marked).collect()
}

// spec: spec/09-macros.md §9.8 (references bound by the expansion's
// introductions); §5.9 row 5 — a name the group declares returns to
// `Enclosing` in every form: declared directly, through an inner `def`
// taking the name as the caller's argument, and through an inner macro
// that spells it in its own template (J11's `defb`, another expansion).
// Quoted data is untouched, and an undeclared name stays `Module`.
#[test]
fn a_name_the_group_declares_returns_to_enclosing() {
    assert_eq!(
        group(&["(defn!1 a!1 [] (b!1 c!1))", "(defn!1 b!1 [] 7)"]),
        ["(defn! a [] (b c!))", "(defn! b [] 7)"]
    );
    assert_eq!(
        group(&["(defn!1 a!1 [] (b!1))", "(defn b [] 7)"]),
        ["(defn! a [] (b))", "(defn b [] 7)"]
    );
    assert_eq!(
        group(&["(defn!1 a!1 [] (b!1 (quote (b!1))))", "(defn!2 b!2 [] 7)"]),
        ["(defn! a [] (b (quote (b!))))", "(defn! b [] 7)"]
    );
}

// spec: §5.4 rule 2 — a written form has no group: a name it declares does
// not return a template symbol of its spelling.
#[test]
fn a_written_form_has_no_group_neg() {
    assert_eq!(passed("(defn b [] (b!1))"), "(defn b [] (b!))");
}

// spec: spec/09-macros.md §9.8; §5.4, *Binding identity survives until the
// fixed point* — a template binder already returned to `Enclosing` still
// binds its own expansion's reference, read from the id map.
#[test]
fn a_binder_cleared_early_still_binds_its_expansions_reference() {
    assert_eq!(passed("(let!1 [x!1e 7] (f!1 x!1))"), "(let! [x 7] (f! x))");
}

// spec: §5.4, *The binding surface* — every binding form of the table binds
// its own expansion's reads: a `deftrait` default body, an `impl` method's
// parameter, a multi-signature `defn`'s second variant, a `defmacro` clause's
// rest and destructured parameters, a nested constructor pattern's variable.
#[test]
fn every_binding_form_binds_its_template_reads() {
    assert_eq!(
        passed("(deftrait!1 T!1 (identity!1 [x!1] :self!1 x!1))"),
        "(deftrait! T (identity [x] :self! x))"
    );
    assert_eq!(
        passed("(impl!1 Tm!1 Int!1 (defn!1 tm!1 [self!1 w!1] (g!1 w!1)))"),
        "(impl! Tm! Int! (defn! tm [self w] (g! w)))"
    );
    assert_eq!(
        passed("(defn!1 f!1 ([a!1] a!1) ([a!1 c!1] (h!1 c!1)))"),
        "(defn! f ([a] a) ([a c] (h! c)))"
    );
    assert_eq!(
        passed("(defmacro!1 m!1 ([a!1 [b!1 &bs!1] &more!1] (g!1 a!1 b!1 bs!1 more!1)))"),
        "(defmacro! m ([a [b &bs] &more] (g! a b bs more)))"
    );
    assert_eq!(
        passed("(match!1 s!1 [(Some!1 (Box!1 v!1)) v!1 _ 0])"),
        "(match! s! [(Some! (Box! v)) v _ 0])"
    );
}

// Rows AG3 and AG7 (`design/int/expansion-qualification-scope.md` §6.4): the
// identity each invocation passes to its clause.

fn fq(name: &str) -> cranelisp_types::FQSymbol {
    let (module, symbol) = name.split_once('/').unwrap();
    cranelisp_types::FQSymbol {
        module: ModuleFullPath::from(module),
        symbol: cranelisp_types::Symbol::from(symbol),
    }
}

/// The ids of `src`, written in `module`, with its form.
fn written(module: &str, src: &str) -> (ExpansionIds, Sexp) {
    let form = cranelisp_frontend::parse(src).unwrap().remove(0);
    let ids = ExpansionIds::new(&ModuleFullPath::from(module), &form);
    (ids, form)
}

// spec: spec/09-macros.md §9.8.1 — row AG3: the invocations of one form, of
// any macro, share digits and count from 0; the same form expanded again gives
// the same identities. Each meets the contract of
// `cranelisp_frontend::synthesize_macro_clause_defn`.
#[test]
fn each_invocation_of_a_form_has_its_own_identity_and_keeps_it() {
    let three = || {
        let (mut ids, form) = written("user", "(mk (other 1))");
        ["m/mk", "m/other", "m/mk"].map(|name| ids.next_identity(&fq(name), form.span()))
    };
    let first = three();
    let digits = first[0].strip_suffix("_0").unwrap();
    assert_eq!(first, [0, 1, 2].map(|k| format!("{digits}_{k}")));
    assert!(
        digits.len() == 12 && digits.chars().all(|c| matches!(c, '0'..='9' | 'a'..='f')),
        "{digits}"
    );
    assert_eq!(three(), first);
}

/// The first identity of `src` in `module`, from an invocation of `name` at
/// the form's span, or at its first child's when `inside`.
fn first_identity(module: &str, src: &str, name: &str, inside: bool) -> String {
    let (mut ids, form) = written(module, src);
    let call_span = match (&form, inside) {
        (Sexp::List(children, _), true) => children[1].span(),
        _ => form.span(),
    };
    ids.next_identity(&fq(name), call_span)
}

// spec: spec/09-macros.md §9.6.1, §9.8.1 — row AG7: two spellings of one call
// have one identity; other arguments, another module and a form that only
// holds the call have others.
#[test]
fn an_identity_is_the_calls_by_canonical_macro_module_and_arguments() {
    let plain = first_identity("user", "(mk 1)", "h/mk", false);
    assert_eq!(first_identity("user", "(h/mk 1)", "h/mk", false), plain);
    let mut all = vec![
        first_identity("user", "(mk 2)", "h/mk", false),
        first_identity("user", "(mk 1)", "k/mk", false),
        first_identity("other", "(mk 1)", "h/mk", false),
        first_identity("user", "(f (mk 1))", "h/mk", true),
        first_identity("user", "(g (mk 1))", "h/mk", true),
        plain,
    ];
    all.sort();
    all.dedup();
    assert_eq!(all.len(), 6, "{all:?}");
}
