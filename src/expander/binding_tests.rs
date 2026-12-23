// The one binder enumeration (`design/int/expansion-qualification-scope.md`
// §5.4, *The binding surface*): every parameter, binding and pattern variable
// the frontend builds is a binder `binding_steps` reports.

use std::collections::BTreeSet;

use cranelisp_types::{Expr, MacroParam, Pattern, Sexp, TopLevel};

use super::{ScopeStep, binding_steps, bound_name, node_at};

/// One form of each row of §5.4's table.
const FORMS: [&str; 9] = [
    "(defn f [:Int a :Tr :Tr2 b] (g a b))",
    "(defn f2 ([a] a) ([a c] (h a c)))",
    "(fn [p :Int q] (k p q))",
    "(let [x 1 y :Int x] (k x y))",
    "(match s [(Some v) v x x _ 0])",
    "(deftrait Ti (ti [self n] (g self n)) (tr2 [a] primitives/Int))",
    "(impl Tm primitives/Int (defn tm [self w] (g self w)))",
    "(defmacro mac ([a [b &bs] &more] (g a b bs more)))",
    "(defn outer [o] (fn [i] (let [l i] (match l [(Some z) z _ o]))))",
];

/// The names `binding_steps` reports anywhere in `sexp`.
fn enumerated(sexp: &Sexp, out: &mut BTreeSet<String>) {
    let children = match sexp {
        Sexp::List(children, _) | Sexp::Bracket(children, _) => children,
        _ => return,
    };
    match binding_steps(children) {
        Some(steps) => steps_of(children, &steps, out),
        None => children.iter().for_each(|child| enumerated(child, out)),
    }
}

fn steps_of(children: &[Sexp], steps: &[ScopeStep], out: &mut BTreeSet<String>) {
    for step in steps {
        match step {
            ScopeStep::Read(path) => {
                if let Some(node) = node_at(children, path) {
                    enumerated(node, out);
                }
            }
            ScopeStep::Bind(path) => {
                if let Some(Sexp::Symbol(name, _, _)) = node_at(children, path) {
                    out.insert(bound_name(name).to_string());
                }
            }
            ScopeStep::Within(inner) => steps_of(children, inner, out),
        }
    }
}

/// The names the frontend's built tree binds.
fn built(sexp: &Sexp, out: &mut BTreeSet<String>) {
    if cranelisp_frontend::is_defmacro(sexp) {
        let info = cranelisp_frontend::parse_defmacro(sexp).unwrap();
        out.insert(info.name.to_string());
        for clause in info.clauses {
            for param in clause.fixed_params {
                match param {
                    MacroParam::Name(name) => {
                        out.insert(name.to_string());
                    }
                    MacroParam::Bracket { fixed, rest } => {
                        out.extend(fixed.iter().chain(rest.iter()).map(|n| n.to_string()))
                    }
                }
            }
            out.extend(clause.rest_param.map(|n| n.to_string()));
        }
        return;
    }
    let program = crate::worker::build_program_compat(std::slice::from_ref(sexp));
    for top in program.unwrap_or_else(|e| panic!("{}: {e}", sexp.format_flat())) {
        match top {
            TopLevel::Defn(defn) => defn_binders(&defn, out),
            TopLevel::Expr(expr) => expr_binders(&expr, out),
            TopLevel::TraitDecl(decl) => {
                for method in decl.methods {
                    out.extend(method.params.iter().map(|(name, _)| name.to_string()));
                }
            }
            TopLevel::TraitImpl(imp) => imp.methods.iter().for_each(|m| defn_binders(m, out)),
            TopLevel::TypeDef { .. } => {}
        }
    }
}

fn defn_binders(defn: &cranelisp_types::Defn, out: &mut BTreeSet<String>) {
    out.insert(defn.name.to_string());
    for variant in &defn.variants {
        out.extend(variant.params.iter().map(|(name, _)| name.to_string()));
        expr_binders(&variant.body, out);
    }
}

fn expr_binders(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Lambda { params, body, .. } => {
            out.extend(params.iter().map(|(name, _)| name.to_string()));
            expr_binders(body, out);
        }
        Expr::Let { bindings, body, .. } => {
            for (name, value) in bindings {
                out.insert(name.to_string());
                expr_binders(value, out);
            }
            expr_binders(body, out);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            expr_binders(scrutinee, out);
            for arm in arms {
                match &arm.pattern {
                    Pattern::Var { name, .. } => {
                        out.insert(name.to_string());
                    }
                    Pattern::Constructor { bindings, .. } => {
                        out.extend(bindings.iter().map(|n| n.to_string()))
                    }
                    Pattern::Wildcard { .. } => {}
                }
                expr_binders(&arm.body, out);
            }
        }
        Expr::Apply { callee, args, .. } => {
            expr_binders(callee, out);
            args.iter().for_each(|arg| expr_binders(arg, out));
        }
        _ => {}
    }
}

// spec: design/int/expansion-qualification-scope.md §5.4, *The frontend is
// the oracle* — for one form of every binding form, each binder the
// frontend's built tree holds is one the enumeration reports.
#[test]
fn every_binder_the_frontend_builds_is_enumerated() {
    for src in FORMS {
        let form = cranelisp_frontend::parse(src).unwrap().remove(0);
        let (mut found, mut oracle) = (BTreeSet::new(), BTreeSet::new());
        enumerated(&form, &mut found);
        built(&form, &mut oracle);
        let missing: Vec<_> = oracle.difference(&found).collect();
        assert!(missing.is_empty(), "{src}: not enumerated {missing:?}");
    }
}
