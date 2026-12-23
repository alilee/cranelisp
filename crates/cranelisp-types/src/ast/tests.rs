//! `TraitImpl::authored_label`: the one derivation of a writer record's label
//! from an `impl` form (`design/arch/trait-impl-cache-carrier.md` §2.1).

use super::*;
use crate::{ModuleFullPath, TraitName, TypeName};

fn trait_ref(module: Option<&str>, name: &str) -> TraitRef {
    TraitRef::new(
        module.map(ModuleFullPath::from),
        TraitName::from(name),
        ReferenceScope::Enclosing,
    )
}

fn type_ref(module: Option<&str>, name: &str) -> TypeRef {
    TypeRef::new(
        module.map(ModuleFullPath::from),
        TypeName::from(name),
        ReferenceScope::Enclosing,
    )
}

fn impl_form(trait_name: TraitRef, head_con_var: Option<&str>, target: TypeExpr) -> TraitImpl {
    TraitImpl {
        trait_name,
        head_con_var: head_con_var.map(Symbol::from),
        target,
        type_constraints: Vec::new(),
        methods: Vec::new(),
        span: Span::SYNTHETIC,
    }
}

fn label(form: &TraitImpl) -> String {
    form.authored_label().to_string()
}

// spec: spec §7.3 — impl head; design/arch/trait-impl-cache-carrier.md §2.1
#[test]
fn label_is_the_written_trait_and_target_head() {
    let bare = impl_form(
        trait_ref(None, "Show"),
        None,
        TypeExpr::Named(type_ref(None, "B")),
    );
    assert_eq!(label(&bare), "Show.B");

    // An applied target contributes its head only, the grain of the record key.
    let applied = impl_form(
        trait_ref(None, "Show"),
        None,
        TypeExpr::Applied(
            type_ref(None, "Box"),
            vec![TypeExpr::TypeVar(Symbol::from("a"))],
        ),
    );
    assert_eq!(label(&applied), "Show.Box");
}

// spec: spec §8.5 — qualified references; design/arch/trait-impl-cache-carrier.md §2.1
#[test]
fn label_keeps_each_written_qualifier() {
    let through_a = impl_form(
        trait_ref(Some("fmt"), "Show"),
        None,
        TypeExpr::Named(type_ref(Some("a"), "Box")),
    );
    let through_b = impl_form(
        trait_ref(Some("fmt"), "Show"),
        None,
        TypeExpr::Named(type_ref(Some("b"), "Box")),
    );
    let bare_trait = impl_form(
        trait_ref(None, "Show"),
        None,
        TypeExpr::Named(type_ref(Some("a"), "Box")),
    );
    assert_eq!(label(&through_a), "fmt/Show.a/Box");
    // Two heads that differ only in a qualifier are two labels: with bare
    // names they would share one, and the keyed read would be ambiguous.
    assert_ne!(label(&through_a), label(&through_b));
    assert_ne!(label(&through_a), label(&bare_trait));
}

// spec: spec §7.3.5 — higher-kinded impl head; design/arch/trait-impl-cache-carrier.md §2.1
#[test]
fn higher_kinded_label_names_the_constructor_before_and_after_the_rewrite() {
    let constructor = type_ref(Some("lib"), "Opt");
    let as_built = impl_form(
        trait_ref(None, "Functor"),
        Some("f"),
        TypeExpr::Applied(
            type_ref(None, "Functor"),
            vec![TypeExpr::Named(constructor.clone())],
        ),
    );
    // Typecheck's normalisation replaces the pairing with the bare constructor
    // and keeps the echoed head.
    let rewritten = TraitImpl {
        target: TypeExpr::Named(constructor),
        ..as_built.clone()
    };
    assert_eq!(label(&as_built), "Functor.lib/Opt");
    assert_eq!(label(&rewritten), label(&as_built));

    // Without an echoed head the same target is a conventional applied type,
    // and its own head is the label's type.
    let conventional = TraitImpl {
        head_con_var: None,
        ..as_built
    };
    assert_eq!(label(&conventional), "Functor.Functor");
}

// spec: design/arch/trait-impl-cache-carrier.md §2.1 — a target with no head reference
#[test]
fn headless_target_contributes_an_underscore() {
    let headless = impl_form(
        trait_ref(None, "Show"),
        None,
        TypeExpr::TypeVar(Symbol::from("a")),
    );
    assert_eq!(label(&headless), "Show._");

    // An echoed head whose pairing argument has no head reference falls back to
    // the target's own head.
    let pairing_of_var = impl_form(
        trait_ref(None, "Functor"),
        Some("f"),
        TypeExpr::Applied(
            type_ref(None, "Functor"),
            vec![TypeExpr::TypeVar(Symbol::from("g"))],
        ),
    );
    assert_eq!(label(&pairing_of_var), "Functor.Functor");
}

// --- Row MH-1: the scope on a variable reference and on a symbol ---

// spec: spec §9.8 — a template's reference binds where the macro is defined
#[test]
fn a_synthesised_variable_is_enclosing_and_a_scoped_one_is_never_free() {
    let Expr::Var { scope, .. } = Expr::var(Symbol::from("x"), Span::SYNTHETIC) else {
        panic!("Expr::var builds a Var");
    };
    assert_eq!(scope, ReferenceScope::Enclosing);

    let scoped = Expr::Var {
        name: Symbol::from("x"),
        span: Span::new(1, 2),
        scope: ReferenceScope::Module(ModuleFullPath::from("lib")),
        resolved_call: None,
        inferred_type: None,
    };
    let enclosing = Expr::var(Symbol::from("x"), Span::new(1, 2));
    let globals = HashSet::new();
    // No local binding binds a reference read at a module's top level, so it
    // is not a free variable of the expression that holds it.
    assert!(free_vars_expr(&scoped, &globals).is_empty());
    assert_eq!(
        free_vars_expr(&enclosing, &globals),
        HashSet::from([Symbol::from("x")])
    );

    let decoded: Expr = serde_json::from_value(serde_json::to_value(&scoped).unwrap()).unwrap();
    assert!(matches!(
        decoded,
        Expr::Var { scope: ReferenceScope::Module(module), .. } if module.as_ref() == "lib"
    ));
}

#[test]
fn a_symbols_scope_is_carried_compared_and_not_printed() {
    let enclosing = Sexp::Symbol("f".into(), Span::new(0, 1), ReferenceScope::Enclosing);
    let scoped = Sexp::Symbol(
        "f".into(),
        Span::new(0, 1),
        ReferenceScope::Module(ModuleFullPath::from("lib")),
    );
    assert_ne!(enclosing, scoped);
    assert_eq!(enclosing.format_flat(), scoped.format_flat());
    assert_eq!(scoped.span(), Span::new(0, 1));
    let decoded: Sexp = serde_json::from_value(serde_json::to_value(&scoped).unwrap()).unwrap();
    assert_eq!(decoded, scoped);
}

// --- Row IV-1: the head and the written bound ---

fn bound_ref(name: &str, args: Vec<TypeExpr>) -> BoundRef {
    BoundRef {
        trait_ref: trait_ref(None, name),
        args,
    }
}

// spec: spec §7.1 — the three `deftrait` heads
#[test]
fn a_trait_head_is_read_by_its_variant_and_round_trips() {
    for head in [
        TraitHead::Plain,
        TraitHead::Constructor(Symbol::from("f")),
        TraitHead::ImplFixed(Symbol::from("a")),
    ] {
        let decl = TraitDecl {
            name: TraitName::from("Lookup"),
            docstring: None,
            head: head.clone(),
            methods: Vec::new(),
            visibility: Visibility::Public,
            span: Span::SYNTHETIC,
        };
        let decoded: TraitDecl =
            serde_json::from_value(serde_json::to_value(&decl).unwrap()).unwrap();
        // A head derives no `PartialEq`: a reader matches the variant.
        assert!(match (&head, &decoded.head) {
            (TraitHead::Plain, TraitHead::Plain) => true,
            (TraitHead::Constructor(a), TraitHead::Constructor(b))
            | (TraitHead::ImplFixed(a), TraitHead::ImplFixed(b)) => a == b,
            _ => false,
        });
    }
    // The two binder-carrying heads are different roles over one spelling.
    assert!(!matches!(
        TraitHead::ImplFixed(Symbol::from("a")),
        TraitHead::Constructor(_)
    ));
}

// spec: spec §3.9.2, repl/spec.md §1.4 — a bound keeps its written arguments
#[test]
fn a_written_bound_keeps_its_arguments_in_each_of_its_three_carriers() {
    let int = TypeExpr::Named(type_ref(None, "Int"));
    let applied = bound_ref("Lookup", vec![int]);
    let bare = bound_ref("Display", Vec::new());

    let run = TypeExpr::Bounds(vec![bare.clone(), applied.clone()]);
    let bounded = TypeExpr::BoundedVar(vec![applied.clone()], Symbol::from("b"));
    for expr in [&run, &bounded] {
        assert!(expr.head_ref().is_none());
    }

    let decoded: TypeExpr =
        serde_json::from_value(serde_json::to_value(&bounded).unwrap()).unwrap();
    let TypeExpr::BoundedVar(bounds, subject) = decoded else {
        panic!("a bound type variable decodes as one");
    };
    assert_eq!(subject, Symbol::from("b"));
    assert_eq!(bounds[0].trait_ref, trait_ref(None, "Lookup"));
    assert!(matches!(
        bounds[0].args.as_slice(),
        [TypeExpr::Named(name)] if name == &type_ref(None, "Int")
    ));

    let mut form = impl_form(
        trait_ref(None, "Display"),
        None,
        TypeExpr::Applied(
            type_ref(None, "Box"),
            vec![TypeExpr::TypeVar(Symbol::from("t"))],
        ),
    );
    form.type_constraints = vec![(Symbol::from("t"), applied)];
    let decoded: TraitImpl = serde_json::from_value(serde_json::to_value(&form).unwrap()).unwrap();
    let (variable, bound) = &decoded.type_constraints[0];
    assert_eq!(variable, &Symbol::from("t"));
    assert_eq!(bound.args.len(), 1, "the impl target's bound keeps `Int`");
}
