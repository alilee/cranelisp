//! Rows CM2–CM4 of `design/typecheck/traits.md` §3.3.10.

use std::collections::{HashMap, HashSet};

use cranelisp_types::{
    DefnVariant, Expr, FQTraitName, FQTypeName, ModuleFullPath, Scheme, Span, Symbol, TraitName,
    Type, TypeName,
};

use super::*;
use crate::program::dispatch_test_support::{Legs, turn_in};
use crate::program::test_support::tc_with_prims;

/// No message prints an internal variable: `t` or `Var(`, then a digit.
pub(crate) fn assert_no_internal_variable(message: &str) {
    for (at, _) in message.char_indices() {
        let rest = &message[at..];
        let starts_word = !message[..at].ends_with(|c: char| c.is_alphanumeric() || c == '_');
        let digit = |rest: &str| rest.starts_with(|c: char| c.is_ascii_digit());
        assert!(
            !(rest.strip_prefix("Var(").is_some_and(digit)
                || starts_word && rest.strip_prefix('t').is_some_and(digit)),
            "prints an internal variable: {message}"
        );
    }
}

const WORLD: &str = "(deftype (Box a) (Bx [:a v]))\n\
     (deftrait (Lookup [a]) (contains? [:a needle stack] primitives/Bool))\n\
     (deftrait Disp (disp [self] primitives/Int))\n\
     (deftrait T (tm [self] primitives/Int))\n\
     (deftrait T2 (tm2 [self y] primitives/Int))\n\
     (deftrait U (um [:(Lookup primitives/Int) y self] primitives/Int))\n\
     (deftrait U2 (um2 [:(Lookup q) y :q z self] primitives/Int))\n\
     (defn ov ([:primitives/Int x] x) ([:primitives/Bool x] 9))\n\
     (defn need [:Disp s] 1)\n";

fn boxed(ty: Type) -> Type {
    Type::ADT(
        FQTypeName::new(ModuleFullPath::from("user"), TypeName::from("Box")),
        vec![ty],
    )
}

fn func(params: Vec<Type>, result: Type) -> Type {
    Type::Fn(params, Box::new(result))
}

fn refusal(source: &str) -> String {
    let mut tc = tc_with_prims();
    turn_in(&mut tc, "test", &format!("{WORLD}{source}")).expect_err("accepted")
}

// spec: repl/spec.md §5.3; spec/03-types.md §3.8 — CM2: each message that
// prints a type, reached from source.
#[test]
fn cm2_no_message_prints_an_internal_variable() {
    let mut legs = Legs::default();
    for (leg, source, parts) in [
        (
            "a: type mismatch",
            "(defn u [x] (if (Bx x) 1 2))",
            &["expected primitives/Bool, got (test/Box a)"][..],
        ),
        (
            "b: rigid variable",
            "(defn u [:Disp x y] (if true x (Bx y)))",
            &["the concrete type (test/Box a) "],
        ),
        (
            "c: held variable",
            "(impl T2 (Box t) (defn tm2 [s y] (match s [(Bx v) (let [z (if true v (Bx y))] 1)])))",
            &[
                "target variable `t`",
                "be fixed to (test/Box (test/Box a)) ",
            ],
        ),
        (
            "d: infinite type",
            "(defn lp [x] (x x))",
            &["infinite type: a occurs in (Fn [a] b)"],
        ),
        (
            "f: no matching signature",
            "(defn u [] (fn [x] (ov (Bx x))))",
            &["no matching signature for 'ov' with arg types ((test/Box a))"],
        ),
        (
            "h: no impl for an applied type",
            "(defn u [] (need (Bx 3)))",
            &["no impl of trait test/Disp for type (test/Box primitives/Int)"],
        ),
        (
            "i: a trait not known to hold",
            "(impl T (Box t) (defn tm [:Disp s] 1))",
            &["`test/Disp`", "type (test/Box a) is not known"],
        ),
        (
            "j: a binding the signature fixes otherwise",
            "(impl U primitives/Int (defn um [:(Lookup (Box q)) y s] 1))",
            &[
                "bound to (test/Box a)",
                "the signature binds it to primitives/Int",
            ],
        ),
        (
            "j: the target variable alone",
            "(impl U (Box t) (defn um [:(Lookup t) y s] 1))",
            &[
                "bound to the impl's target variable `t`, but the signature binds it to primitives/Int",
            ],
        ),
        (
            "j: the signature's own variable alone",
            "(impl U2 primitives/Int (defn um2 [:(Lookup primitives/Int) y z s] 1))",
            &[
                "bound to primitives/Int, but the signature binds it to a type chosen only by the caller",
            ],
        ),
        (
            "k: a constraint on a function type",
            "(defn u [] :Disp (fn [:primitives/Int n] n))",
            &["type (Fn [primitives/Int] primitives/Int) does not implement"],
        ),
    ] {
        legs.run(leg, || {
            let message = refusal(source);
            assert_no_internal_variable(&message);
            for part in parts {
                assert!(message.contains(part), "`{part}`: {message}");
            }
        });
    }
    legs.run("g: binding differs", || {
        let trait_name = FQTraitName::new(ModuleFullPath::from("user"), TraitName::from("Lookup"));
        let error = crate::traits::binding_differs(
            &trait_name,
            &boxed(Type::Var(41)),
            &func(vec![Type::Var(17)], Type::Var(41)),
            Span::SYNTHETIC,
        );
        let message = error.message();
        assert_no_internal_variable(message);
        assert!(
            message.contains("for (user/Box a) does not fix its variable to (Fn [b] a)"),
            "{message}"
        );
    });
    legs.run("l: overlapping declarations", || {
        let mut tc = tc_with_prims();
        turn_in(&mut tc, "a", "(deftrait Z (zz [self] 7))").expect("a");
        turn_in(&mut tc, "b", "(defn zz [x] 8)").expect("b");
        let exposures = ["a", "b"].map(|module| {
            let held = tc
                .modules
                .get(&ModuleFullPath::from(module))
                .expect("the module")
                .name_candidates(&Symbol::from("zz"));
            (Symbol::from("zz"), held[0].source.clone())
        });
        let error = crate::check_exposure_overlap(
            &tc.modules,
            &ModuleFullPath::from("test"),
            &tc.prelude_fallback,
            &exposures,
            Span::SYNTHETIC,
        )
        .expect_err("accepted");
        let message = error.message();
        assert_no_internal_variable(message);
        for part in ["a/Z.zz :(Fn [a] b)", "b/zz :(Fn [a] primitives/Int)"] {
            assert!(message.contains(part), "`{part}`: {message}");
        }
    });
    let defn = |ty: Type| DefnVariant {
        params: vec![],
        body: Expr::IntLit {
            value: 1,
            span: Span::SYNTHETIC,
            inferred_type: Some(Box::new(ty)),
        },
        span: Span::SYNTHETIC,
    };
    legs.run("m: a residual after defaulting", || {
        let error = crate::program::build_concrete_codegen_view(
            &Symbol::from("u"),
            &defn(Type::Var(17)),
            &crate::scheme::mono(func(vec![], Type::Var(17))),
            &HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect_err("accepted");
        assert_no_internal_variable(error.message());
        assert!(
            error.message().contains("codegen view of `u`"),
            "{}",
            error.message()
        );
    });
    legs.run("n: a constrained residual", || {
        let bound = cranelisp_types::TraitBound {
            trait_name: FQTraitName::new(ModuleFullPath::from("user"), TraitName::from("Disp")),
            binding: None,
        };
        let scheme = Scheme {
            type_vars: vec![17],
            constraints: HashMap::from([(17, vec![bound])]),
            ty: func(vec![], Type::Int),
        };
        let error =
            crate::program::default_residual_parameters(&defn(boxed(Type::Var(17))), &scheme)
                .expect_err("accepted");
        assert_no_internal_variable(error.message());
        assert!(
            error.message().contains("constrained residual"),
            "{}",
            error.message()
        );
    });
    legs.finish();
}

// spec: repl/spec.md §5.3 — CM3: the two types of one message share a letter.
#[test]
fn cm3_one_letter_map_covers_a_message() {
    let left = func(vec![Type::Var(90)], Type::Var(40));
    let right = boxed(Type::Var(40));
    let error = crate::unify::unify_with_rigid(
        &mut crate::unify::ClusterSubst::new(),
        &HashSet::new(),
        &left,
        &right,
    )
    .expect_err("accepted");
    assert!(
        error
            .message()
            .contains("expected (Fn [a] b), got (user/Box b)"),
        "{}",
        error.message()
    );
}

// spec: repl/spec.md §5.3 — CM4: the letters do not run out.
#[test]
fn cm4_every_variable_has_its_own_letter() {
    let vars: Vec<Type> = (100..127).map(Type::Var).collect();
    let names = message_type_list(&vars);
    assert_eq!(names.iter().collect::<HashSet<_>>().len(), 27);
    assert_eq!((names[0].as_str(), names[25].as_str()), ("a", "z"));
    assert_eq!(names[26], "a1");
    names
        .iter()
        .for_each(|name| assert_no_internal_variable(name));
    let [whole] = message_types([&func(vars, Type::Int)]);
    assert_no_internal_variable(&whole);
}

// spec: repl/spec.md §5.3; spec/03-types.md §3.8 — CM2 legs o to s: the
// sites converted last, each with the design's text (traits §3.3.10).
#[test]
fn cm2_the_last_sites_print_no_internal_variable() {
    let mut legs = Legs::default();
    legs.run("o: an undetermined binding", || {
        let message = refusal("(impl Lookup (Box t) (defn contains? [needle s] true))");
        assert_no_internal_variable(&message);
        assert!(
            message.contains(
                "impl of trait `test/Lookup` for `test/Box` does not determine the trait's \
                 variable `a`: its methods must fix `a` from the target's type"
            ),
            "{message}"
        );
        assert!(!message.contains("(test/Box"), "{message}");
    });
    legs.run("p: the pair disagreement", || {
        let mut tc = tc_with_prims();
        turn_in(
            &mut tc,
            "test",
            &format!("{WORLD}(impl Lookup (Box t) (defn contains? [:t needle s] true))"),
        )
        .expect("the first implementation");
        let message = turn_in(
            &mut tc,
            "test",
            "(impl Lookup (Box t) (defn contains? [:(Box t) needle s] true))",
        )
        .expect_err("the replacement disagrees");
        assert_no_internal_variable(&message);
        assert_eq!(
            message,
            "impl of trait `test/Lookup` for `(test/Box a)` fixes the trait's variable to \
             (test/Box a), which disagrees with the implementation it replaces, which fixes \
             it to a for `(test/Box a)` (spec §7.3.6)"
        );
    });
    legs.run("q: a declared bound", || {
        let message = refusal("(defn f ([:Disp x] 7) ([x y] (f (Bx 3))))");
        assert_no_internal_variable(&message);
        assert!(
            message.contains("no impl of trait test/Disp for type (test/Box primitives/Int)"),
            "{message}"
        );
    });
    legs.run("r: the depth refusal", || {
        let message = refusal(
            "(deftype (Opt a) Nope (Yep [:a v]))\n\
             (deftrait Size (size [self] primitives/Int))\n\
             (impl Size primitives/Int (defn size [n] n))\n\
             (impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) \
             (primitives/add-i64 1 (size (Yep o)))])))\n\
             (defn main [] (size (Yep 3)))",
        );
        assert_no_internal_variable(&message);
        assert!(
            message.contains(
                "first instantiated at `(Fn [(test/Opt primitives/Int)] primitives/Int)`"
            ),
            "{message}"
        );
    });
    legs.run("s: an unreadable implementation", || {
        let trait_name = FQTraitName::new(ModuleFullPath::from("user"), TraitName::from("Lookup"));
        let impl_type = FQTypeName::new(ModuleFullPath::from("user"), TypeName::from("Box"));
        let template = cranelisp_types::FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: Symbol::from("Lookup.contains?$user/Box$user"),
        };
        let signature = func(vec![Type::Var(41), boxed(Type::Var(17))], Type::Bool);
        let declared = func(vec![Type::Var(41), Type::Var(9)], Type::Bool);
        let error = crate::traits::unreadable_implementation(
            &template,
            &trait_name,
            &impl_type,
            "the self variable is not bound",
            &signature,
            Some(&declared),
            Span::SYNTHETIC,
        );
        let message = error.message();
        assert_no_internal_variable(message);
        assert!(
            message.contains("signature `(Fn [a (user/Box b)] primitives/Bool)`"),
            "{message}"
        );
        assert!(
            message.contains("against `(Fn [a c] primitives/Bool)`"),
            "{message}"
        );
    });
    legs.finish();
}
