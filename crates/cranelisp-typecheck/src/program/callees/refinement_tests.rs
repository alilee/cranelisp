//! Rows RR1–RR10 of `design/typecheck/traits.md` §7.0.2: a trait method's use
//! takes the selected method's type at whichever seam selects it.

use cranelisp_types::{
    FQTraitName, FQTypeName, JitSymbol, ModuleFullPath, Span, Symbol, TraitName, Type, TypeName,
};

use crate::program::dispatch_test_support::*;
use crate::program::test_support::{tc_with_prims, test_fqtn};
use crate::program::{DispatchUse, PendingDispatch, SelectedMethod};

const USE_STR: &str = "(use-str {})";

fn int_world() -> String {
    format!("{WORLD}{INT_IMPLS}")
}

// spec: spec/07-traits.md §7.1.5, §7.4.1 — RR1: with nothing else constraining
// it, a use's result is the selected default's, at every seam.
#[test]
fn rr1_each_seam_publishes_the_selected_result() {
    let mut legs = Legs::default();
    for seam in SEAMS {
        legs.run(seam.name, || {
            let tc = accepted(&(int_world() + &seam.definition("u", INT, "{}")));
            assert_eq!(result_of(&tc, "u"), Type::Int);
        });
    }
    legs.run("partial call, closure", || {
        let tc = accepted(&(int_world() + "(defn u [] (m 3))"));
        let closure = Type::Fn(vec![Type::Int], Box::new(Type::Int));
        assert_eq!(result_of(&tc, "u"), closure);
    });
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1; spec/03-types.md §3.5 — RR2: a result used
// as a `String` is refused at the use, at every seam.
#[test]
fn rr2_each_seam_refuses_a_contradicted_result() {
    let mut legs = Legs::default();
    for seam in SEAMS {
        legs.run(seam.name, || {
            let world = int_world();
            let source = world.clone() + &seam.definition("u", INT, USE_STR);
            let (message, span) = refusal(&source);
            assert_string_int_mismatch(seam.name, &message);
            assert!(
                span.start as usize >= world.len() && span.end as usize <= source.len(),
                "located in `u`: {span:?}"
            );
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5, §8.6.4 — RR1 and RR2 for a contested name:
// the replay selects when the receiver is known, the deferred pass when the
// body fixes it later.
#[test]
fn rr1_rr2_a_contested_name_is_refined_at_the_replay_and_after_it() {
    let mut legs = Legs::default();
    let z = "(deftrait Z (zz [self] 7))\n(impl Z primitives/Int)";
    for (label, body) in [
        ("replay", "(defn u [] {c})"),
        (
            "after the replay",
            "(defn u [x] (let [r (zz x)] (let [fixed (primitives/add-i64 x 0)] {c})))",
        ),
    ] {
        let inner = if label == "replay" { "(zz 3)" } else { "r" };
        legs.run(format!("{label}, published"), || {
            let mut tc = contested_zz(z);
            turn(&mut tc, &(contested_world() + &body.replace("{c}", inner)))
                .unwrap_or_else(|e| panic!("{e}"));
            assert_eq!(result_of(&tc, "u"), Type::Int);
        });
        legs.run(format!("{label}, refused"), || {
            let mut tc = contested_zz(z);
            let consumed = body.replace("{c}", &format!("(use-str {inner})"));
            let (message, _) = refusal_in(&mut tc, &(contested_world() + &consumed));
            assert_string_int_mismatch(label, &message);
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5 — RR3: an override's own result reaches the
// use, so the type comes from the selected implementation.
#[test]
fn rr3_an_overrides_result_reaches_each_seam() {
    let mut legs = Legs::default();
    for seam in SEAMS {
        legs.run(seam.name, || {
            let source = format!("{OPEN_WORLD}{OPEN_INT_IMPLS}{STRING_IMPLS}");
            let tc = accepted(&(source + &seam.definition("u", STRING, "{}")));
            assert_eq!(result_of(&tc, "u"), Type::String);
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.3, §7.4.1 — RR4: at a generic receiver, an
// inherited default and an override that returns the content both give `Int`
// at `(Box Int)`, at every seam.
#[test]
fn rr4_a_generic_receiver_is_refined_at_each_seam() {
    let mut legs = Legs::default();
    for (kind, world, impls) in [
        ("inherited", WORLD, BOX_INHERITS),
        ("override", OPEN_WORLD, BOX_OVERRIDES),
    ] {
        for seam in SEAMS {
            let label = format!("{kind}, {}", seam.name);
            legs.run(label.clone(), || {
                let world = format!("{BOX}{world}{impls}");
                let tc = accepted(&(world.clone() + &seam.definition("u", INT_BOX, "{}")));
                assert_eq!(result_of(&tc, "u"), Type::Int);
                assert_every_view_is_dispatched(&label, &tc);
                let (message, _) = refusal(&(world + &seam.definition("u", INT_BOX, USE_STR)));
                assert_string_int_mismatch(&label, &message);
            });
        }
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.3; spec/03-types.md §3.5.2 — RR4: two uses at two
// receivers in one body do not narrow each other, or the method's scheme.
#[test]
fn rr4_two_receivers_do_not_narrow_each_other() {
    let mut legs = Legs::default();
    for seam in SEAMS.iter().filter(|seam| seam.is_expression()) {
        legs.run(seam.name, || {
            let world = format!("{BOX}{OPEN_WORLD}{BOX_OVERRIDES}");
            let uses = format!(
                "(defn u [] (let [a {} b {}] (primitives/add-i64 a (primitives/str-len b))))",
                seam.expression(INT_BOX, "{}"),
                seam.expression(STRING_BOX, "{}"),
            );
            let tc = accepted(&(world + &uses));
            assert_eq!(result_of(&tc, "u"), Type::Int);
            for (trait_name, method) in [("Z", "zz"), ("T", "m"), ("Z2", "z2")] {
                let method = scheme(&tc, &method_key(trait_name, method, "test", "Box"));
                let Type::Fn(params, result) = &method.ty else {
                    panic!("{method:?}")
                };
                let receiver = params
                    .iter()
                    .find(|param| matches!(param, Type::ADT(..)))
                    .expect("a receiver");
                assert_eq!(
                    *receiver,
                    Type::ADT(test_fqtn("Box"), vec![(**result).clone()]),
                    "the method stays generic"
                );
                assert!(!method.type_vars.is_empty());
            }
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5; spec/05-definitions.md §5.13.1 — RR5: a
// default calls a sibling declared after it as it calls one declared before.
#[test]
fn rr5_a_siblings_declaration_order_does_not_matter() {
    let mut legs = Legs::default();
    let int = Type::Fn(vec![Type::Int], Box::new(Type::Int));
    for (order, good, bad) in [
        (
            "caller first",
            "(deftrait S (a1 [self] (b1 self)) (b1 [self] 7))",
            "(deftrait S (a1 [self] (use-str (b1 self))) (b1 [self] 7))",
        ),
        (
            "caller last",
            "(deftrait S (b1 [self] 7) (a1 [self] (b1 self)))",
            "(deftrait S (b1 [self] 7) (a1 [self] (use-str (b1 self))))",
        ),
    ] {
        legs.run(format!("{order}, published"), || {
            let tc = accepted(&format!("{WORLD}{good}\n(impl S primitives/Int)"));
            let a1 = scheme(&tc, &method_key("S", "a1", "primitives", "Int"));
            assert_eq!(a1.ty, int);
        });
        legs.run(format!("{order}, refused"), || {
            let (message, _) = refusal(&format!("{WORLD}{bad}\n(impl S primitives/Int)"));
            assert_string_int_mismatch(order, &message);
            assert!(
                message.contains("`S`") && message.contains("`a1`"),
                "names the implementation and the method: {message}"
            );
        });
    }
    // A written method and an inherited default, in both directions.
    for (label, decl, impl_) in [
        (
            "written caller",
            "(deftrait S (a1 [self] 0) (b1 [self] 7))",
            "(impl S primitives/Int (defn a1 [self] (use-str (b1 self))))",
        ),
        (
            "inherited caller",
            "(deftrait S (a1 [self] (use-str (b1 self))) (b1 [self] \"s\"))",
            "(impl S primitives/Int (defn b1 [self] 7))",
        ),
    ] {
        legs.run(label, || {
            let (message, _) = refusal(&format!("{WORLD}{decl}\n{impl_}"));
            assert_string_int_mismatch(label, &message);
            assert!(message.contains("`a1`"), "{message}");
        });
    }
    legs.finish();
}

// spec: spec/03-types.md §3.10; spec/07-traits.md §7.1.5 — RR6: methods that
// call each other, or themselves, share one undecided result.
#[test]
fn rr6_a_cycle_shares_its_undecided_result() {
    let mut legs = Legs::default();
    let int = Type::Fn(vec![Type::Int], Box::new(Type::Int));
    for (label, decl, methods) in [
        (
            "mutual",
            "(deftrait S (a1 [self] (if false 7 (b1 self))) (b1 [self] (a1 self)))",
            &["a1", "b1"][..],
        ),
        (
            "mutual, undecided first",
            "(deftrait S (a1 [self] (b1 self)) (b1 [self] (if false 7 (a1 self))))",
            &["a1", "b1"][..],
        ),
        (
            "self",
            "(deftrait S (a1 [self] (if false 7 (a1 self))))",
            &["a1"][..],
        ),
    ] {
        legs.run(label, || {
            let tc = accepted(&format!("{WORLD}{decl}\n(impl S primitives/Int)"));
            for method in methods {
                let method = scheme(&tc, &method_key("S", method, "primitives", "Int"));
                assert_eq!(method.ty, int);
            }
            assert_every_view_is_dispatched(label, &tc);
        });
    }
    for (label, decl) in [
        (
            "decided last",
            "(deftrait S (a1 [self] (let [n (use-str (b1 self))] 7)) (b1 [self] (if false 7 (a1 self))))",
        ),
        (
            "decided first",
            "(deftrait S (b1 [self] (if false 7 (a1 self))) (a1 [self] (let [n (use-str (b1 self))] 7)))",
        ),
        (
            "self",
            "(deftrait S (a1 [self] (let [n (use-str (a1 self))] 7)))",
        ),
    ] {
        legs.run(format!("conflict, {label}"), || {
            let (message, _) = refusal(&format!("{WORLD}{decl}\n(impl S primitives/Int)"));
            assert_string_int_mismatch(label, &message);
        });
    }
    // A shared result meets the infinite type that a copy would miss.
    legs.run("infinite", || {
        let (message, _) = refusal(&format!(
            "{BOX}(deftrait S (a1 [self] (Bx (a1 self))))\n(impl S primitives/Int)"
        ));
        assert!(message.contains("infinite"), "{message}");
    });
    legs.finish();
}

// spec: spec/05-definitions.md §5.4.5; spec/07-traits.md §7.1.5 — RR7: an
// implementation entered again refines a use from the new method.
#[test]
fn rr7_a_re_entered_implementation_refines_from_the_new_method() {
    let mut legs = Legs::default();
    let decl = "(deftrait S (a1 [self] (b1 self)) (b1 [self] [1]))";
    let ints = Type::ADT(
        FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("Vec")),
        vec![Type::Int],
    );
    for (label, body) in [
        ("outside a cycle", "[8]"),
        ("in a cycle", "(if false [8] (a1 self))"),
    ] {
        legs.run(format!("{label}, one type"), || {
            let mut tc = tc_with_prims();
            let first = "(impl S primitives/Int (defn b1 [self] [7]))";
            turn(&mut tc, &format!("{OPEN_WORLD}{decl}\n{first}")).expect("first turn");
            let a1 = method_key("S", "a1", "primitives", "Int");
            assert_eq!(result_of(&tc, &a1), ints, "first turn");
            let second = format!("(impl S primitives/Int (defn b1 [self] {body}))");
            turn(&mut tc, &second).unwrap_or_else(|e| panic!("second turn: {e}"));
            assert_eq!(result_of(&tc, &a1), ints, "second turn");
        });
        // The inherited `a1` has the new `b1`'s type, so it is the first
        // method whose type has changed (REPL §18.7).
        legs.run(format!("{label}, another type"), || {
            let mut tc = tc_with_prims();
            let first = "(impl S primitives/Int (defn b1 [self] []))";
            turn(&mut tc, &format!("{OPEN_WORLD}{decl}\n{first}")).expect("first turn");
            let second = format!("(impl S primitives/Int (defn b1 [self] {body}))");
            let message = turn(&mut tc, &second).expect_err("refused");
            assert!(
                message.contains(
                    "method `a1` does not conform: its type is `(Fn [primitives/Int] \
                     (primitives/Vec primitives/Int))`, but the implementation this one \
                     replaces has `(Fn [primitives/Int] (primitives/Vec a))`"
                ),
                "{message}"
            );
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1; spec/03-types.md §3.11.3 — RR8: a generic
// definition's use is refined in its instance.
#[test]
fn rr8_a_generic_definitions_instance_is_refined() {
    let mut legs = Legs::default();
    for (label, generic) in [
        ("saturated", "(defn gen [x] (zz x))"),
        ("value", "(defn gen [x] (ap zz x))"),
        ("partial", "(defn gen [x] ((m x) 4))"),
        ("partial, receiver later", "(defn gen [x] ((z2 1) x))"),
    ] {
        legs.run(label, || {
            let world = format!("{}{generic}\n", int_world());
            let tc = accepted(&format!(
                "{world}(defn u [] (primitives/add-i64 1 (gen 3)))"
            ));
            assert_every_view_is_dispatched(label, &tc);
            let (message, _) = refusal(&format!("{world}(defn u [] (use-str (gen 3)))"));
            assert_string_int_mismatch(label, &message);
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1; spec/04-expressions.md §4.5, §4.6 — RR9:
// uses that held their types already are unchanged.
#[test]
fn rr9_controls_are_unchanged() {
    let declared = "(deftrait Z (zz [self] primitives/Int))\n\
         (deftrait T (m [self :primitives/Int y] primitives/Int))\n\
         (deftrait Z2 (z2 [:primitives/Int n self] primitives/Int))\n\
         (defn use-str [:primitives/String s] (primitives/str-len s))\n\
         (defn ap [f x] (f x))\n\
         (impl Z primitives/Int (defn zz [self] self))\n\
         (impl T primitives/Int (defn m [self y] y))\n\
         (impl Z2 primitives/Int (defn z2 [n self] n))\n";
    for seam in SEAMS {
        let tc = accepted(&(declared.to_owned() + &seam.definition("u", INT, "{}")));
        assert_eq!(result_of(&tc, "u"), Type::Int, "{}", seam.name);
        let (message, _) = refusal(&(declared.to_owned() + &seam.definition("u", INT, USE_STR)));
        assert_string_int_mismatch(seam.name, &message);
    }
    for (label, forms) in [
        (
            "curried function",
            "(defn add [x y] (primitives/add-i64 x y))\n(defn u [] ((add 1) 2))",
        ),
        ("curried builtin", "(defn u [] ((primitives/add-i64 1) 2))"),
        (
            "shadowing local",
            "(defn u [] (let [zz (fn [x] 1)] (zz \"s\")))",
        ),
        (
            "shadowing local, curried",
            "(defn u [] (let [m (fn [x y] 1)] ((m \"s\") 2)))",
        ),
    ] {
        let tc = accepted(&(int_world() + forms));
        assert_eq!(result_of(&tc, "u"), Type::Int, "{label}");
        assert_every_view_is_dispatched(label, &tc);
    }
}

// spec: spec/07-traits.md §7.4.1 — RR10: a selection whose method has another
// parameter count, or no type at all, is a located internal error, never a
// use left unrefined. No program reaches either.
#[test]
fn rr10_a_selection_that_cannot_be_refined_is_an_internal_error() {
    let mut tc = accepted(&int_world());
    let site = Span::new(5_000, 5_010);
    let mut settle = |method: &str, callee_type: &Type| {
        let selected = SelectedMethod {
            trait_name: FQTraitName::new(ModuleFullPath::from("test"), TraitName::from("T")),
            method_name: Symbol::from(method),
            impl_type: FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("Int")),
            mangled_name: JitSymbol::from(method_key("T", method, "primitives", "Int").as_str()),
            impl_module: ModuleFullPath::from("test"),
        };
        let env = crate::checker::TypeCheckEnv::new(
            &tc.modules,
            &tc.next_id,
            &tc.module_aliases,
            &tc.prelude_fallback,
        );
        env.settle_dispatch(
            &mut tc.state,
            DispatchUse {
                site,
                reference: site,
                callee_type,
            },
            PendingDispatch::method(selected),
        )
    };
    let binary = Type::Fn(vec![Type::Int, Type::Int], Box::new(Type::Int));
    settle("m", &binary).expect("control: the counts agree");
    let unary = Type::Fn(vec![Type::Int], Box::new(Type::Int));
    for (label, method, callee_type) in [
        ("another count", "m", &unary),
        ("no method", "absent", &binary),
    ] {
        let error = settle(method, callee_type).expect_err(label);
        assert!(
            error.message().starts_with("internal:"),
            "{label}: {}",
            error.message()
        );
        assert_eq!(error.span(), site, "{label}");
    }
    assert!(
        !tc.state
            .method_resolutions
            .resolved_calls
            .contains_key(&site),
        "no resolution is recorded"
    );
}
