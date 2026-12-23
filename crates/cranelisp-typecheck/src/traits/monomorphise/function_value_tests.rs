//! Rows TV1–TV7 of `design/typecheck/traits.md` §7.0.4: a generic
//! implementation's method used as a value or as a partial call names its
//! concrete instance, in every carrier.

use cranelisp_types::{
    ApplyRef, CallableTarget, FQSymbol, Life, ModuleFullPath, ResolvedCall, VarRef,
};

use crate::checker::TestFixture;
use crate::program::dispatch_test_support::*;
use crate::program::test_support::{seed_glob_import, seed_specific_import, tc_with_prims};

/// Value uses of `zz` at one argument, with the receiver as `{}`.
const VALUE_USES: &[(&str, &str)] = &[
    ("argument", "(ap zz {})"),
    ("let", "(let [g zz] (g {}))"),
    ("branch", "((if true zz zz) {})"),
];

/// Partial uses: `m` with its receiver supplied, `z2` with it to come.
const PARTIAL_USES: &[(&str, &str)] = &[
    ("immediate", "((m {}) 4)"),
    ("bound", "(let [h (m {})] (h 4))"),
    ("receiver later", "((z2 1) {})"),
];

fn box_world() -> String {
    format!("{WORLD}{BOX}{BOX_INHERITS}")
}

fn at(use_: &str, receiver: &str) -> String {
    use_.replace("{}", receiver)
}

/// The instances of the template `symbol` in `test`.
fn instances(tc: &TestFixture, symbol: &str) -> Vec<String> {
    let table = tc.modules.get(&ModuleFullPath::from("test")).expect("test");
    table
        .all_symbols()
        .filter(|(_, binding)| {
            binding.callable().is_some_and(|callable| {
                matches!(
                    &callable.arm.life,
                    Life::Concrete { minted_from: Some(link), .. }
                        if matches!(&link.template, CallableTarget::Binding(owner)
                            if owner.symbol.as_ref() == symbol)
                )
            })
        })
        .map(|(name, _)| name.to_string())
        .collect()
}

fn the_instance(tc: &TestFixture, symbol: &str) -> FQSymbol {
    let found = instances(tc, symbol);
    assert_eq!(found.len(), 1, "one instance of {symbol}: {found:?}");
    FQSymbol {
        module: ModuleFullPath::from("test"),
        symbol: found[0].as_str().into(),
    }
}

/// Every carrier of every concrete view.
fn all_carriers(tc: &TestFixture) -> Vec<Carrier> {
    let mut all = Vec::new();
    for (_, view) in concrete_views(tc) {
        carriers(&view.body, &mut all);
    }
    all
}

/// Some reference in value position names `instance`, with no resolution.
fn assert_value_use(tc: &TestFixture, label: &str, symbol: &str) {
    assert_every_view_is_dispatched(label, tc);
    let instance = the_instance(tc, symbol);
    let values: Vec<_> = all_carriers(tc)
        .into_iter()
        .filter_map(|carrier| match carrier {
            Carrier::Value(VarRef::Global(named), call) if named == instance => Some(call),
            _ => None,
        })
        .collect();
    assert!(!values.is_empty(), "{label}: a value names {instance}");
    assert!(
        values.iter().all(Option::is_none),
        "{label}: no trait resolution: {values:?}"
    );
}

/// Some partial call's target, verdict and inner resolution are `symbol`'s
/// one instance.
fn assert_partial_use(tc: &TestFixture, label: &str, symbol: &str) {
    assert_every_view_is_dispatched(label, tc);
    let instance = the_instance(tc, symbol);
    let named = all_carriers(tc).into_iter().any(|carrier| match carrier {
        Carrier::Call(
            ApplyRef::Dispatch(verdict),
            Some(ResolvedCall::AutoCurry {
                target_name,
                trait_resolution: Some(inner),
                ..
            }),
            _,
        ) => {
            verdict == instance
                && target_name == instance.symbol
                && matches!(
                    inner.as_ref(),
                    ResolvedCall::SigDispatch { target: CallableTarget::Binding(target) }
                        if *target == instance
                )
        }
        _ => false,
    });
    assert!(
        named,
        "{label}: a curry names {instance} three times: {:?}",
        all_carriers(tc)
    );
}

fn partial_symbol(use_: &str) -> String {
    if use_.contains("z2") {
        method_key("Z2", "z2", "test", "Box")
    } else {
        method_key("T", "m", "test", "Box")
    }
}

// spec: spec/07-traits.md §7.6, §7.4.1 — TV1.
#[test]
fn tv1_a_value_use_names_the_instance() {
    let mut legs = Legs::default();
    let zz = method_key("Z", "zz", "test", "Box");
    for (label, use_) in VALUE_USES {
        legs.run(*label, || {
            let tc = accepted(&format!(
                "{}(defn u [] {})",
                box_world(),
                at(use_, "(Bx 3)")
            ));
            assert_value_use(&tc, label, &zz);
        });
    }
    legs.run("typed parameter", || {
        let tc = accepted(&format!(
            "{}(defn at-box [:(Fn [(Box primitives/Int)] primitives/Int) f] (f (Bx 1)))\n\
             (defn u [] (at-box zz))",
            box_world()
        ));
        assert_value_use(&tc, "typed parameter", &zz);
    });
    legs.finish();
}

// spec: spec/05-definitions.md §5.7; spec/07-traits.md §7.4.1 — TV2.
#[test]
fn tv2_a_partial_use_names_the_instance_throughout() {
    let mut legs = Legs::default();
    for (label, use_) in PARTIAL_USES {
        legs.run(*label, || {
            let tc = accepted(&format!(
                "{}(defn u [] {})",
                box_world(),
                at(use_, "(Bx 3)")
            ));
            assert_partial_use(&tc, label, &partial_symbol(use_));
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5, §7.4.1 — TV3.
#[test]
fn tv3_every_body_kind_reaches_the_instance() {
    let mut legs = Legs::default();
    let zz = method_key("Z", "zz", "test", "Box");
    let uses = VALUE_USES
        .iter()
        .map(|use_| (use_, true))
        .chain(PARTIAL_USES.iter().map(|use_| (use_, false)));
    for ((label, use_), is_value) in uses {
        let boxed = at(use_, "(Bx 3)");
        for (body, forms) in [
            (
                "clause",
                format!("(defn u ([] {boxed}) ([:primitives/Int k] k))"),
            ),
            (
                "written method",
                format!(
                    "(deftrait M (mm [self] primitives/Int))\n\
                     (impl M primitives/Int (defn mm [self] {boxed}))"
                ),
            ),
            (
                "inherited default",
                format!("(deftrait M (mm [self] {boxed}))\n(impl M primitives/Int)"),
            ),
            (
                "resolved before the clone",
                format!(
                    "(defn lift [x] {})\n(defn u [] (lift 3))",
                    at(use_, "(Bx x)")
                ),
            ),
            (
                "resolved after the clone",
                format!(
                    // The context pins the result: a scheme cannot say that it
                    // follows the receiver's implementation (traits §7.0.2).
                    "(defn lift [x] {})\n(defn u [] (primitives/add-i64 1 (lift (Bx 3))))",
                    at(use_, "x")
                ),
            ),
        ] {
            let label = format!("{body}: {label}");
            legs.run(label.clone(), || {
                let tc = accepted(&format!("{}{forms}", box_world()));
                if is_value {
                    assert_value_use(&tc, &label, &zz);
                } else {
                    assert_partial_use(&tc, &label, &partial_symbol(use_));
                }
            });
        }
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.6 — TV3: the method that holds the use keeps a
// call edge to the instance, as a definition does.
#[test]
fn tv3_the_holder_records_the_instance_as_a_callee() {
    let mut legs = Legs::default();
    let holder = method_key("M", "mm", "primitives", "Int");
    for (label, forms, owner) in [
        (
            "definition",
            "(defn u [] (ap zz (Bx 3)))".to_string(),
            "u".to_string(),
        ),
        (
            "method",
            "(deftrait M (mm [self] primitives/Int))\n\
             (impl M primitives/Int (defn mm [self] (ap zz (Bx 3))))"
                .to_string(),
            holder,
        ),
    ] {
        legs.run(label, || {
            let tc = accepted(&format!("{}{forms}", box_world()));
            let instance = the_instance(&tc, &method_key("Z", "zz", "test", "Box"));
            let callees = match &binding(&tc, &owner).callable().expect("callable").arm.life {
                Life::Concrete { callees, .. } => callees.clone(),
                _ => panic!("{owner} is concrete"),
            };
            assert!(callees.contains(&instance), "{callees:?}");
        });
    }
    legs.finish();
}

// spec: spec/03-types.md §3.10 — TV4: one instance for one identity.
#[test]
fn tv4_every_position_shares_one_instance() {
    let tc = accepted(&format!(
        "{}(defn a [] (m (Bx 3) 4))\n\
         (defn b [] (let [g m] (g (Bx 3) 4)))\n\
         (defn c [] ((m (Bx 3)) 4))",
        box_world()
    ));
    let symbol = method_key("T", "m", "test", "Box");
    assert_value_use(&tc, "shared", &symbol);
    assert_partial_use(&tc, "shared", &symbol);
}

const OPT: &str = "(deftrait Show (show [x] primitives/Int) (shown [:primitives/Int n x] \
     primitives/Int))\n\
     (deftype (Opt a) (Som [:a v]) Non)\n\
     (deftype NS (Ns [:primitives/Int v]))\n\
     (impl Show primitives/Int (defn show [x] x) (defn shown [n x] x))\n\
     (impl Show (Opt :Show a) (defn show [o] 7) (defn shown [n o] n))\n\
     (defn ap [f x] (f x))\n";

// spec: spec/07-traits.md §7.4.1, §7.5.2 — TV5: a bounded target.
#[test]
fn tv5_a_bounded_target_is_judged_at_the_use() {
    let mut legs = Legs::default();
    legs.run("value accepted", || {
        let tc = accepted(&format!("{OPT}(defn u [] (ap show (Som 3)))"));
        assert_value_use(&tc, "bounded", &method_key("Show", "show", "test", "Opt"));
    });
    legs.run("partial accepted", || {
        let tc = accepted(&format!("{OPT}(defn u [] ((shown 1) (Som 3)))"));
        assert_partial_use(&tc, "bounded", &method_key("Show", "shown", "test", "Opt"));
    });
    for (label, use_, at) in [
        ("saturated", "(show (Som (Ns 1)))", "(show (Som (Ns 1)))"),
        ("value", "(ap show (Som (Ns 1)))", "show"),
        ("partial", "((shown 1) (Som (Ns 1)))", "(shown 1)"),
    ] {
        legs.run(format!("{label} refused"), || {
            let source = format!("{OPT}(defn u [] {use_})");
            let (message, span) = refusal(&source);
            assert!(message.contains("no impl of trait"), "{message}");
            let start = source.rfind(use_).expect("use") + use_.find(at).expect("within");
            assert_eq!(
                (span.start as usize, span.end as usize),
                (start, start + at.len()),
                "{message}"
            );
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.7, §7.6 — TV5: a higher-kinded method.
#[test]
fn tv5_a_higher_kinded_method_reaches_its_instance() {
    let world = "(deftype (Opt a) (Som [:a v]) Non)\n\
         (deftrait (Probe f) (probe [:(f a) x] primitives/Int)\n\
             (probed [:primitives/Int n :(f a) x] primitives/Int))\n\
         (impl (Probe f) (Probe Opt) (defn probe [x] 7) (defn probed [n x] n))\n\
         (defn ap [f x] (f x))\n";
    let mut legs = Legs::default();
    legs.run("value", || {
        let tc = accepted(&format!("{world}(defn u [] (ap probe (Som 3)))"));
        assert_value_use(&tc, "hk", &method_key("Probe", "probe", "test", "Opt"));
    });
    legs.run("partial", || {
        let tc = accepted(&format!("{world}(defn u [] ((probed 1) (Som 3)))"));
        assert_partial_use(&tc, "hk", &method_key("Probe", "probed", "test", "Opt"));
    });
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1, spec/08-modules.md §8.6 — TV5: the
// implementation is another module's, and the instance is the user's.
#[test]
fn tv5_an_imported_implementation_reaches_its_instance() {
    let mut legs = Legs::default();
    for (label, use_) in VALUE_USES.iter().chain(PARTIAL_USES) {
        legs.run(*label, || {
            let mut tc = tc_with_prims();
            let lib = ModuleFullPath::from("lib");
            tc.set_current_module(lib.clone());
            seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
            turn_in(&mut tc, "lib", &box_world()).expect("lib");
            tc.set_current_module(ModuleFullPath::from("test"));
            seed_specific_import(&mut tc, &lib, &["zz", "m", "z2", "Bx", "ap"]);
            turn(&mut tc, &format!("(defn u [] {})", at(use_, "(Bx 3)"))).expect("user");
            if use_.contains("zz") {
                assert_value_use(&tc, label, &method_key("lib/Z", "zz", "lib", "Box"));
            } else {
                let symbol = partial_symbol(use_)
                    .replace("test/Box", "lib/Box")
                    .replace("$test", "$lib");
                assert_partial_use(&tc, label, &symbol);
            }
        });
    }
    legs.finish();
}

// spec: spec/03-types.md §3.10 — TV6.
#[test]
fn tv6_two_types_reach_two_instances() {
    let tc = accepted(&format!(
        "{}(defn u [] (primitives/add-i64 (ap zz (Bx 3)) (ap zz (Bx \"s\"))))",
        box_world()
    ));
    assert_every_view_is_dispatched("two types", &tc);
    assert_eq!(
        instances(&tc, &method_key("Z", "zz", "test", "Box")).len(),
        2
    );
}

// spec: spec/07-traits.md §7.6 — TV7: uses that need no instance, and the
// instances other uses had, are unchanged.
#[test]
fn tv7_controls_are_unchanged() {
    let mut legs = Legs::default();
    legs.run("concrete implementation, value", || {
        let tc = accepted(&format!("{WORLD}{INT_IMPLS}(defn u [] (ap zz 3))"));
        assert!(
            carriers_of(&tc, "u").iter().any(|carrier| matches!(
                carrier,
                Carrier::Value(_, Some(ResolvedCall::TraitMethod { .. }))
            )),
            "{:?}",
            carriers_of(&tc, "u")
        );
    });
    legs.run("concrete implementation, partial", || {
        let tc = accepted(&format!("{WORLD}{INT_IMPLS}(defn u [] ((m 3) 4))"));
        assert!(carriers_of(&tc, "u").iter().any(|carrier| matches!(
            carrier,
            Carrier::Call(
                ApplyRef::Dispatch(verdict),
                Some(ResolvedCall::AutoCurry { trait_resolution: Some(inner), .. }),
                _
            ) if verdict.symbol.as_ref() == method_key("T", "m", "primitives", "Int")
                && matches!(inner.as_ref(), ResolvedCall::TraitMethod { .. })
        )));
    });
    legs.run("generic function value", || {
        let tc = accepted(&format!(
            "{WORLD}(defn ident [x] x)\n(defn u [] (ap ident 3))"
        ));
        assert_value_use(&tc, "generic", "ident");
    });
    legs.run("curried constrained function", || {
        let tc = accepted(&format!(
            "{WORLD}{INT_IMPLS}(defn both [x y] (let [k (zz x)] y))\n(defn u [] ((both 3) 4))"
        ));
        assert_every_view_is_dispatched("constrained", &tc);
        let instance = the_instance(&tc, "both");
        assert!(carriers_of(&tc, "u").iter().any(|carrier| matches!(
            carrier,
            Carrier::Call(
                ApplyRef::Dispatch(verdict),
                Some(ResolvedCall::AutoCurry { target_name, trait_resolution: None, .. }),
                _
            ) if *verdict == instance && *target_name == instance.symbol
        )));
    });
    legs.finish();
}
