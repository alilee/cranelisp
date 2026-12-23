//! Rows GS1–GS12 of `design/typecheck/traits.md` §7.0.11: what several bodies
//! of a binding group share stays undecided until the last of them that can
//! decide it. Each program runs with its forms, its trait's methods and its
//! implementation's methods in every order.

use cranelisp_types::{
    FQTraitName, FQTypeName, ModuleFullPath, Scheme, Span, TraitName, Type, TypeName,
};

use crate::checker::{CheckState, TestFixture, TypeCheckEnv};
use crate::program::dispatch_test_support::*;

/// What no row permutes. `Disp` is implemented for `Int` alone.
const WORLD: &str = "(deftype (Box a) (Bx [:a v]))\n\
     (deftype (Opt a) Nn (Sm [:a v]))\n\
     (deftrait Disp (disp [self] primitives/Int))\n\
     (impl Disp primitives/Int (defn disp [x] x))\n\
     (defn need [:Disp x] (disp x))\n\
     (defn use-str [:primitives/String s] (primitives/str-len s))\n\
     (defn unb [:(Box primitives/Int) b] (match b [(Bx v) v]))\n";

/// `pp` is a default that does not fix the binding.
const P: &str = "(deftrait (P [a]) | (pp [self :a y] 11) | (anchor [self :a y] primitives/Int) |)";
const P_INT: &str = "(impl P primitives/Int (defn anchor [x :primitives/Int y] 1))";
const W: &str =
    "(deftrait (P [a]) | (w1 [self :a y] primitives/Int) | (w2 [self :a y] primitives/Int) |)";
const W1: &str = "(deftrait (P [a]) (w1 [self :a y] primitives/Int))";

fn permutations<T: Clone>(items: &[T]) -> Vec<Vec<T>> {
    if items.is_empty() {
        return vec![Vec::new()];
    }
    (0..items.len())
        .flat_map(|first| {
            let mut rest = items.to_vec();
            let head = rest.remove(first);
            permutations(&rest).into_iter().map(move |mut tail| {
                tail.insert(0, head.clone());
                tail
            })
        })
        .collect()
}

/// Every order of a form's methods, which `|` separates and encloses.
fn method_orders(form: &str) -> Vec<String> {
    let Some((head, rest)) = form.split_once('|') else {
        return vec![form.to_string()];
    };
    let (methods, tail) = rest.rsplit_once('|').expect("a closing bar");
    permutations(&methods.split('|').collect::<Vec<_>>())
        .into_iter()
        .map(|order| format!("{head}{}{tail}", order.join(" ")))
        .collect()
}

/// Every order of `forms` crossed with every order of each form's methods,
/// after the world, and every method order with the world last.
fn orders(forms: &[&str]) -> Vec<String> {
    let mut choices: Vec<Vec<String>> = vec![Vec::new()];
    for form in forms {
        choices = choices
            .iter()
            .flat_map(|chosen| {
                method_orders(form).into_iter().map(|form| {
                    let mut chosen = chosen.clone();
                    chosen.push(form);
                    chosen
                })
            })
            .collect();
    }
    choices
        .iter()
        .flat_map(|chosen| {
            permutations(chosen)
                .into_iter()
                .map(|order| format!("{WORLD}{}\n", order.join("\n")))
                .chain([format!("{}\n{WORLD}", chosen.join("\n"))])
        })
        .collect()
}

fn check(source: &str) -> Result<TestFixture, String> {
    let mut tc = crate::program::test_support::tc_with_prims();
    turn(&mut tc, source)?;
    // FD1's invariant 1, which step 12's helpers rest on.
    tc.env()
        .assert_stored_callees_exist(&ModuleFullPath::from("test"));
    Ok(tc)
}

/// The published binding of `trait_name` on `target`.
fn binding_of(tc: &TestFixture, trait_name: &str, target: &str) -> String {
    let (module, target) = target.split_once('/').expect("a qualified target");
    let test = ModuleFullPath::from("test");
    tc.modules
        .get(&test)
        .expect("test")
        .written_trait_impl(
            &FQTypeName::new(ModuleFullPath::from(module), TypeName::from(target)),
            &FQTraitName::new(test.clone(), TraitName::from(trait_name)),
        )
        .expect("a record")
        .binding
        .as_ref()
        .expect("a binding")
        .binding()
        .to_string()
}

/// One program: what it publishes, a use that answers, and a twin whose use
/// is at a wrong type.
struct Program<'p> {
    forms: &'p [&'p str],
    /// An expression of type `Int`.
    answers: &'p str,
    /// Definitions that use the result or the binding at a wrong type.
    twins: &'p [&'p str],
    /// Each name with its published type.
    published: &'p [(&'p str, &'p str)],
    /// Each trait and target with its binding.
    bindings: &'p [(&'p str, &'p str, &'p str)],
}

impl Program<'_> {
    /// Accepted with and without its use, and each twin refused as a
    /// mismatch, in every order.
    fn run(&self, legs: &mut Legs, label: &str) {
        let user = format!("(defn u [] (primitives/add-i64 0 {}))", self.answers);
        for (leg, user) in [("unused", None), ("used", Some(user.as_str()))] {
            legs.run(format!("{label}, {leg}"), || {
                for source in orders(&[self.forms, user.as_slice()].concat()) {
                    let tc = check(&source)
                        .unwrap_or_else(|message| panic!("refused: {message}\n{source}"));
                    assert_every_view_is_dispatched(label, &tc);
                    for (name, ty) in self.published {
                        // A variable is written without its number.
                        let mut published = scheme(&tc, name).ty.to_string();
                        published.retain(|c| !c.is_ascii_digit());
                        assert_eq!(published, *ty, "{name} is {published}\n{source}");
                    }
                    for (trait_name, target, binding) in self.bindings {
                        assert_eq!(
                            binding_of(&tc, trait_name, target),
                            *binding,
                            "{trait_name} on {target}\n{source}"
                        );
                    }
                }
            });
        }
        for twin in self.twins {
            mismatches(legs, &format!("{label}, twin {twin}"), self.forms, twin);
        }
    }
}

/// `forms` with `twin` is refused in every order as a mismatch, or with
/// §7.8's text.
fn mismatches(legs: &mut Legs, label: &str, forms: &[&str], twin: &str) {
    legs.run(label, || {
        for source in orders(&[forms, &[twin]].concat()) {
            let Err(message) = check(&source) else {
                panic!("accepted:\n{source}");
            };
            assert!(
                ["type mismatch", "is fixed to", "no impl of trait"]
                    .iter()
                    .any(|text| message.contains(text))
                    && !["internal", "ambiguous", "does not determine"]
                        .iter()
                        .any(|text| message.contains(text)),
                "{message}\n{source}"
            );
        }
    });
}

/// Refused in every order with a message that names each of `names`.
fn refuses(legs: &mut Legs, label: &str, forms: &[&str], names: &[&str]) {
    legs.run(label, || {
        for source in orders(forms) {
            let Err(message) = check(&source) else {
                panic!("accepted:\n{source}");
            };
            for name in names {
                assert!(message.contains(name), "`{name}`: {message}\n{source}");
            }
            assert!(!message.contains("internal"), "{message}\n{source}");
        }
    });
}

const INT_BINDING: &[(&str, &str, &str)] = &[("P", "primitives/Int", "Int")];

// spec: spec/07-traits.md §7.8, §7.3.6; spec/08-modules.md §8.6.4 — GS1: a
// method that mentions the binding and one that fixes it, in every order.
#[test]
fn gs1_any_method_of_the_implementation_can_fix_the_binding() {
    let mut legs = Legs::default();
    let twins: &[&str] = &[
        "(defn bad [] (use-str (pp 3 4)))",
        "(defn bad [] (pp 3 \"s\"))",
    ];
    for (label, forms) in [
        ("a default beside it", &[P, P_INT][..]),
        (
            "two defaults",
            &[
                "(deftrait (P [a]) | (pp [self :a y] 11) | (qq [self :a y] 12) | (anchor [self :a y] primitives/Int) |)",
                P_INT,
            ],
        ),
        (
            "two written methods",
            &[
                P,
                "(impl P primitives/Int | (defn pp [x y] 5) | (defn anchor [x :primitives/Int y] 1) |)",
            ],
        ),
        (
            "three written methods",
            &[
                "(deftrait (P [a]) | (pp [self :a y] 11) | (qq [self :a y] 12) | (anchor [self :a y] primitives/Int) |)",
                "(impl P primitives/Int | (defn pp [x y] 5) | (defn qq [x y] 6) | (defn anchor [x :primitives/Int y] 1) |)",
            ],
        ),
        (
            "fixed by a body",
            &[
                P,
                "(impl P primitives/Int (defn anchor [x y] (primitives/add-i64 y 1)))",
            ],
        ),
        (
            "fixed by a default",
            &[
                "(deftrait (P [a]) | (pp [self :a y] 11) | (anchor [self :a y] (primitives/add-i64 y 1)) |)",
                "(impl P primitives/Int)",
            ],
        ),
    ] {
        Program {
            forms,
            answers: "(pp 3 4)",
            twins,
            published: &[("P.pp$primitives/Int$test", "(Fn [Int Int] Int)")],
            bindings: INT_BINDING,
        }
        .run(&mut legs, label);
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1, §7.8; spec/03-types.md §3.3.1 — GS2: where the
// method that comes first holds the binding.
#[test]
fn gs2_a_method_can_use_the_binding_before_it_is_fixed() {
    let mut legs = Legs::default();
    for (label, pp, answers, twins, ty) in [
        (
            "returned",
            "(pp [self :a y] y)",
            "(pp 3 4)",
            &["(defn bad [] (use-str (pp 3 4)))"][..],
            "(Fn [Int Int] Int)",
        ),
        (
            "returned in a box",
            "(pp [self :a y] (Bx y))",
            "(unb (pp 3 4))",
            &["(defn bad [] (match (pp 3 4) [(Bx v) (use-str v)]))"],
            "(Fn [Int Int] (test/Box Int))",
        ),
        (
            "given to a sibling",
            "(pp [self :a y] (anchor self y))",
            "(pp 3 4)",
            &["(defn bad [] (pp 3 \"s\"))"],
            "(Fn [Int Int] Int)",
        ),
        (
            "bounded",
            "(pp [self :a y] (need y))",
            "(pp 3 4)",
            &["(defn bad [] (pp 3 \"s\"))"],
            "(Fn [Int Int] Int)",
        ),
        (
            "dispatched on",
            "(pp [self :a y] (disp y))",
            "(pp 3 4)",
            &["(defn bad [] (pp 3 \"s\"))"],
            "(Fn [Int Int] Int)",
        ),
        (
            "a variable of its own beside it",
            "(pp [self :a y :b z] z)",
            "(pp 3 4 5)",
            &[
                "(defn bad [] (use-str (pp 3 4 5)))",
                "(defn bad [] (pp 3 \"s\" 5))",
            ],
            "(Fn [Int Int t] t)",
        ),
        (
            "in a value alone",
            "(pp [self] (let [f (fn [:a z] z)] 11))",
            "(pp 3)",
            &["(defn bad [] (use-str (pp 3)))"],
            "(Fn [Int] Int)",
        ),
        (
            "a value used",
            "(pp [self :a y] 11)",
            "(let [f pp] (f 3 4))",
            &["(defn bad [] (let [f pp] (f 3 \"s\")))"],
            "(Fn [Int Int] Int)",
        ),
    ] {
        let decl = format!("(deftrait (P [a]) | {pp} | (anchor [self :a y] primitives/Int) |)");
        let own = ty.ends_with("t] t)");
        let published = [("P.pp$primitives/Int$test", ty)];
        Program {
            forms: &[&decl, P_INT],
            answers,
            twins,
            published: if own { &[] } else { &published },
            bindings: INT_BINDING,
        }
        .run(&mut legs, label);
        if own {
            legs.run(format!("{label}, its scheme"), || {
                for source in orders(&[&decl, P_INT]) {
                    let tc = check(&source).unwrap_or_else(|e| panic!("refused: {e}\n{source}"));
                    let scheme = scheme(&tc, "P.pp$primitives/Int$test");
                    assert_eq!(scheme.type_vars.len(), 1, "{}\n{source}", scheme.ty);
                    assert_eq!(cranelisp_types::free_vars(&scheme.ty).len(), 1);
                }
            });
        }
    }
    Program {
        forms: &[
            P,
            "(impl P primitives/Int (defn anchor [x :primitives/Int y] (pp x y)))",
        ],
        answers: "(anchor 3 4)",
        twins: &["(defn bad [] (anchor 3 \"s\"))"],
        published: &[("P.pp$primitives/Int$test", "(Fn [Int Int] Int)")],
        bindings: INT_BINDING,
    }
    .run(&mut legs, "the default called by the method that fixes it");
    refuses(
        &mut legs,
        "a bound the binding does not meet",
        &[
            "(deftrait (P [a]) | (pp [self :a y] (need y)) | (anchor [self :a y] primitives/Int) |)",
            "(impl P primitives/Int (defn anchor [x :primitives/String y] 1))",
        ],
        &["no impl of trait", "Disp", "String"],
    );
    legs.finish();
}

// spec: spec/07-traits.md §7.3.6, §7.8 — GS3: a generic target, whose own
// variable or a type can be the binding.
#[test]
fn gs3_a_generic_target_has_one_binding_for_each_instance() {
    let mut legs = Legs::default();
    Program {
        forms: &[
            P,
            "(impl P (Box t) (defn anchor [x y] (match x [(Bx v) (let [same (if true v y)] 1)])))",
        ],
        answers: "(primitives/add-i64 (pp (Bx 3) 4) (pp (Bx \"s\") \"t\"))",
        twins: &[
            "(defn bad [] (pp (Bx 3) \"s\"))",
            "(defn bad [] (use-str (pp (Bx 3) 4)))",
        ],
        published: &[],
        bindings: &[],
    }
    .run(&mut legs, "the target's variable");
    Program {
        forms: &[P, "(impl P (Box t) (defn anchor [x :primitives/Int y] 1))"],
        answers: "(pp (Bx \"s\") 4)",
        twins: &["(defn bad [] (pp (Bx \"s\") \"t\"))"],
        published: &[],
        bindings: &[("P", "test/Box", "Int")],
    }
    .run(&mut legs, "a type");
    Program {
        forms: &[
            "(deftrait (P [a]) | (w1 [self :a y] primitives/Int) | (w2 [self :a y] primitives/Int) | (w3 [self :a y] primitives/Int) |)",
            "(impl P (Box t) | (defn w1 [x y] 11) | (defn w2 [x y] (w1 (Bx x) x)) | (defn w3 [x y] (match x [(Bx v) (let [same (if true v y)] 1)])) |)",
        ],
        answers: "(w2 (Bx 3) 4)",
        twins: &["(defn bad [] (w2 (Bx 3) \"s\"))"],
        published: &[],
        bindings: &[],
    }
    .run(&mut legs, "a sibling at another instance");
    refuses(
        &mut legs,
        "a sibling at another instance, twin",
        &[
            "(deftrait (P [a]) | (w1 [self :a y] primitives/Int) | (w2 [self :a y] primitives/Int) | (w3 [self :a y] primitives/Int) |)",
            "(impl P (Box t) | (defn w1 [x y] 11) | (defn w2 [x y] (w1 (Bx x) y)) | (defn w3 [x y] (match x [(Bx v) (let [same (if true v y)] 1)])) |)",
        ],
        &["test/Box"],
    );
    let returned = "(deftrait (P [a]) | (w1 [self :a y] a) | (w2 [self :a y] primitives/Int) | (w3 [self :a y] primitives/Int) |)";
    Program {
        forms: &[
            returned,
            "(impl P (Box t) | (defn w1 [x y] y) | (defn w2 [x y] (match (w1 (Bx x) x) [(Bx v) 11])) | (defn w3 [x y] (match x [(Bx v) (let [same (if true v y)] 1)])) |)",
        ],
        answers: "(w2 (Bx 3) 4)",
        twins: &["(defn bad [] (w2 (Bx 3) \"s\"))"],
        published: &[],
        bindings: &[],
    }
    .run(&mut legs, "a sibling's result at another instance");
    refuses(
        &mut legs,
        "a sibling's result at another instance, twin",
        &[
            returned,
            "(impl P (Box t) | (defn w1 [x y] y) | (defn w2 [x y] (match (w1 (Bx x) x) [(Bx v) (use-str v)])) | (defn w3 [x y] (match x [(Bx v) (let [same (if true v y)] 1)])) |)",
        ],
        &[],
    );
    legs.finish();
}

// spec: spec/07-traits.md §7.3.6 — GS4: two implementations of one trait.
#[test]
fn gs4_each_implementation_has_its_own_binding() {
    let mut legs = Legs::default();
    Program {
        forms: &[
            P,
            P_INT,
            "(impl P primitives/String (defn anchor [x :primitives/Bool y] (pp 3 4)))",
        ],
        answers: "(primitives/add-i64 (pp 3 4) (pp \"s\" true))",
        twins: &["(defn bad [] (pp 3 true))", "(defn bad [] (pp \"s\" 4))"],
        published: &[
            ("P.pp$primitives/Int$test", "(Fn [Int Int] Int)"),
            ("P.pp$primitives/String$test", "(Fn [String Bool] Int)"),
        ],
        bindings: &[
            ("P", "primitives/Int", "Int"),
            ("P", "primitives/String", "Bool"),
        ],
    }
    .run(&mut legs, "two targets");
    Program {
        forms: &[
            "(deftrait (P [a]) | (pp [self :a y] primitives/Int) | (anchor [self :a y] primitives/Int) |)",
            "(impl P primitives/Int | (defn pp [x y] 11) | (defn anchor [x :primitives/Int y] 1) |)",
            "(defn via [:(P a) s :a y] (pp s y))",
        ],
        answers: "(via 3 4)",
        twins: &["(defn bad [] (via 3 \"s\"))"],
        published: &[],
        bindings: INT_BINDING,
    }
    .run(&mut legs, "a bounded caller");
    for (label, methods) in [
        ("returned", "(pp [self :a y] y)"),
        (
            "through a match",
            "(pp [self :a y] (match (Bx y) [(Bx v) v]))",
        ),
        (
            "through a sibling",
            "(echo [self :a y] y) | (pp [self :a y] (echo self y))",
        ),
    ] {
        let decl =
            format!("(deftrait (P [a]) | {methods} | (anchor [self :a y] primitives/Int) |)");
        Program {
            forms: &[
                &decl,
                P_INT,
                "(defn via [:(P primitives/Int) s] (primitives/add-i64 0 (pp s 4)))",
            ],
            answers: "(via 3)",
            twins: &["(defn bad [:(P primitives/Int) s] (use-str (pp s 4)))\n(defn v [] (bad 3))"],
            published: &[],
            bindings: INT_BINDING,
        }
        .run(
            &mut legs,
            &format!("a bounded caller of a default's result, {label}"),
        );
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.8, §7.3.6 — GS5: an implementation's own use of
// its own target is a use of the same binding.
#[test]
fn gs5_an_own_use_fixes_the_binding() {
    let mut legs = Legs::default();
    let both: &[(&str, &str)] = &[
        ("P.w1$primitives/Int$test", "(Fn [Int Int] Int)"),
        ("P.w2$primitives/Int$test", "(Fn [Int Int] Int)"),
    ];
    for (label, implementation) in [
        (
            "a cycle",
            "(impl P primitives/Int | (defn w1 [x y] (if true 5 (w2 x y))) | (defn w2 [x y] (w1 x 7)) |)",
        ),
        (
            "no cycle",
            "(impl P primitives/Int | (defn w1 [x y] 5) | (defn w2 [x y] (w1 x 7)) |)",
        ),
    ] {
        Program {
            forms: &[W, implementation],
            answers: "(w1 3 4)",
            twins: &[
                "(defn bad [] (w1 3 \"s\"))",
                "(defn bad [] (use-str (w1 3 4)))",
            ],
            published: both,
            bindings: INT_BINDING,
        }
        .run(&mut legs, label);
    }
    Program {
        forms: &[
            W,
            "(impl P (Box t) | (defn w1 [x y] (if true 11 (w2 x y))) | (defn w2 [x y] (w1 x 7)) |)",
        ],
        answers: "(w1 (Bx \"s\") 4)",
        twins: &["(defn bad [] (w1 (Bx \"s\") \"t\"))"],
        published: &[],
        bindings: &[("P", "test/Box", "Int")],
    }
    .run(&mut legs, "a generic target");
    mismatches(
        &mut legs,
        "used at another type",
        &[W],
        "(impl P primitives/Int | (defn w1 [x y] 5) | (defn w2 [x :primitives/Int y] (w1 x \"s\")) |)",
    );
    legs.run("used at another type before a method fixes it", || {
        let source = format!(
            "{WORLD}(deftrait (P [a]) (w1 [self :a y] primitives/Int) (w2 [self :a y] primitives/Int) (w3 [self :a y] primitives/Int))\n\
             (impl P primitives/Int (defn w1 [x y] 5) (defn w2 [x y] (w1 x \"s\")) (defn w3 [x :primitives/Int y] 6))"
        );
        let (message, span) = refusal(&source);
        assert!(
            message.contains(
                "trait `test/P` on `primitives/Int` is fixed to primitives/Int, but this use \
                 fixes it to primitives/String"
            ),
            "{message}"
        );
        let at = &source[span.start as usize..span.end as usize];
        assert!("(w1 x \"s\")".contains(at), "located at `{at}`");
    });
    legs.finish();
}

// spec: spec/03-types.md §3.10, §3.5.2 — GS6: a definition and an
// implementation that call each other share the definition's type.
#[test]
fn gs6_a_cycle_shares_the_definitions_type() {
    let mut legs = Legs::default();
    const Z: &str = "(deftrait Z (zz [self] (h self)))";
    const IMPL: &str = "(impl Z primitives/Int)";
    for (label, forms, answers, twin, ty) in [
        (
            "a result",
            &[Z, IMPL, "(defn h [x] (if true 5 (zz x)))"][..],
            "(zz 3)",
            "(defn bad [] (use-str (zz 3)))",
            "(Fn [Int] Int)",
        ),
        (
            "a boxed result",
            &[Z, IMPL, "(defn h [x] (if true (Bx 5) (zz x)))"],
            "(unb (zz 3))",
            "(defn bad [] (match (zz 3) [(Bx v) (use-str v)]))",
            "(Fn [Int] (test/Box Int))",
        ),
        (
            "two definitions",
            &[
                Z,
                IMPL,
                "(defn h [x] (h2 x))",
                "(defn h2 [x] (if true 5 (zz x)))",
            ],
            "(zz 3)",
            "(defn bad [] (use-str (zz 3)))",
            "(Fn [Int] Int)",
        ),
        (
            "shared, not copied",
            &[
                "(deftrait Z (zz [self] primitives/Int))",
                "(impl Z primitives/Int (defn zz [x] (h x)))",
                "(defn h [x] (if true 5 (zz 3)))",
            ],
            "(h 4)",
            "(defn bad [] (h \"s\"))",
            "(Fn [Int] Int)",
        ),
    ] {
        Program {
            forms,
            answers,
            twins: &[twin],
            published: &[("Z.zz$primitives/Int$test", ty), ("h", ty)],
            bindings: &[],
        }
        .run(&mut legs, label);
    }
    legs.finish();
}

// spec: spec/03-types.md §3.11.1, §3.10 — GS7: the cycle reaches a value
// inside the method.
#[test]
fn gs7_a_value_waits_for_the_group() {
    let mut legs = Legs::default();
    for (label, forms) in [
        (
            "an inherited default",
            &[
                "(deftrait Z (zz [self] (match (h self) [(Bx v) 3])))",
                "(impl Z primitives/Int)",
                "(defn h [x] (if true (Bx 5) (Bx (zz x))))",
            ][..],
        ),
        (
            "a written method",
            &[
                "(deftrait Z (zz [self] primitives/Int))",
                "(impl Z primitives/Int (defn zz [x] (match (h x) [(Bx v) 3])))",
                "(defn h [x] (if true (Bx 5) (Bx (zz x))))",
            ],
        ),
    ] {
        Program {
            forms,
            answers: "(zz 3)",
            twins: &["(defn bad [] (use-str (zz 3)))"],
            published: &[("Z.zz$primitives/Int$test", "(Fn [Int] Int)")],
            bindings: &[],
        }
        .run(&mut legs, label);
    }
    refuses(
        &mut legs,
        "left undecided by the group",
        &[
            "(deftrait Z (zz [self] (match (h self) [Nn 3 (Sm v) 4])))",
            "(impl Z primitives/Int)",
            "(defn h [x] (if true Nn (let [n (zz x)] Nn)))",
        ],
        &["ambiguous type", "zz"],
    );
    legs.finish();
}

// spec: spec/07-traits.md §7.3.6; spec/03-types.md §3.10 — GS8: the body that
// fixes the binding is another definition's, or another implementation's.
#[test]
fn gs8_the_rest_of_the_group_can_fix_the_binding() {
    let mut legs = Legs::default();
    let twins: &[&str] = &[
        "(defn bad [] (w1 3 \"s\"))",
        "(defn bad [] (use-str (w1 3 4)))",
    ];
    for (label, forms, bindings) in [
        (
            "a definition",
            &[
                W1,
                "(impl P primitives/Int (defn w1 [x y] (h x y)))",
                "(defn h [x y] (if true (primitives/add-i64 y 1) (w1 x y)))",
            ][..],
            INT_BINDING,
        ),
        (
            "a second implementation",
            &[
                W1,
                "(deftrait (R [b]) (r1 [self :b y] primitives/Int))",
                "(impl P primitives/Int (defn w1 [x y] (r1 x y)))",
                "(impl R primitives/Int (defn r1 [x y] (if true (primitives/add-i64 y 1) (w1 x y))))",
            ],
            &[
                ("P", "primitives/Int", "Int"),
                ("R", "primitives/Int", "Int"),
            ],
        ),
    ] {
        Program {
            forms,
            answers: "(w1 3 4)",
            twins,
            published: &[("P.w1$primitives/Int$test", "(Fn [Int Int] Int)")],
            bindings,
        }
        .run(&mut legs, label);
    }
    // `h` reads the binding of an implementation whose record is still
    // pending: the read is the group's own variable, and not a copy of it.
    let pending = "(impl P primitives/Int (defn w1 [x y] (h x y)))";
    Program {
        forms: &[W1, pending, "(defn h [x y] (if true 5 (w1 3 7)))"],
        answers: "(w1 3 4)",
        twins,
        published: &[("P.w1$primitives/Int$test", "(Fn [Int Int] Int)")],
        bindings: INT_BINDING,
    }
    .run(&mut legs, "a definition's use of the binding fixes it");
    refuses(
        &mut legs,
        "a definition uses the binding at another type",
        &[
            W1,
            pending,
            "(defn h [x y] (if true (primitives/add-i64 y 0) (w1 3 \"s\")))",
        ],
        &["String", "Int"],
    );
    legs.finish();
}

// spec: spec/07-traits.md §7.3.6 — GS9: nothing fixes the binding, or two
// methods fix it differently.
#[test]
fn gs9_a_binding_no_body_fixes_is_refused_at_the_implementation() {
    let mut legs = Legs::default();
    let undetermined = &["does not determine", "`a`"];
    for (label, forms) in [
        (
            "alone",
            &[W1, "(impl P primitives/Int (defn w1 [x y] 5))"][..],
        ),
        (
            "own uses alone",
            &[
                W,
                "(impl P primitives/Int | (defn w1 [x y] (if true 5 (w2 x y))) | (defn w2 [x y] (w1 x y)) |)",
            ],
        ),
        (
            "a definition in the group",
            &[
                W1,
                "(impl P primitives/Int (defn w1 [x y] (h x y)))",
                "(defn h [x y] (w1 x y))",
            ],
        ),
    ] {
        refuses(&mut legs, label, forms, undetermined);
    }
    legs.run("alone, at the check", || {
        // The group's own check refuses it, before a later group is judged.
        let source = format!(
            "{WORLD}{W1}\n(impl P primitives/Int (defn w1 [x y] 5))\n(defn z [] (use-str (w1 3 4)))"
        );
        let (message, span) = refusal(&source);
        assert!(message.contains("does not determine"), "{message}");
        assert!(
            source[span.start as usize..].starts_with("(impl P"),
            "at the impl"
        );
    });
    refuses(
        &mut legs,
        "fixed differently",
        &[
            W,
            "(impl P primitives/Int | (defn w1 [x :primitives/Int y] 5) | (defn w2 [x :primitives/String y] 6) |)",
        ],
        &["does not conform", "type mismatch", "Int", "String"],
    );
    legs.finish();
}

// spec: spec/03-type-system.md §3.5 — a use renames every variable the scheme
// quantifies, whatever this cluster has bound under the same number, and takes
// every other variable as the cluster now has it.
#[test]
fn a_reader_renames_what_a_scheme_quantifies_and_resolves_the_rest() {
    let tc = TestFixture::new();
    let env = tc.env();
    let mut legs = Legs::default();
    let trait_name = FQTraitName {
        module: ModuleFullPath::from("test"),
        name: TraitName::from("P"),
    };
    // An imported scheme's variable can have the number of one this
    // cluster has bound (a trait declaration's, in another module).
    legs.run("a bound number", || {
        let mut state = CheckState::new(ModuleFullPath::from("user"));
        let quantified = bound_to(&env, &mut state, &Type::Int);
        let scheme = Scheme {
            type_vars: vec![quantified],
            constraints: Default::default(),
            ty: Type::Fn(vec![Type::Var(quantified)], Box::new(Type::Var(quantified))),
        };
        let (params, result) = function(env.instantiate_use(&mut state, &scheme, Span::SYNTHETIC));
        assert!(
            matches!(params[0], Type::Var(var) if var != quantified),
            "{}",
            params[0]
        );
        assert_eq!(params[0], result);
    });
    // A held method's scheme stores the binding, which has since become
    // the target's variable: the use's instance of it, not the owner's.
    legs.run("a binding that became the target's", || {
        let mut state = CheckState::new(ModuleFullPath::from("user"));
        let target = env.fresh_var_id().1;
        let binding = bound_to(&env, &mut state, &Type::Var(target));
        let bound = cranelisp_types::TraitBound {
            trait_name: trait_name.clone(),
            binding: Some(Type::Var(binding)),
        };
        let scheme = Scheme {
            type_vars: vec![target],
            constraints: [(target, vec![bound])].into_iter().collect(),
            ty: Type::Fn(
                vec![Type::Var(target), Type::Var(binding)],
                Box::new(Type::Int),
            ),
        };
        let (params, _) = function(env.instantiate_use(&mut state, &scheme, Span::SYNTHETIC));
        let Type::Var(used) = params[0] else {
            panic!("{}", params[0])
        };
        assert_ne!(used, target);
        assert_eq!(params[1], params[0], "the owner's variable is in the use");
        let installed: Vec<_> = state
            .active_constraints
            .all()
            .flat_map(|(subject, bounds)| {
                bounds
                    .iter()
                    .map(move |bound| (*subject, bound.binding.clone()))
            })
            .collect();
        assert_eq!(installed, vec![(used, Some(Type::Var(used)))]);
    });
    legs.finish();
}

/// `pk`'s clauses differ in their results, so a default that returns
/// `(pk self)` fixes none: the implementation does.
const PK: &str = "(defn pk ([:primitives/Int x] 5) ([:primitives/Bool x] \"b\"))\n";

/// A body at `(Box t)` that gives the content, and calls `method` at
/// `(Box Int)` where that fixes nothing here.
fn content(method: &str) -> String {
    format!("(match x [(Bx v) (if true v (let [k (primitives/add-i64 0 ({method} (Bx 3)))] v))])")
}

/// Each twin of `program` is refused, and not by blaming the target.
fn blames_no_target(legs: &mut Legs, label: &str, forms: &[&str], twin: &str) {
    legs.run(format!("{label}, twin's text"), || {
        for source in orders(&[forms, &[twin]].concat()) {
            let Err(message) = check(&source) else {
                panic!("accepted:\n{source}");
            };
            assert!(!message.contains("held abstract"), "{message}\n{source}");
        }
    });
}

// spec: spec/03-types.md §3.10; spec/07-traits.md §7.4.1, §7.3.6, §7.3.5 —
// GS10: a method's call of its own trait's method at another instance is an
// independent use, and one at its own instance is the same use.
#[test]
fn gs10_a_use_at_another_instance_is_independent() {
    let mut legs = Legs::default();
    let wrong = "(defn bad [] (primitives/add-i64 0 (q1 (Bx \"s\"))))";
    let content_type = &[("Q.q1$test/Box$test", "(Fn [(test/Box t)] t)")][..];
    for (label, head, methods, sibling) in [
        ("the binding", "(Q [e])", "(q1 [self] e)", false),
        (
            "the binding, through a sibling",
            "(Q [e])",
            "(q1 [self] e) | (q2 [self] e)",
            true,
        ),
    ] {
        let decl = format!("{PK}(deftrait {head} | {methods} |)");
        let bodies = if sibling {
            format!(
                "(defn q1 [x] {}) | (defn q2 [x] {})",
                content("q2"),
                content("q1")
            )
        } else {
            format!("(defn q1 [x] {})", content("q1"))
        };
        let implementation = format!("(impl Q (Box t) | {bodies} |)");
        let forms = [decl.as_str(), implementation.as_str()];
        Program {
            forms: &forms,
            answers: "(primitives/str-len (q1 (Bx \"s\")))",
            twins: &[wrong],
            published: content_type,
            bindings: &[],
        }
        .run(&mut legs, label);
        blames_no_target(&mut legs, label, &forms, wrong);
    }
    Program {
        forms: &[
            "(deftrait (P [a]) | (w1 [self :a y] primitives/Int) | (w3 [self :a y] primitives/Int) |)",
            "(impl P (Box t) | (defn w1 [x y] (if true 5 (w1 (Bx 3) 3))) | (defn w3 [x y] (match x [(Bx v) (let [same (if true v y)] 1)])) |)",
        ],
        answers: "(w1 (Bx \"s\") \"t\")",
        twins: &["(defn bad [] (w1 (Bx \"s\") 4))"],
        published: &[],
        bindings: &[],
    }
    .run(&mut legs, "a binding a later method fixes");
    // At its own instance a use is of the same result: it can fix it, be
    // dispatched on, and meet its infinite type.
    Program {
        forms: &[
            "(deftrait (Q [r]) | (q1 [self] r) | (q2 [self] r) |)",
            "(impl Q (Box t) | (defn q1 [x] (if true (q2 x) (let [k (primitives/add-i64 0 (q2 x))] (q2 x)))) | (defn q2 [x] (let [k (disp (q1 x))] (q1 x))) |)",
        ],
        answers: "(primitives/add-i64 (q1 (Bx \"s\")) (q2 (Bx true)))",
        twins: &["(defn bad [] (use-str (q1 (Bx \"s\"))))"],
        published: &[
            ("Q.q1$test/Box$test", "(Fn [(test/Box t)] Int)"),
            ("Q.q2$test/Box$test", "(Fn [(test/Box t)] Int)"),
        ],
        bindings: &[],
    }
    .run(&mut legs, "a use at its own instance fixes the result");
    // With its result the trait's parameter, a method whose body contains its
    // own result at its own instance fixes the binding to contain itself.
    for (label, forms, names) in [
        (
            "an infinite type",
            &[
                "(deftrait (Q [r]) (q1 [self] r))",
                "(impl Q (Box t) (defn q1 [x] (Bx (q1 x))))",
            ][..],
            &[
                "trait `test/Q` on `(test/Box a)` is fixed to",
                "(spec §7.8)",
            ][..],
        ),
        (
            "an infinite type, inherited",
            &[
                "(deftrait Q (q1 [self] (Bx (q1 self))))",
                "(impl Q primitives/Int)",
            ],
            &["infinite type"],
        ),
        (
            "an infinite type, through a sibling",
            &[
                "(deftrait (Q [r]) | (q1 [self] r) | (q2 [self] r) |)",
                "(impl Q (Box t) | (defn q1 [x] (Bx (q2 x))) | (defn q2 [x] (q1 x)) |)",
            ],
            &["infinite type"],
        ),
        (
            "an infinite type, across two implementations",
            &[
                "(deftrait (Q [r]) (q1 [self] r))",
                "(deftrait (R [s]) (r1 [self] s))",
                "(impl Q primitives/Int (defn q1 [x] (Bx (r1 x))))",
                "(impl R primitives/Int (defn r1 [x] (q1 x)))",
            ],
            &["infinite type"],
        ),
    ] {
        refuses(&mut legs, label, forms, names);
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1, §7.8; spec/03-types.md §3.10 — GS11: a
// caller's bound reads the pending binding as the group's own variable.
#[test]
fn gs11_a_bound_fixes_the_binding_through_the_group() {
    let mut legs = Legs::default();
    Program {
        forms: &[
            W1,
            "(defn via [:(P b) s :b y] 5)",
            "(impl P primitives/Int (defn w1 [x y] (h x y)))",
            "(defn h [x y] (if true (via x \"s\") (w1 x y)))",
        ],
        answers: "(w1 3 \"s\")",
        twins: &["(defn bad [] (w1 3 4))"],
        published: &[("P.w1$primitives/Int$test", "(Fn [Int String] Int)")],
        bindings: &[("P", "primitives/Int", "String")],
    }
    .run(&mut legs, "a bound");
    // `h` is in the group through a method that does not mention the binding,
    // so only the read of the pending binding ties the bound to `y`.
    Program {
        forms: &[
            "(deftrait (P [a]) | (w1 [self :a y] primitives/Int) | (c1 [self] primitives/Int) |)",
            "(defn via [:(P b) s :b y] 5)",
            "(impl P primitives/Int | (defn w1 [x y] (h x y)) | (defn c1 [x] 6) |)",
            "(defn h [x y] (if true (via x \"s\") (c1 x)))",
        ],
        answers: "(w1 3 \"s\")",
        twins: &["(defn bad [] (w1 3 4))"],
        published: &[("P.w1$primitives/Int$test", "(Fn [Int String] Int)")],
        bindings: &[("P", "primitives/Int", "String")],
    }
    .run(&mut legs, "a bound, with no use of the binding");
    legs.finish();
}

// spec: spec/03-types.md §3.5 — GS12: no fresh variable has the number of one
// a stored scheme holds, a trait method's included.
#[test]
fn gs12_the_counter_passes_a_trait_methods_scheme() {
    let tc = check(&P.replace('|', "")).expect("the trait is accepted");
    let table = tc.symbol_table();
    let mut methods = 0;
    let mut others = 0;
    for (_, entry) in table.all_symbols() {
        if let cranelisp_types::Decl::TraitMethod(method) = &entry.declaration {
            methods = methods.max(cranelisp_types::max_type_var_id(&method.scheme.ty).unwrap());
        } else if let Some(callable) = entry.callable() {
            others =
                others.max(cranelisp_types::max_type_var_id(&callable.arm.scheme.ty).unwrap_or(0));
        }
    }
    assert!(
        methods > others,
        "the highest variable, {methods}, is a trait method's, not {others}"
    );
    let next_id = std::sync::atomic::AtomicU32::new(0);
    crate::checker::advance_next_id_past_table(&next_id, &table);
    let next = next_id.into_inner();
    assert!(next > methods, "{next} is not past {methods}");
}

fn bound_to(env: &TypeCheckEnv<'_>, state: &mut CheckState, ty: &Type) -> cranelisp_types::TypeId {
    let (var, id) = env.fresh_var_id();
    env.unify(
        state,
        crate::checker::Expected(&var),
        crate::checker::Actual(ty),
        Span::SYNTHETIC,
    )
    .expect("a fresh variable binds");
    id
}

fn function(ty: Type) -> (Vec<Type>, Type) {
    let Type::Fn(params, result) = ty else {
        panic!("{ty}")
    };
    (params, *result)
}

/// The bound that fixes `P`'s binding, in a definition.
const VIA: &str = "(defn via [:(P b) s :b y] 5)";

// spec: spec/07-traits.md §7.3.6; design/typecheck/traits.md §7.0.11 rule 8 —
// GS15, in the cluster: a helper that requires the bound determines the
// binding, by every route the order's reading follows.
#[test]
fn gs15_a_helper_in_the_cluster_determines_the_binding() {
    let mut legs = Legs::default();
    for (route, implementation, helpers) in [
        (
            "bare",
            "(impl P primitives/Int (defn w1 [x y] (h x)))",
            &["(defn h [x] (via x \"s\"))"][..],
        ),
        (
            "own-module-qualified",
            "(impl P primitives/Int (defn w1 [x y] (test/h x)))",
            &["(defn h [x] (via x \"s\"))"],
        ),
        (
            "a family",
            "(impl P primitives/Int (defn w1 [x y] (h)))",
            &["(defn h ([] (via 3 \"s\")) ([a b] b))"],
        ),
        (
            "closed",
            "(impl P primitives/Int (defn w1 [x y] (h)))",
            &["(defn h [] (via 3 \"s\"))"],
        ),
        (
            "in the group",
            "(impl P primitives/Int (defn w1 [x y] (if true 5 (h x))))",
            &["(defn h [x] (if true (w1 3 \"s\") (w1 x \"s\")))"],
        ),
        (
            "closed, in the group",
            "(impl P primitives/Int (defn w1 [x y] (if true 5 (h))))",
            &["(defn h [] (if true (w1 3 \"s\") 0))"],
        ),
        (
            "closed, through a second helper",
            "(impl P primitives/Int (defn w1 [x y] (h)))",
            &["(defn h [] (g))", "(defn g [] (via 3 \"s\"))"],
        ),
    ] {
        let forms: Vec<&str> = [W1, VIA, implementation]
            .into_iter()
            .chain(helpers.iter().copied())
            .collect();
        Program {
            forms: &forms,
            answers: "(w1 3 \"s\")",
            twins: &["(defn bad [] (w1 3 4))"],
            published: &[("P.w1$primitives/Int$test", "(Fn [Int String] Int)")],
            bindings: &[("P", "primitives/Int", "String")],
        }
        .run(&mut legs, route);
    }
    // Negative: a local of the helper's name is no helper.
    for local in [
        "(impl P primitives/Int (defn w1 [x y] (let [h (fn [q] 1)] (h x))))",
        "(impl P primitives/Int (defn w1 [h y] 1))",
    ] {
        refuses(
            &mut legs,
            &format!("a local `h`: {local}"),
            &[W1, VIA, local, "(defn h [x] (via x \"s\"))"],
            &["does not determine"],
        );
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.3.6; design/typecheck/traits.md §7.0.11 rule 8 —
// GS14, a default: a default whose body requires the bound, inherited by two
// implementations, is owed by each implementation's own copy, whose text is
// the trait's. It determines the binding of `Int`; `Bool`'s own body fixes its.
// (A default requiring the bound on `self` is refused at the trait, where the
// trait's variable is the caller's.)
#[test]
fn gs14_a_default_inherited_by_two_implementations_is_owed_by_each_copy() {
    let mut legs = Legs::default();
    Program {
        forms: &[
            "(deftrait (P [a]) | (w1 [self :a y] primitives/Int) | (w2 [self] (via 3 \"s\")) |)",
            VIA,
            "(impl P primitives/Int (defn w1 [x y] 1))",
            "(impl P primitives/Bool (defn w1 [x y] (use-str y)))",
        ],
        answers: "(primitives/add-i64 (w1 3 \"s\") (w1 true \"t\"))",
        twins: &["(defn bad [] (w1 true 4))"],
        published: &[],
        bindings: &[
            ("P", "primitives/Int", "String"),
            ("P", "primitives/Bool", "String"),
        ],
    }
    .run(&mut legs, "a default inherited by two");
    legs.finish();
}

// spec: spec/07-traits.md §7.3.6; spec/08-modules.md §8.6.4 — GS15, contested:
// a helper of the cluster against an imported function of the same name, the
// use picking each in turn. The cluster's determines; the imported, which
// requires nothing, does not.
#[test]
fn gs15_a_contested_helper_determines_only_when_picked() {
    let mut legs = Legs::default();
    const GENERIC: &str = "(defn h [x] (via x \"s\"))";
    // UH1: a closed helper requires the bound whether or not it is called.
    const CLOSED: &str = "(defn h [] (via 3 \"s\"))";
    const BAD: &str = "(defn bad [] (w1 3 4))";
    for (label, call, helper, extra, accepted) in [
        ("the cluster's", "(h x)", GENERIC, None, true),
        ("the imported", "(h x 1)", GENERIC, None, false),
        ("closed, the cluster's", "(h)", CLOSED, None, true),
        (
            "closed, the cluster's in full",
            "(test/h)",
            CLOSED,
            None,
            true,
        ),
        ("closed, the imported", "(h x 1)", CLOSED, None, false),
        (
            "closed, the imported in full",
            "(m/h x 1)",
            CLOSED,
            None,
            false,
        ),
        (
            "closed, the imported, a use at another binding",
            "(h x 1)",
            CLOSED,
            Some(BAD),
            false,
        ),
    ] {
        legs.run(label, || {
            let implementation = format!("(impl P primitives/Int (defn w1 [x y] {call}))");
            let mut forms = vec![W1, VIA, implementation.as_str(), helper];
            forms.extend(extra);
            for order in permutations(&forms) {
                let mut tc = crate::program::test_support::tc_with_prims();
                turn_in(&mut tc, "m", "(defn h [a b] 0)").expect("m");
                tc.set_current_module(ModuleFullPath::from("test"));
                crate::program::test_support::seed_specific_import(
                    &mut tc,
                    &ModuleFullPath::from("m"),
                    &["h"],
                );
                let source = format!("{WORLD}{}\n", order.join("\n"));
                let verdict = turn_in(&mut tc, "test", &source);
                if verdict.is_ok() {
                    // FD1's invariant 1, which the resolved helpers rest on.
                    tc.env()
                        .assert_stored_callees_exist(&ModuleFullPath::from("test"));
                }
                if accepted {
                    verdict.unwrap_or_else(|message| panic!("refused: {message}\n{source}"));
                    assert_eq!(binding_of(&tc, "P", "primitives/Int"), "String", "{source}");
                } else {
                    let message = verdict.expect_err("accepted");
                    assert!(
                        message.contains("does not determine"),
                        "{message}\n{source}"
                    );
                }
            }
        });
    }
    legs.finish();
}

/// The six shapes of a method's use of its own trait at another instance whose
/// result meets the implementation's held target variable, with the text and
/// place `cranelisp-step11-a` gave them (S130 evidence delta §13.212).
const HELD: &str = "type mismatch: the impl's target variable `t` is held abstract in its \
     methods and cannot be fixed to primitives/Int — the impl claims its trait for every \
     instance of its target (spec §3.3, §7.3.5)";
const BOX: &str = "(deftype (Box a) (Bx [:a v]))\n";
const BOUNDED: &str = "(deftrait V (vv [self] primitives/Int))\n\
     (impl V primitives/Int (defn vv [x] 1))\n\
     (impl V primitives/String (defn vv [x] 2))\n";
const Q_SELF: &str = "(deftrait (Q [e]) (q1 [self] e))\n";
const Q_SIBLING: &str = "(deftrait (Q [e]) (q1 [self] e) (q2 [self] e))\n";
const Q_CYCLE: &str = "(deftrait (Q [e]) (q1 [self] e) (q2 [self] e) (q3 [self] e))\n";

fn body(method: &str, calls: &str) -> String {
    format!("(defn {method} [x] (match x [(Bx v) (if true v ({calls} (Bx 3)))]))")
}

// spec: spec/03-types.md §3.3; spec/07-traits.md §7.3.5; design/typecheck/traits.md
// §7.0.11, "Wave B, two results ruled" — RD: where a requirement meets the
// binding and one side is the implementation's held target variable, the
// rigid-target refusal answers, with the text, method and place it had before
// step 12. Two closed types keep §7.8's text.
#[test]
fn rd_a_held_target_variable_keeps_its_refusal() {
    let mut legs = Legs::default();
    let sibling = format!("{} {}", body("q1", "q2"), body("q2", "q1"));
    let cycle = format!(
        "{} {} {}",
        body("q1", "q2"),
        body("q2", "q3"),
        body("q3", "q1")
    );
    let conform = "impl of trait `Q` for `test/Box`: method `q2` does not conform: ";
    for (label, world, decl, methods, prefix, place) in [
        (
            "self, generic",
            "",
            Q_SELF,
            body("q1", "q1"),
            "",
            (121, 123),
        ),
        (
            "self, bounded",
            BOUNDED,
            Q_SELF,
            body("q1", "q1"),
            "",
            (247, 249),
        ),
        (
            "sibling, generic",
            "",
            Q_SIBLING,
            sibling.clone(),
            conform,
            (191, 202),
        ),
        (
            "sibling, bounded",
            BOUNDED,
            Q_SIBLING,
            sibling,
            conform,
            (317, 328),
        ),
        (
            "three-cycle, generic",
            "",
            Q_CYCLE,
            cycle.clone(),
            conform,
            (205, 216),
        ),
        (
            "three-cycle, bounded",
            BOUNDED,
            Q_CYCLE,
            cycle,
            conform,
            (331, 342),
        ),
    ] {
        legs.run(label, || {
            let target = if world.is_empty() {
                "(Box t)"
            } else {
                "(Box :V t)"
            };
            let source = format!("{BOX}{world}{decl}(impl Q {target} {methods})\n");
            let (message, span) = refusal(&source);
            assert_eq!(message, format!("{prefix}{HELD}"), "{source}");
            assert_eq!((span.start, span.end), place, "{source}");
        });
    }
    legs.run("twin: no call of its own trait", || {
        let source = format!(
            "{BOX}{Q_SELF}(impl Q (Box t) (defn q1 [x] (match x [(Bx v) (if true v 3)])))\n"
        );
        let (message, _) = refusal(&source);
        assert!(message.contains("is held abstract"), "{message}");
    });
    legs.run("twin: two closed types", || {
        let source = format!(
            "{W1}\n{VIA}\n(impl P primitives/Int (defn w1 [x :primitives/Int y] (via x \"s\")))\n"
        );
        let (message, _) = refusal(&source);
        assert!(
            message.ends_with(
                "trait `test/P` on `primitives/Int` is fixed to primitives/Int, but this use \
                 fixes it to primitives/String (spec §7.8)"
            ),
            "{message}"
        );
    });
    legs.finish();
}

const BOTH: &str = "(defn both [:(P b) s :b a :(P c) u :c v] 5)";

// spec: spec/07-traits.md §7.8, §7.3.6; design/typecheck/traits.md §7.0.11,
// "Review of step 12, two corrections", R2 — ND1: two bounds of one call read the
// one open binding at two instances; each is read once, whichever is handed to
// the normalisation first, and the verdict and its text are the same every run.
#[test]
fn nd1_two_bounds_of_one_call_are_each_read_in_either_order() {
    let mut legs = Legs::default();
    let program = |second: &str| {
        format!(
            "{WORLD}{W1}\n{BOTH}\n(impl P (Box t) (defn w1 [x y] (both x \"s\" (Bx 3) {second})))\n"
        )
    };
    let conflict = program("4");
    let valid = program("\"t\"");
    // The text both orders and every run give (traits §7.0.11, R2).
    let text = "impl of trait `P` for `test/Box`: method `w1` does not conform: trait `test/P` \
                on `(test/Box primitives/Int)` is fixed to primitives/String, but this use \
                fixes it to primitives/Int (spec §7.8)";
    for reversed in [false, true] {
        legs.run(format!("handed over reversed: {reversed}"), || {
            crate::traits::reverse_bound_order(reversed);
            let conflict = check(&conflict);
            let valid = check(&valid);
            crate::traits::reverse_bound_order(false);
            let Err(message) = conflict else {
                panic!("the conflict is accepted");
            };
            assert_eq!(message, text);
            if let Err(message) = valid {
                panic!("the valid twin is refused: {message}");
            }
        });
    }
    legs.run("repeated", || {
        for _ in 0..20 {
            let Err(message) = check(&conflict) else {
                panic!("the conflict is accepted");
            };
            assert_eq!(message, text);
            check(&valid).unwrap_or_else(|message| panic!("the valid twin: {message}"));
        }
    });
    legs.run("the valid twin, used", || {
        let source = format!("{valid}(defn u [] (primitives/add-i64 0 (w1 (Bx true) \"s\")))\n");
        check(&source).unwrap_or_else(|message| panic!("refused: {message}"));
    });
    legs.run("two calls", || {
        let source = format!(
            "{WORLD}{W1}\n{VIA}\n(impl P (Box t) (defn w1 [x y] (let [k (via x \"s\")] (via (Bx 3) 4))))\n"
        );
        assert!(check(&source).is_err(), "accepted");
    });
    legs.finish();
}
