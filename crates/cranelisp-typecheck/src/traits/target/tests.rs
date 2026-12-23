//! Rows BS1–BS12 of `design/typecheck/traits.md` §3.11: a bound is satisfied
//! only where the implementation applies.

use crate::checker::TestFixture;
use crate::program::dispatch_test_support::*;
use crate::program::test_support::{seed_glob_import, seed_specific_import, tc_with_prims};
use cranelisp_types::{Decl, ModuleFullPath, SymbolTable, Type};

pub(super) mod cost;
mod parameter;
mod waiting;

const TYPES: &str = "(deftype (Box a) (Bx [:a v]))\n(deftype (P a b) (Pr [:a l :b r]))\n";
const V: &str =
    "(deftrait V (vv [self] primitives/Int))\n(impl V primitives/Int (defn vv [x] 1))\n";
const E: &str = "(deftrait E (ee [self] primitives/Int))\n";
/// `E` whose variable its implementation fixes.
const ER: &str = "(deftrait (E [r]) (ee [self] r))\n";
const G: &str = "(defn g [:E x] 5)\n";

/// Where an implementation stands beside the forms that judge a bound by it.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Place {
    Before,
    After,
    EarlierCluster,
    OtherModule,
}
use Place::*;
const PLACES: [Place; 4] = [Before, After, EarlierCluster, OtherModule];

fn module(path: &str) -> ModuleFullPath {
    ModuleFullPath::from(path)
}

/// A world with each `(module, source)` checked, each importing what the
/// earlier ones declare, and `test` current.
fn world(units: &[(&str, &str)]) -> TestFixture {
    let mut tc = tc_with_prims();
    let mut earlier: Vec<&str> = Vec::new();
    for (name, source) in units {
        tc.set_current_module(module(name));
        for import in &earlier {
            seed_glob_import(&mut tc, &module(import));
        }
        turn_in(&mut tc, name, source).unwrap_or_else(|message| panic!("{name}: {message}"));
        earlier.push(name);
    }
    tc.set_current_module(module("test"));
    tc
}

/// One program in two parts: what declares and implements, and what uses.
struct Program {
    declared: String,
    implemented: String,
    used: String,
}

impl Program {
    fn new(declared: &str, implemented: &str, used: impl Into<String>) -> Self {
        Program {
            declared: format!("{TYPES}{declared}"),
            implemented: implemented.to_string(),
            used: used.into(),
        }
    }

    /// Check it with the implementations at `place`. A refusal is its text,
    /// `main/` being the module of the declarations, and the source it is
    /// located at.
    fn check(&self, place: Place) -> Result<SymbolTable, (String, String)> {
        let Program {
            declared,
            implemented,
            used,
        } = self;
        let (tc, last, home) = match place {
            Before => (
                world(&[]),
                format!("{declared}{implemented}{used}"),
                "test/",
            ),
            After => (
                world(&[]),
                format!("{declared}{used}{implemented}"),
                "test/",
            ),
            EarlierCluster => {
                let earlier = format!("{declared}{implemented}");
                (world(&[("test", &earlier)]), used.clone(), "test/")
            }
            OtherModule => {
                let mut tc = world(&[("lib", &format!("{declared}{implemented}"))]);
                seed_glob_import(&mut tc, &module("lib"));
                (tc, used.clone(), "lib/")
            }
        };
        staged_turn_in(&tc, "test", &last).map_err(|(message, span)| {
            let at = last
                .get(span.start as usize..span.end as usize)
                .unwrap_or("out of the source");
            (message.replace(home, "main/"), at.to_string())
        })
    }

    fn accepted(&self, place: Place) -> SymbolTable {
        self.check(place)
            .unwrap_or_else(|(message, at)| panic!("refused at {at}: {message}\n{}", self.used))
    }

    fn refused(&self, place: Place, text: &str, at: &str) {
        match self.check(place) {
            Ok(_) => panic!("accepted:\n{}", self.used),
            Err(refusal) => assert_eq!(refusal, (text.to_string(), at.to_string())),
        }
    }
}

fn covers(target: &str, ty: &str) -> String {
    format!("no impl of trait `main/E` for type `{ty}`: it is implemented for `{target}`")
}

fn requires(inner: &str, ty: &str, outer: &str, target: &str) -> String {
    format!(
        "no impl of trait `main/{inner}` for type `{ty}`, which the implementation of \
         `main/{outer}` for `{target}` requires"
    )
}

const BOX_INT: &str = "(main/Box primitives/Int)";
const BOX_BOOL: &str = "(main/Box primitives/Bool)";
const BOX_A: &str = "(main/Box a)";

/// An implementation with the receiver it refuses, the one it covers, and the
/// text of the refusal.
struct Case {
    label: &'static str,
    declared: String,
    implemented: &'static str,
    refused: &'static str,
    fits: &'static str,
    text: String,
}

fn cases() -> Vec<Case> {
    let case = |label, declared: &[&str], implemented, refused, fits, text| Case {
        label,
        declared: declared.concat(),
        implemented,
        refused,
        fits,
        text,
    };
    vec![
        case(
            "an argument",
            &[E],
            "(impl E (Box primitives/Int) (defn ee [x] 8))\n",
            "(Bx true)",
            "(Bx 3)",
            covers(BOX_INT, BOX_BOOL),
        ),
        case(
            "the target's bound",
            &[V, E],
            "(impl E (Box :V a) (defn ee [x] 8))\n",
            "(Bx true)",
            "(Bx 3)",
            requires("V", "primitives/Bool", "E", BOX_A),
        ),
        case(
            "a repeated variable",
            &[E],
            "(impl E (P a a) (defn ee [x] 8))\n",
            "(Pr 1 true)",
            "(Pr 1 2)",
            covers("(main/P a a)", "(main/P primitives/Int primitives/Bool)"),
        ),
        case(
            "an argument, beside a binding",
            &[ER],
            "(impl E (Box primitives/Int) (defn ee [x] 8))\n",
            "(Bx true)",
            "(Bx 3)",
            covers(BOX_INT, BOX_BOOL),
        ),
    ]
}

// spec: spec/07-traits.md §7.3.6, §7.8; spec/03-types.md §3.9.2 — BS1: a bound
// holds at a type only where the implementation's whole target covers it,
// wherever the implementation stands; the refusal names both types at the use.
#[test]
fn bs1_a_bound_is_refused_where_the_target_does_not_apply() {
    let mut legs = Legs::default();
    for case in cases() {
        let forms = if case.declared.contains("(E [r])") {
            "(defn g [:(E primitives/Int) x] 5)\n"
        } else {
            G
        };
        for place in PLACES {
            legs.run(format!("{}, {place:?}", case.label), || {
                let of = |receiver: &str| {
                    let used = format!("{forms}(defn u [] (g {receiver}))\n");
                    Program::new(&case.declared, case.implemented, used)
                };
                of(case.refused).refused(place, &case.text, &format!("(g {})", case.refused));
                of(case.fits).accepted(place);
            });
        }
    }
    legs.finish();
}

// spec: spec/03-types.md §3.3.2, §3.3.3; spec/07-traits.md §7.8 — BS2: every
// site that judges a bound judges the whole target.
#[test]
fn bs2_every_site_judges_the_whole_target() {
    // (site, the forms that use `{r}` of type `{t}`, the refusal's ending, its
    // place)
    const SITES: [(&str, &str, &str, &str); 8] = [
        (
            "a definition",
            "(defn g [:E x] 5)\n(defn u [] (g {r}))\n",
            "",
            "(g {r})",
        ),
        (
            "a clause",
            "(defn g ([:E x] 5) ([:E x y] 6))\n(defn u [] (g {r}))\n",
            "",
            "(g {r})",
        ),
        (
            "a `fn`",
            "(defn u [] ((fn [:E x] 5) {r}))\n",
            " (declared bound of parameter `x` of a `fn`)",
            "(fn [:E x] 5)",
        ),
        ("a value", "(defn u [] (let [k :E {r}] 5))\n", "", ":E {r}"),
        (
            "a written method's parameter",
            "(deftrait W (ww [self] primitives/Int))\n(impl W {t} (defn ww [:E x] 5))\n",
            " (the bound on parameter `x`)",
            "(defn ww [:E x] 5)",
        ),
        (
            "a generic caller",
            "(defn g [:E x] 5)\n(defn c [y] (g y))\n(defn u [] (c {r}))\n",
            "",
            "(c {r})",
        ),
        (
            "an instance's own body",
            "(defn g [:E x] 5)\n(defn c [y] (g (Bx y)))\n(defn u [] (c {e}))\n",
            "",
            "(g (Bx y))",
        ),
        (
            "an inherited default",
            "(defn g [:E x] 5)\n(deftrait W (ww [self] (g self)))\n(impl W {t})\n",
            "",
            "(g self)",
        ),
    ];
    let mut legs = Legs::default();
    for case in cases().into_iter().take(2) {
        for (site, forms, ending, at) in SITES {
            for place in PLACES {
                legs.run(format!("{}, {site}, {place:?}", case.label), || {
                    let fill = |text: &str, element: &str, ty: &str| {
                        text.replace("{r}", &format!("(Bx {element})"))
                            .replace("{e}", element)
                            .replace("{t}", &format!("(Box primitives/{ty})"))
                    };
                    let of = |element, ty| {
                        Program::new(&case.declared, case.implemented, fill(forms, element, ty))
                    };
                    let (message, span) = of("true", "Bool")
                        .check(place)
                        .map(|_| ())
                        .expect_err("a refusal");
                    let nonconformance = "impl of trait `W` for `main/Box`: method `ww` does not \
                                          conform: ";
                    let message = message.strip_prefix(nonconformance).unwrap_or(&message);
                    assert_eq!(message, format!("{}{ending}", case.text));
                    assert_eq!(span, fill(at, "true", "Bool"));
                    of("3", "Int").accepted(place);
                });
            }
        }
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.3.6, §7.8 — BS3: the target's own bounds hold at
// what its variables become, at every depth; those a body adds count too.
#[test]
fn bs3_the_targets_bounds_hold_at_every_depth() {
    let nested = "(impl E primitives/Int (defn ee [x] 1))\n(impl E (Box :E a) (defn ee [x] 8))\n";
    let f = "(deftrait F (ff [self] primitives/Int))\n";
    let through = format!("{nested}(impl F (Box :E a) (defn ff [x] 8))\n");
    let u = "(deftrait U (uu [self] primitives/Int))\n(impl U primitives/Int (defn uu [x] 1))\n";
    let bool_v = "(impl V primitives/Bool (defn vv [x] 2))\n";
    let bool_u = "(impl U primitives/Bool (defn uu [x] 2))\n";
    let two = "(impl E (Box :V a) (defn ee [x] (match x [(Bx v) (uu v)])))\n";
    let two_methods = "(deftrait E (ee [self] primitives/Int) (e2 [self] primitives/Int))\n";
    let one_body = "(impl E (Box a) (defn ee [x] 8) (defn e2 [x] (match x [(Bx v) (vv v)])))\n";
    let k = "(deftrait (K [r]) (kk [self] r))\n(impl K primitives/Int (defn kk [x] x))\n\
             (impl K primitives/Bool (defn kk [x] x))\n";
    let bound_k = "(impl E (Box :(K primitives/Int) a) (defn ee [x] 8))\n";
    let no_v = requires("V", "primitives/Bool", "E", BOX_A);
    let no_u = requires("U", "primitives/Bool", "E", BOX_A);
    let no_e = requires("E", "primitives/Bool", "E", BOX_A);
    let other_k = "the impl of trait main/K for primitives/Bool does not fix its variable to \
                   primitives/Int (spec §7.8), which the implementation of `main/E` for \
                   `(main/Box a)` requires"
        .to_string();
    let g = |use_: &str| format!("{G}(defn u [] {use_})\n");
    let only = |use_: &str| format!("(defn u [] {use_})\n");
    let mut legs = Legs::default();
    for (label, declared, implemented, refused, fits, text) in [
        (
            "two levels",
            E.into(),
            nested,
            g("(g (Bx (Bx true)))"),
            g("(g (Bx (Bx 3)))"),
            &no_e,
        ),
        (
            "a direct call",
            E.into(),
            nested,
            only("(ee (Bx (Bx true)))"),
            only("(ee (Bx (Bx 3)))"),
            &no_e,
        ),
        (
            "a direct call through another trait",
            format!("{E}{f}"),
            through.as_str(),
            only("(ff (Bx (Bx true)))"),
            only("(ff (Bx (Bx 3)))"),
            &no_e,
        ),
        (
            "two bounds, the written one fails",
            format!("{V}{u}{bool_u}{E}"),
            two,
            g("(g (Bx true))"),
            g("(g (Bx 3))"),
            &no_v,
        ),
        (
            "two bounds, the body's fails",
            format!("{V}{u}{bool_v}{E}"),
            two,
            g("(g (Bx true))"),
            g("(g (Bx 3))"),
            &no_u,
        ),
        (
            "one body's bound, at another method",
            format!("{V}{two_methods}"),
            one_body,
            g("(g (Bx true))"),
            g("(g (Bx 3))"),
            &no_v,
        ),
        (
            "a bound with a binding",
            format!("{k}{E}"),
            bound_k,
            g("(g (Bx true))"),
            g("(g (Bx 3))"),
            &other_k,
        ),
    ] {
        for place in PLACES {
            legs.run(format!("{label}, {place:?}"), || {
                let at = &refused[refused.rfind("(defn u [] ").expect("the use") + 11..];
                Program::new(&declared, implemented, refused.as_str()).refused(
                    place,
                    text,
                    at.trim_end().strip_suffix(')').expect("a definition"),
                );
                Program::new(&declared, implemented, fits.as_str()).accepted(place);
            });
        }
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.3.6, §7.8 — BS4: a target that does not cover the
// type is reported before its binding; a binding that differs keeps its text;
// and one verdict is given wherever the implementation stands.
#[test]
fn bs4_the_target_is_judged_before_the_binding() {
    const SITES: [(&str, &str); 4] = [
        (
            "a definition",
            "(defn g [:(E {b}) x] 5)\n(defn u [] (g {r}))\n",
        ),
        ("a value", "(defn u [] (let [k :(E {b}) {r}] 5))\n"),
        (
            "a value decided later",
            "(defn u [] (let [f (fn [z] (let [k :(E {b}) z] 5))] (f {r})))\n",
        ),
        (
            "a written parameter",
            "(deftrait W (ww [self] primitives/Int))\n(impl W {t} (defn ww [:(E {b}) x] 5))\n",
        ),
    ];
    let mut legs = Legs::default();
    for (world, implemented, fits) in [
        (
            "an argument",
            "(impl E (Box primitives/Int) (defn ee [x] 8))\n",
            ["(Bx 3)", "(Box primitives/Int)"],
        ),
        (
            "a variable",
            "(impl E (Box a) (defn ee [x] 8))\n",
            ["(Bx 3)", "(Box primitives/Int)"],
        ),
        (
            "a scalar",
            "(impl E primitives/Int (defn ee [x] 8))\n",
            ["3", "primitives/Int"],
        ),
    ] {
        for (site, forms) in SITES {
            for place in PLACES {
                legs.run(format!("{world}, {site}, {place:?}"), || {
                    let of = |binding: &str, [receiver, ty]: [&str; 2]| {
                        let used = forms
                            .replace("{b}", binding)
                            .replace("{r}", receiver)
                            .replace("{t}", ty);
                        Program::new(ER, implemented, used)
                    };
                    of("primitives/Int", fits).accepted(place);
                    let (message, _) = of("primitives/String", fits)
                        .check(place)
                        .map(|_| ())
                        .expect_err("another binding");
                    let binding_texts = [
                        "fixes it to primitives/String (spec §7.8)",
                        "binds it to primitives/Int here (spec §7.8)",
                        "does not fix its variable to primitives/String (spec §7.8)",
                    ];
                    assert!(
                        binding_texts.iter().any(|text| message.ends_with(text)),
                        "{message}"
                    );
                    if world == "an argument" {
                        for binding in ["primitives/Int", "primitives/String"] {
                            let (message, _) = of(binding, ["(Bx true)", "(Box primitives/Bool)"])
                                .check(place)
                                .map(|_| ())
                                .expect_err("another argument");
                            assert!(message.contains(&covers(BOX_INT, BOX_BOOL)), "{message}");
                        }
                    }
                });
            }
        }
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.8; spec/03-types.md §3.11 — BS5: a type that fits
// only if one of its variables is decided is neither refused nor accepted: each
// instance judges it.
#[test]
fn bs5_an_undetermined_type_is_judged_by_the_instance() {
    let exact = "(impl E (Box primitives/Int) (defn ee [x] 8))\n";
    let repeated = "(impl E (P a a) (defn ee [x] 8))\n";
    let mut legs = Legs::default();
    for (label, implemented, forms, fits, refused, text) in [
        (
            "an argument",
            exact,
            "(defn k [y] (g (Bx y)))\n",
            "(k 3)",
            "(k true)",
            covers(BOX_INT, BOX_BOOL),
        ),
        (
            "a repeated variable",
            repeated,
            "(defn k [y z] (g (Pr y z)))\n",
            "(k 1 2)",
            "(k 1 true)",
            covers("(main/P a a)", "(main/P primitives/Int primitives/Bool)"),
        ),
        (
            "one variable twice",
            repeated,
            "(defn k [y] (g (Pr y y)))\n",
            "(k true)",
            "",
            String::new(),
        ),
    ] {
        for place in PLACES {
            legs.run(format!("{label}, {place:?}"), || {
                let of = |use_: &str| Program::new(E, implemented, format!("{G}{forms}{use_}"));
                of("").accepted(place);
                of(&format!("(defn u [] {fits})\n")).accepted(place);
                if !refused.is_empty() {
                    let at = forms.trim_end().strip_suffix(')').expect("a definition");
                    let at = &at[at.find("(g").expect("the judged call")..];
                    of(&format!("(defn u [] {refused})\n")).refused(place, &text, at);
                }
            });
        }
    }
    // The target's variable in the type it is compared with is another one.
    legs.run("the target's own variable", || {
        let own = "(impl E (P a b) (defn ee [x] (match x [(Pr l r) \
                   (let [k :E (Pr (Bx l) r)] 5)])))\n";
        Program::new(E, own, "").accepted(Before);
    });
    legs.finish();
}

// spec: spec/03-types.md §3.3.3 — BS6: a value's bound is judged once its type
// is decided, however late, and changes no type; one never decided keeps the
// verdict it had.
#[test]
fn bs6_a_values_bound_is_judged_when_its_type_is_decided() {
    let family = "(defn ov ([:primitives/Int n] \"s\") ([:primitives/Bool b] 3))\n";
    let missing = "type String does not implement trait V — a value-position constraint is a \
                   satisfaction check (spec §3.3.3)";
    let mut legs = Legs::default();
    for (label, forms, fits, refused, at) in [
        (
            "later in the body",
            "(defn u [] (let [f (fn [z] (let [k :V z] 5))] (f {})))\n",
            "3",
            "\"s\"",
            ":V z",
        ),
        (
            "in the drain",
            "(defn u [] (let [k :V (ov {})] 5))\n",
            "true",
            "3",
            ":V (ov 3)",
        ),
        (
            "in an instance",
            "(defn k [z] (let [k :V z] 5))\n(defn u [] (k {}))\n",
            "3",
            "\"s\"",
            ":V z",
        ),
        (
            "later in an instance",
            "(defn k [z] (let [f (fn [w] (let [k :V w] 5))] (f z)))\n(defn u [] (k {}))\n",
            "3",
            "\"s\"",
            ":V w",
        ),
        (
            "in a multi-signature clause",
            "(defn m ([z] (let [k :V z] 5)) ([z y] (m z)))\n(defn u [] (m {} 1))\n",
            "3",
            "\"s\"",
            "",
        ),
    ] {
        for place in PLACES {
            legs.run(format!("{label}, {place:?}"), || {
                let v = V
                    .split_once('\n')
                    .expect("the trait, then its implementation");
                let of = |argument: &str| {
                    let used = format!("{family}{}", forms.replace("{}", argument));
                    Program::new(&format!("{}\n", v.0), v.1, used)
                };
                of(fits).accepted(place);
                let (message, span) = of(refused).check(place).map(|_| ()).expect_err("no impl");
                assert_eq!(message, missing);
                assert!(at.is_empty() || span == at, "at {span}");
            });
        }
    }
    for place in PLACES {
        legs.run(format!("an argument later in the body, {place:?}"), || {
            let of = |argument: &str| {
                let used = "(defn u [] (let [f (fn [z] (let [k :E (Bx z)] 5))] (f {})))\n";
                let exact = "(impl E (Box primitives/Int) (defn ee [x] 8))\n";
                Program::new(E, exact, used.replace("{}", argument))
            };
            of("3").accepted(place);
            of("true").refused(place, &covers(BOX_INT, BOX_BOOL), ":E (Bx z)");
        });
    }
    // Never decided: the ambiguity verdict, as before.
    legs.run("never decided", || {
        let program = Program::new(V, "", "(defn u [] (let [f (fn [z] (let [k :V z] 5))] 5))\n");
        let verdict = program.check(Before).map(|_| ());
        assert!(
            verdict
                .as_ref()
                .is_err_and(|(message, _)| message.contains("ambiguous")),
            "{verdict:?}"
        );
    });
    legs.finish();
}

/// The candidate that the contested use in `name` chose: `which` gives each
/// one's result another type.
fn chosen(table: &SymbolTable, name: &str) -> &'static str {
    let Some(Decl::Callable(callable)) = table.get(name).map(|binding| &binding.declaration) else {
        panic!("`{name}` is a definition");
    };
    match &callable.arm.scheme.ty {
        Type::Fn(_, result) if **result == Type::Int => "first",
        Type::Fn(_, result) if **result == Type::String => "second",
        other => panic!("{other:?}"),
    }
}

/// A world where what `m1` and `m2` both define is contested, over what `lib`
/// declares.
fn contested_world(lib: &str, m1: &str, m2: &str) -> TestFixture {
    let mut tc = world(&[("lib", lib)]);
    let names = |source: &str| -> Vec<String> {
        let names = source.split("(defn ").skip(1);
        names
            .map(|form| form.split(' ').next().expect("a name").to_string())
            .collect()
    };
    for (writer, source) in [("m1", m1), ("m2", m2)] {
        tc.set_current_module(module(writer));
        seed_glob_import(&mut tc, &module("lib"));
        turn_in(&mut tc, writer, source).unwrap_or_else(|message| panic!("{writer}: {message}"));
    }
    tc.set_current_module(module("test"));
    seed_glob_import(&mut tc, &module("lib"));
    for (writer, source) in [("m1", m1), ("m2", m2)] {
        let names = names(source);
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        seed_specific_import(&mut tc, &module(writer), &names);
    }
    tc
}

/// Check `forms` in [`contested_world`].
fn check_contested(
    lib: &str,
    m1: &str,
    m2: &str,
    forms: &str,
) -> Result<SymbolTable, (String, cranelisp_types::Span)> {
    staged_turn_in(&contested_world(lib, m1, m2), "test", forms)
}

/// What [`check_contested`] decides of each of `uses`: the candidate chosen,
/// or the kind of refusal.
fn decided(
    checked: &Result<SymbolTable, (String, cranelisp_types::Span)>,
    uses: &[&str],
) -> Vec<&'static str> {
    match checked {
        Ok(table) => uses.iter().map(|name| chosen(table, name)).collect(),
        Err((message, _)) if message.contains("ambiguous bare name '") => vec!["ambiguous"],
        Err((message, _)) if message.contains("no matching declaration for '") => vec!["none"],
        Err((message, _)) => panic!("{message}"),
    }
}

fn contested(lib: &str, m1: &str, m2: &str, forms: &str) -> &'static str {
    decided(&check_contested(lib, m1, m2, forms), &["u"])[0]
}

const WHICH: &str = "(defn which ([:primitives/Int n] 1) ([:primitives/String s] \"s\"))\n";

// spec: spec/08-modules.md §8.6.4; spec/07-traits.md §7.8 — BS7, WE1: a candidate
// whose bound fails is no candidate, by its target, the target's bound or its
// binding; the choice is the same wherever the implementation stands.
#[test]
fn bs7_a_candidate_whose_bound_fails_is_no_candidate() {
    let f = "(deftrait F (ff [self] primitives/Int))\n";
    let fr = "(deftrait (F [r]) (ff [self] r))\n";
    let exact = "(impl E (Box primitives/Int) (defn ee [x] 8))\n\
                 (impl F (Box primitives/Bool) (defn ff [x] 8))\n";
    let bounded = "(impl E (Box :V a) (defn ee [x] 8))\n";
    let added = "(impl E (Box a) (defn ee [x] (match x [(Bx v) (vv v)])))\n";
    let fixed =
        "(impl E primitives/Int (defn ee [x] 8))\n(impl F primitives/Int (defn ff [x] 8))\n";
    let second = "(defn pk [x] \"two\")\n";
    let pk = |bound: &str, result: &str| format!("(defn pk [{bound} x] {result})\n");
    let [int, string] = ["primitives/Int", "primitives/String"];
    let mut legs = Legs::default();
    for (label, traits, implemented, m1, m2, uses) in [
        (
            "one bounded",
            format!("{E}{f}"),
            exact,
            pk(":E", "1"),
            second.to_string(),
            vec![("(Bx 3)", "ambiguous"), ("(Bx true)", "second")],
        ),
        (
            "both bounded",
            format!("{E}{f}"),
            exact,
            pk(":E", "1"),
            pk(":F", "\"two\""),
            vec![
                ("(Bx 3)", "first"),
                ("(Bx true)", "second"),
                ("(Bx \"s\")", "none"),
            ],
        ),
        (
            "the target's bound",
            E.to_string(),
            bounded,
            pk(":E", "1"),
            second.to_string(),
            vec![("(Bx 3)", "ambiguous"), ("(Bx true)", "second")],
        ),
        (
            "a bound a body adds",
            E.to_string(),
            added,
            pk(":E", "1"),
            second.to_string(),
            vec![("(Bx 3)", "ambiguous"), ("(Bx true)", "second")],
        ),
        (
            "a binding, both hold",
            format!("{ER}{fr}"),
            fixed,
            pk(&format!(":(E {int})"), "1"),
            pk(&format!(":(F {int})"), "\"two\""),
            vec![("3", "ambiguous")],
        ),
        (
            "a binding, the first fails",
            format!("{ER}{fr}"),
            fixed,
            pk(&format!(":(E {string})"), "1"),
            pk(&format!(":(F {int})"), "\"two\""),
            vec![("3", "second")],
        ),
        (
            "a binding, the second fails",
            format!("{ER}{fr}"),
            fixed,
            pk(&format!(":(E {int})"), "1"),
            pk(&format!(":(F {string})"), "\"two\""),
            vec![("3", "first")],
        ),
        (
            "a binding, both fail",
            format!("{ER}{fr}"),
            fixed,
            pk(&format!(":(E {string})"), "1"),
            pk(&format!(":(F {string})"), "\"two\""),
            vec![("3", "none")],
        ),
        (
            "a binding of the candidate's own",
            ER.to_string(),
            "(impl E primitives/Int (defn ee [x] 8))\n",
            "(defn pk [:(E r) x :r y] 1)\n".to_string(),
            "(defn pk [x y] \"two\")\n".to_string(),
            vec![("3 4", "ambiguous"), ("3 \"s\"", "second")],
        ),
        (
            "a binding still a variable",
            ER.to_string(),
            "(impl E primitives/Int (defn ee [x] 8))\n",
            pk(":(E r)", "1"),
            second.to_string(),
            vec![("3", "ambiguous")],
        ),
    ] {
        let lib = format!("{TYPES}{V}{traits}");
        for (argument, expected) in uses {
            let main = format!("{WHICH}(defn u [] (which (pk {argument})))\n");
            for (place, got) in [
                (
                    "in another module",
                    contested(&format!("{lib}{implemented}"), &m1, &m2, &main),
                ),
                (
                    "above the use",
                    contested(&lib, &m1, &m2, &format!("{implemented}{main}")),
                ),
                (
                    "below the use",
                    contested(&lib, &m1, &m2, &format!("{main}{implemented}")),
                ),
            ] {
                legs.run(format!("{label}, {argument}, {place}"), || {
                    assert_eq!(got, expected);
                });
            }
        }
    }
    // Undetermined where the body settles: both stay.
    legs.run("an undetermined receiver", || {
        let lib = format!("{TYPES}{V}{E}{f}{exact}");
        let main = format!("{WHICH}(defn u [y] (which (pk (Bx y))))\n");
        assert_eq!(contested(&lib, &pk(":E", "1"), second, &main), "ambiguous");
    });
    legs.finish();
}

// spec: spec/07-traits.md §7.8 — BS8: where the constructor is the whole
// target, nothing but the implementation is asked; and an implementation whose
// target cannot be read satisfies nothing.
#[test]
fn bs8_controls_and_the_unreadable_target() {
    let mut legs = Legs::default();
    for (label, declared, implemented, receiver) in [
        (
            "a target of variables",
            E.to_string(),
            "(impl E (Box a) (defn ee [x] 8))\n",
            "(Bx true)",
        ),
        (
            "a scalar",
            E.to_string(),
            "(impl E primitives/Bool (defn ee [x] 8))\n",
            "true",
        ),
        (
            "a type without parameters",
            format!("{E}(deftype T Tt)\n"),
            "(impl E T (defn ee [x] 8))\n",
            "Tt",
        ),
        (
            "a higher-kinded trait",
            "(deftrait (E f) (ee [:(f a) x] primitives/Int))\n".to_string(),
            "(impl (E f) (E Box) (defn ee [x] 8))\n",
            "(Bx true)",
        ),
    ] {
        for place in PLACES {
            legs.run(format!("{label}, {place:?}"), || {
                let g = if label == "a higher-kinded trait" {
                    "(defn g [x] (ee x))\n"
                } else {
                    G
                };
                let used = format!("{g}(defn u [] (g {receiver}))\n");
                Program::new(&declared, implemented, used).accepted(place);
            });
        }
    }
    legs.run("the writer's table emptied", || {
        let mut tc = world(&[("lib", &format!("{TYPES}{E}"))]);
        tc.set_current_module(module("writer"));
        seed_glob_import(&mut tc, &module("lib"));
        turn_in(&mut tc, "writer", "(impl E (Box a) (defn ee [x] 8))\n").expect("implemented");
        tc.set_current_module(module("test"));
        seed_glob_import(&mut tc, &module("lib"));
        let used = format!("{G}(defn u [] (g (Bx 3)))\n");
        assert!(staged_turn_in(&tc, "test", &used).is_ok(), "the control");
        tc.modules.insert(
            module("writer"),
            SymbolTable::new_with_params(module("writer")),
        );
        let (message, _) = staged_turn_in(&tc, "test", &used)
            .map(|_| ())
            .expect_err("no target can be read");
        assert_eq!(
            message,
            "no impl of trait lib/E for type (lib/Box primitives/Int)"
        );
    });
    legs.finish();
}

// spec: spec/07-traits.md §7.8; spec/03-types.md §3.3.3 — BS9: the target of
// an implementation of the cluster is read at each moment of the cluster: in a
// body checked before its own, in the drain, and once its record is published.
#[test]
fn bs9_the_target_is_read_at_every_moment_of_the_cluster() {
    let family = "(defn ov ([:primitives/Int n] (Bx true)) ([:primitives/Bool b] (Bx 3)))\n";
    let mut legs = Legs::default();
    for (world, implemented, text) in [
        (
            "the target",
            "(impl E (Box primitives/Int) (defn ee [x] 8))\n",
            covers(BOX_INT, BOX_BOOL),
        ),
        (
            "a bound a body adds",
            "(impl E (Box a) (defn ee [x] (match x [(Bx v) (vv v)])))\n",
            requires("V", "primitives/Bool", "E", BOX_A),
        ),
    ] {
        for (moment, forms, refused, fits) in [
            (
                "before its bodies",
                "(defn u [] (let [k :E {}] 5))\n",
                "(Bx true)",
                "(Bx 3)",
            ),
            (
                "before the publication",
                "(defn u [] (let [k :E (ov {})] 5))\n",
                "3",
                "true",
            ),
            (
                "at the declared bounds",
                "(defn u [] ((fn [:E x] 5) {}))\n",
                "(Bx true)",
                "(Bx 3)",
            ),
            (
                "at a mint",
                "(defn g [:E x] 5)\n(defn u [] (g {}))\n",
                "(Bx true)",
                "(Bx 3)",
            ),
        ] {
            for place in [Before, After] {
                legs.run(format!("{world}, {moment}, {place:?}"), || {
                    let of = |argument: &str| {
                        let used = format!("{family}{}", forms.replace("{}", argument));
                        Program::new(&format!("{V}{E}"), implemented, used)
                    };
                    let (message, _) = of(refused).check(place).map(|_| ()).expect_err("a refusal");
                    assert!(message.starts_with(&text), "{message}");
                    of(fits).accepted(place);
                });
            }
        }
    }
    legs.finish();
}
