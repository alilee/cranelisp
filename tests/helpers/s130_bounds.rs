use super::helpers::e2e::{CrOutput, Cranelisp};
use super::s130_evidence as e;

const TRAITS: &str = "(deftype (Box a) (Bx [:a v]))\n(deftrait (E [r]) (ee [self] r))\n(deftrait (F [r]) (ff [self] r))\n";
const WHICH: &str = "(defn which ([:primitives/Int n] n) ([:primitives/String s] 22))\n";

fn fixture(first: &str, second: &str, implementations: &str) -> Cranelisp {
    e::bare()
        .file("lib.cl", &format!("{TRAITS}{implementations}"))
        .file(
            "m1.cl",
            &format!("(import [lib [*]])\n(defn pk [:{first} x] 1)\n"),
        )
        .file(
            "m2.cl",
            &format!("(import [lib [*]])\n(defn pk [:{second} x] \"two\")\n"),
        )
}

fn capture(cr: Cranelisp, forms: &str, expression: &str, mode: &str, begin: bool) -> CrOutput {
    if mode == "repl" {
        let input = if begin {
            {
                let (imports, body) = forms.split_once('\n').unwrap();
                format!("{imports}\n(begin {body}{expression})\n/quit\n")
            }
        } else {
            format!("{forms}\n{expression}\n/quit\n")
        };
        cr.stdin(&input).output()
    } else {
        let cr = cr.user(&format!(
            "{forms}(defn main [] (primitives/pure {expression}))\n"
        ));
        if mode == "run" {
            cr.run("user.cl").output()
        } else {
            cr.link_then_run("user.cl").output()
        }
    }
}

fn check(ev: &mut e::Evidence, label: &str, o: &CrOutput, mode: &str, expected: &str) {
    let t = e::text(o);
    let ok = match expected {
        "ambiguous" => {
            t.to_lowercase().contains("ambiguous")
                && !t.contains("codegen")
                && o.status.code() == Some(if mode == "repl" { 0 } else { 1 })
        }
        "refused" => {
            (t.contains("no matching") || t.contains("no viable"))
                && !t.contains("codegen")
                && o.status.code() == Some(if mode == "repl" { 0 } else { 1 })
        }
        _ => {
            let n = expected.parse::<i32>().unwrap();
            e::clean(&t)
                && o.status.code() == Some(if mode == "repl" { 0 } else { n })
                && (mode != "repl" || e::value(&t, n))
        }
    };
    ev.leg(label, ok, o);
}

// spec: spec/03-types.md §3.3.3; spec/08-modules.md §8.6.5; spec/07-traits.md §7.3.6 — only applicable bounds select a contested name, including its binding.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::trait_satisfaction found=S130 owner=/dev
#[test]
fn s130_bs7_binding_selects_candidate_and_both_neighbours() {
    let mut ev = e::Evidence::default();
    let impls = "(impl E (Box primitives/Int) (defn ee [x] 8))\n(impl F (Box primitives/Int) (defn ff [x] 8))\n";
    for order in ["module", "above", "below"] {
        for (a, b, expected) in [
            ("Int", "String", "1"),
            ("String", "Int", "22"),
            ("Int", "Int", "ambiguous"),
            ("String", "String", "refused"),
        ] {
            for mode in ["run", "link", "repl"] {
                let use_form = "(defn u [] (which (pk (Bx 3))))\n";
                let forms = format!(
                    "(import [lib [*] m1 [pk] m2 [pk]])\n{WHICH}{}{}",
                    if order == "above" { impls } else { use_form },
                    if order == "below" {
                        impls
                    } else if order == "above" {
                        use_form
                    } else {
                        ""
                    }
                );
                let o = capture(
                    fixture(
                        &format!("(E primitives/{a})"),
                        &format!("(F primitives/{b})"),
                        if order == "module" { impls } else { "" },
                    ),
                    &forms,
                    "(u)",
                    mode,
                    order != "module",
                );
                check(
                    &mut ev,
                    &format!("BS7 binding {a}/{b} {order} {mode} expects {expected}"),
                    &o,
                    mode,
                    expected,
                );
            }
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.6.5; spec/07-traits.md §7.3.6 — the target's arguments select one candidate, neither, or leave both ambiguous.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::trait_satisfaction found=S130 owner=/dev
#[test]
fn s130_bs7_target_selects_candidate_and_both_neighbours() {
    let mut ev = e::Evidence::default();
    for (a, b, arg, expected) in [
        ("Int", "Bool", "3", "1"),
        ("Int", "Bool", "true", "22"),
        ("Int", "Bool", "\"s\"", "refused"),
        ("Int", "Int", "3", "ambiguous"),
    ] {
        for mode in ["run", "link", "repl"] {
            let impls = format!(
                "(impl E (Box primitives/{a}) (defn ee [x] 8))\n(impl F (Box primitives/{b}) (defn ff [x] 8))\n"
            );
            let o = capture(
                fixture("(E primitives/Int)", "(F primitives/Int)", &impls),
                &format!("(import [lib [*] m1 [pk] m2 [pk]])\n{WHICH}"),
                &format!("(which (pk (Bx {arg})))"),
                mode,
                false,
            );
            check(
                &mut ev,
                &format!("BS7 target {a}/{b} {arg} {mode} expects {expected}"),
                &o,
                mode,
                expected,
            );
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.6.5; spec/07-traits.md §7.3.6 — applicability bounds on the target select a candidate and preserve both neighbours.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::trait_satisfaction found=S130 owner=/dev
#[test]
fn s130_bs7_target_bound_selects_candidate_and_both_neighbours() {
    let mut ev = e::Evidence::default();
    for (second, arg, expected) in [
        ("Bool", "3", "1"),
        ("Bool", "true", "22"),
        ("Bool", "\"s\"", "refused"),
        ("Int", "3", "ambiguous"),
    ] {
        for mode in ["run", "link", "repl"] {
            let impls = format!(
                "(deftrait V (vv [self] primitives/Int))\n(deftrait W (ww [self] primitives/Int))\n(impl V primitives/Int (defn vv [x] 8))\n(impl W primitives/{second} (defn ww [x] 8))\n(impl E (Box :V a) (defn ee [x] 8))\n(impl F (Box :W a) (defn ff [x] 8))\n"
            );
            let o = capture(
                fixture("(E primitives/Int)", "(F primitives/Int)", &impls),
                &format!("(import [lib [*] m1 [pk] m2 [pk]])\n{WHICH}"),
                &format!("(which (pk (Bx {arg})))"),
                mode,
                false,
            );
            check(
                &mut ev,
                &format!("BS7 target bound V=Int W={second} {arg} {mode} expects {expected}"),
                &o,
                mode,
                expected,
            );
        }
    }
    ev.finish();
}

// spec: spec/08-modules.md §8.6.5; spec/07-traits.md §7.3.6 — a local implementation's binding decides the same contested name above and below its use.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/callees.rs found=S130 owner=/dev
#[test]
fn s130_we_impl_above_and_below_use_file_and_prompt_begin() {
    let mut ev = e::Evidence::default();
    for above in [true, false] {
        for mode in ["run", "link", "repl"] {
            let implementation = "(impl E primitives/Int (defn ee [x] 8))\n";
            let use_form = "(defn u [y] (which (pk 3)))\n";
            let forms = format!(
                "(import [lib [*] m1 [pk] m2 [pk]])\n{WHICH}{}{}",
                if above { implementation } else { use_form },
                if above { use_form } else { implementation }
            );
            let cr = e::bare()
                .file("lib.cl", TRAITS)
                .file(
                    "m1.cl",
                    "(import [lib [*]])\n(defn pk [:(E primitives/String) x] 1)\n",
                )
                .file("m2.cl", "(defn pk [x] \"two\")\n");
            let o = capture(cr, &forms, "(u 0)", mode, true);
            check(
                &mut ev,
                &format!("WE above={above} {mode} expects 22"),
                &o,
                mode,
                "22",
            );
        }
    }
    ev.finish();
}

fn bs10_capture(control: bool, uses_bound: bool, mode: &str) -> CrOutput {
    let implementation = if control {
        "(Box t)"
    } else {
        "(Box primitives/Int)"
    };
    let body = if uses_bound { "(ee x)" } else { "5" };
    let cr = e::bare().env("CRANELISP_MODULE_TRACE", "1")
        .file("lib.cl", &format!("(deftype (Box a) (Bx [:a v]))\n(deftrait E (ee [self] primitives/Int))\n(deftrait W (ww [self] primitives/Int))\n(impl E {implementation} (defn ee [x] 5))\n"))
        .user(&format!("(import [lib [*]])\n(impl W (Box t) (defn ww [:E x] {body}))\n(defn main [] (primitives/pure (ww (Bx true))))\n"));
    match mode {
        "run" => cr.run("user.cl").output(),
        "link" => cr.link_then_run("user.cl").output(),
        _ => cr.stdin("(ww (Bx true))\n/quit\n").output(),
    }
}

// spec: spec/03-types.md §3.3.4; spec/05-definitions.md §5.4.5 — BS10: a method parameter may claim only a bound guaranteed by the implementation's target.
// defect: class=silent-accept locus=crates/cranelisp-typecheck/src/infer.rs found=S130 owner=/dev
#[test]
fn s130_bs10_method_parameter_bound_is_refused_at_impl() {
    let mut ev = e::Evidence::default();
    for mode in ["run", "link", "repl"] {
        for (control, uses_bound) in [(true, false), (true, true), (false, true), (false, false)] {
            let mut o = bs10_capture(control, uses_bound, mode);
            for cached in [false, true] {
                if cached {
                    o = o
                        .run_again()
                        .file(
                            "seed.cl",
                            "(import [lib [Bx]])\n(defn main [] (primitives/pure 0))\n",
                        )
                        .run("seed.cl")
                        .output()
                        .assert_exit(0);
                    let cr = o.run_again().env("CRANELISP_MODULE_TRACE", "1");
                    o = match mode {
                        "run" => cr.run("user.cl").output(),
                        "link" => cr.link_then_run("user.cl").output(),
                        _ => cr.stdin("(ww (Bx true))\n/quit\n").output(),
                    };
                    ev.leg(
                        &format!(
                            "BS10 {mode} control={control} uses_bound={uses_bound} cached library"
                        ),
                        o.stderr.contains("cache hit (.meta valid) for lib"),
                        &o,
                    );
                }
                let t = e::text(&o);
                let ok = if control {
                    e::clean(&t)
                        && o.status.code() == Some(if mode == "repl" { 0 } else { 5 })
                        && (mode != "repl" || e::value(&o.stdout, 5))
                } else {
                    o.status.code() == Some(if mode == "repl" { 0 } else { 1 })
                        && if uses_bound {
                            t.contains("impl of trait `W` for `lib/Box`: method `ww` does not conform: type mismatch: the impl's target variable `t` is held abstract in its methods and cannot be fixed to primitives/Int — the impl claims its trait for every instance of its target (spec §3.3, §7.3.5)")
                        } else {
                            t.lines().any(|line| line.split_once("parameter `x`").is_some_and(|(_, rest)| rest == " is annotated with trait `lib/E`, which its type (lib/Box a) is not known to implement here"))
                        }
                        && !e::value(&o.stdout, 5)
                        && !t.contains("panicked")
                };
                ev.leg(
                    &format!(
                        "BS10 {mode} control={control} uses_bound={uses_bound} cached={cached}"
                    ),
                    ok,
                    &o,
                );
            }
        }
    }
    ev.finish();
}

fn bn3_project(shape: &str, depth: usize, wrong: bool) -> (Cranelisp, String) {
    let scalar = if wrong { "true" } else { "3" };
    let mut value = scalar.to_owned();
    for _ in 0..depth {
        value = if shape == "two-parameters" {
            format!("(Pair {value} 3)")
        } else {
            format!("(Bx {value})")
        };
    }
    let forms = if shape == "binding" {
        "(deftype (Box a) (Bx [:a v]))\n(deftrait F (ff [self] primitives/Int))\n(deftrait (K [r]) (kk [self] r))\n(impl F primitives/Int (defn ff [x] 5))\n(impl K primitives/Int (defn kk [x] 5))\n(impl F (Box :F a) (defn ff [x] (match x [(Bx v) (let [k (kk v)] 5)])))\n(impl K (Box :(K r) a) (defn kk [x] (match x [(Bx v) (ff v)])))\n(defn g [:(K primitives/Int) x] 5)\n".to_owned()
    } else if shape == "two-parameters" {
        "(deftype (P a b) (Pair [:a v :b w]))\n(deftrait E (ee [self] primitives/Int))\n(deftrait F (ff [self] primitives/Int))\n(impl E primitives/Int (defn ee [x] 5))\n(impl F primitives/Int (defn ff [x] 5))\n(impl E (P :E a :E b) (defn ee [x] (match x [(Pair v w) (let [k (ff v) j (ff w)] 5)])))\n(impl F (P :E a :E b) (defn ff [x] (match x [(Pair v w) (let [k (ff v) j (ff w)] 5)])))\n(defn g [:E x] 5)\n".to_owned()
    } else {
        "(deftype (Box a) (Bx [:a v]))\n(deftrait E (ee [self] primitives/Int))\n(deftrait F (ff [self] primitives/Int))\n(impl E primitives/Int (defn ee [x] 5))\n(impl F primitives/Int (defn ff [x] 5))\n(impl E (Box :E a) (defn ee [x] (match x [(Bx v) (let [k (ff v)] 5)])))\n(impl F (Box :E a) (defn ff [x] (match x [(Bx v) (let [k (ff v)] 5)])))\n(defn g [:E x] 5)\n".to_owned()
    };
    let mut cr = e::bare().file("lib.cl", &forms);
    let expression = match shape {
        "direct" => format!("(ee {value})"),
        "value" => format!("(let [h (fn [:E x] 5)] (h {value}))"),
        "contested" => {
            cr = cr.file("m1.cl", "(import [lib [*]])\n(defn choose [:E x] 5)\n")
                .file("m2.cl", "(deftrait Other (other [self] primitives/Int))\n(defn choose [:Other x] \"six\")\n");
            format!("(which (choose {value}))")
        }
        _ => format!("(g {value})"),
    };
    let imports = if shape == "contested" {
        "(import [lib [*] m1 [choose] m2 [choose]])\n(defn which ([:primitives/Int n] n) ([:primitives/String s] 22))\n"
    } else {
        "(import [lib [*]])\n"
    };
    (
        cr.user(&format!(
            "{imports}(defn main [] (primitives/pure {expression}))\n"
        )),
        expression,
    )
}

fn bn3_depth40(shape: &str) {
    let mut ev = e::Evidence::default();
    for depth in [4, 40] {
        for mode in ["run", "link", "repl"] {
            let (cr, expression) = bn3_project(shape, depth, false);
            let result = match mode {
                "run" => cr.run("user.cl").try_output(),
                "link" => cr.link_then_run("user.cl").try_output(),
                _ => cr.stdin(&format!("{expression}\n/quit\n")).try_output(),
            };
            let label = format!("BN3 {shape} depth={depth} {mode}");
            match result {
                Ok(o) => ev.leg(
                    &label,
                    e::clean(&e::text(&o))
                        && o.status.code() == Some(if mode == "repl" { 0 } else { 5 })
                        && (mode != "repl" || e::value(&o.stdout, 5)),
                    &o,
                ),
                Err(err) => ev.problem(&label, &err.to_string()),
            }
        }
    }
    ev.finish();
}

// spec: spec/03-types.md §3.3.4 — BN3: a declared bound accepts a deeply nested fitting value.
#[test]
fn s130_bn3_depth40_declared_bound() {
    bn3_depth40("declared");
}
// spec: spec/07-traits.md §7.4.1 — BN3: a direct method call accepts a deeply nested fitting value.
#[test]
fn s130_bn3_depth40_direct_call() {
    bn3_depth40("direct");
}
// spec: spec/03-types.md §3.3.4 — BN3: a value's bound accepts a deeply nested fitting value.
#[test]
fn s130_bn3_depth40_value_bound() {
    bn3_depth40("value");
}
// spec: spec/08-modules.md §8.6.5 — BN3: bounds select one contested name at depth 40.
#[test]
fn s130_bn3_depth40_contested_name() {
    bn3_depth40("contested");
}
// spec: spec/07-traits.md §7.3.6 — BN3: both parameters' bounds hold at depth 40.
#[test]
fn s130_bn3_depth40_two_parameters() {
    bn3_depth40("two-parameters");
}
// spec: spec/03-types.md §3.3.4 — BN3: a bound with a binding holds at depth 40.
#[test]
fn s130_bn3_depth40_binding() {
    bn3_depth40("binding");
}

// spec: spec/03-types.md §3.3.4 — BS12: an unfitting innermost value remains refused at depths 4, 16 and 40.
#[test]
fn s130_bn3_nested_true_is_refused_at_each_depth() {
    let mut ev = e::Evidence::default();
    for depth in [4, 16, 40] {
        for mode in ["run", "link", "repl"] {
            let (cr, expression) = bn3_project("declared", depth, true);
            let o = match mode {
                "run" => cr.run("user.cl").output(),
                "link" => cr.link("user.cl").output(),
                _ => cr.stdin(&format!("{expression}\n/quit\n")).output(),
            };
            let t = e::text(&o);
            ev.leg(&format!("BS12 true depth={depth} {mode}"),
                t.lines().any(|line| line.trim_end().ends_with("no impl of trait `lib/E` for type `primitives/Bool`, which the implementation of `lib/E` for `(lib/Box a)` requires"))
                && !t.contains("panicked") && !t.contains("codegen")
                && o.status.code() == Some(if mode == "repl" { 0 } else { 1 })
                && !e::value(&o.stdout, 5), &o);
        }
    }
    ev.finish();
}

// spec: spec/05-definitions.md §5.4.5; repl/spec/05-error-presentation.md — RS1: the same method refusal has the same message at the form and at settlement.
// defect: class=display-envelope-mirror locus=crates/cranelisp-typecheck/src/program/finalize.rs found=S130 owner=/dev
#[test]
fn s130_rs1_form_and_settlement_refusals_have_equal_text_after_place() {
    let declarations = "(deftype (Box a) (Bx [:a v]))\n(deftrait V (vv [self] primitives/Int))\n(impl V primitives/Int (defn vv [x] 8))\n(deftrait E (ee [self] primitives/Int))\n(deftrait W (ww [self] primitives/Int))\n";
    let provider = "(impl E (Box a) (defn ee [x] (match x [(Bx v) (vv v)])))\n";
    let consumer = "(impl W (Box primitives/Bool) (defn ww [:E x] 5))\n";
    let mut ev = e::Evidence::default();
    for mode in ["run", "link", "repl"] {
        let mut messages = Vec::new();
        for first in [true, false] {
            let forms = format!(
                "{declarations}{}{}",
                if first { provider } else { consumer },
                if first { consumer } else { provider }
            );
            let cr = e::bare().user(&forms);
            let o = match mode {
                "run" => cr.run("user.cl").output(),
                "link" => cr.link("user.cl").output(),
                _ => cr.stdin("/quit\n").output(),
            };
            eprintln!("RS1 {mode} provider_first={first}\n{}", e::text(&o));
            let text = e::text(&o);
            let diagnostic = text
                .lines()
                .find(|line| line.contains("no impl of trait `user/V` for type `primitives/Bool`"));
            ev.leg(
                &format!("RS1 {mode} first={first} same refusal control"),
                diagnostic.is_some() && o.status.code() == Some(if mode == "repl" { 0 } else { 1 }),
                &o,
            );
            if let Some(line) = diagnostic {
                let message = line
                    .split_once("type error: ")
                    .or_else(|| line.split_once(": "))
                    .expect("diagnostic after place")
                    .1;
                messages.push(message.to_owned());
            }
        }
        assert_eq!(messages.len(), 2, "RS1 {mode}: missing twin");
        if messages[0] != messages[1] {
            ev.problem(
                &format!("RS1 {mode}: form versus settlement"),
                &format!("form={}\nsettlement={}", messages[0], messages[1]),
            );
        }
    }
    ev.finish();
}
