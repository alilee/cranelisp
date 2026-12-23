// F-D2-11 regression: a method used as a value on a type with no Eq impl
// silently fell back to primitive equality. Direct calls are the control.
// The historical infer.rs::resolve_value_position_trait_methods seam was removed;
// current use-site method refinement lives in program/callees.rs.
// F-D2-12 fences concrete auto-curry uses of the same no-impl method.

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::{Cranelisp, PreludeVariant};

const WIDGET: &str = "(deftype Widget [:Int w])\n";

fn run(src: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .with_prelude(PreludeVariant::TestStandard)
        .run("user.cl")
        .user(src)
        .output()
}

fn link(src: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .with_prelude(PreludeVariant::TestStandard)
        .link("user.cl")
        .user(src)
        .output()
}

fn repl(stdin: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::TestStandard)
        .stdin(stdin)
        .output()
}

fn names_eq_no_impl(out: &helpers::e2e::CrOutput) -> bool {
    let c = format!("{}{}", out.stdout, out.stderr).to_lowercase();
    c.contains("no impl of trait") && c.contains("eq")
}

// spec: spec/07-traits.md §7.11.2 — a no-impl dispatch is a located error naming the owning trait.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/infer.rs::resolve_value_position_trait_methods found=S114 owner=/dev
#[test]
fn value_position_trait_method_no_impl_wrong_accepts_neg() {
    let src = format!(
        "{WIDGET}(defn f [] (let [eq =] (eq (Widget 1) (Widget 2))))\n\
         (defn main [] (primitives/pure (if (f) 7 8)))\n"
    );
    let out = run(&src);
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        names_eq_no_impl(&out),
        "`=` in VALUE position applied to two no-`Eq`-impl `Widget`s MUST be a \
         located error naming the owning trait `Eq` (§7.11.2(c)) (exit {:?}); got:\n{c}",
        out.status.code()
    );
}

// spec: spec/07-traits.md §7.11.2 — no-impl dispatch is a located error (REPL face).
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/infer.rs::resolve_value_position_trait_methods found=S114 owner=/dev
#[test]
fn value_position_trait_method_no_impl_wrong_accepts_repl_neg() {
    let out = repl(&format!(
        "{WIDGET}(let [eq =] (eq (Widget 1) (Widget 2)))\n"
    ));
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        names_eq_no_impl(&out),
        "at the REPL, `=` in value position on two no-`Eq`-impl `Widget`s MUST \
         report a located `Eq` no-impl error; got:\n{c}"
    );
}

// spec: spec/07-traits.md §7.11.2 — no-impl dispatch is a located error (`--link`).
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/infer.rs::resolve_value_position_trait_methods found=S114 owner=/dev
#[test]
fn value_position_trait_method_no_impl_wrong_accepts_link_neg() {
    let src = format!(
        "{WIDGET}(defn f [] (let [eq =] (eq (Widget 1) (Widget 2))))\n\
         (defn main [] (primitives/pure (if (f) 7 8)))\n"
    );
    let out = link(&src);
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        names_eq_no_impl(&out),
        "`--link` of the value-position no-impl program MUST fail with a located \
         `Eq` no-impl error; got:\n{c}"
    );
}

// spec: spec/07-traits.md §7.11.2 — a direct no-impl call is a located error naming the trait.
#[test]
fn direct_call_trait_method_no_impl_rejects_naming_trait_green() {
    let out = run(&format!(
        "{WIDGET}(defn main [] (primitives/pure (if (= (Widget 1) (Widget 2)) 7 8)))\n"
    ));
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        names_eq_no_impl(&out),
        "a DIRECT call `(= (Widget 1) (Widget 2))` on a no-`Eq`-impl ADT MUST reject \
         with a located error naming the owning trait `Eq`; got:\n{c}"
    );
}

// spec: spec/07-traits.md §7.11.2 — an auto-curried no-impl application is a located error naming the owning trait.
#[test]
fn auto_curry_trait_method_no_impl_rejects_naming_trait_green() {
    let out = run(&format!(
        "{WIDGET}(defn main [] (primitives/pure (if ((= (Widget 1)) (Widget 2)) 7 8)))\n"
    ));
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        names_eq_no_impl(&out),
        "an auto-curried `((= (Widget 1)) (Widget 2))` on a no-`Eq`-impl ADT MUST \
         reject with a located error naming `Eq`; got:\n{c}"
    );
}

// spec: spec/07-traits.md §7.11.2 — auto-curried no-impl is a located error (REPL).
#[test]
fn auto_curry_trait_method_no_impl_rejects_naming_trait_repl_green() {
    let out = repl(&format!("{WIDGET}((= (Widget 1)) (Widget 2))\n"));
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        names_eq_no_impl(&out),
        "at the REPL, `((= (Widget 1)) (Widget 2))` on a no-`Eq`-impl ADT MUST \
         report a located `Eq` no-impl error (conformant fence); got:\n{c}"
    );
}

// spec: spec/07-traits.md §7.11.2 — auto-curried no-impl is a located error (`--link`).
#[test]
fn auto_curry_trait_method_no_impl_rejects_naming_trait_link_green() {
    let out = link(&format!(
        "{WIDGET}(defn main [] (primitives/pure (if ((= (Widget 1)) (Widget 2)) 7 8)))\n"
    ));
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        names_eq_no_impl(&out),
        "`--link` of the auto-curried no-impl program MUST fail with a located `Eq` \
         no-impl error (conformant fence); got:\n{c}"
    );
}
