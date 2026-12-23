//! Row BS10 of `design/typecheck/traits.md` §3.11: a written method's
//! parameter may claim only a bound that its signature guarantees.

use super::*;

const E2: &str = "(deftrait E2 (e2 [self] primitives/Int))\n";
const W: &str = "(deftrait W (ww [self] primitives/Int))\n";
const K: &str = "(deftrait (K [r]) (kk [self] r))\n(impl K primitives/Int (defn kk [x] x))\n\
                 (impl K primitives/String (defn kk [x] x))\n";
const EXACT: &str = "(impl E (Box primitives/Int) (defn ee [x] 8))\n";
const E_INT: &str = "(impl E primitives/Int (defn ee [x] 8))\n";

/// The whole refusal, the conformance prefix included at every place (traits
/// §3.11, "A written parameter's bound that the signature does not guarantee").
fn not_known(name: &str) -> String {
    format!(
        "impl of trait `W` for `main/Box`: method `ww` does not conform: parameter `x` is annotated with trait `main/{name}`, which its type (main/Box a) is \
         not known to implement here"
    )
}

fn implements(target: &str, bound: &str) -> String {
    format!("(impl W {target} (defn ww [{bound} x] 5))\n")
}

// spec: spec/05-definitions.md §5.4.5; spec/03-types.md §3.3.4 — BS10: a bound
// that only some instances of the parameter's type have is refused at the
// `impl`, used or not, wherever the implementation that has it stands.
#[test]
fn bs10_a_bound_the_signature_does_not_guarantee_is_refused_at_the_impl() {
    let written = format!("{E_INT}(impl E2 (Box :E a) (defn e2 [x] 8))\n");
    let added = format!("{E_INT}(impl E2 (Box a) (defn e2 [x] (match x [(Bx v) (ee v)])))\n");
    let mut legs = Legs::default();
    for (label, implemented, bound, name) in [
        ("an argument", EXACT, ":E", "E"),
        ("a written bound", written.as_str(), ":E2", "E2"),
        ("a bound a body adds", added.as_str(), ":E2", "E2"),
    ] {
        for place in PLACES {
            for use_ in [
                "",
                "(defn u [] (ww (Bx true)))\n",
                "(defn u [] (ww (Bx 3)))\n",
            ] {
                legs.run(format!("{label}, {place:?}, {use_:?}"), || {
                    let used = format!("{W}{}{use_}", implements("(Box t)", bound));
                    let method = format!("(defn ww [{bound} x] 5)");
                    Program::new(&format!("{E}{E2}"), implemented, used).refused(
                        place,
                        &not_known(name),
                        &method,
                    );
                });
            }
        }
    }
    legs.finish();
}

// spec: spec/05-definitions.md §5.4.5; spec/03-types.md §3.3.4 — BS10: accepted
// where every instance has the bound: by the target alone, or by a bound that
// the signature's variable holds.
#[test]
fn bs10_a_bound_the_signature_guarantees_is_accepted() {
    let any = "(impl E2 (Box a) (defn e2 [x] 8))\n";
    let needs_e = format!("{E_INT}(impl E2 (Box :E a) (defn e2 [x] 8))\n");
    let adds_e = format!("{E_INT}(impl E2 (Box a) (defn e2 [x] (match x [(Bx v) (ee v)])))\n");
    let int = "(impl E2 (Box :(K primitives/Int) a) (defn e2 [x] 8))\n";
    let free = "(impl E2 (Box :(K r) a) (defn e2 [x] 8))\n";
    let mut legs = Legs::default();
    for (label, implemented, target) in [
        ("any", any, "(Box t)"),
        ("a written bound", needs_e.as_str(), "(Box :E t)"),
        ("a bound a body adds", adds_e.as_str(), "(Box :E t)"),
        ("a binding", int, "(Box :(K primitives/Int) t)"),
        ("any binding", free, "(Box :(K primitives/Int) t)"),
        (
            "a concrete target",
            needs_e.as_str(),
            "(Box primitives/Int)",
        ),
    ] {
        for place in PLACES {
            legs.run(format!("{label}, {place:?}"), || {
                let used = format!("{W}{}(defn u [] (ww (Bx 3)))\n", implements(target, ":E2"));
                Program::new(&format!("{E}{E2}{K}"), implemented, used).accepted(place);
            });
        }
    }
    for (label, target) in [
        ("another binding", "(Box :(K primitives/String) t)"),
        ("another bound", "(Box :E t)"),
    ] {
        for place in PLACES {
            legs.run(format!("{label}, {place:?}"), || {
                let used = format!("{W}{}", implements(target, ":E2"));
                Program::new(&format!("{E}{E2}{K}"), int, used).refused(
                    place,
                    &not_known("E2"),
                    "(defn ww [:E2 x] 5)",
                );
            });
        }
    }
    legs.finish();
}
