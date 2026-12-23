mod helpers;
use helpers::e2e::{CrOutput, Cranelisp, PreludeVariant};

const LOOKUP: &str = "(deftrait (Lookup [a]) (contains? [:a needle stack] primitives/Bool))\n";
const BOXES: &str = "(deftype IntBox (IB [:primitives/Int v]))\n(deftype StrBox (SB [:primitives/String v]))\n(deftype (Wrap t) (W [:t v]))\n(impl Lookup IntBox (defn contains? [needle stack] (match stack [(IB v) (primitives/eq-i64 needle v)])))\n(impl Lookup StrBox (defn contains? [needle stack] (match stack [(SB v) (primitives/str-eq needle v)])))\n(impl Lookup (Wrap t) (defn contains? [:t needle stack] true))\n";
const REQUIREMENTS: &str = "(defn has-zero? [s] (contains? 0 s))\n(defn has-zero-explicit? [:(Lookup primitives/Int) s] (contains? 0 s))\n(defn member? [:a needle :(Lookup a) stack] (contains? needle stack))\n(defn wrapped? [:(Lookup a) s] (has-zero? s))\n";
fn fixture() -> String {
    format!("{LOOKUP}{BOXES}{REQUIREMENTS}")
}
fn repl(forms: &str) -> CrOutput {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .stdin(forms)
        .output()
}
fn t(o: &CrOutput) -> String {
    format!("{}{}", o.stdout, o.stderr)
}
fn accepted(o: &CrOutput) {
    assert_eq!(o.status.code(), Some(0), "{}", t(o));
    assert!(
        !t(o).to_lowercase().contains("error"),
        "accepted fixture required before a negative: {}",
        t(o)
    );
}
fn after_marker(o: &CrOutput) -> &str {
    // This value is obtained only after declarations and impls have been accepted.
    assert!(
        o.stdout.contains(":primitives/Bool true"),
        "accepted fixture did not dispatch: {}",
        t(o)
    );
    o.stdout.split_once(":primitives/Bool true").unwrap().1
}

// spec: spec/07-traits.md §7.1, §7.1.1, §7.10.1 — condition 55 bracketed declaration, receiver occurrence and impl head.
#[test]
fn impl_fixed_declaration_accepted() {
    let o = repl(&format!("{LOOKUP}Lookup\n"));
    accepted(&o);
    assert!(o.stdout.contains("(Lookup [a])"), "{}", t(&o));
    for invalid in [
        "(impl (Lookup [a]) primitives/Int (defn contains? [needle stack] true))",
        "(deftrait (Missing [a]) (bad [:a x] primitives/Bool))",
    ] {
        let o = repl(&format!("{}(contains? 0 (IB 0))\n{invalid}\n", fixture()));
        let after = after_marker(&o).to_lowercase();
        assert!(after.contains("error"), "{after}");
        if invalid.contains("Missing") {
            assert!(
                after.contains("self") || after.contains("implementing type"),
                "occurrence reason: {after}"
            );
        }
    }
}

// spec: spec/07-traits.md §7.3.6, §7.4.1 — condition 55 binding inferred from unannotated bodies.
#[test]
fn impl_fixed_binding_inferred_and_dispatches() {
    let source = fixture();
    let o = repl(&format!(
        "{source}(contains? 0 (IB 0))\n(contains? \"x\" (SB \"x\"))\n"
    ));
    accepted(&o);
    assert_eq!(
        o.stdout.matches(":primitives/Bool true").count(),
        2,
        "{}",
        t(&o)
    );
    Cranelisp::new().with_prelude(PreludeVariant::None).user(&format!("{source}(defn main [] (primitives/pure (if (contains? 0 (IB 0)) (if (contains? \"x\" (SB \"x\")) 42 1) 2)))\n")).run("user.cl").output().assert_exit(42);
}

// spec: spec/07-traits.md §7.3.6 — condition 55, one determined binding shared by methods and defaults.
#[test]
fn impl_fixed_undetermined_or_conflicting_binding_neg() {
    for bad in [
        "(deftype Empty E)\n(impl Lookup Empty (defn contains? [needle stack] true))",
        "(deftrait (Both [a]) (first [:a n s] primitives/Bool) (second [:a n s] primitives/Bool))\n(impl Both IntBox (defn first [n s] (primitives/eq-i64 n 0)) (defn second [n s] (primitives/str-eq n \"x\")))",
    ] {
        let o = repl(&format!("{}(contains? 0 (IB 0))\n{bad}\n", fixture()));
        assert!(
            after_marker(&o).to_lowercase().contains("error"),
            "{}",
            t(&o)
        );
    }
    let o = repl(&format!(
        "{}(deftrait (Defaulted [a]) (hit [:a n s] primitives/Bool) (twice [:a n s] (hit n s)))\n(impl Defaulted IntBox (defn hit [n s] (primitives/eq-i64 n 0)))\n(twice 0 (IB 0))\n",
        fixture()
    ));
    accepted(&o);
    assert!(o.stdout.contains(":primitives/Bool true"), "{}", t(&o));
}

// spec: spec/07-traits.md §7.3.6, §7.4.1 — condition 55 overlapping impls agree on binding.
#[test]
fn impl_fixed_overlap_bindings_agree() {
    for binding in ["primitives/String"] {
        let o = repl(&format!(
            "{}(contains? 0 (W 0))\n(impl Lookup (Wrap primitives/Int) (defn contains? [:{binding} needle stack] true))\n(contains? 0 (W 0))\n",
            fixture()
        ));
        let after = after_marker(&o);
        if binding.ends_with("String") {
            assert!(after.to_lowercase().contains("error"), "{}", t(&o));
        } else {
            accepted(&o);
        }
    }
}

// spec: spec/07-traits.md §7.8 — condition 55, inferred, applied and related constraints propagate.
#[test]
fn impl_fixed_constraint_forms_equivalent() {
    let o = repl(&format!(
        "{}(has-zero? (IB 0))\n(has-zero-explicit? (IB 0))\n(has-zero? (W 0))\n(has-zero-explicit? (W 0))\n(member? \"x\" (SB \"x\"))\n(wrapped? (IB 0))\n",
        fixture()
    ));
    accepted(&o);
    assert_eq!(
        o.stdout.matches(":primitives/Bool true").count(),
        6,
        "{}",
        t(&o)
    );
}

// spec: spec/07-traits.md §7.8 — condition 55, contradictory equation refused unused.
// Old compiler reported trait user/Lookup on the internal variable t15.
#[test]
fn impl_fixed_contradiction_refused_at_definition_neg() {
    let o = repl(&format!(
        "{}(contains? 0 (IB 0))\n(defn contradictory? [:(Lookup a) s] (if (contains? 0 s) (contains? \"x\" s) false))\n",
        fixture()
    ));
    let diagnostic = after_marker(&o);
    assert!(
        diagnostic.to_lowercase().contains("error")
            && diagnostic.contains("Int")
            && diagnostic.contains("String")
            && !helpers::regex::compiler::internal_type_variable().is_match(&t(&o)),
        "{diagnostic}"
    );
}

// spec: spec/07-traits.md §7.4.1, §7.8 — condition 55, concrete call refused before specialisation.
#[test]
fn impl_fixed_call_checked_before_specialisation_neg() {
    for expr in [
        "(has-zero? (SB \"x\"))",
        "(wrapped? (SB \"x\"))",
        "(contains? 0 (SB \"x\"))",
    ] {
        let o = repl(&format!("{}(contains? 0 (IB 0))\n{expr}\n", fixture()));
        let after = after_marker(&o).to_lowercase();
        assert!(
            after.contains("error") && !after.contains("codegen"),
            "{after}"
        );
        let source = format!(
            "{}(defn valid [] (contains? 0 (IB 0)))\n(defn main [] (primitives/pure (if {expr} 42 0)))\n",
            fixture()
        );
        let o = Cranelisp::new()
            .with_prelude(PreludeVariant::None)
            .user(&source)
            .run("user.cl")
            .output();
        assert_eq!(o.status.code(), Some(1), "{}", t(&o));
        assert!(
            !t(&o).contains("codegen") && t(&o).contains("String") && t(&o).contains("Int"),
            "{}",
            t(&o)
        );
    }
}

// spec: spec/07-traits.md §7.3.6 — condition 55, undeclared variable stays caller chosen.
#[test]
fn impl_fixed_caller_chosen_variable_not_narrowed_neg() {
    let o = repl(&format!(
        "{}(contains? 0 (IB 0))\n(deftrait (Separate [a]) (check [:a needle :b other stack] primitives/Bool))\n(impl Separate IntBox (defn check [needle other stack] (if (primitives/eq-i64 needle 0) (primitives/eq-i64 other 0) false)))\n",
        fixture()
    ));
    assert!(
        after_marker(&o).to_lowercase().contains("error"),
        "{}",
        t(&o)
    );
}

// spec: spec/07-traits.md §7.10.2; repl/spec/01-display-format.md §1.4 — condition 55 pasteable method type and applied constraint.
#[test]
fn impl_fixed_display_pasteable() {
    let o = repl(&format!(
        "{}contains?\n(:(Fn [a :(user/Lookup a) b] primitives/Bool) contains? 0 (IB 0))\n/sig has-zero?\n",
        fixture()
    ));
    accepted(&o);
    assert!(
        o.stdout
            .contains(":(Fn [a :(user/Lookup a) b] primitives/Bool) user/Lookup.contains?"),
        "{}",
        t(&o)
    );
    assert!(
        o.stdout.contains("(user/Lookup primitives/Int)"),
        "{}",
        t(&o)
    );
    assert!(o.stdout.contains(":primitives/Bool true"), "{}", t(&o));
    let negative = repl(&format!(
        "{}(:(Fn [a :(user/Lookup a) b] primitives/Bool) contains? \"s\" (IB 0))\n",
        fixture()
    ));
    assert!(
        t(&negative).to_lowercase().contains("error"),
        "{}",
        t(&negative)
    );
}

// spec: repl/spec/18-redefinition.md §18.6, §18.7 — condition 55 reimpl preserves binding and prior dispatch.
#[test]
fn impl_fixed_reimpl_preserves_binding() {
    let o = repl(&format!(
        "{}(contains? 0 (IB 0))\n(impl Lookup IntBox (defn contains? [:primitives/Int needle stack] false))\n(contains? 0 (IB 0))\n(impl Lookup IntBox (defn contains? [:primitives/String needle stack] true))\n(contains? 0 (IB 0))\n",
        fixture()
    ));
    let after = after_marker(&o);
    assert!(after.to_lowercase().contains("error"), "{}", t(&o));
    assert_eq!(
        after.matches(":primitives/Bool false").count(),
        2,
        "prior binding dispatch survives: {}",
        t(&o)
    );
}
