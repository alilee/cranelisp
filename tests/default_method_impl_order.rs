mod helpers;

use helpers::e2e::{Cranelisp, PreludeVariant};

const TRAIT: &str = r#"
(import [prelude []])
(import [primitives [Bool Int Pair eq-bool pure]])
(deftrait Eq2 (eq2 [a b] Bool) (ne2 [a b] :Bool (if (eq2 a b) false true)))
"#;
const BOOL_IMPL: &str = "(impl Eq2 Bool (defn eq2 [a b] (eq-bool a b)))";
const PAIR_IMPL: &str = "(impl Eq2 (Pair a b) (defn eq2 [x y] true))";
const TRUE_BOOL_IMPL: &str = "(impl Eq2 Bool (defn eq2 [a b] true))";
const FALSE_INT_IMPL: &str = "(impl Eq2 Int (defn eq2 [a b] false))";

fn check_result(
    label: &str,
    forms: &str,
    expression: &str,
    expected: i32,
    files: &[(&str, &str)],
) -> Vec<String> {
    check_result_with_ledger(label, forms, expression, expected, files, false)
}

fn check_result_with_ledger(
    label: &str,
    forms: &str,
    expression: &str,
    expected: i32,
    files: &[(&str, &str)],
    ledger: bool,
) -> Vec<String> {
    let program = format!("{forms}\n(defn main [] (primitives/pure {expression}))\n");
    // A file load keeps both default copies in one cluster at the REPL too.
    let fixture = || {
        let mut c = Cranelisp::new()
            .with_prelude(PreludeVariant::None)
            .file("e.cl", &program);
        if ledger {
            c = c.env("CRANELISP_RC_STATS", "1");
        }
        for (path, source) in files {
            c = c.file(path, source);
        }
        c
    };
    let outcomes = [
        (
            "REPL",
            fixture()
                .repl()
                .stdin("(import [e [main]])\n(main)\n")
                .output(),
        ),
        ("--run", fixture().run("e.cl").output()),
        ("--link", fixture().link_then_run("e.cl").output()),
    ];
    let mut failures = Vec::new();
    for (mode, out) in outcomes {
        // Link captures compiler stderr before the executable's; its ledger is the last one.
        let ledger_line = out
            .stderr
            .lines()
            .rev()
            .find(|line| line.starts_with("[RC_STATS]"));
        let balanced = !ledger || ledger_line.is_some_and(|line| {
            let field = |key: &str| -> Option<u64> {
                line.split_whitespace()
                    .find_map(|word| word.strip_prefix(key))
                    .and_then(|value| value.parse().ok())
            };
            matches!((field("allocs="), field("deallocs=")), (Some(a), Some(d)) if a > 0 && a == d)
        });
        let diagnostics_empty = out
            .stderr
            .lines()
            .all(|line| ledger && line.starts_with("[RC_STATS]"));
        let correct = if mode == "REPL" {
            out.status.success()
                && out
                    .stdout
                    .lines()
                    .any(|line| line.ends_with(&format!(":primitives/Int {expected}")))
                && !out.stdout.to_lowercase().contains("error")
                && diagnostics_empty
        } else {
            out.status.code() == Some(expected)
        } && balanced;
        eprintln!(
            "[{label} / {mode}] {} (expected {expected}, exit={:?})",
            if correct { "GREEN" } else { "RED" },
            out.status.code()
        );
        if ledger {
            eprintln!(
                "[{label} / {mode}] {}",
                ledger_line.unwrap_or("allocation ledger missing")
            );
        }
        if !correct {
            failures.push(format!(
                "[{label} / {mode}] expected={expected} exit={:?} status={}\nstdout:\n{}\nstderr:\n{}",
                out.status.code(),
                out.status,
                out.stdout,
                out.stderr
            ));
        }
    }
    failures
}

fn assert_results(failures: Vec<String>) {
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

fn ordered_forms(first: &str, second: &str) -> String {
    format!("{TRAIT}\n{first}\n{second}")
}

// spec: spec/07-traits.md §7.1.5 — a default is instantiated against its own impl's target.
// defect: class=node-span-collision locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev fixed=S127
#[test]
fn bool_default_calls_its_sibling_after_parametric_impl() {
    assert_results(check_result(
        "Bool before Pair",
        &ordered_forms(BOOL_IMPL, PAIR_IMPL),
        "(if (ne2 true false) 7 9)",
        7,
        &[],
    ));
}

// spec: spec/07-traits.md §7.1.5 — parametric-first default instantiation control.
#[test]
fn bool_default_calls_its_sibling_with_parametric_impl_first_control() {
    assert_results(check_result(
        "Pair before Bool",
        &ordered_forms(PAIR_IMPL, BOOL_IMPL),
        "(if (ne2 true false) 7 9)",
        7,
        &[],
    ));
}

// spec: spec/07-traits.md §7.1.5 — the earlier concrete default uses its own sibling in either order.
// defect: class=node-span-collision locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev fixed=S127
#[test]
fn earlier_concrete_default_calls_its_own_sibling_not_the_later_impls() {
    let mut failures = check_result(
        "Bool before Int, call Bool",
        &ordered_forms(TRUE_BOOL_IMPL, FALSE_INT_IMPL),
        "(if (ne2 true false) 7 9)",
        9,
        &[],
    );
    failures.extend(check_result(
        "Int before Bool, call Int",
        &ordered_forms(FALSE_INT_IMPL, TRUE_BOOL_IMPL),
        "(if (ne2 1 2) 7 9)",
        7,
        &[],
    ));
    assert_results(failures);
}

// spec: spec/07-traits.md §7.1.5 — the later concrete default keeps its own sibling in either order.
#[test]
fn later_concrete_default_calls_its_own_sibling() {
    let mut failures = check_result(
        "Bool before Int, call Int",
        &ordered_forms(TRUE_BOOL_IMPL, FALSE_INT_IMPL),
        "(if (ne2 1 2) 7 9)",
        7,
        &[],
    );
    failures.extend(check_result(
        "Int before Bool, call Bool",
        &ordered_forms(FALSE_INT_IMPL, TRUE_BOOL_IMPL),
        "(if (ne2 true false) 7 9)",
        9,
        &[],
    ));
    assert_results(failures);
}

// spec: spec/07-traits.md §7.1.5 — overriding the second impl's default leaves only the first copy.
#[test]
fn second_impl_writing_the_method_leaves_one_copy_control() {
    let pair = "(impl Eq2 (Pair a b) (defn eq2 [x y] true) (defn ne2 [x y] false))";
    assert_results(check_result(
        "Pair overrides default",
        &ordered_forms(BOOL_IMPL, pair),
        "(if (ne2 true false) 7 9)",
        7,
        &[],
    ));
}

// spec: spec/07-traits.md §7.1.5 — inherited defaults in different modules use their own siblings.
#[test]
fn second_impl_in_another_module_control() {
    let other = r#"
(import [prelude []])
(import [primitives [Bool]])
(import [base [Eq2 eq2 ne2]])
(deftype (Box a) (Box [:a value]))
(impl Eq2 (Box a) (defn eq2 [x y] true))
(defn boxed [] (if (ne2 (Box 1) (Box 2)) 5 3))
"#;
    let base = ordered_forms(BOOL_IMPL, "");
    let forms = "(import [prelude []])\n(import [base [ne2]])\n(import [other [boxed]])";
    let mut failures = check_result(
        "other module, call Bool",
        forms,
        "(if (ne2 true false) 7 9)",
        7,
        &[("base.cl", &base), ("other.cl", other)],
    );
    failures.extend(check_result(
        "other module, call Box",
        forms,
        "(boxed)",
        3,
        &[("base.cl", &base), ("other.cl", other)],
    ));
    assert_results(failures);
}

// spec: spec/07-traits.md §7.1.5 — default-local types follow each impl's scalar or heap representation.
// defect: class=node-span-collision locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev fixed=S127
// The Int copy's abort is the callee record: it calls String's `eq2`, and `str-eq` reads 17 as a string
// (S127 evidence delta §19.69). The type record's own collision needs constant siblings to show.
#[test]
fn default_local_type_differs_by_impl() {
    let forms = r#"
(import [prelude []])
(import [primitives [Bool Int String eq-i64 str-eq str-concat]])
(deftrait Eq2 (eq2 [a b] Bool) (ne2 [a b] :Bool (let [y a] (eq2 y b))))
(impl Eq2 Int (defn eq2 [a b] (eq-i64 a b)))
(impl Eq2 String (defn eq2 [a b] (str-eq a b)))
"#;
    let mut failures = check_result("local Int", forms, "(if (ne2 17 17) 7 9)", 7, &[]);
    failures.extend(check_result(
        "local String",
        forms,
        "(if (ne2 \"left\" (str-concat \"le\" \"ft\")) 7 9)",
        7,
        &[],
    ));
    assert_results(failures);
}

const LOCAL_TYPE_TRAIT: &str = r#"
(import [prelude []])
(import [primitives [Bool Int String str-concat]])
(deftrait Eq2 (eq2 [a b] Bool) (ne2 [a b] :Bool (let [y a] (eq2 y b))))
"#;
const CONSTANT_INT_IMPL: &str = "(impl Eq2 Int (defn eq2 [a b] true))";
const CONSTANT_STRING_IMPL: &str = "(impl Eq2 String (defn eq2 [a b] true))";
const HEAP_LOCAL_CALL: &str =
    "(if (ne2 (str-concat \"le\" \"ft\") (str-concat \"ri\" \"ght\")) 7 9)";

// Constant siblings make a callee-record collision harmless; only the local types distinguish copies.
// spec: spec/07-traits.md §7.1.5 — the earlier default's scalar locals keep its impl's type.
// defect: class=node-span-collision locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev fixed=S127
#[test]
fn earlier_copy_keeps_scalar_locals_with_constant_siblings() {
    let forms = format!("{LOCAL_TYPE_TRAIT}\n{CONSTANT_INT_IMPL}\n{CONSTANT_STRING_IMPL}");
    assert_results(check_result(
        "scalar locals, Int before String",
        &forms,
        "(if (ne2 17 17) 7 9)",
        7,
        &[],
    ));
}

// spec: spec/07-traits.md §7.1.5 — scalar-local default with a single impl.
#[test]
fn scalar_locals_with_constant_sibling_single_impl_control() {
    let forms = format!("{LOCAL_TYPE_TRAIT}\n{CONSTANT_INT_IMPL}");
    assert_results(check_result(
        "scalar locals, Int only",
        &forms,
        "(if (ne2 17 17) 7 9)",
        7,
        &[],
    ));
}

// spec: spec/07-traits.md §7.1.5; spec/12-runtime.md §12.3.1 — the earlier default releases its heap locals.
// defect: class=node-span-collision locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev fixed=S127
#[test]
fn earlier_copy_releases_heap_locals_with_constant_siblings() {
    let forms = format!("{LOCAL_TYPE_TRAIT}\n{CONSTANT_STRING_IMPL}\n{CONSTANT_INT_IMPL}");
    assert_results(check_result_with_ledger(
        "heap locals, String before Int",
        &forms,
        HEAP_LOCAL_CALL,
        7,
        &[],
        true,
    ));
}

// spec: spec/07-traits.md §7.1.5; spec/12-runtime.md §12.3.1 — single-impl heap-local default releases its values.
#[test]
fn heap_locals_with_constant_sibling_single_impl_control() {
    let forms = format!("{LOCAL_TYPE_TRAIT}\n{CONSTANT_STRING_IMPL}");
    assert_results(check_result_with_ledger(
        "heap locals, String only",
        &forms,
        HEAP_LOCAL_CALL,
        7,
        &[],
        true,
    ));
}
