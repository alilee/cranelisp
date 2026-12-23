mod helpers;
use helpers::e2e::{Cranelisp, PreludeVariant};

fn template_heap_balance(expression: &str) {
    let mut failures = Vec::new();
    for link in [false, true] {
        for ownership in [false, true] {
            for string_local in [false, true] {
                for control in [false, true] {
                    let local = if control { "w2" } else { "word" };
                    let value = if string_local {
                        "\"me\""
                    } else {
                        "(fn [] \"me\")"
                    };
                    let result = if string_local {
                        format!("(primitives/add-i64 {expression} (primitives/str-len {local}))")
                    } else {
                        expression.to_string()
                    };
                    let source = format!(
                        "(import [m [mk mv]])\n(defn ap [f] (f))\n(defn main [] (primitives/pure (let [{local} {value}] {result})))\n"
                    );
                    let cr = Cranelisp::new().with_prelude(PreludeVariant::None)
                        .env("CRANELISP_NO_LENIENT", "1").env("CRANELISP_RC_STATS", "1")
                        .file("h.cl", "(defn word [] \"template\")\n")
                        .file("m.cl", "(import [h [word]])\n(defmacro mk [] `(word))\n(defmacro mv [] `word)\n")
                        .user(&source);
                    let cr = if ownership {
                        cr.env_remove("CRANELISP_NO_OWNERSHIP")
                    } else {
                        cr.env("CRANELISP_NO_OWNERSHIP", "1")
                    };
                    let o = if link {
                        cr.link_then_run("user.cl").output()
                    } else {
                        cr.run("user.cl").output()
                    };
                    let stats = o.stderr.lines().find(|l| l.contains("[RC_STATS]"));
                    let field = |key: &str| {
                        stats.and_then(|l| {
                            l.split_whitespace()
                                .find_map(|v| v.strip_prefix(key)?.parse::<u64>().ok())
                        })
                    };
                    let balanced = field("allocs=")
                        .zip(field("deallocs="))
                        .is_some_and(|(a, d)| a > 0 && a == d);
                    let expected = if string_local { 10 } else { 8 };
                    eprintln!(
                        "link={link}, ownership={ownership}, string={string_local}, control={control}: {:?}\n{}\n{}",
                        o.status, o.stdout, o.stderr
                    );
                    if o.status.code() != Some(expected) || !balanced {
                        failures.push(format!("link={link}, ownership={ownership}, string={string_local}, control={control}: expected {expected} and nonzero balance; {:?}\n{}\n{}", o.status, o.stdout, o.stderr));
                    }
                }
            }
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

// spec: spec/09-macros.md §9.8 — caller locals cannot capture template references; spec/12-runtime.md §12.3.1 — balanced ownership.
// defect: class=wrong-scope-lookup locus=src/ found=S130 owner=/dev
#[test]
fn s130_template_call_under_a_same_spelled_caller_local_balances() {
    template_heap_balance("(primitives/str-len (mk))");
}

// spec: spec/09-macros.md §9.8 — template function value keeps its defining context; spec/12-runtime.md §12.3.1 — balanced ownership.
// defect: class=wrong-scope-lookup locus=src/ found=S130 owner=/dev
#[test]
fn s130_template_value_under_a_same_spelled_caller_local_balances() {
    template_heap_balance("(primitives/str-len (ap (mv)))");
}

// spec: spec/09-macros.md §9.8 — closure references keep their template context; spec/12-runtime.md §12.3.1 — balanced ownership.
// defect: class=wrong-scope-lookup locus=src/ found=S130 owner=/dev
#[test]
fn s130_template_name_captured_by_a_closure_under_a_caller_local_balances() {
    template_heap_balance("(primitives/str-len (ap (fn [] (mk))))");
}
