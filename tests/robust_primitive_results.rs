//! S126 conditions 1–5, 10 and 12: matched robust primitive results.
mod helpers;
use helpers::e2e::{CrOutput, Cranelisp};
use helpers::marginal::{Child, MarginalPair};

fn capture(defs: &str, expression: &str, mode: &str) -> CrOutput {
    let source = format!("(import [primitives [*]])\n{defs}\n(defn main [] (pure {expression}))\n");
    let cr = Cranelisp::new().user(&source);
    match mode {
        "run" => cr.run("user.cl").output(),
        "link" => cr.link_then_run("user.cl").output(),
        "repl" => cr.stdin("(main)\n").output(),
        _ => unreachable!(),
    }
}
fn value(defs: &str, expression: &str, expected: i32, mode: &str) {
    let out = capture(defs, expression, mode);
    if mode == "repl" {
        out.assert_ok()
            .assert_stdout_contains(&format!(":primitives/Int {expected}\n"));
    } else {
        assert_eq!(
            out.status.code(),
            Some(expected),
            "{mode}: {}{}",
            out.stdout,
            out.stderr
        );
        if mode == "link" {
            assert!(out.linked_execution_elapsed.is_some());
        }
    }
}
fn balance(label: &str, control: &str, subject: &str) {
    let program = |e: &str| format!("(import [primitives [*]])\n(defn main [] (pure {e}))\n");
    let m = MarginalPair::new(
        label,
        Child::new(&program(control)),
        Child::new(&program(subject)),
    )
    .measure();
    assert_eq!(m.control().exit_code(), Some(7), "{}", m.report());
    assert_eq!(m.subject().exit_code(), Some(7), "{}", m.report());
    m.assert_balanced(label);
}

fn division(shape: &str, mode: &str) {
    let call = match shape {
        "direct" => "(div-i64 a b)",
        "value" => "(let [f div-i64] (f a b))",
        _ => "(let [f (div-i64 a)] (f b))",
    };
    for (a, b, result) in [
        ("7", "2", Some("3")),
        ("-7", "2", Some("-3")),
        ("5", "0", None),
        ("-9223372036854775808", "-1", None),
        ("-9223372036854775808", "1", Some("-9223372036854775808")),
        ("-9223372036854775807", "-1", Some("9223372036854775807")),
    ] {
        let (none, some) = match result {
            None => ("7", String::from("92")),
            Some(q) => ("91", format!("(if (eq-i64 q {q}) 7 93)")),
        };
        value(
            &format!("(defn quotient [a b] (match {call} [None {none} (Some q) {some}]))"),
            &format!("(quotient {a} {b})"),
            7,
            mode,
        );
    }
}
fn get(ty: &str, shape: &str, mode: &str) {
    let (vector, consume, first, last) = match ty {
        "int" => ("[11 29]", "(if (eq-i64 x expected) 7 81)", 11, 29),
        "string" => (
            r#"[(str-concat "a" "b") (str-concat "c" "de")]"#,
            "(if (eq-i64 (str-len x) expected) 7 81)",
            2,
            3,
        ),
        "vector" => (
            "[[11 12] [29 30 31]]",
            "(if (eq-i64 (vec-len x) expected) 7 81)",
            2,
            3,
        ),
        _ => (
            "[None None]",
            "(match x [None 7 (Some n) (add-i64 n 81)])",
            0,
            0,
        ),
    };
    let call = match shape {
        "direct" => "(vec-get v i)",
        "value" => "(let [f vec-get] (f v i))",
        _ => "(let [f (vec-get v)] (f i))",
    };
    let defs = format!(
        "(defn lookup [i expected] (let [v {vector}] (match {call} [None (if (lt-i64 i 0) 7 (if (eq-i64 i 2) 7 82)) (Some x) (if (lt-i64 i 0) 83 (if (eq-i64 i 2) 83 {consume}))])))"
    );
    for (i, expected) in [(-1, 0), (0, first), (1, last), (2, 0)] {
        value(&defs, &format!("(lookup {i} {expected})"), 7, mode);
    }
}
fn set_none(shared: bool, mode: &str) {
    for index in ["-1", "(vec-len v)", "(add-i64 (vec-len v) 1)"] {
        let observed = if shared {
            r#"(match (vec-get v 0) [None 93 (Some x) (if (str-eq x "ab") 7 94)])"#
        } else {
            "7"
        };
        value(
            "",
            &format!(
                r#"(let [v [(str-concat "a" "b") (str-concat "c" "d")] i {index} x (str-concat "e" "f")]
 (match (vec-set v i x) [None {observed} (Some wrong) (add-i64 80 (vec-len wrong))]))"#
            ),
            7,
            mode,
        );
    }
}
fn set_some(mode: &str) {
    value(
        "",
        r#"(let [v [(str-concat "a" "b") (str-concat "c" "d")]]
 (match (vec-set v 1 (str-concat "e" "f")) [None 90 (Some w)
  (match (vec-get w 1) [None 91 (Some b)
   (match (vec-get v 1) [None 92 (Some a)
    (if (str-eq a "cd") (if (str-eq b "ef") 7 93) 94)])])]))"#,
        7,
        mode,
    );
}
// spec: spec/12-runtime.md §12.7.3
#[test]
fn s126_checked_quot_is_unbound_run() {
    let out = capture("", "(checked-quot 7 2)", "run");
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(
        text.contains("checked-quot")
            && (text.contains("unbound")
                || text.contains("unknown")
                || text.contains("not found")
                || text.contains("undefined")),
        "{text}"
    );
}

// spec: spec/12-runtime.md §12.7.7
#[test]
fn s126_no_raise_names_run() {
    for name in ["panic", "error", "throw", "raise"] {
        let out = capture("", &format!("({name} 7)"), "run");
        let text = format!("{}{}", out.stdout, out.stderr);
        assert!(
            text.contains(name)
                && (text.contains("unbound")
                    || text.contains("unknown")
                    || text.contains("not found")
                    || text.contains("undefined")),
            "{text}"
        );
    }
}

// spec: spec/12-runtime.md §12.7.3
#[test]
fn s126_checked_quot_is_unbound_link() {
    let out = capture("", "(checked-quot 7 2)", "link");
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(
        text.contains("checked-quot")
            && (text.contains("unbound")
                || text.contains("unknown")
                || text.contains("not found")
                || text.contains("undefined")),
        "{text}"
    );
}

// spec: spec/12-runtime.md §12.7.7
#[test]
fn s126_no_raise_names_link() {
    for name in ["panic", "error", "throw", "raise"] {
        let out = capture("", &format!("({name} 7)"), "link");
        let text = format!("{}{}", out.stdout, out.stderr);
        assert!(
            text.contains(name)
                && (text.contains("unbound")
                    || text.contains("unknown")
                    || text.contains("not found")
                    || text.contains("undefined")),
            "{text}"
        );
    }
}

// spec: spec/12-runtime.md §12.7.3
#[test]
fn s126_checked_quot_is_unbound_repl() {
    let out = capture("", "(checked-quot 7 2)", "repl");
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(
        text.contains("checked-quot")
            && (text.contains("unbound")
                || text.contains("unknown")
                || text.contains("not found")
                || text.contains("undefined")),
        "{text}"
    );
}

// spec: spec/12-runtime.md §12.7.7
#[test]
fn s126_no_raise_names_repl() {
    for name in ["panic", "error", "throw", "raise"] {
        let out = capture("", &format!("({name} 7)"), "repl");
        let text = format!("{}{}", out.stdout, out.stderr);
        assert!(
            text.contains(name)
                && (text.contains("unbound")
                    || text.contains("unknown")
                    || text.contains("not found")
                    || text.contains("undefined")),
            "{text}"
        );
    }
}

// spec: spec/appendix-a-builtins.md §A.3
#[test]
fn s126_div_repl_option_display() {
    for (args, expected) in [("7 2", "(Option.Some 3)"), ("5 0", "Option.None")] {
        Cranelisp::new()
            .stdin(&format!("(primitives/div-i64 {args})\n"))
            .output()
            .assert_ok()
            .assert_stdout_contains(&format!(":(primitives/Option primitives/Int) {expected}"));
    }
}

// spec: spec/12-runtime.md §12.3.1; §12.7.2.1
#[test]
fn s126_vget_string_some_balance() {
    balance(
        "vget string 0",
        "7",
        r#"(match (vec-get [(str-concat "a" "b")] 0) [None 91 (Some x) (let [n (str-len x)] 7)])"#,
    );
}

// spec: spec/12-runtime.md §12.3.1; §12.7.2.1
#[test]
fn s126_vget_string_none_balance() {
    balance(
        "vget string -1",
        "7",
        r#"(match (vec-get [(str-concat "a" "b")] -1) [None 7 (Some x) (let [n (str-len x)] 92)])"#,
    );
}

// spec: spec/12-runtime.md §12.3.1; §12.7.2.1
#[test]
fn s126_vget_vector_some_balance() {
    balance(
        "vget vector 0",
        "7",
        r#"(match (vec-get [[1 2]] 0) [None 91 (Some x) (let [n (vec-len x)] 7)])"#,
    );
}

// spec: spec/12-runtime.md §12.3.1; §12.7.2.1
#[test]
fn s126_vget_vector_none_balance() {
    balance(
        "vget vector -1",
        "7",
        r#"(match (vec-get [[1 2]] -1) [None 7 (Some x) (let [n (vec-len x)] 92)])"#,
    );
}

// spec: spec/12-runtime.md §12.3.1; §12.3.3
#[test]
fn s126_vset_neg1_balance() {
    balance(
        "vset -1",
        r#"(let [v [(str-concat "a" "b") (str-concat "c" "d")]] (match (vec-set v 1 (str-concat "e" "f")) [None 91 (Some w) (let [n (vec-len w)] 7)]))"#,
        r#"(let [v [(str-concat "a" "b") (str-concat "c" "d")]] (match (vec-set v -1 (str-concat "e" "f")) [None 7 (Some w) (let [n (vec-len w)] 92)]))"#,
    );
}

// spec: spec/12-runtime.md §12.3.1; §12.3.3
#[test]
fn s126_vset_2_balance() {
    balance(
        "vset 2",
        r#"(let [v [(str-concat "a" "b") (str-concat "c" "d")]] (match (vec-set v 1 (str-concat "e" "f")) [None 91 (Some w) (let [n (vec-len w)] 7)]))"#,
        r#"(let [v [(str-concat "a" "b") (str-concat "c" "d")]] (match (vec-set v 2 (str-concat "e" "f")) [None 7 (Some w) (let [n (vec-len w)] 92)]))"#,
    );
}

// spec: spec/12-runtime.md §12.3.1; §12.3.3
#[test]
fn s126_vset_3_balance() {
    balance(
        "vset 3",
        r#"(let [v [(str-concat "a" "b") (str-concat "c" "d")]] (match (vec-set v 1 (str-concat "e" "f")) [None 91 (Some w) (let [n (vec-len w)] 7)]))"#,
        r#"(let [v [(str-concat "a" "b") (str-concat "c" "d")]] (match (vec-set v 3 (str-concat "e" "f")) [None 7 (Some w) (let [n (vec-len w)] 92)]))"#,
    );
}

// spec: spec/12-runtime.md §12.3.1; §12.3.3
#[test]
fn s126_vset_1_balance() {
    balance(
        "vset 1",
        "7",
        r#"(let [v [(str-concat "a" "b") (str-concat "c" "d")]] (match (vec-set v 1 (str-concat "e" "f")) [None 91 (Some w) (let [n (vec-len w)] 7)]))"#,
    );
}

// spec: spec/12-runtime.md §12.3.3; design/backend/backend.md §7.3
#[test]
fn s126_vset_linear_reuse_and_copy_control() {
    for (failure, copy) in [
        ("(vec-push (build [] 0 0) -91)", false),
        ("(vec-push v -91)", true),
    ] {
        let source = format!(
            r#"(import [primitives [*]])
(defn build [v i n] (if (eq-i64 i n) v (build (vec-push v 0) (add-i64 i 1) n)))
(defn fill [v i n]
 (if (eq-i64 i n) v
  (match (vec-set v i i) [(Some w) (fill w (add-i64 i 1) n) None {failure}])))
(defn main [] (pure (vec-len (fill (build [] 0 10000) 0 10000))))"#
        );
        let out = Cranelisp::new()
            .user(&source)
            .env("CRANELISP_RC_STATS", "1")
            .run("user.cl")
            .output();
        assert_eq!(
            out.status.code(),
            Some(10000 % 256),
            "{}{}",
            out.stdout,
            out.stderr
        );
        let re = regex::Regex::new(r"reuse_miss[=:](\d+)").unwrap();
        let misses: u64 = re.captures(&out.stderr).expect(&out.stderr)[1]
            .parse()
            .unwrap();
        if copy {
            assert!(misses >= 10000, "{}", out.stderr);
        } else {
            assert_eq!(misses, 0, "{}", out.stderr);
        }
    }
}

// spec: spec/09-macros.md §9.9.4 — C-MACRO-DIV failure is a value during expansion.
#[test]
fn s126_macro_division_none_run() {
    value(
        r#"(defmacro robust [] (match (div-i64 1 0) [None (macros/SexpInt 7) (Some q) (macros/SexpInt 91)]))"#,
        "(robust)",
        7,
        "run",
    );
}

// spec: spec/09-macros.md §9.9.4 — C-MACRO-DIV failure is a value during expansion.
#[test]
fn s126_macro_division_none_link() {
    value(
        r#"(defmacro robust [] (match (div-i64 1 0) [None (macros/SexpInt 7) (Some q) (macros/SexpInt 91)]))"#,
        "(robust)",
        7,
        "link",
    );
}

// spec: spec/09-macros.md §9.9.4 — C-MACRO-DIV failure is a value during expansion.
#[test]
fn s126_macro_division_none_repl() {
    value(
        r#"(defmacro robust [] (match (div-i64 1 0) [None (macros/SexpInt 7) (Some q) (macros/SexpInt 91)]))"#,
        "(robust)",
        7,
        "repl",
    );
}

// spec: repl/spec/16-test-discovery.md §16.5 — C-DISCOVER each callable survives a failure value.
#[test]
fn s126_discover_tests_failure_value_continues() {
    let defs = r#"
(defn test-a [] None)
(defn test-b [] (match (div-i64 1 0) [None (Some "zero") (Some q) (Some "unexpected quotient")]))
(defn test-c [] None)
(defn invoke [pairs i score]
 (if (eq-i64 i (vec-len pairs)) score
  (match (vec-get pairs i) [None -91 (Some pair)
   (match pair [(Pair name run)
    (match (run) [None (invoke pairs (add-i64 i 1) (add-i64 score 1))
                 (Some why) (if (str-eq why "zero") (invoke pairs (add-i64 i 1) (add-i64 score 5)) -92)])])])))
"#;
    value(defs, "(invoke (discover-tests []) 0 0)", 7, "repl");
}
// spec: spec/12-runtime.md §12.7.2.1; §12.7.3; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_div_direct_run() {
    division("direct", "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_int_direct_run() {
    get("int", "direct", "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_string_direct_run() {
    get("string", "direct", "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_vector_direct_run() {
    get("vector", "direct", "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_nullary_direct_run() {
    get("nullary", "direct", "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.7.3; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_div_value_run() {
    division("value", "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_int_value_run() {
    get("int", "value", "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_string_value_run() {
    get("string", "value", "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_vector_value_run() {
    get("vector", "value", "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_nullary_value_run() {
    get("nullary", "value", "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.7.3; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_div_partial_run() {
    division("partial", "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_int_partial_run() {
    get("int", "partial", "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_string_partial_run() {
    get("string", "partial", "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_vector_partial_run() {
    get("vector", "partial", "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_nullary_partial_run() {
    get("nullary", "partial", "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.3
#[test]
fn s126_vset_none_unique_run() {
    set_none(false, "run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.3
#[test]
fn s126_vset_none_shared_run() {
    set_none(true, "run");
}

// spec: spec/12-runtime.md §12.3.3
#[test]
fn s126_vset_some_pure_run() {
    set_some("run");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.7.3; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_div_direct_link() {
    division("direct", "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_int_direct_link() {
    get("int", "direct", "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_string_direct_link() {
    get("string", "direct", "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_vector_direct_link() {
    get("vector", "direct", "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_nullary_direct_link() {
    get("nullary", "direct", "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.7.3; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_div_value_link() {
    division("value", "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_int_value_link() {
    get("int", "value", "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_string_value_link() {
    get("string", "value", "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_vector_value_link() {
    get("vector", "value", "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_nullary_value_link() {
    get("nullary", "value", "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.7.3; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_div_partial_link() {
    division("partial", "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_int_partial_link() {
    get("int", "partial", "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_string_partial_link() {
    get("string", "partial", "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_vector_partial_link() {
    get("vector", "partial", "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_nullary_partial_link() {
    get("nullary", "partial", "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.3
#[test]
fn s126_vset_none_unique_link() {
    set_none(false, "link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.3
#[test]
fn s126_vset_none_shared_link() {
    set_none(true, "link");
}

// spec: spec/12-runtime.md §12.3.3
#[test]
fn s126_vset_some_pure_link() {
    set_some("link");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.7.3; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_div_direct_repl() {
    division("direct", "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_int_direct_repl() {
    get("int", "direct", "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_string_direct_repl() {
    get("string", "direct", "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_vector_direct_repl() {
    get("vector", "direct", "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_nullary_direct_repl() {
    get("nullary", "direct", "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.7.3; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_div_value_repl() {
    division("value", "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_int_value_repl() {
    get("int", "value", "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_string_value_repl() {
    get("string", "value", "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_vector_value_repl() {
    get("vector", "value", "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_nullary_value_repl() {
    get("nullary", "value", "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.7.3; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_div_partial_repl() {
    division("partial", "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_int_partial_repl() {
    get("int", "partial", "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_string_partial_repl() {
    get("string", "partial", "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_vector_partial_repl() {
    get("vector", "partial", "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.1
#[test]
fn s126_vget_nullary_partial_repl() {
    get("nullary", "partial", "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.3
#[test]
fn s126_vset_none_unique_repl() {
    set_none(false, "repl");
}

// spec: spec/12-runtime.md §12.7.2.1; §12.3.3
#[test]
fn s126_vset_none_shared_repl() {
    set_none(true, "repl");
}

// spec: spec/12-runtime.md §12.3.3
#[test]
fn s126_vset_some_pure_repl() {
    set_some("repl");
}

// spec: spec/12-runtime.md §12.3.3 — unique successful update exposes the written String.
#[test]
fn s126_vset_some_unique_value() {
    for mode in ["run", "link", "repl"] {
        value(
            "",
            r#"(match (vec-set [(str-concat "a" "b")] 0 (str-concat "e" "f"))
 [None 91 (Some v) (match (vec-get v 0) [None 92 (Some s) (if (str-eq s "ef") 7 93)])])"#,
            7,
            mode,
        );
    }
}
// spec: spec/12-runtime.md §12.3.1; §12.3.3 — C-VSET-NONE shared-holder marginal against in-range twin.
#[test]
fn s126_vset_shared_none_balance() {
    let expr = |index, expected| {
        format!(
            r#"(let [v [(str-concat "a" "b") (str-concat "c" "d")]
 result (vec-set v {index} (str-concat "e" "f"))]
 (match (vec-get v 0) [None 90 (Some s) (if (str-eq s "ab")
  (match result [None {expected} (Some w) (let [n (vec-len w)] {success})]) 92)]))"#,
            success = if index == "1" { "7" } else { "93" }
        )
    };
    balance("shared holder", &expr("1", "91"), &expr("-1", "7"));
}
