//! C-NEST, C-FOREIGN, C-Q18 and C-DIV-TRACE inspect public Trace fields.
mod helpers;
use helpers::e2e::{CrOutput, Cranelisp};
use helpers::marginal::{Child, MarginalPair};
const TRACE_READERS: &str = r#"
(import [primitives [*]])
(import [macros [SNil SCons]])
(defn id [x] x)
(defn count-name [wanted xs]
 (match xs [SNil 0 (SCons h t)
  (match h [(TraceCall n p r c ns)
   (add-i64 (if (str-eq n wanted) 1 0)
    (add-i64 (count-name wanted c) (count-name wanted t)))])]))
(defn unrecorded [tr expected]
 (match tr [(TraceCall n p r c ns)
  (if (str-eq n "::untraced::")
   (if (str-eq r expected) (match p [SNil (match c [SNil true (SCons h t) false]) (SCons h t) false]) false)
   false)]))
(defn recorded [tr]
 (match tr [(TraceCall n p r c ns) (str-eq n "::trace::")]))
"#;
fn capture(defs: &str, expression: &str, mode: &str) -> CrOutput {
    let source = format!("{TRACE_READERS}\n{defs}\n(defn main [] (pure {expression}))\n");
    let cr = Cranelisp::new().user(&source);
    match mode {
        "run" => cr.run("user.cl").output(),
        "link" => cr.link_then_run("user.cl").output(),
        _ => cr.stdin("(main)\n").output(),
    }
}
fn score(defs: &str, expression: &str, mode: &str) {
    let out = capture(defs, expression, mode);
    if mode == "repl" {
        out.assert_ok()
            .assert_stdout_contains(":primitives/Int 7\n");
    } else {
        assert_eq!(
            out.status.code(),
            Some(7),
            "{mode}: {}{}",
            out.stdout,
            out.stderr
        );
        if mode == "link" {
            assert!(out.linked_execution_elapsed.is_some());
        }
    }
}
fn nested(mode: &str, string: bool) {
    let (body, display) = if string {
        ("\"hello\"", "\"hello\"")
    } else {
        ("7", "7")
    };
    let defs = format!(
        r#"
(defn inside [a]
 (let [t (trace (id a))]
  (if (unrecorded t {expected}) (id 7) 91)))
"#,
        expected = format!("\"{}\"", display.replace('"', "\\\""))
    );
    score(
        &defs,
        &format!(
            r#"(let [t (trace (inside {body}))]
 (match t [(TraceCall n p r c ns)
  (if (recorded t) (if (str-eq r "7")
   (if (eq-i64 (count-name "user/id" c) 2) 7 92) 93) 94)]))"#
        ),
        mode,
    );
}
fn lexical(mode: &str) {
    score(
        "",
        r#"(let [t (trace (primitives/name (trace (id 7))))]
 (match t [(TraceCall n p r c ns)
  (if (recorded t) (if (str-eq r "\"::untraced::\"")
   (if (eq-i64 (count-name "user/id" c) 1) 7 91) 92) 93)]))"#,
        mode,
    );
}

// Mutual entry recursion admits both bindings to the spark path. B delays
// 200M iterations before entry while A does 4B; Q18's B then does 20B before C.
const FOREIGN: &str = r#"
(defn wait-a [n acc] (if (eq-i64 n 0) acc (wait-a (sub-i64 n 1) (add-i64 acc 1))))
(defn wait-b [n acc] (if (eq-i64 n 0) acc (wait-b (sub-i64 n 1) (add-i64 acc 1))))
(defn a-body [] (wait-a 4000000000 0))
(defn b-body [] "B")
(defn form-a [] (trace (a-body)))
(defn form-b [] (if (eq-i64 (wait-b 200000000 0) 200000000) (trace (b-body)) (trace "bad delay")))
(defn enter-a [n] (if (eq-i64 n 0) (form-a) (again-a (sub-i64 n 1))))
(defn again-a [n] (if (eq-i64 n 0) (form-a) (enter-a (sub-i64 n 1))))
(defn enter-b [n] (if (eq-i64 n 0) (form-b) (again-b (sub-i64 n 1))))
(defn again-b [n] (if (eq-i64 n 0) (form-b) (enter-b (sub-i64 n 1))))
"#;
fn foreign(mode: &str) {
    assert!(
        std::thread::available_parallelism().unwrap().get() >= 2,
        "fixture requires at least two workers"
    );
    score(
        FOREIGN,
        r#"(let [a (enter-a 3) b (enter-b 3)]
 (match a [(TraceCall an ap ar ac at)
  (match b [(TraceCall bn bp br bc bt)
   (if (recorded b) 98 (if (recorded a) (if (unrecorded b "\"B\"")
    (if (str-eq ar "4000000000")
     (if (eq-i64 (count-name "user/a-body" ac) 1)
      (if (eq-i64 (count-name "user/b-body" ac) 0) (if (eq-i64 (count-name "user/wait-a" ac) 1) (if (eq-i64 (count-name "user/wait-b" ac) 0) 7 96) 97) 91) 92) 93) 94) 95))])]))"#,
        mode,
    );
}
fn q18(mode: &str) {
    assert!(
        std::thread::available_parallelism().unwrap().get() >= 2,
        "fixture requires at least two workers"
    );
    let defs = q18_defs(true);
    score(
        &defs,
        r#"(let [a (enter-a 3) pair (enter-q-b 3)]
 (match pair [(Pair b d)
  (if (recorded b) 98
   (match b [(TraceCall bn bp br bc bt)
    (match (parse-int br) [None 90 (Some ct)
     (if (recorded a) (if (unrecorded b br)
      (if (gt-i64 ct -1) (if (gt-i64 (sub-i64 bt ct) (nanos a))
       (if (recorded d) (if (eq-i64 (count-name "user/id" (children d)) 1) 7 91) 92) 93) 94) 95) 96)])]))]))"#,
        mode,
    );
}
fn q18_defs(nested: bool) -> String {
    let c = if nested {
        r#"(match (trace (id "C")) [c (if (unrecorded c "\"C\"") (nanos c) -91)])"#
    } else {
        "0"
    };
    format!(
        r#"{FOREIGN}
(defn late-b []
 (if (eq-i64 (wait-b 20000000000 0) 20000000000)
  {c} -92))
(defn q-b []
 (if (eq-i64 (wait-b 200000000 0) 200000000)
  (match (trace (late-b)) [b (Pair b (trace (id 7)))])
  (Pair (trace -93) (trace -94))))
(defn enter-q-b [n] (if (eq-i64 n 0) (q-b) (again-q-b (sub-i64 n 1))))
(defn again-q-b [n] (if (eq-i64 n 0) (q-b) (enter-q-b (sub-i64 n 1))))
"#
    )
}
fn division(mode: &str) {
    score(
        "(defn quotient [a b] (div-i64 a b))",
        r#"(let [t (trace (quotient 7 2))]
 (match t [(TraceCall n p r c ns)
  (match c [SNil 91 (SCons f tail)
   (match f [(TraceCall fname fp fr fc ft)
    (match fc [SNil 92 (SCons d dt)
     (match d [(TraceCall dn dp dr dc dns)
      (if (str-eq dn "primitives/div-i64") (if (str-eq dr "(Option.Some 3)")
       (match dp [SNil 93 (SCons a at) (match at [SNil 94 (SCons b bt)
        (if (str-eq a "7") (if (str-eq b "2") 7 95) 96)])]) 97) 98)])])])])]))"#,
        mode,
    );
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6
#[test]
fn s126_trace_nested_lexical_run() {
    lexical("run");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6
#[test]
fn s126_trace_nested_lexical_link() {
    lexical("link");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6
#[test]
fn s126_trace_nested_lexical_repl() {
    lexical("repl");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6
#[test]
fn s126_trace_foreign_run() {
    foreign("run");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6
#[test]
fn s126_trace_foreign_link() {
    foreign("link");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6
#[test]
fn s126_trace_foreign_repl() {
    foreign("repl");
}

// spec: spec/04-expressions.md §4.12.5
#[test]
fn s126_trace_q18_run() {
    q18("run");
}

// spec: spec/04-expressions.md §4.12.5
#[test]
fn s126_trace_q18_link() {
    q18("link");
}

// spec: spec/04-expressions.md §4.12.5
#[test]
fn s126_trace_q18_repl() {
    q18("repl");
}

// spec: spec/04-expressions.md §4.12.3
#[test]
fn s126_trace_division_run() {
    division("run");
}

// spec: spec/04-expressions.md §4.12.3
#[test]
fn s126_trace_division_link() {
    division("link");
}

// spec: spec/04-expressions.md §4.12.3
#[test]
fn s126_trace_division_repl() {
    division("repl");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6
#[test]
fn s126_trace_nested_int_run() {
    nested("run", false);
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6
#[test]
fn s126_trace_nested_int_link() {
    nested("link", false);
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6
#[test]
fn s126_trace_nested_int_repl() {
    nested("repl", false);
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6
#[test]
fn s126_trace_nested_string_run() {
    nested("run", true);
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6
#[test]
fn s126_trace_nested_string_link() {
    nested("link", true);
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6
#[test]
fn s126_trace_nested_string_repl() {
    nested("repl", true);
}

// spec: spec/04-expressions.md §4.12.5; spec/12-runtime.md §12.3.1 — String inner-body ownership.
#[test]
fn s126_trace_nested_string_balance() {
    let program = |inner: &str| {
        format!("{TRACE_READERS}\n(defn main [] (pure (let [t (trace {inner})] 7)))\n")
    };
    let m = MarginalPair::new(
        "nested String",
        Child::new(&program("(id (str-concat \"a\" \"b\"))")),
        Child::new(&program("(trace (id (str-concat \"a\" \"b\")))")),
    )
    .measure();
    assert_eq!(m.control().exit_code(), Some(7), "{}", m.report());
    assert_eq!(m.subject().exit_code(), Some(7), "{}", m.report());
    m.assert_balanced("nested String");
}

// spec: spec/04-expressions.md §4.12.6 — C-FOREIGN workload margin control.
#[test]
fn s126_trace_work_margin_control() {
    let source = format!("{TRACE_READERS}\n{FOREIGN}\n");
    let out = Cranelisp::new()
        .user(&source)
        .stdin("(nanos (trace (a-body)))\n(nanos (trace (wait-b 200000000 0)))\n")
        .output()
        .assert_ok();
    let numbers: Vec<i64> = out
        .stdout
        .lines()
        .filter_map(|l| {
            l.split_once(":primitives/Int ")
                .and_then(|(_, v)| v.trim().parse().ok())
        })
        .collect();
    assert_eq!(numbers.len(), 2, "{}{}", out.stdout, out.stderr);
    eprintln!(
        "C-FOREIGN A={} ns, delay={} ns, ratio={}",
        numbers[0],
        numbers[1],
        numbers[0] / numbers[1].max(1)
    );
    assert!(
        numbers[1] >= 20_000_000 && numbers[0] >= 10 * numbers[1],
        "overlap fixture margin: {numbers:?}"
    );
}

// spec: spec/04-expressions.md §4.12.6 — foreign and Q18 entry twins actually overlap.
#[test]
fn s126_trace_overlap_control() {
    // Removing only C lets the Q18 twin observe B's entry without a later
    // trace overwriting the root that the old unbracketed runtime returns.
    for (defs, b, project) in [
        (FOREIGN.to_owned(), "(enter-b 3)", "b"),
        (
            q18_defs(false),
            "(enter-q-b 3)",
            "(match b [(Pair tr d) tr])",
        ),
    ] {
        let defs = format!(
            r#"{defs}
(defn roots [a b] (Pair (name a) (name {project})))
(defn overlap [a b] (match (roots a b) [(Pair an bn)
 (if (str-eq an "::trace::")
  (if (str-eq bn "::trace::") 98
   (if (str-eq bn "::skipped::") 7 (if (str-eq bn "::untraced::") 7 96))) 97)]))"#
        );
        for mode in ["run", "link", "repl"] {
            score(&defs, &format!("(overlap (enter-a 3) {b})"), mode);
        }
        let out = Cranelisp::new()
            .user(&format!("{TRACE_READERS}\n{defs}"))
            .stdin(&format!("(roots (enter-a 3) {b})\n"))
            .output()
            .assert_ok();
        assert!(
            out.stdout.contains(r#"(Pair "::trace::" "::skipped::")"#)
                || out.stdout.contains(r#"(Pair "::trace::" "::untraced::")"#),
            "overlap witness: {}{}",
            out.stdout,
            out.stderr
        );
        eprintln!("{b} overlap witness: {}", out.stdout);
    }
}

const REENTER: &str = r#"
(defn f [n]
 (trace (if (eq-i64 n 0) (id 42)
  (let [t (f (sub-i64 n 1))] (if (unrecorded t "42") (id 42) 91)))))
"#;
const REENTER_TWIN: &str = r#"
(defn f0 [] (trace (id 42)))
(defn f1 [] (trace (let [t (f0)] (if (unrecorded t "42") (id 42) 91))))
(defn f2 [] (trace (let [t (f1)] (if (unrecorded t "42") (id 42) 91))))
"#;

fn reenter_result(call: &str, twin: bool, depth: bool) -> String {
    let frames = if depth {
        "true".to_string()
    } else if twin {
        r#"(if (eq-i64 (count-name "user/f1" c) 1) (eq-i64 (count-name "user/f0" c) 1) false)"#
            .to_string()
    } else {
        r#"(eq-i64 (count-name "user/f" c) 2)"#.to_string()
    };
    format!(
        r#"(match {call} [(TraceCall n p r c ns)
 (if (str-eq n "::trace::")
  (match p [SNil (if (str-eq r "42")
   (if {frames} (if (eq-i64 (count-name "user/id" c) {ids}) 7 95) 94) 93)
   (SCons h t) 92]) 91)])"#,
        ids = if depth { 1 } else { 3 }
    )
}

fn reenter_capture(defs: &str, expression: &str, mode: &str) {
    use std::time::Duration;
    let source = format!("{TRACE_READERS}\n{defs}\n(defn main [] (pure {expression}))\n");
    let cr = Cranelisp::new()
        .user(&source)
        .timeout(Duration::from_secs(10));
    let cr = match mode {
        "run" => cr.run("user.cl"),
        "link" => cr.link_then_run("user.cl"),
        _ => cr.stdin("(main)\n"),
    };
    let out = cr
        .try_output()
        .unwrap_or_else(|e| panic!("C-REENTER clause 1, {mode}: {e}"));
    eprintln!(
        "C-REENTER {mode}: ending={}, stderr={}",
        out.status, out.stderr
    );
    if mode == "repl" {
        assert!(
            out.status.success(),
            "C-REENTER clause 1, {mode}: ending={}, stderr={}",
            out.status,
            out.stderr
        );
        assert!(
            out.stdout.contains(":primitives/Int 7\n"),
            "C-REENTER clauses 2–4, {mode}: {}{}",
            out.stdout,
            out.stderr
        );
    } else {
        assert_eq!(
            out.status.code(),
            Some(7),
            "C-REENTER clause 1 (or field score 91–95), {mode}: ending={}, stdout={}, stderr={}",
            out.status,
            out.stdout,
            out.stderr
        );
        if mode == "link" {
            assert!(out.linked_execution_elapsed.is_some());
        }
    }
}

fn reenter(mode: &str, case: &str) {
    let (defs, expr) = match case {
        "depth" => (REENTER, reenter_result("(f 0)", false, true)),
        "twin" => (REENTER_TWIN, reenter_result("(f2)", true, false)),
        "reuse" => {
            let result = reenter_result("(f 2)", false, false);
            (REENTER, format!("(if (eq-i64 {result} 7) {result} 96)"))
        }
        _ => (REENTER, reenter_result("(f 2)", false, false)),
    };
    reenter_capture(defs, &expr, mode);
}

// Re-entering the same site formerly overwrote its saved wrapper slots.
// spec: spec/04-expressions.md §4.12.5; §4.12.6 — C-REENTER subject.
// defect: class=activation-state-overwrite locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S126 owner=/dev fixed=S126/d9f9515a
#[test]
fn s126_trace_reenter_subject_run() {
    reenter("run", "subject");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6 — C-REENTER subject.
// defect: class=activation-state-overwrite locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S126 owner=/dev fixed=S126/d9f9515a
#[test]
fn s126_trace_reenter_subject_link() {
    reenter("link", "subject");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6 — C-REENTER subject.
// defect: class=activation-state-overwrite locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S126 owner=/dev fixed=S126/d9f9515a
#[test]
fn s126_trace_reenter_subject_repl() {
    reenter("repl", "subject");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6 — C-REENTER depth.
#[test]
fn s126_trace_reenter_depth_run() {
    reenter("run", "depth");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6 — C-REENTER depth.
#[test]
fn s126_trace_reenter_depth_link() {
    reenter("link", "depth");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6 — C-REENTER depth.
#[test]
fn s126_trace_reenter_depth_repl() {
    reenter("repl", "depth");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6 — C-REENTER twin.
#[test]
fn s126_trace_reenter_twin_run() {
    reenter("run", "twin");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6 — C-REENTER twin.
#[test]
fn s126_trace_reenter_twin_link() {
    reenter("link", "twin");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6 — C-REENTER twin.
#[test]
fn s126_trace_reenter_twin_repl() {
    reenter("repl", "twin");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6 — C-REENTER reuse.
// defect: class=activation-state-overwrite locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S126 owner=/dev fixed=S126/d9f9515a
#[test]
fn s126_trace_reenter_reuse_run() {
    reenter("run", "reuse");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6 — C-REENTER reuse.
// defect: class=activation-state-overwrite locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S126 owner=/dev fixed=S126/d9f9515a
#[test]
fn s126_trace_reenter_reuse_link() {
    reenter("link", "reuse");
}

// spec: spec/04-expressions.md §4.12.5; §4.12.6 — C-REENTER reuse.
// defect: class=activation-state-overwrite locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S126 owner=/dev fixed=S126/d9f9515a
#[test]
fn s126_trace_reenter_reuse_repl() {
    reenter("repl", "reuse");
}

// spec: spec/04-expressions.md §4.12.5; spec/12-runtime.md §12.3.1 — C-REENTER balance.
// defect: class=activation-state-overwrite locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S126 owner=/dev fixed=S126/d9f9515a
#[test]
fn s126_trace_reenter_balance_run() {
    // Require the subject's value before reading allocator counters: an abort
    // has no counters and is the ending clause, not a balance measurement.
    reenter_capture(REENTER_TWIN, &reenter_result("(f2)", true, false), "run");
    reenter_capture(REENTER, &reenter_result("(f 2)", false, false), "run");
    let program =
        |defs: &str, expr: &str| format!("{TRACE_READERS}\n{defs}\n(defn main [] (pure {expr}))\n");
    let m = MarginalPair::new(
        "C-REENTER",
        Child::new(&program(REENTER_TWIN, &reenter_result("(f2)", true, false))),
        Child::new(&program(REENTER, &reenter_result("(f 2)", false, false))),
    )
    .timeout(std::time::Duration::from_secs(10))
    .measure();
    assert_eq!(m.control().exit_code(), Some(7), "{}", m.report());
    assert_eq!(
        m.subject().exit_code(),
        Some(7),
        "C-REENTER clause 1: {}",
        m.report()
    );
    m.assert_balanced("C-REENTER");
}

// Both sparkable entry functions reach this single form. A's id call occurs
// after B has entered and left it, while A still owns the recording.
const REENTER_FOREIGN: &str = r#"
(defn wait-a [n acc] (if (eq-i64 n 0) acc (wait-a (sub-i64 n 1) (add-i64 acc 1))))
(defn wait-b [n acc] (if (eq-i64 n 0) acc (wait-b (sub-i64 n 1) (add-i64 acc 1))))
(defn a-body [] (if (eq-i64 (wait-a 4000000000 0) 4000000000) (id "A") "bad A"))
(defn b-body [] "B")
(defn shared-form [which] (trace (if (eq-i64 which 0) (a-body) (b-body))))
(defn enter-a [n] (if (eq-i64 n 0) (shared-form 0) (again-a (sub-i64 n 1))))
(defn again-a [n] (if (eq-i64 n 0) (shared-form 0) (enter-a (sub-i64 n 1))))
(defn delayed-b [] (if (eq-i64 (wait-b 200000000 0) 200000000) (shared-form 1) (trace "bad delay")))
(defn enter-b [n] (if (eq-i64 n 0) (delayed-b) (again-b (sub-i64 n 1))))
(defn again-b [n] (if (eq-i64 n 0) (delayed-b) (enter-b (sub-i64 n 1))))
"#;

// spec: spec/04-expressions.md §4.12.5; §4.12.6 — C-REENTER another thread.
// defect: class=activation-state-overwrite locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S126 owner=/dev fixed=S126/d9f9515a
#[test]
fn s126_trace_reenter_other_thread_run() {
    assert!(std::thread::available_parallelism().unwrap().get() >= 2);
    reenter_capture(
        REENTER_FOREIGN,
        r#"(let [a (enter-a 3) b (enter-b 3)]
 (match a [(TraceCall n p r c ns)
  (if (recorded a) (match p [SNil
   (if (str-eq r "\"A\"") (if (unrecorded b "\"B\"")
    (if (eq-i64 (count-name "user/a-body" c) 1)
     (if (eq-i64 (count-name "user/id" c) 1)
      (if (eq-i64 (count-name "user/wait-a" c) 1)
       (if (eq-i64 (count-name "user/b-body" c) 0)
        (if (eq-i64 (count-name "user/wait-b" c) 0) 7 97) 96) 95) 94) 93) 92) 91)
   (SCons h t) 98]) 99)]))"#,
        "run",
    );
}

// spec: spec/04-expressions.md §4.12.6 — C-REENTER other-thread workload margins.
#[test]
fn s126_trace_reenter_work_margin_control() {
    let out = Cranelisp::new()
        .user(&format!("{TRACE_READERS}\n{REENTER_FOREIGN}"))
        .stdin("(nanos (trace (a-body)))\n(nanos (trace (wait-b 200000000 0)))\n")
        .output()
        .assert_ok();
    let values: Vec<i64> = out
        .stdout
        .lines()
        .filter_map(|line| {
            line.split_once(":primitives/Int ")
                .and_then(|(_, n)| n.trim().parse().ok())
        })
        .collect();
    assert_eq!(values.len(), 2, "{}{}", out.stdout, out.stderr);
    eprintln!(
        "C-REENTER margin: A={} ns, B delay={} ns, ratio={}",
        values[0],
        values[1],
        values[0] as f64 / values[1].max(1) as f64
    );
    assert!(
        values[1] >= 20_000_000 && values[0] >= 10 * values[1],
        "C-REENTER overlap margin: {values:?}"
    );
}

// spec: tests/plan/s126-evidence-delta.md §11.3 — C-REENTER bound retains child stderr.
#[test]
fn s126_trace_reenter_bound_retains_stderr() {
    use helpers::e2e::CrError;
    use std::time::Duration;
    let source = |n| {
        format!(
            r#"
(import [primitives [*]])
(defn spin [n] (if (eq-i64 n 0) 7 (spin n)))
(defn main [] (pure (spin {n})))
"#
        )
    };
    for mode in ["run", "repl", "link"] {
        for n in [0, 1] {
            let cr = Cranelisp::new()
                .user(&source(n))
                .env("CRANELISP_CODEGEN_DUMP", "*")
                .timeout(Duration::from_secs(2));
            let cr = match mode {
                "run" => cr.run("user.cl"),
                "link" => cr.link_then_run("user.cl"),
                _ => cr.stdin("(main)\n"),
            };
            match (n, cr.try_output()) {
                (0, Ok(out)) => {
                    assert_eq!(
                        out.status.code(),
                        Some(if mode == "repl" { 0 } else { 7 }),
                        "{mode}: {}{}",
                        out.stdout,
                        out.stderr
                    );
                    assert!(
                        out.stderr.contains("; === CLIF user::spin ==="),
                        "{}",
                        out.stderr
                    );
                }
                (1, Err(CrError::TimeoutCaptured { duration, stderr })) => {
                    assert_eq!(duration, Duration::from_secs(2));
                    if mode != "link" {
                        assert!(
                            stderr.contains("; === CLIF user::spin ==="),
                            "{mode}: lost stderr: {stderr}"
                        );
                    }
                }
                (_, Err(e)) => panic!("{mode}, spin {n}: unexpected ending: {e}"),
                (_, Ok(out)) => panic!("{mode}, spin {n}: expected the bound, got {}", out.status),
            }
        }
    }
}

// spec: spec/04-expressions.md §4.12.3 — C-TRACE-REDEF (condition 24).
#[test]
fn s126_trace_redefined_callee_uses_current_body_repl() {
    let out = Cranelisp::new()
        .user(&format!(
            "{TRACE_READERS}\n(defn g [x] (add-i64 x 1))\n(defn f [x] (trace (g x)))\n"
        ))
        .stdin_lines(&[
            r#"(match (f 10) [(TraceCall n p r c ns) r])"#,
            "(defn g [x] (add-i64 x 100))",
            r#"(match (f 10) [(TraceCall n p r c ns)
 (if (eq-i64 (count-name "user/g" c) 1)
  (match c [SNil "missing g frame" (SCons frame tail)
   (match frame [(TraceCall gn gp gr gc gt)
    (if (str-eq gn "user/g")
     (if (str-eq gr "110") r "stale g frame") "wrong frame")])])
  "wrong g frame count")])"#,
            "(g 10)",
        ])
        .output()
        .assert_ok();
    let readings: Vec<&str> = out
        .stdout
        .lines()
        .filter_map(|line| line.split_once(":primitives/").map(|(_, value)| value))
        .collect();
    eprintln!("C-TRACE-REDEF: {readings:?}");
    assert_eq!(
        readings,
        [r#"String "11""#, r#"String "110""#, "Int 110"],
        "C-TRACE-REDEF clauses: {}{}",
        out.stdout,
        out.stderr
    );
}
