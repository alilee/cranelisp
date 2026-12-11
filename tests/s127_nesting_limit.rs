mod helpers;
use helpers::e2e::{COMPILATION_NESTING_LIMIT, CrOutput, Cranelisp, PreludeVariant};

fn nested(open: &str, leaf: &str, close: &str, depth: usize) -> String {
    format!("{}{}{}", open.repeat(depth), leaf, close.repeat(depth))
}

fn run_expr(expr: &str, mode: &str) -> CrOutput {
    let source = format!(
        "{}\n\n(defn main [] (primitives/pure (let [v {expr}] 42)))\n",
        "; located deep form"
    );
    let c = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("deep.cl", &source);
    match mode {
        "run" => c.run("deep.cl").output(),
        "link" => c.link_then_run("deep.cl").output(),
        "repl" => c
            .stdin(&format!("{expr}\n(primitives/add-i64 20 22)\n"))
            .output(),
        _ => unreachable!(),
    }
}

fn limit_message(text: &str) {
    assert!(
        text.contains(&COMPILATION_NESTING_LIMIT.to_string()),
        "limit value: {text}"
    );
    assert!(
        !text.contains("macro expansion depth limit"),
        "one compilation limit: {text}"
    );
}

fn located_refusal(out: &CrOutput, mode: &str) {
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(!text.contains("stack exhausted"), "{text}");
    assert_eq!(
        out.status.code(),
        Some(if mode == "repl" { 0 } else { 1 }),
        "{text}"
    );
    assert!(
        text.to_lowercase().contains("error") && text.to_lowercase().contains("nest"),
        "{text}"
    );
    if mode == "repl" {
        assert!(
            text.contains(":primitives/Int 42"),
            "following turn must evaluate: {text}"
        );
    } else {
        assert!(
            text.contains("deep.cl:3:") || (text.contains("deep.cl") && text.contains("3 |")),
            "third-line location: {text}"
        );
    }
}

fn check_nesting_limit_boundary(mode: &str) {
    let mut last_good = None;
    let mut refused = false;
    for depth in COMPILATION_NESTING_LIMIT - 8..=COMPILATION_NESTING_LIMIT + 1 {
        let out = run_expr(&nested("(primitives/add-i64 0 ", "42", ")", depth), mode);
        let text = format!("{}{}", out.stdout, out.stderr);
        let good = if mode == "repl" {
            !text.to_lowercase().contains("error")
                && text.matches(":primitives/Int 42").count() == 2
        } else {
            out.status.code() == Some(42)
        };
        if good {
            assert!(!refused, "non-monotonic boundary at {depth}: {text}");
            last_good = Some(depth);
        } else {
            located_refusal(&out, mode);
            limit_message(&text);
            refused = true;
        }
    }
    assert!(
        last_good.is_some() && refused,
        "{mode}: boundary must fall within N-8..N+1, last good {last_good:?}"
    );
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53 boundary, location and survival.
#[test]
fn nesting_limit_boundary() {
    check_nesting_limit_boundary("run");
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53 boundary, location and survival.
#[test]
fn nesting_limit_boundary_link() {
    check_nesting_limit_boundary("link");
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53 boundary, location and survival.
#[test]
fn nesting_limit_boundary_repl() {
    check_nesting_limit_boundary("repl");
}

fn check_nesting_far_beyond_limit_refused(depth: usize) {
    located_refusal(
        &run_expr(&nested("(primitives/add-i64 0 ", "42", ")", depth), "run"),
        "run",
    );
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, very deep reader input.
#[test]
fn nesting_far_beyond_limit_refused() {
    check_nesting_far_beyond_limit_refused(100 * COMPILATION_NESTING_LIMIT);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, very deep reader input.
#[test]
fn nesting_far_beyond_limit_refused_200000() {
    check_nesting_far_beyond_limit_refused(200_000);
}

fn check_nesting_limit_each_shape(depth: usize, selected: usize) {
    let shapes = [
        nested("[", "42", "]", depth),
        format!("'{}", nested("(", "42", ")", depth)),
        nested("(let [x 0] ", "42", ")", depth),
        nested("(fn [:primitives/Int x] ", "42", ")", depth),
        nested("(primitives/Vec ", "primitives/Int", ")", depth),
    ];
    for (shape, expr) in shapes.iter().enumerate().filter(|(i, _)| *i == selected) {
        let out = if shape == 4 {
            Cranelisp::new().with_prelude(PreludeVariant::None)
                .file("deep.cl", &format!("; annotation alone\n\n(defn unused [:{expr} x] 0)\n(defn main [] (primitives/pure 42))\n"))
                .run("deep.cl").output()
        } else {
            run_expr(expr, "run")
        };
        if depth <= 100 {
            assert_eq!(
                out.status.code(),
                Some(42),
                "shape {shape}: {}{}",
                out.stdout,
                out.stderr
            );
        } else {
            located_refusal(&out, "run");
        }
    }
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, syntax-shape boundary.
// defect: class=input-depth-stack-exhaustion locus=crates/cranelisp-typecheck/src/infer.rs::infer_expr found=S124 owner=/dev — stage provisional
#[test]
fn nesting_limit_each_shape_vector_within() {
    check_nesting_limit_each_shape(100, 0);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, syntax-shape boundary.
#[test]
fn nesting_limit_each_shape_vector_beyond() {
    check_nesting_limit_each_shape(4 * COMPILATION_NESTING_LIMIT, 0);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, syntax-shape boundary.
// defect: class=input-depth-stack-exhaustion locus=crates/cranelisp-typecheck/src/infer.rs::infer_expr found=S124 owner=/dev — stage provisional
#[test]
fn nesting_limit_each_shape_quote_within() {
    check_nesting_limit_each_shape(100, 1);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, syntax-shape boundary.
#[test]
fn nesting_limit_each_shape_quote_beyond() {
    check_nesting_limit_each_shape(4 * COMPILATION_NESTING_LIMIT, 1);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, syntax-shape boundary.
// defect: class=input-depth-stack-exhaustion locus=crates/cranelisp-typecheck/src/infer.rs::infer_expr found=S124 owner=/dev — stage provisional
#[test]
fn nesting_limit_each_shape_let_within() {
    check_nesting_limit_each_shape(100, 2);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, syntax-shape boundary.
#[test]
fn nesting_limit_each_shape_let_beyond() {
    check_nesting_limit_each_shape(4 * COMPILATION_NESTING_LIMIT, 2);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, syntax-shape boundary.
// defect: class=input-depth-stack-exhaustion locus=crates/cranelisp-typecheck/src/infer.rs::infer_expr found=S124 owner=/dev — stage provisional
#[test]
fn nesting_limit_each_shape_fn_within() {
    check_nesting_limit_each_shape(100, 3);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, syntax-shape boundary.
#[test]
fn nesting_limit_each_shape_fn_beyond() {
    check_nesting_limit_each_shape(4 * COMPILATION_NESTING_LIMIT, 3);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, syntax-shape boundary.
#[test]
fn nesting_limit_each_shape_annotation_within() {
    check_nesting_limit_each_shape(100, 4);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, syntax-shape boundary.
#[test]
fn nesting_limit_each_shape_annotation_beyond() {
    check_nesting_limit_each_shape(4 * COMPILATION_NESTING_LIMIT, 4);
}

fn check_nesting_limit_expanded_code(count: usize, levels: usize, splice: bool) {
    // Each macro is shallow; their composition creates the deep tree after reading.
    let mut source = String::from("(defmacro level0 [x] x)\n");
    for n in 1..=count {
        let template = nested(
            "(primitives/add-i64 0 ",
            &format!("(level{} ~x)", n - 1),
            ")",
            levels,
        );
        source.push_str(&format!("(defmacro level{n} [x] `{template})\n"));
    }
    if splice {
        source.push_str("(defmacro below [& xs] `(primitives/add-i64 0 ~@xs))\n");
    }
    let call = if splice {
        format!("(below (level{count} 42))")
    } else {
        format!("(level{count} 42)")
    };
    let call_line = source.lines().count() + 1;
    source.push_str(&format!("(defn main [] (primitives/pure {call}))\n"));
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("expanded.cl", &source)
        .run("expanded.cl")
        .output();
    let text = format!("{}{}", out.stdout, out.stderr);
    if count * levels <= COMPILATION_NESTING_LIMIT {
        assert_eq!(out.status.code(), Some(42), "{text}");
    } else {
        assert_eq!(out.status.code(), Some(1), "{text}");
        limit_message(&text);
        assert!(
            text.to_lowercase().contains("nest")
                && (text.contains(&format!("expanded.cl:{call_line}:"))
                    || text.contains(&format!("{call_line} |"))),
            "macro call location: {text}"
        );
        assert!(!text.contains("stack exhausted"), "{text}");
    }
}

// spec: spec/09-macros.md §9.3 — expansion location.
// spec: spec/appendix-c-nfr.md §C.7 — condition 53 expanded-code limit.
#[test]
fn nesting_limit_expanded_code() {
    check_nesting_limit_expanded_code(66, 8, false);
}

// spec: spec/09-macros.md §9.3 — expansion location.
// spec: spec/appendix-c-nfr.md §C.7 — condition 53 expanded-code limit.
#[test]
fn nesting_limit_expanded_code_spliced() {
    check_nesting_limit_expanded_code(66, 8, true);
}

// spec: spec/09-macros.md §9.3 — expansion location.
// spec: spec/appendix-c-nfr.md §C.7 — condition 53 expanded-code limit.
// defect: class=input-depth-stack-exhaustion locus=crates/cranelisp-typecheck/src/infer.rs::infer_expr found=S124 owner=/dev — stage provisional
#[test]
fn nesting_limit_expanded_code_within_control() {
    check_nesting_limit_expanded_code(12, 8, false);
}

// spec: spec/09-macros.md §9.3 — expansion location.
// spec: spec/appendix-c-nfr.md §C.7 — condition 53 expanded-code limit.
// defect: class=input-depth-stack-exhaustion locus=crates/cranelisp-typecheck/src/infer.rs::infer_expr found=S124 owner=/dev — stage provisional
#[test]
fn nesting_limit_expanded_code_spliced_within_control() {
    check_nesting_limit_expanded_code(12, 8, true);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53; REPL dependency worker survives.
#[test]
fn nesting_over_limit_file_imported_repl() {
    let source = format!(
        "(defn f [] {})\n",
        nested(
            "(primitives/add-i64 0 ",
            "42",
            ")",
            4 * COMPILATION_NESTING_LIMIT
        )
    );
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("deep.cl", &source)
        .stdin("(import [deep [f]])\n(primitives/add-i64 20 22)\n")
        .output();
    let text = format!("{}{}", out.stdout, out.stderr);
    located_refusal(&out, "repl");
    assert!(text.contains("deep.cl"), "{text}");
}

fn check_flat_quoted_list_never_ends_process(length: usize) {
    let out = run_expr(&format!("'({})", "0 ".repeat(length)), "run");
    if length == 400 || out.status.code() == Some(42) {
        assert_eq!(out.status.code(), Some(42), "{}{}", out.stdout, out.stderr);
    } else {
        located_refusal(&out, "run");
    }
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, flat quote lowering.
// defect: class=input-depth-stack-exhaustion locus=crates/cranelisp-typecheck/src/infer.rs::infer_expr found=S124 owner=/dev — stage provisional
#[test]
fn flat_quoted_list_never_ends_process() {
    check_flat_quoted_list_never_ends_process(400);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, flat quote lowering.
#[test]
fn flat_quoted_list_never_ends_process_3000() {
    check_flat_quoted_list_never_ends_process(3000);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53 diagnostic observer, breadth is not nesting.
#[test]
fn breadth_within_limit_compiles() {
    let bindings = (0..2000).map(|n| format!("x{n} {n} ")).collect::<String>();
    for expr in [
        format!("(let [{bindings}] 42)"),
        format!("[{}]", "42 ".repeat(5000)),
    ] {
        run_expr(&expr, "run").assert_exit(42);
    }
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53 shallow syntax control for vector.
#[test]
fn nesting_limit_each_shape_vector_shallow_control() {
    check_nesting_limit_each_shape(4, 0);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53 shallow syntax control for quote.
#[test]
fn nesting_limit_each_shape_quote_shallow_control() {
    check_nesting_limit_each_shape(4, 1);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53 shallow syntax control for let.
#[test]
fn nesting_limit_each_shape_let_shallow_control() {
    check_nesting_limit_each_shape(4, 2);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53 shallow syntax control for fn.
#[test]
fn nesting_limit_each_shape_fn_shallow_control() {
    check_nesting_limit_each_shape(4, 3);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53 shallow syntax control for annotation.
#[test]
fn nesting_limit_each_shape_annotation_shallow_control() {
    check_nesting_limit_each_shape(4, 4);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53 shallow macro control.
#[test]
fn nesting_limit_expanded_code_shallow_control() {
    check_nesting_limit_expanded_code(4, 1, false);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53 shallow spliced macro control.
#[test]
fn nesting_limit_expanded_code_spliced_shallow_control() {
    check_nesting_limit_expanded_code(4, 1, true);
}

fn check_macro_result(depth: usize) {
    let helper = "(defn build [n acc] (if (primitives/le-i64 n 0) acc (build (primitives/sub-i64 n 1) (macros/SexpList (macros/SCons (macros/SexpSym \"primitives/add-i64\") (macros/SCons (macros/SexpInt 0) (macros/SCons acc macros/SNil)))))))";
    let out = Cranelisp::new().with_prelude(PreludeVariant::None)
        .file("builder.cl", helper)
        .file("deep.cl", &format!("(import [builder [build]])\n(defmacro deep [] (build {depth} (macros/SexpInt 42)))\n(defn main [] (primitives/pure (deep)))\n"))
        .run("deep.cl").output();
    let text = format!("{}{}", out.stdout, out.stderr);
    if depth <= 100 {
        out.assert_exit(42);
    } else {
        located_refusal(&out, "run");
        limit_message(&text);
    }
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, shallow iterative macro result control.
#[test]
fn s127_nesting_macro_result_shallow_control() {
    check_macro_result(4);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, within-limit iterative macro result.
// defect: class=input-depth-stack-exhaustion locus=crates/cranelisp-typecheck/src/infer.rs::infer_expr found=S124 owner=/dev — stage provisional
#[test]
fn s127_nesting_macro_result_within() {
    check_macro_result(100);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, expanded nesting counted and located.
#[test]
fn s127_nesting_macro_result_beyond() {
    check_macro_result(4 * COMPILATION_NESTING_LIMIT);
}

// spec: spec/appendix-c-nfr.md §C.7 — condition 53, rejected expansion survives release.
#[test]
fn s127_nesting_macro_result_200000() {
    check_macro_result(200_000);
}

// spec: spec/appendix-c-nfr.md §C.7 — /type agrees with evaluation at the nesting boundary.
// spec: repl/spec/03-slash-commands.md §3.1 — /type reports the expression type.
// spec: repl/spec/05-error-presentation.md §5.1 — refusal is located and the next turn survives.
#[test]
fn type_command_on_deep_nesting() {
    for depth in [
        COMPILATION_NESTING_LIMIT - 1,
        COMPILATION_NESTING_LIMIT,
        COMPILATION_NESTING_LIMIT + 1,
        100 * COMPILATION_NESTING_LIMIT,
    ] {
        let expr = nested("(primitives/add-i64 0 ", "37", ")", depth);
        let query = Cranelisp::new()
            .with_prelude(PreludeVariant::None)
            .stdin(&format!("/type {expr}\n(primitives/add-i64 20 22)\n"))
            .output();
        let evaluated = Cranelisp::new()
            .with_prelude(PreludeVariant::None)
            .stdin(&format!("{expr}\n(primitives/add-i64 20 22)\n"))
            .output();
        for out in [&query, &evaluated] {
            let text = format!("{}{}", out.stdout, out.stderr);
            assert_eq!(out.status.code(), Some(0), "depth {depth}: {text}");
            assert!(
                text.contains(":primitives/Int 42") && !text.contains("stack exhausted"),
                "surviving turn at {depth}: {text}"
            );
        }
        let typed = query
            .stdout
            .lines()
            .any(|line| line.ends_with(":primitives/Int"));
        let value = evaluated
            .stdout
            .lines()
            .any(|line| line.ends_with(":primitives/Int 37"));
        assert_eq!(
            typed, value,
            "depth {depth}: /type {}{}; eval {}{}",
            query.stdout, query.stderr, evaluated.stdout, evaluated.stderr
        );
        for out in [&query, &evaluated] {
            let text = format!("{}{}", out.stdout, out.stderr);
            if typed {
                assert!(!text.to_lowercase().contains("error"), "{text}");
            } else {
                limit_message(&text);
                assert!(
                    text.to_lowercase().contains("error") && text.to_lowercase().contains("nest"),
                    "{text}"
                );
                assert!(
                    ::regex::Regex::new(r"(?:at |span[^0-9]*)([0-9]+)\.\.([0-9]+)")
                        .unwrap()
                        .captures_iter(&text)
                        .any(|span| span[1] != span[2]),
                    "nonempty source span: {text}"
                );
            }
        }
    }
}

fn exact_boundary(mode: &str) {
    let mut failures = Vec::new();
    let allowed = if mode == "repl" {
        COMPILATION_NESTING_LIMIT
    } else {
        COMPILATION_NESTING_LIMIT - 1
    };
    for depth in [allowed, allowed + 1] {
        let expr = nested("(primitives/add-i64 0 ", "37", ")", depth);
        let c = Cranelisp::new().with_prelude(PreludeVariant::None);
        let out = if mode == "repl" {
            c.stdin(&format!("{expr}\n42\n")).output()
        } else {
            c.file(
                "deep.cl",
                &format!(
                    "; exact defn body boundary\n\n(defn f [] {expr})\n(defn main [] (primitives/pure (f)))\n"
                ),
            )
            .run("deep.cl")
            .output()
        };
        let text = format!("{}{}", out.stdout, out.stderr);
        if depth == allowed {
            let good = if mode == "repl" {
                out.status.code() == Some(0)
                    && text.contains(":primitives/Int 37")
                    && text.contains(":primitives/Int 42")
            } else {
                out.status.code() == Some(37)
            };
            if !good || text.to_lowercase().contains("error") {
                failures.push(format!("{depth} must evaluate: {text}"));
            }
        } else {
            located_refusal(&out, mode);
            limit_message(&text);
            assert!(
                !text.contains(":primitives/Int 37"),
                "refused expression ran: {text}"
            );
            if mode == "repl" {
                assert!(
                    ::regex::Regex::new(r"(?:at |span[^0-9]*)([0-9]+)\.\.([0-9]+)")
                        .unwrap()
                        .captures_iter(&text)
                        .any(|span| span[1] != span[2]),
                    "{text}"
                );
            }
        }
        assert!(!text.contains("stack exhausted"), "{text}");
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// spec: spec/appendix-c-nfr.md §C.7 — NL-1 counts defn at level 1: a body of 511 applications compiles, 512 is refused.
// defect: class=wrong-reject locus=src/ found=S127 owner=/dev fixed=S127
#[test]
fn nesting_limit_exact_boundary() {
    exact_boundary("run");
}

// spec: spec/appendix-c-nfr.md §C.7 — NL-1 admits 512 bare REPL applications and refuses 513 with a source span.
// defect: class=wrong-reject locus=src/ found=S127 owner=/dev fixed=S127
#[test]
fn nesting_limit_exact_boundary_repl() {
    exact_boundary("repl");
}
