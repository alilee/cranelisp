//! Scalar-indexed string conditions C-STR-LEN through C-REPLACE.
mod helpers;
use helpers::e2e::Cranelisp;
const STRINGS: [&str; 7] = [
    "",
    "abc",
    "aé日😀",
    "😀a",
    "e\u{0301}",
    "\u{1f469}\u{200d}\u{1f4bb}",
    "\u{1f1e6}\u{1f1fa}",
];
fn quoted(s: &str) -> String {
    format!("\"{s}\"")
}
fn check(defs: &str, clause: &str, mode: &str) {
    let source =
        format!("(import [primitives [*]])\n{defs}\n(defn main [] (pure (if {clause} 7 91)))\n");
    let cr = Cranelisp::new().user(&source);
    let out = match mode {
        "run" => cr.run("user.cl").output(),
        "link" => cr.link_then_run("user.cl").output(),
        _ => cr.stdin("(main)\n").output(),
    };
    if mode == "repl" {
        out.assert_ok()
            .assert_stdout_contains(":primitives/Int 7\n");
    } else {
        assert_eq!(
            out.status.code(),
            Some(7),
            "{mode}, {clause}: {}{}",
            out.stdout,
            out.stderr
        );
        if mode == "link" {
            assert!(out.linked_execution_elapsed.is_some());
        }
    }
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_str_len_0_run() {
    check(
        "",
        &format!("(eq-i64 (str-len {}) 0)", quoted(STRINGS[0])),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_str_len_1_run() {
    check(
        "",
        &format!("(eq-i64 (str-len {}) 3)", quoted(STRINGS[1])),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_str_len_2_run() {
    check(
        "",
        &format!("(eq-i64 (str-len {}) 4)", quoted(STRINGS[2])),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_str_len_2_link() {
    check(
        "",
        &format!("(eq-i64 (str-len {}) 4)", quoted(STRINGS[2])),
        "link",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_str_len_2_repl() {
    check(
        "",
        &format!("(eq-i64 (str-len {}) 4)", quoted(STRINGS[2])),
        "repl",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_str_len_3_run() {
    check(
        "",
        &format!("(eq-i64 (str-len {}) 2)", quoted(STRINGS[3])),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_str_len_4_run() {
    check(
        "",
        &format!("(eq-i64 (str-len {}) 2)", quoted(STRINGS[4])),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_str_len_5_run() {
    check(
        "",
        &format!("(eq-i64 (str-len {}) 3)", quoted(STRINGS[5])),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_str_len_6_run() {
    check(
        "",
        &format!("(eq-i64 (str-len {}) 2)", quoted(STRINGS[6])),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_str_len_concat() {
    for (a, b) in [("e", "\u{301}"), (STRINGS[2], STRINGS[2])] {
        check(
            "",
            &format!(
                "(let [a {} b {}] (eq-i64 (str-len (str-concat a b)) (add-i64 (str-len a) (str-len b))))",
                quoted(a),
                quoted(b)
            ),
            "run",
        );
    }
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_neg1_run() {
    check("", r#"(str-eq (char-at "aé日😀" -1) "")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_neg1_link() {
    check("", r#"(str-eq (char-at "aé日😀" -1) "")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_neg1_repl() {
    check("", r#"(str-eq (char-at "aé日😀" -1) "")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_0_run() {
    check("", r#"(str-eq (char-at "aé日😀" 0) "a")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_0_link() {
    check("", r#"(str-eq (char-at "aé日😀" 0) "a")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_0_repl() {
    check("", r#"(str-eq (char-at "aé日😀" 0) "a")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_1_run() {
    check("", r#"(str-eq (char-at "aé日😀" 1) "é")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_1_link() {
    check("", r#"(str-eq (char-at "aé日😀" 1) "é")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_1_repl() {
    check("", r#"(str-eq (char-at "aé日😀" 1) "é")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_2_run() {
    check("", r#"(str-eq (char-at "aé日😀" 2) "日")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_2_link() {
    check("", r#"(str-eq (char-at "aé日😀" 2) "日")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_2_repl() {
    check("", r#"(str-eq (char-at "aé日😀" 2) "日")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_3_run() {
    check("", r#"(str-eq (char-at "aé日😀" 3) "😀")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_3_link() {
    check("", r#"(str-eq (char-at "aé日😀" 3) "😀")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_3_repl() {
    check("", r#"(str-eq (char-at "aé日😀" 3) "😀")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_4_run() {
    check("", r#"(str-eq (char-at "aé日😀" 4) "")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_4_link() {
    check("", r#"(str-eq (char-at "aé日😀" 4) "")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_4_repl() {
    check("", r#"(str-eq (char-at "aé日😀" 4) "")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_neg9223372036854775808_run() {
    check(
        "",
        r#"(str-eq (char-at "aé日😀" -9223372036854775808) "")"#,
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_neg9223372036854775808_link() {
    check(
        "",
        r#"(str-eq (char-at "aé日😀" -9223372036854775808) "")"#,
        "link",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_neg9223372036854775808_repl() {
    check(
        "",
        r#"(str-eq (char-at "aé日😀" -9223372036854775808) "")"#,
        "repl",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_9223372036854775807_run() {
    check(
        "",
        r#"(str-eq (char-at "aé日😀" 9223372036854775807) "")"#,
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_9223372036854775807_link() {
    check(
        "",
        r#"(str-eq (char-at "aé日😀" 9223372036854775807) "")"#,
        "link",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_m_9223372036854775807_repl() {
    check(
        "",
        r#"(str-eq (char-at "aé日😀" 9223372036854775807) "")"#,
        "repl",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_s() {
    check("", r#"(str-eq (char-at "😀a" 1) "a")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_k0() {
    check("", "(str-eq (char-at \"e\u{0301}\" 0) \"e\")", "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_k1() {
    check("", "(str-eq (char-at \"e\u{0301}\" 1) \"\u{0301}\")", "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_char_at_whole_scalar() {
    for (j, n) in [0, 3, 4, 2, 2, 3, 2].into_iter().enumerate() {
        for i in 0..n {
            check(
                "",
                &format!("(eq-i64 (str-len (char-at {} {i})) 1)", quoted(STRINGS[j])),
                "run",
            );
        }
    }
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row0_run() {
    check("", r#"(str-eq (substring "aé日😀" 1 2) "é日")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row0_link() {
    check("", r#"(str-eq (substring "aé日😀" 1 2) "é日")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row0_repl() {
    check("", r#"(str-eq (substring "aé日😀" 1 2) "é日")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row1_run() {
    check("", r#"(str-eq (substring "aé日😀" 3 1) "😀")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row1_link() {
    check("", r#"(str-eq (substring "aé日😀" 3 1) "😀")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row1_repl() {
    check("", r#"(str-eq (substring "aé日😀" 3 1) "😀")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row2_run() {
    check("", r#"(str-eq (substring "aé日😀" 3 5) "😀")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row2_link() {
    check("", r#"(str-eq (substring "aé日😀" 3 5) "😀")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row2_repl() {
    check("", r#"(str-eq (substring "aé日😀" 3 5) "😀")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row3_run() {
    check("", r#"(str-eq (substring "aé日😀" 0 4) "aé日😀")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row3_link() {
    check("", r#"(str-eq (substring "aé日😀" 0 4) "aé日😀")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row3_repl() {
    check("", r#"(str-eq (substring "aé日😀" 0 4) "aé日😀")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row4_run() {
    check("", r#"(str-eq (substring "aé日😀" 0 99) "aé日😀")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row4_link() {
    check("", r#"(str-eq (substring "aé日😀" 0 99) "aé日😀")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row4_repl() {
    check("", r#"(str-eq (substring "aé日😀" 0 99) "aé日😀")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row5_run() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" -1 9223372036854775807) "aé日😀")"#,
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row5_link() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" -1 9223372036854775807) "aé日😀")"#,
        "link",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row5_repl() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" -1 9223372036854775807) "aé日😀")"#,
        "repl",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row6_run() {
    check("", r#"(str-eq (substring "aé日😀" -2 3) "a")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row6_link() {
    check("", r#"(str-eq (substring "aé日😀" -2 3) "a")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row6_repl() {
    check("", r#"(str-eq (substring "aé日😀" -2 3) "a")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row7_run() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" 1 9223372036854775807) "é日😀")"#,
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row7_link() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" 1 9223372036854775807) "é日😀")"#,
        "link",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row7_repl() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" 1 9223372036854775807) "é日😀")"#,
        "repl",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row8_run() {
    check("", r#"(str-eq (substring "aé日😀" 2 0) "")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row8_link() {
    check("", r#"(str-eq (substring "aé日😀" 2 0) "")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row8_repl() {
    check("", r#"(str-eq (substring "aé日😀" 2 0) "")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row9_run() {
    check("", r#"(str-eq (substring "aé日😀" 2 -1) "")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row9_link() {
    check("", r#"(str-eq (substring "aé日😀" 2 -1) "")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row9_repl() {
    check("", r#"(str-eq (substring "aé日😀" 2 -1) "")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row10_run() {
    check("", r#"(str-eq (substring "aé日😀" 4 1) "")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row10_link() {
    check("", r#"(str-eq (substring "aé日😀" 4 1) "")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row10_repl() {
    check("", r#"(str-eq (substring "aé日😀" 4 1) "")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row11_run() {
    check("", r#"(str-eq (substring "aé日😀" 9 1) "")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row11_link() {
    check("", r#"(str-eq (substring "aé日😀" 9 1) "")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row11_repl() {
    check("", r#"(str-eq (substring "aé日😀" 9 1) "")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row12_run() {
    check("", r#"(str-eq (substring "aé日😀" -5 5) "")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row12_link() {
    check("", r#"(str-eq (substring "aé日😀" -5 5) "")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row12_repl() {
    check("", r#"(str-eq (substring "aé日😀" -5 5) "")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row13_run() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" 9223372036854775807 9223372036854775807) "")"#,
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row13_link() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" 9223372036854775807 9223372036854775807) "")"#,
        "link",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row13_repl() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" 9223372036854775807 9223372036854775807) "")"#,
        "repl",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row14_run() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" -9223372036854775808 9223372036854775807) "")"#,
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row14_link() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" -9223372036854775808 9223372036854775807) "")"#,
        "link",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row14_repl() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" -9223372036854775808 9223372036854775807) "")"#,
        "repl",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row15_run() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" -9223372036854775808 -9223372036854775808) "")"#,
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row15_link() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" -9223372036854775808 -9223372036854775808) "")"#,
        "link",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row15_repl() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" -9223372036854775808 -9223372036854775808) "")"#,
        "repl",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row16_run() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" 0 -9223372036854775808) "")"#,
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row16_link() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" 0 -9223372036854775808) "")"#,
        "link",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_m_row16_repl() {
    check(
        "",
        r#"(str-eq (substring "aé日😀" 0 -9223372036854775808) "")"#,
        "repl",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_k() {
    check("", "(str-eq (substring \"e\u{0301}\" 0 1) \"e\")", "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_z() {
    check(
        "",
        "(str-eq (substring \"\u{1f469}\u{200d}\u{1f4bb}\" 1 1) \"\u{200d}\")",
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_e0() {
    check("", r#"(str-eq (substring "é" 0 1) "é")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_e1() {
    check("", r#"(str-eq (substring "é" 1 2) "")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_substring_ae() {
    check("", r#"(str-eq (substring "aé" 0 2) "aé")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_split_nonempty_property() {
    for (text, sep) in [
        ("", ","),
        (",a,,b,", ","),
        ("aé日é😀", "é"),
        ("aa", "aa"),
        ("abc", "x"),
        ("aaa", "aa"),
    ] {
        check(
            "",
            &format!(
                "(str-eq (join {} (split {} {})) {})",
                quoted(sep),
                quoted(text),
                quoted(sep),
                quoted(text)
            ),
            "run",
        );
    }
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_split_nonempty_literal() {
    check(
        "",
        r#"(str-eq (join "|" (split ",a,,b," ",")) "|a||b|")"#,
        "run",
    );
    check(
        "",
        r#"(str-eq (join "|" (split "aé日é😀" "é")) "a|日|😀")"#,
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_split_empty_0_run() {
    check(
        "",
        &format!(
            "(eq-i64 (vec-len (split {} \"\")) (str-len {}))",
            quoted(STRINGS[0]),
            quoted(STRINGS[0])
        ),
        "run",
    );
    check(
        "",
        &format!(
            "(str-eq (join \"\" (split {} \"\")) {})",
            quoted(STRINGS[0]),
            quoted(STRINGS[0])
        ),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_split_empty_1_run() {
    check(
        "",
        &format!(
            "(eq-i64 (vec-len (split {} \"\")) (str-len {}))",
            quoted(STRINGS[1]),
            quoted(STRINGS[1])
        ),
        "run",
    );
    check(
        "",
        &format!(
            "(str-eq (join \"\" (split {} \"\")) {})",
            quoted(STRINGS[1]),
            quoted(STRINGS[1])
        ),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_split_empty_2_run() {
    check(
        "",
        &format!(
            "(eq-i64 (vec-len (split {} \"\")) (str-len {}))",
            quoted(STRINGS[2]),
            quoted(STRINGS[2])
        ),
        "run",
    );
    check(
        "",
        &format!(
            "(str-eq (join \"\" (split {} \"\")) {})",
            quoted(STRINGS[2]),
            quoted(STRINGS[2])
        ),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_split_empty_2_link() {
    check(
        "",
        &format!(
            "(eq-i64 (vec-len (split {} \"\")) (str-len {}))",
            quoted(STRINGS[2]),
            quoted(STRINGS[2])
        ),
        "link",
    );
    check(
        "",
        &format!(
            "(str-eq (join \"\" (split {} \"\")) {})",
            quoted(STRINGS[2]),
            quoted(STRINGS[2])
        ),
        "link",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_split_empty_2_repl() {
    check(
        "",
        &format!(
            "(eq-i64 (vec-len (split {} \"\")) (str-len {}))",
            quoted(STRINGS[2]),
            quoted(STRINGS[2])
        ),
        "repl",
    );
    check(
        "",
        &format!(
            "(str-eq (join \"\" (split {} \"\")) {})",
            quoted(STRINGS[2]),
            quoted(STRINGS[2])
        ),
        "repl",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_split_empty_3_run() {
    check(
        "",
        &format!(
            "(eq-i64 (vec-len (split {} \"\")) (str-len {}))",
            quoted(STRINGS[3]),
            quoted(STRINGS[3])
        ),
        "run",
    );
    check(
        "",
        &format!(
            "(str-eq (join \"\" (split {} \"\")) {})",
            quoted(STRINGS[3]),
            quoted(STRINGS[3])
        ),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_split_empty_4_run() {
    check(
        "",
        &format!(
            "(eq-i64 (vec-len (split {} \"\")) (str-len {}))",
            quoted(STRINGS[4]),
            quoted(STRINGS[4])
        ),
        "run",
    );
    check(
        "",
        &format!(
            "(str-eq (join \"\" (split {} \"\")) {})",
            quoted(STRINGS[4]),
            quoted(STRINGS[4])
        ),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_split_empty_5_run() {
    check(
        "",
        &format!(
            "(eq-i64 (vec-len (split {} \"\")) (str-len {}))",
            quoted(STRINGS[5]),
            quoted(STRINGS[5])
        ),
        "run",
    );
    check(
        "",
        &format!(
            "(str-eq (join \"\" (split {} \"\")) {})",
            quoted(STRINGS[5]),
            quoted(STRINGS[5])
        ),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_split_empty_6_run() {
    check(
        "",
        &format!(
            "(eq-i64 (vec-len (split {} \"\")) (str-len {}))",
            quoted(STRINGS[6]),
            quoted(STRINGS[6])
        ),
        "run",
    );
    check(
        "",
        &format!(
            "(str-eq (join \"\" (split {} \"\")) {})",
            quoted(STRINGS[6]),
            quoted(STRINGS[6])
        ),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_replace_property() {
    let pairs = [
        ("", ","),
        (",a,,b,", ","),
        ("aé日é😀", "é"),
        ("aa", "aa"),
        ("abc", "x"),
        ("aaa", "aa"),
    ];
    for (text, old) in pairs
        .into_iter()
        .chain(STRINGS.into_iter().map(|s| (s, "")))
    {
        for new in [String::new(), "-".into(), format!("x{old}x")] {
            check(
                "",
                &format!(
                    "(str-eq (replace {} {} {}) (join {} (split {} {})))",
                    quoted(text),
                    quoted(old),
                    quoted(&new),
                    quoted(&new),
                    quoted(text),
                    quoted(old)
                ),
                "run",
            );
        }
    }
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_replace_literal0_run() {
    check("", r#"(str-eq (replace "aé" "" "-") "a-é")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_replace_literal1_run() {
    check("", r#"(str-eq (replace "" "" "-") "")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_replace_literal2_run() {
    check("", r#"(str-eq (replace "日" "" "-") "日")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_replace_literal3_run() {
    check(
        "",
        "(str-eq (replace \"e\u{0301}\" \"\" \"-\") \"e-\u{0301}\")",
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_replace_literal4_run() {
    check("", r#"(str-eq (replace "aé日😀" "" "") "aé日😀")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_replace_literal4_link() {
    check("", r#"(str-eq (replace "aé日😀" "" "") "aé日😀")"#, "link");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_replace_literal4_repl() {
    check("", r#"(str-eq (replace "aé日😀" "" "") "aé日😀")"#, "repl");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_replace_literal5_run() {
    check("", r#"(str-eq (replace "aaa" "aa" "b") "ba")"#, "run");
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3
#[test]
fn s126_scalar_repl_display() {
    for (expr, expected) in [
        (r#"(primitives/str-len "aé日😀")"#, ":primitives/Int 4"),
        (
            r#"(primitives/char-at "aé日😀" 3)"#,
            ":primitives/String \"😀\"",
        ),
        (
            r#"(primitives/substring "aé日😀" 1 2)"#,
            ":primitives/String \"é日\"",
        ),
        (
            r#"(primitives/split "aé日😀" "")"#,
            ":(primitives/Vec primitives/String) [\"a\" \"é\" \"日\" \"😀\"]",
        ),
    ] {
        Cranelisp::new()
            .stdin(&format!("{expr}\n"))
            .output()
            .assert_ok()
            .assert_stdout_contains(expected);
    }
}

const AGREEMENT: &str = r#"
(defn chars-check [s n i]
 (if (eq-i64 i n) -1
  (if (str-eq (char-at s i) "") i (chars-check s n (add-i64 i 1)))))
(defn agree [s n i acc]
 (if (eq-i64 i n)
  (if (str-eq acc s) (if (str-eq (substring s 0 n) s)
   (if (str-eq (char-at s n) "") (if (str-eq (substring s n 1) "") 7 84) 83) 82) 81)
  (if (str-eq (char-at s i) (substring s i 1))
   (agree s n (add-i64 i 1) (str-concat acc (char-at s i))) (add-i64 40 i))))
(defn prefixes [s n i]
 (if (gt-i64 i n) 7
  (if (str-eq (str-concat (substring s 0 i) (substring s i n)) s)
   (prefixes s n (add-i64 i 1)) (add-i64 100 i))))
"#;
fn agreement(string: usize) {
    let source = format!(
        "(import [primitives [*]])\n{AGREEMENT}\n(defn main [] (pure (let [s {} n (str-len s) missing (chars-check s n 0)] (if (lt-i64 missing 0) (let [score (agree s n 0 \"\")] (if (eq-i64 score 7) (prefixes s n 0) score)) (add-i64 20 missing)))))\n",
        quoted(STRINGS[string])
    );
    let out = Cranelisp::new().user(&source).run("user.cl").output();
    assert_eq!(
        out.status.code(),
        Some(7),
        "string={string}; codes 20+i=empty char; 40+i=char/substr; 81..84=reconstruction/boundary; 100+i=prefix partition; {}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3 — C-STR-AGREE clauses 1–4.
#[test]
fn s126_strings_agree_0() {
    agreement(0);
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3 — C-SPLIT piece i equals char-at i.
#[test]
fn s126_split_piece_sequence_0() {
    check(
        "",
        &format!(
            r#"(let [s {}] (str-eq (join "|" (split s "")) ""))"#,
            quoted(STRINGS[0])
        ),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3 — C-STR-AGREE clauses 1–4.
#[test]
fn s126_strings_agree_1() {
    agreement(1);
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3 — C-SPLIT piece i equals char-at i.
#[test]
fn s126_split_piece_sequence_1() {
    check(
        "",
        &format!(
            r#"(let [s {}] (str-eq (join "|" (split s "")) (str-concat (str-concat (str-concat (str-concat (str-concat "" (char-at s 0)) "|") (char-at s 1)) "|") (char-at s 2))))"#,
            quoted(STRINGS[1])
        ),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3 — C-STR-AGREE clauses 1–4.
#[test]
fn s126_strings_agree_2() {
    agreement(2);
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3 — C-SPLIT piece i equals char-at i.
#[test]
fn s126_split_piece_sequence_2() {
    check(
        "",
        &format!(
            r#"(let [s {}] (str-eq (join "|" (split s "")) (str-concat (str-concat (str-concat (str-concat (str-concat (str-concat (str-concat "" (char-at s 0)) "|") (char-at s 1)) "|") (char-at s 2)) "|") (char-at s 3))))"#,
            quoted(STRINGS[2])
        ),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3 — C-STR-AGREE clauses 1–4.
#[test]
fn s126_strings_agree_3() {
    agreement(3);
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3 — C-SPLIT piece i equals char-at i.
#[test]
fn s126_split_piece_sequence_3() {
    check(
        "",
        &format!(
            r#"(let [s {}] (str-eq (join "|" (split s "")) (str-concat (str-concat (str-concat "" (char-at s 0)) "|") (char-at s 1))))"#,
            quoted(STRINGS[3])
        ),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3 — C-STR-AGREE clauses 1–4.
#[test]
fn s126_strings_agree_4() {
    agreement(4);
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3 — C-SPLIT piece i equals char-at i.
#[test]
fn s126_split_piece_sequence_4() {
    check(
        "",
        &format!(
            r#"(let [s {}] (str-eq (join "|" (split s "")) (str-concat (str-concat (str-concat "" (char-at s 0)) "|") (char-at s 1))))"#,
            quoted(STRINGS[4])
        ),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3 — C-STR-AGREE clauses 1–4.
#[test]
fn s126_strings_agree_5() {
    agreement(5);
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3 — C-SPLIT piece i equals char-at i.
#[test]
fn s126_split_piece_sequence_5() {
    check(
        "",
        &format!(
            r#"(let [s {}] (str-eq (join "|" (split s "")) (str-concat (str-concat (str-concat (str-concat (str-concat "" (char-at s 0)) "|") (char-at s 1)) "|") (char-at s 2))))"#,
            quoted(STRINGS[5])
        ),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3 — C-STR-AGREE clauses 1–4.
#[test]
fn s126_strings_agree_6() {
    agreement(6);
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3 — C-SPLIT piece i equals char-at i.
#[test]
fn s126_split_piece_sequence_6() {
    check(
        "",
        &format!(
            r#"(let [s {}] (str-eq (join "|" (split s "")) (str-concat (str-concat (str-concat "" (char-at s 0)) "|") (char-at s 1))))"#,
            quoted(STRINGS[6])
        ),
        "run",
    );
}

// spec: spec/03-types.md §3.1; spec/appendix-a-builtins.md §A.3 — one scalar of a joined grapheme.
#[test]
fn s126_substring_z_scalar_length() {
    check(
        "",
        &format!(
            "(eq-i64 (str-len (substring {} 1 1)) 1)",
            quoted(STRINGS[5])
        ),
        "run",
    );
}

// spec: spec/appendix-a-builtins.md §A.3 — split, C-SPLIT-EMPTY (condition 38)
// Reject [] (which also satisfies join identity): observe length and sole piece.
// Control: the empty separator has no pieces, s126_split_empty_0_run.
#[test]
fn s126_split_empty_nonempty_separator() {
    for sep in [",", ",,"] {
        check(
            "",
            &format!(r#"(eq-i64 (vec-len (split "" "{sep}")) 1)"#),
            "run",
        );
        check(
            "",
            &format!(
                r#"(match (vec-get (split "" "{sep}") 0) [(Some x) (str-eq x "") None false])"#
            ),
            "run",
        );
    }
}
