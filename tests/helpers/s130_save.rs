use super::e2e::{CrOutput, Cranelisp, PreludeVariant};

const RULING: &str = ";; My module.\n\n;; Doubles a number. Keep this note.\n(defn twice [x]\n  (primitives/add-i64 x x)) ; trailing note\n\n;; final note\n";
const QA_FILE: &str = ";; My module.\n\n; ABOVE\n(defn a [] 1) ; BESIDE\n\n; BETWEEN\n(defn b []\n  ; INNER\n  2)\n\n; LAST\n";

fn bare() -> Cranelisp {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .timeout(std::time::Duration::from_secs(20))
}

fn clean(o: &CrOutput) -> bool {
    let text = format!("{}{}", o.stdout, o.stderr).to_lowercase();
    o.status.success()
        && ![
            "error",
            "unknown command",
            "unrecognized command",
            "locked",
            "panicked",
        ]
        .iter()
        .any(|word| text.contains(word))
}

#[derive(Default)]
struct Evidence(Vec<String>);

impl Evidence {
    fn check(&mut self, name: &str, holds: bool, detail: impl std::fmt::Display) {
        eprintln!("{} {name}", if holds { "GREEN" } else { "RED" });
        if !holds {
            self.0.push(format!("{name}: {detail}"));
        }
    }

    fn finish(self) {
        assert!(self.0.is_empty(), "{}", self.0.join("\n\n"));
    }
}

fn diagnostics(o: &CrOutput) -> String {
    format!("status={}\n{}{}", o.status, o.stdout, o.stderr)
}

fn restart(e: &mut Evidence, name: &str, o: CrOutput, expression: &str, value: &str) {
    let next = o
        .run_again()
        .use_workspace_platforms()
        .stdin(&format!("{expression}\n/quit\n"))
        .output();
    e.check(
        &format!("{name}: restart"),
        clean(&next) && next.stdout.contains(value),
        diagnostics(&next),
    );
}

fn exact_case(
    e: &mut Evidence,
    name: &str,
    original: &str,
    input: &str,
    expected: &str,
    expression: &str,
    value: &str,
) {
    let o = bare()
        .user(original)
        .file("m.cl", "(defn f [] 7)\n")
        .stdin(&format!("{input}\n{expression}\n/quit\n"))
        .output();
    assert!(
        clean(&o),
        "{name}: setup/action failed, stop this cell\n{}",
        diagnostics(&o)
    );
    assert!(
        o.stdout.contains(value),
        "{name}: live answer\n{}",
        diagnostics(&o)
    );
    let saved = o.read_tmp("user.cl");
    e.check(
        name,
        saved == expected,
        format!("expected={expected:?}\nactual={saved:?}"),
    );
    restart(e, name, o, expression, value);
}

// spec: repl/spec/15-session-persistence.md §15.4, §15.6 — SV1: only the entered form changes.
// defect: class=authored-order-loss locus=src/save.rs found=S130 owner=/dev
#[test]
fn sv1_saved_forms_keep_the_rulings_handwritten_text() {
    let mut e = Evidence::default();
    for (name, original, expr, value) in [
        ("ruling", RULING, "(twice 4)", ":primitives/Int 8"),
        ("qa", QA_FILE, "(b)", ":primitives/Int 2"),
    ] {
        exact_case(
            &mut e,
            &format!("SV1 {name}: append"),
            original,
            "(defn three [] 3)",
            &format!("{original}\n(defn three [] 3)\n"),
            expr,
            value,
        );
    }
    let replacement = "(defn b [] ; NEW-INNER\n  3)";
    let expected = QA_FILE.replace("(defn b []\n  ; INNER\n  2)", replacement);
    exact_case(
        &mut e,
        "SV1 redefine commented",
        QA_FILE,
        replacement,
        &expected,
        "(b)",
        ":primitives/Int 3",
    );
    let retyped = "(defn b []\n    ; INNER\n    2)";
    exact_case(
        &mut e,
        "SV1 different layout",
        QA_FILE,
        retyped,
        &QA_FILE.replace("(defn b []\n  ; INNER\n  2)", retyped),
        "(b)",
        ":primitives/Int 2",
    );
    exact_case(
        &mut e,
        "SV1 identical text",
        QA_FILE,
        "(defn b []\n  ; INNER\n  2)",
        QA_FILE,
        "(b)",
        ":primitives/Int 2",
    );
    for (name, form, expr, value) in [
        (
            "type",
            "(deftype Token MkToken)",
            "(a)",
            ":primitives/Int 1",
        ),
        (
            "trait",
            "(deftrait G (g [self] primitives/Int))",
            "(a)",
            ":primitives/Int 1",
        ),
        (
            "impl",
            "(impl G Token (defn g [self] 8))",
            "(g MkToken)",
            ":primitives/Int 8",
        ),
        (
            "macro",
            "(defmacro three [] `3)",
            "(three)",
            ":primitives/Int 3",
        ),
    ] {
        let original = if name == "impl" {
            format!(
                "{QA_FILE}\n(deftype Token MkToken)\n\n(deftrait G (g [self] primitives/Int))\n"
            )
        } else {
            QA_FILE.to_owned()
        };
        exact_case(
            &mut e,
            &format!("SV1 new {name}"),
            &original,
            form,
            &format!("{original}\n{form}\n"),
            expr,
            value,
        );
    }
    let old_impl = "(impl G Token (defn g [self] 8))";
    let original = format!(
        "{QA_FILE}\n(deftype Token MkToken)\n\n(deftrait G (g [self] primitives/Int))\n\n{old_impl}\n"
    );
    let new_impl = "(impl G Token (defn g [self] 9))";
    exact_case(
        &mut e,
        "SV1 re-impl",
        &original,
        new_impl,
        &original.replace(old_impl, new_impl),
        "(g MkToken)",
        ":primitives/Int 9",
    );

    let import = "(import [m [f]])";
    let o = bare()
        .user(QA_FILE)
        .file("m.cl", "(defn f [] 7)\n")
        .stdin(&format!("{import}\n(f)\n/quit\n"))
        .output();
    assert!(
        clean(&o) && o.stdout.contains(":primitives/Int 7"),
        "{}",
        diagnostics(&o)
    );
    let saved = o.read_tmp("user.cl");
    e.check(
        "SV1 new import once",
        saved.matches(import).count() == 1,
        &saved,
    );
    let expected = QA_FILE.replacen("\n\n", &format!("\n\n{import}\n\n"), 1);
    e.check(
        "SV1 new import after preamble, original bytes kept",
        saved == expected && saved.replacen(&format!("{import}\n\n"), "", 1) == QA_FILE,
        format!("expected={expected:?}\nactual={saved:?}"),
    );
    restart(&mut e, "SV1 import", o, "(f)", ":primitives/Int 7");
    e.finish();
}

// spec: repl/spec/15-session-persistence.md §15.4, §15.6 — SV2: comments and refused turns have different persistence rules.
// defect: class=authored-order-loss locus=src/save.rs found=S130 owner=/dev
#[test]
fn sv2_comments_outside_forms_and_rejected_redefinitions() {
    let mut e = Evidence::default();
    exact_case(
        &mut e,
        "SV2 prompt-only comment",
        QA_FILE,
        "; PROMPT-ONLY",
        QA_FILE,
        "(b)",
        ":primitives/Int 2",
    );
    let new = "(defn b [] ; REPLACEMENT\n  4)";
    exact_case(
        &mut e,
        "SV2 inside replaced, neighbours kept",
        QA_FILE,
        new,
        &QA_FILE.replace("(defn b []\n  ; INNER\n  2)", new),
        "(b)",
        ":primitives/Int 4",
    );
    let o = bare()
        .user(QA_FILE)
        .stdin("(defn a [] (primitives/add-i64 1 \"wrong\"))\n(a)\n/quit\n")
        .output();
    let text = diagnostics(&o);
    assert!(
        text.to_lowercase().contains("error") && o.stdout.contains(":primitives/Int 1"),
        "SV2: refusal must occur, live answer retained\n{text}"
    );
    e.check(
        "SV2 refusal bytes",
        o.read_tmp("user.cl") == QA_FILE,
        o.read_tmp("user.cl"),
    );
    restart(&mut e, "SV2 refusal", o, "(a)", ":primitives/Int 1");
    e.finish();
}

// spec: repl/spec/15-session-persistence.md §15.4 — SV3: a save leaves the original byte layout intact.
// defect: class=authored-order-loss locus=src/save.rs found=S130 owner=/dev
#[test]
fn sv3_layout_boundaries_survive_an_append() {
    let mut e = Evidence::default();
    for (name, original) in [
        ("no final newline", ";; HEAD\n\n(defn old [] 1)"),
        ("no final newline after comment", "(defn old [] 1)\n; LAST"),
        (
            "trailing spaces",
            ";; HEAD  \n\n(defn old [] 1)  \n; LAST   \n",
        ),
        ("tabs", ";; HEAD\n\n\t(defn old []\n\t1)\n\t; LAST\n"),
        ("crlf", ";; HEAD\r\n\r\n(defn old [] 1)\r\n; LAST\r\n"),
        (
            "unicode",
            ";; café 🦀\n\n(defn text [] \"é雪\")\n; 保持\n(defn old [] 1)\n",
        ),
        ("empty", ""),
        ("comments only", ";; HEAD\n\n; KEEP\n"),
        ("comment at first byte", "; FIRST\n(defn old [] 1)\n"),
    ] {
        let newline = if name == "crlf" { "\r\n" } else { "\n" };
        let separator = if original.is_empty() {
            ""
        } else if original.ends_with('\n') {
            newline
        } else {
            "\n\n"
        };
        exact_case(
            &mut e,
            &format!("SV3 {name}"),
            original,
            "(defn added [] 9)",
            &format!("{original}{separator}(defn added [] 9){newline}"),
            "(added)",
            ":primitives/Int 9",
        );
    }
    e.finish();
}

// spec: repl/spec/15-session-persistence.md §15.4 — SV4: the file's structural forms remain as written.
// defect: class=authored-order-loss locus=src/save.rs found=S130 owner=/dev
#[test]
fn sv4_file_forms_are_neither_split_nor_dissolved() {
    let mut e = Evidence::default();
    for (name, original) in [
        (
            "multi import",
            "(import [m [f] n [g]])\n; KEEP\n(defn old [] 1)\n",
        ),
        (
            "out of section order",
            "(defn old [] 1)\n; KEEP\n(import [m [f]])\n",
        ),
        (
            "begin",
            "(begin ; INSIDE-BEGIN\n  (defn old [] 1)\n  (defn other [] 2))\n; KEEP\n",
        ),
    ] {
        let o = bare()
            .user(original)
            .file("m.cl", "(defn f [] 7)\n")
            .file("n.cl", "(defn g [] 8)\n")
            .stdin("(defn added [] 9)\n(added)\n/quit\n")
            .output();
        assert!(
            clean(&o) && o.stdout.contains(":primitives/Int 9"),
            "SV4 {name}: setup/action\n{}",
            diagnostics(&o)
        );
        let saved = o.read_tmp("user.cl");
        e.check(
            &format!("SV4 {name}"),
            saved == format!("{original}\n(defn added [] 9)\n"),
            &saved,
        );
        restart(
            &mut e,
            &format!("SV4 {name}"),
            o,
            "(added)",
            ":primitives/Int 9",
        );
    }
    let original = "(mod nested (defn child [] 5))\n; KEEP\n(defn old [] 1)\n";
    let cut = "(mod nested)\n; KEEP\n(defn old [] 1)\n";
    for save in [false, true] {
        let input = if save {
            "(defn added [] 9)\n(added)\n(user.nested/child)\n/quit\n"
        } else {
            "/quit\n"
        };
        let o = bare().user(original).stdin(input).output();
        let label = if save {
            "SV4 inline mod"
        } else {
            "SV4 inline mod no-turn control"
        };
        assert!(clean(&o), "{label}: {}", diagnostics(&o));
        let expected = if save {
            format!("{cut}\n(defn added [] 9)\n")
        } else {
            cut.to_owned()
        };
        e.check(
            label,
            o.read_tmp("user.cl") == expected,
            format!("expected={expected:?}\nactual={:?}", o.read_tmp("user.cl")),
        );
        e.check(
            &format!("{label}: child bytes"),
            o.read_tmp("user/nested.cl") == "(defn child [] 5)",
            o.read_tmp("user/nested.cl"),
        );
        if save {
            e.check(
                "SV4 inline mod: live values",
                o.stdout.contains(":primitives/Int 9") && o.stdout.contains(":primitives/Int 5"),
                diagnostics(&o),
            );
            let mut out = o;
            for cold in [false, true] {
                let mut cr = out.run_again();
                if cold {
                    cr = cr.cli_flag("--no-cache");
                }
                out = cr.stdin("(added)\n(user.nested/child)\n/quit\n").output();
                e.check(
                    &format!("SV4 inline mod: restart no-cache={cold}"),
                    clean(&out)
                        && out.stdout.contains(":primitives/Int 9")
                        && out.stdout.contains(":primitives/Int 5"),
                    diagnostics(&out),
                );
                e.check(
                    &format!("SV4 inline mod: restart bytes no-cache={cold}"),
                    out.read_tmp("user.cl") == expected
                        && out.read_tmp("user/nested.cl") == "(defn child [] 5)",
                    out.read_tmp("user.cl"),
                );
            }
        }
    }
    let original = "(import [m [f] n [g]])\n; KEEP\n(defn old [] 1)\n";
    let added = "(import [m [f]])";
    let o = bare()
        .user(original)
        .file("m.cl", "(defn f [] 7)\n")
        .file("n.cl", "(defn g [] 8)\n")
        .stdin(&format!("{added}\n(f)\n/quit\n"))
        .output();
    assert!(
        clean(&o) && o.stdout.contains(":primitives/Int 7"),
        "{}",
        diagnostics(&o)
    );
    let saved = o.read_tmp("user.cl");
    e.check(
        "SV4 repeated member: original bytes, nothing added",
        saved == original,
        &saved,
    );
    restart(&mut e, "SV4 repeated member", o, "(f)", ":primitives/Int 7");
    e.finish();
}

// spec: repl/spec/15-session-persistence.md §15.4; spec/09-macros.md §9.6.1 — SV5: only an explicitly superseded definition may leave.
// defect: class=authored-order-loss locus=src/save.rs found=S130 owner=/dev
#[test]
fn sv5_saves_do_not_delete_forms_without_live_entries() {
    let mut e = Evidence::default();
    for (name, original) in [
        ("repeated import", "(import [m [f]])\n(import [m [f]])\n"),
        ("prelude import", "(import [prelude [*]])\n"),
        ("second mod", "(mod nested)\n(mod nested)\n"),
        ("repeated platform", "(platform stdio)\n(platform stdio)\n"),
        (
            "no-definition macro call",
            "(defmacro nothing [] `(begin))\n(nothing)\n",
        ),
    ] {
        let o = bare()
            .user(original)
            .file("m.cl", "(defn f [] 7)\n")
            .file("prelude.cl", "")
            .use_workspace_platforms()
            .file("user/nested.cl", "(defn child [] 5)\n")
            .stdin("(defn added [] 9)\n(added)\n/quit\n")
            .output();
        if !clean(&o) || !o.stdout.contains(":primitives/Int 9") {
            e.check(
                &format!("SV5 {name}: STOP before save assertions"),
                false,
                diagnostics(&o),
            );
            continue;
        }
        let saved = o.read_tmp("user.cl");
        e.check(
            &format!("SV5 {name}"),
            saved == format!("{original}\n(defn added [] 9)\n"),
            &saved,
        );
        restart(
            &mut e,
            &format!("SV5 {name}"),
            o,
            "(added)",
            ":primitives/Int 9",
        );
    }
    let mut original = String::from(";; thirty forms\n\n");
    for i in 0..30 {
        original.push_str(&format!("; KEEP-{i}\n(defn f{i} [] {i})\n"));
    }
    let mut expected = original.clone();
    let mut o = bare().user(&original).stdin("(f0)\n/quit\n").output();
    assert!(clean(&o), "{}", diagnostics(&o));
    for i in 0..30 {
        let old = format!("(defn f{i} [] {i})");
        let new = format!("(defn f{i} [] {})", i + 100);
        expected = expected.replace(&old, &new);
        o = o
            .run_again()
            .stdin(&format!("{new}\n(f{i})\n/quit\n"))
            .output();
        assert!(clean(&o), "{}", diagnostics(&o));
        e.check(
            &format!("SV5 thirty forms: replace {i}"),
            o.read_tmp("user.cl") == expected,
            o.read_tmp("user.cl"),
        );
    }
    restart(
        &mut e,
        "SV5 thirty forms",
        o,
        "(f29)",
        ":primitives/Int 129",
    );
    let original = ";; takeover\n\n; ABOVE\n(defn f [] 1) ; BESIDE\n; BELOW\n(defmacro make [] `(defn f [] 2))\n";
    let o = bare().user(original).stdin("(make)\n(f)\n/quit\n").output();
    assert!(
        clean(&o) && o.stdout.contains(":primitives/Int 2"),
        "{}",
        diagnostics(&o)
    );
    let expected = original.replace("(defn f [] 1)", "");
    e.check(
        "SV5 macro takeover",
        o.read_tmp("user.cl") == format!("{expected}\n(make)\n"),
        o.read_tmp("user.cl"),
    );
    let before = o.read_tmp("user.cl");
    let o = o.run_again().stdin("(defn f [] 3)\n(f)\n/quit\n").output();
    assert!(
        diagnostics(&o).to_lowercase().contains("error") && o.stdout.contains(":primitives/Int 2"),
        "{}",
        diagnostics(&o)
    );
    e.check(
        "SV5 macro product refusal bytes",
        o.read_tmp("user.cl") == before,
        o.read_tmp("user.cl"),
    );
    restart(
        &mut e,
        "SV5 macro product refusal",
        o,
        "(f)",
        ":primitives/Int 2",
    );
    e.finish();
}

fn macro_takeover_replaces_all_owning_forms(call: &str, workers: &str) {
    let original = "(defn f [] 1) ; KEEP-F\n(defmacro mk [] `(defn g [] 2))\n(mk) ; KEEP-CALL\n";
    let replacement = "(defmacro mk [] `(begin (defn f [] 3) (defn g [] 4)))";
    let expected = format!("\n ; KEEP-F\n{replacement}\n{call} ; KEEP-CALL\n");
    let mut o = bare()
        .user(original)
        .cli_flag("--priority-workers")
        .cli_flag(workers)
        .stdin(&format!("(begin {replacement} {call})\n(f)\n(g)\n/quit\n"))
        .output();
    let mut e = Evidence::default();
    e.check(
        "takeover: prompt accepts and evaluates both definitions",
        clean(&o)
            && o.stdout.contains(":primitives/Int 3")
            && o.stdout.contains(":primitives/Int 4"),
        diagnostics(&o),
    );
    let saved = o.read_tmp("user.cl");
    e.check(
        "takeover: one definition of f, neighbouring bytes and call comment kept",
        saved == expected && saved.matches("(defn f ").count() == 1,
        format!("expected={expected:?}\nactual={saved:?}"),
    );
    for cold in [true, false] {
        let mut cr = o
            .run_again()
            .cli_flag("--priority-workers")
            .cli_flag(workers);
        if cold {
            cr = cr.cli_flag("--no-cache");
        }
        o = cr.stdin("(f)\n(g)\n/quit\n").output();
        e.check(
            &format!("takeover: restart no-cache={cold} restores both values"),
            clean(&o)
                && o.stdout.contains(":primitives/Int 3")
                && o.stdout.contains(":primitives/Int 4"),
            diagnostics(&o),
        );
        e.check(
            &format!("takeover: restart no-cache={cold} keeps saved bytes"),
            o.read_tmp("user.cl") == expected,
            o.read_tmp("user.cl"),
        );
    }
    e.finish();
}

// spec: repl/spec/15-session-persistence.md §15.1; design/int/s130-src-defects.md §22.3 — an exact macro call displaces every old owner.
// defect: class=authored-order-loss locus=src/save/patch.rs found=S130 owner=/dev
#[test]
fn sv5_macro_takeover_exact_call_one_worker() {
    macro_takeover_replaces_all_owning_forms("(mk)", "1");
}

// spec: repl/spec/15-session-persistence.md §15.1; design/int/s130-src-defects.md §22.3 — an exact macro call displaces every old owner.
// defect: class=authored-order-loss locus=src/save/patch.rs found=S130 owner=/dev
#[test]
fn sv5_macro_takeover_exact_call_four_workers() {
    macro_takeover_replaces_all_owning_forms("(mk)", "4");
}

// spec: repl/spec/15-session-persistence.md §15.1; design/int/s130-src-defects.md §22.3 — a respelled macro call displaces every old owner.
// defect: class=authored-order-loss locus=src/save/patch.rs found=S130 owner=/dev
#[test]
fn sv5_macro_takeover_qualified_call_one_worker() {
    macro_takeover_replaces_all_owning_forms("(user/mk)", "1");
}

// spec: repl/spec/15-session-persistence.md §15.1; design/int/s130-src-defects.md §22.3 — a respelled macro call displaces every old owner.
// defect: class=authored-order-loss locus=src/save/patch.rs found=S130 owner=/dev
#[test]
fn sv5_macro_takeover_qualified_call_four_workers() {
    macro_takeover_replaces_all_owning_forms("(user/mk)", "4");
}

fn macro_answers(o: &CrOutput, values: &[i32]) -> bool {
    let actual: Vec<i32> = regex::Regex::new(r"(?m)(?:^|> ):primitives/Int (-?\d+)\r?$")
        .unwrap()
        .captures_iter(&o.stdout)
        .map(|capture| capture[1].parse().unwrap())
        .collect();
    actual == values
}

fn macro_values(o: &CrOutput, values: &[i32]) -> bool {
    clean(o) && macro_answers(o, values)
}

fn macro_restarts(
    e: &mut Evidence,
    label: &str,
    mut o: CrOutput,
    workers: &str,
    expressions: &str,
    values: &[i32],
    expected: &str,
) {
    for cold in [false, true] {
        let mut cr = o
            .run_again()
            .cli_flag("--priority-workers")
            .cli_flag(workers);
        if cold {
            cr = cr.cli_flag("--no-cache");
        }
        o = cr.stdin(&format!("{expressions}\n/quit\n")).output();
        e.check(
            &format!("{label}: restart no-cache={cold} values"),
            macro_values(&o, values),
            diagnostics(&o),
        );
        e.check(
            &format!("{label}: restart no-cache={cold} bytes"),
            o.read_tmp("user.cl") == expected,
            o.read_tmp("user.cl"),
        );
    }
}

const ORDERED_MACROS: &str =
    "(defmacro k [] '1)\n(defn first [] (k))\n(defmacro k [] '2)\n(defn second [] (k))\n";
const OLD_MK: &str = "(defmacro mk [] '(defn g [] 2))";
const TAKEOVER_MK: &str = "(defmacro mk [] '(begin (defmacro k [] '3) (defn g [] 4)))";

fn macro_checkpoint_takeover(workers: &str) {
    let mut e = Evidence::default();
    for call in ["(mk)", "(user/mk)"] {
        for below in [false, true] {
            let written = "(defmacro k [] '1)\n(defn first [] (k))\n";
            let original = if below {
                format!("{OLD_MK}\n{call}\n{written}")
            } else {
                format!("{written}{OLD_MK}\n{call}\n")
            };
            let expected = if below {
                format!("{TAKEOVER_MK}\n{call}\n\n(defn first [] (k))\n")
            } else {
                original.replace(OLD_MK, TAKEOVER_MK)
            };
            let label = format!("SG1 workers={workers} call={call} below={below}");
            let o = bare()
                .user(&original)
                .cli_flag("--priority-workers")
                .cli_flag(workers)
                .stdin(&format!(
                    "(begin {TAKEOVER_MK} {call})\n(first)\n(g)\n(k)\n/quit\n"
                ))
                .output();
            e.check(
                &format!("{label}: live values"),
                macro_values(&o, &[1, 4, 3]),
                diagnostics(&o),
            );
            e.check(
                &format!("{label}: written macro and source order"),
                o.read_tmp("user.cl") == expected,
                format!("expected={expected:?} actual={:?}", o.read_tmp("user.cl")),
            );
            macro_restarts(
                &mut e,
                &label,
                o,
                workers,
                "(first)\n(g)\n(k)",
                &[if below { 3 } else { 1 }, 4, 3],
                &expected,
            );
        }
    }
    e.finish();
}

// spec: spec/09-macros.md §9.12.1; repl/spec/15-session-persistence.md §15.4 — SG1 preserves source-ordered macro checkpoints.
// defect: class=authored-order-loss locus=src/save/patch.rs found=S130 owner=/dev
#[test]
fn sg1_macro_checkpoint_takeover_one_worker() {
    macro_checkpoint_takeover("1");
}

// spec: spec/09-macros.md §9.12.1; repl/spec/15-session-persistence.md §15.4 — SG1 preserves source-ordered macro checkpoints.
// defect: class=authored-order-loss locus=src/save/patch.rs found=S130 owner=/dev
#[test]
fn sg1_macro_checkpoint_takeover_four_workers() {
    macro_checkpoint_takeover("4");
}

fn refused_macro_shrink(workers: &str) {
    let original = "(defmacro mk [] `(begin (defn f [] 3) (defn g [] 4)))\n(mk)\n";
    let expected = format!("{original}\n(defn fresh [] 7)\n");
    let o = bare().user(original).cli_flag("--priority-workers").cli_flag(workers)
        .stdin("(begin (defmacro mk [] `(defn g [] 2)) (mk))\n(f)\n(g)\n/sh cp user.cl after-refusal.cl\n(defn fresh [] 7)\n(fresh)\n/quit\n").output();
    let mut e = Evidence::default();
    let text = diagnostics(&o);
    e.check(
        "GM1: refuses dropping f",
        text.contains("cannot re-enter")
            && text.contains("no longer defines `f`")
            && text.contains("§9.6.1"),
        &text,
    );
    e.check(
        "GM1: live definitions retained",
        o.status.success() && macro_answers(&o, &[3, 4, 7]),
        &text,
    );
    e.check(
        "GM1: refusal leaves file byte-identical",
        o.read_tmp("after-refusal.cl") == original,
        o.read_tmp("after-refusal.cl"),
    );
    e.check(
        "GM1: later save retains file macro",
        o.read_tmp("user.cl") == expected,
        o.read_tmp("user.cl"),
    );
    macro_restarts(
        &mut e,
        "GM1",
        o,
        workers,
        "(f)\n(g)\n(fresh)",
        &[3, 4, 7],
        &expected,
    );
    e.finish();
}

// spec: spec/09-macros.md §9.6.1 — GM1 refused re-entry leaves the backing file unchanged.
// defect: class=partial-record-update locus=src/eval.rs found=S130 owner=/dev
#[test]
fn gm1_refused_macro_shrink_one_worker() {
    refused_macro_shrink("1");
}

// spec: spec/09-macros.md §9.6.1 — GM1 refused re-entry leaves the backing file unchanged.
// defect: class=partial-record-update locus=src/eval.rs found=S130 owner=/dev
#[test]
fn gm1_refused_macro_shrink_four_workers() {
    refused_macro_shrink("4");
}

fn repeated_macro_save(workers: &str) {
    let expected = format!("{ORDERED_MACROS}\n(defn fresh [] 7)\n");
    let o = bare()
        .user(ORDERED_MACROS)
        .cli_flag("--priority-workers")
        .cli_flag(workers)
        .stdin("(first)\n(second)\n(defn fresh [] 7)\n(fresh)\n/quit\n")
        .output();
    let mut e = Evidence::default();
    e.check(
        "SG2: live checkpoint and appended values",
        macro_values(&o, &[1, 2, 7]),
        diagnostics(&o),
    );
    e.check(
        "SG2: original bytes plus append",
        o.read_tmp("user.cl") == expected,
        o.read_tmp("user.cl"),
    );
    macro_restarts(
        &mut e,
        "SG2",
        o,
        workers,
        "(first)\n(second)\n(fresh)",
        &[1, 2, 7],
        &expected,
    );
    e.finish();
}

// spec: spec/09-macros.md §9.12.1; repl/spec/15-session-persistence.md §15.4 — SG2 saves valid repeated macro definitions.
// defect: class=wrong-reject locus=src/save/patch.rs found=S130 owner=/dev
#[test]
fn sg2_repeated_macro_save_one_worker() {
    repeated_macro_save("1");
}

// spec: spec/09-macros.md §9.12.1; repl/spec/15-session-persistence.md §15.4 — SG2 saves valid repeated macro definitions.
// defect: class=wrong-reject locus=src/save/patch.rs found=S130 owner=/dev
#[test]
fn sg2_repeated_macro_save_four_workers() {
    repeated_macro_save("4");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.4 — SV6: a failed write is reported and the next save includes both turns.
#[cfg(unix)]
#[test]
fn sv6_failed_write_keeps_bytes_and_next_save_retries_both() {
    use super::e2e::Stage::*;
    let cr = bare().user(QA_FILE).file("copies/.keep", "");
    let _permissions = SavePermissions::remember(cr.tmpdir_path());
    let o = cr.staged_output(&[
        Observe(read_only),
        Line("(defn unsaved [] 7)"),
        Observe(copy_failed_bytes),
        Observe(writable),
        Line("(defn next [] 8)"),
        Line("(unsaved)"),
        Line("(next)"),
        Line("/quit"),
    ]);
    let t = diagnostics(&o);
    assert!(
        t.contains("failed to save") && t.contains("Permission denied"),
        "SV6 write failure must actually occur\n{t}"
    );
    let mut e = Evidence::default();
    let failed_turn = o
        .stdout
        .split("(Fn [] primitives/Int) user/unsaved")
        .nth(1)
        .unwrap_or(&o.stdout)
        .split("(Fn [] primitives/Int) user/next")
        .next()
        .unwrap();
    e.check(
        "SV6 failed write reports no save success",
        failed_turn.contains("Error: failed to save ")
            && failed_turn.contains("the definition is not saved;")
            && !failed_turn.contains("[updated:")
            && !failed_turn
                .lines()
                .filter(|line| !line.starts_with("Error: failed to save "))
                .any(|line| line.to_lowercase().contains("saved"))
            && !o.stderr.to_lowercase().contains("successfully saved"),
        &t,
    );
    e.check(
        "SV6 failed write old bytes",
        o.read_tmp("copies/failed.cl") == QA_FILE,
        o.read_tmp("copies/failed.cl"),
    );
    e.check(
        "SV6 retry both, other bytes kept",
        o.read_tmp("user.cl") == format!("{QA_FILE}\n(defn unsaved [] 7)\n\n(defn next [] 8)\n"),
        o.read_tmp("user.cl"),
    );
    e.check(
        "SV6 live both",
        o.stdout.contains(":primitives/Int 7") && o.stdout.contains(":primitives/Int 8"),
        &t,
    );
    restart(
        &mut e,
        "SV6 retry",
        o,
        "(primitives/add-i64 (unsaved) (next))",
        ":primitives/Int 15",
    );
    e.finish();
}

// spec: repl/spec/15-session-persistence.md §15.1; repl/spec/14-file-watching.md §14.5 — SV6: a conflicting disk save that fails to compile is reported and never overwritten.
#[test]
fn sv6_conflicting_disk_save_refuses_definition_without_overwrite() {
    use super::e2e::Stage::*;
    const CONFLICT: &str = "; DISK-SAVE: KEEP\n(defn a [] (primitives/add-i64 1 \"wrong\"))\n";
    let o = bare().user(QA_FILE).staged_output(&[
        Line("(a)"),
        Write("user.cl", CONFLICT.as_bytes()),
        Line("(defn refused [] 8)"),
        Line("818181"),
    ]);
    assert!(
        o.stdout.contains(":primitives/Int 1"),
        "initial source must be loaded: {}",
        diagnostics(&o)
    );
    let mut e = Evidence::default();
    e.check(
        "SV6 disk conflict reported",
        o.stdout.contains("[errors: user.cl]")
            && o.stdout.contains("Cannot evaluate")
            && !o.stdout.contains(":primitives/Int 818181"),
        diagnostics(&o),
    );
    e.check(
        "SV6 disk conflict bytes untouched",
        o.read_tmp("user.cl") == CONFLICT,
        o.read_tmp("user.cl"),
    );
    e.finish();
}

// spec: repl/spec/15-session-persistence.md §15.4 — SV7: the current module alone receives the save.
// defect: class=authored-order-loss locus=src/save.rs found=S130 owner=/dev
#[test]
fn sv7_saving_another_module_keeps_both_files_text() {
    let original_user = "(defn user-value [] 4)\n; USER-KEEP\n";
    let o = bare()
        .user(original_user)
        .file("m.cl", QA_FILE)
        .stdin("/mod m\n(defn added [] 9)\n(added)\n/quit\n")
        .output();
    assert!(
        clean(&o) && o.stdout.contains(":primitives/Int 9"),
        "{}",
        diagnostics(&o)
    );
    let mut e = Evidence::default();
    e.check(
        "SV7 user unchanged",
        o.read_tmp("user.cl") == original_user,
        o.read_tmp("user.cl"),
    );
    e.check(
        "SV7 m patched",
        o.read_tmp("m.cl") == format!("{QA_FILE}\n(defn added [] 9)\n"),
        o.read_tmp("m.cl"),
    );
    restart(&mut e, "SV7", o, "(m/added)", ":primitives/Int 9");
    e.finish();
}

// spec: repl/spec/15-session-persistence.md §15.4 — SV8: mixed re-entry is repeatable and does not compound text loss.
// defect: class=authored-order-loss locus=src/save.rs found=S130 owner=/dev
#[test]
fn sv8_twenty_mixed_turns_have_one_repeatable_saved_text() {
    let mut turns = String::new();
    let mut expected = QA_FILE.to_owned();
    for i in 0..10 {
        turns.push_str(&format!("(defn f{i} [] {i})\n"));
    }
    for i in 0..10 {
        turns.push_str(&format!("(defn f{i} [] {})\n", i + 10));
        expected.push_str(&format!("\n(defn f{i} [] {})\n", i + 10));
    }
    turns.push_str("(f9)\n/quit\n");
    let o = bare().user(QA_FILE).stdin(&turns).output();
    assert!(
        clean(&o) && o.stdout.contains(":primitives/Int 19"),
        "{}",
        diagnostics(&o)
    );
    let mut e = Evidence::default();
    let first = o.read_tmp("user.cl");
    e.check("SV8 twenty turns", first == expected, &first);
    let o = o.run_again().stdin(&turns).output();
    assert!(
        clean(&o) && o.stdout.contains(":primitives/Int 19"),
        "{}",
        diagnostics(&o)
    );
    e.check(
        "SV8 repeat",
        o.read_tmp("user.cl") == first,
        o.read_tmp("user.cl"),
    );
    restart(&mut e, "SV8", o, "(f9)", ":primitives/Int 19");
    e.finish();
}

fn preserved_lines(before: &str, after: &str) -> bool {
    let lines: Vec<_> = before.split_inclusive('\n').collect();
    let result: Vec<_> = after.split_inclusive('\n').collect();
    let mut position = 0;
    for line in &lines {
        if lines.iter().filter(|s| *s == line).count()
            != result.iter().filter(|s| *s == line).count()
        {
            return false;
        }
        let Some(found) = result[position..].iter().position(|s| s == line) else {
            return false;
        };
        position += found + 1;
    }
    true
}

fn snapshot_paid(root: &std::path::Path) -> Result<(), String> {
    std::fs::copy(root.join("user.cl"), root.join("snapshots/paid.cl"))
        .map_err(|e| e.to_string())?;
    let modified = std::fs::metadata(root.join("user.cl"))
        .map_err(|e| e.to_string())?
        .modified()
        .map_err(|e| e.to_string())?;
    std::fs::write(root.join("snapshots/paid-time"), format!("{modified:?}"))
        .map_err(|e| e.to_string())
}
fn snapshot_idle(root: &std::path::Path) -> Result<(), String> {
    let modified = std::fs::metadata(root.join("user.cl"))
        .map_err(|e| e.to_string())?
        .modified()
        .map_err(|e| e.to_string())?;
    std::fs::write(root.join("snapshots/idle-time"), format!("{modified:?}"))
        .map_err(|e| e.to_string())
}
fn no_definition_preserved(o: &CrOutput) -> bool {
    let restored = std::fs::read(o.tmpdir.join("user.cl")).ok();
    let paid = std::fs::read(o.tmpdir.join("snapshots/paid.cl")).ok();
    let same_time = o.read_tmp("snapshots/paid-time") == o.read_tmp("snapshots/idle-time");
    let same_text = restored.is_some() && restored == paid;
    eprintln!("NO-DEFINITION unchanged-time={same_time} restored-bytes={same_text}");
    same_time && same_text
}

// spec: repl/spec/15-session-persistence.md §15.4 — diagnostic generator: lines outside the touched form survive once, in order.
#[test]
fn save_generator_reports_losses_before_counting() {
    use super::e2e::Stage::*;
    let sample = "; A\n(defn a [] 1)\n; B\n";
    assert!(preserved_lines(sample, sample));
    assert!(!preserved_lines(sample, "(defn a [] 1)\n; B\n"));
    assert!(!preserved_lines(sample, "; A\n; A\n(defn a [] 1)\n; B\n"));
    assert!(!preserved_lines(sample, "; B\n(defn a [] 1)\n; A\n"));
    let mut losses = Vec::new();
    let mut count = 0;
    for form in [
        "(defn a [] 1)",
        "(defn a []\n  1)",
        "(defn a [] ; INNER\n  1)",
    ] {
        for (layout, newline) in [("lf", "\n"), ("crlf", "\r\n")] {
            for (position, prefix, suffix) in [
                ("above", "; KEEP-ABOVE\n", ""),
                ("below", "", "; KEEP-BELOW\n"),
                ("both", "; KEEP-ABOVE\n", "; KEEP-BELOW\n"),
            ] {
                for operation in ["append", "replace"] {
                    let original =
                        format!("; KEEP-HEADER\n{prefix}{form}\n{suffix}").replace('\n', newline);
                    let entered = if operation == "append" {
                        "(defn added [] 9)"
                    } else {
                        "(defn a [] 2)"
                    };
                    let o = bare()
                        .user(&original)
                        .file("snapshots/.keep", "")
                        .staged_output(&[
                            Line(entered),
                            Observe(snapshot_paid),
                            Line("1"),
                            Observe(snapshot_idle),
                            Remove("user.cl"),
                            Line("1"),
                        ]);
                    assert!(clean(&o), "generator setup\n{}", diagnostics(&o));
                    let outside = if operation == "replace" {
                        original.replace(&format!("{form}\n").replace('\n', newline), "")
                    } else {
                        original.clone()
                    };
                    let after =
                        std::fs::read_to_string(o.tmpdir.join("user.cl")).unwrap_or_default();
                    if !preserved_lines(&outside, &after) || !no_definition_preserved(&o) {
                        let id = format!("{layout}/{position}/{operation}/{form:?}");
                        // Every loss is emitted before the summary counts.
                        eprintln!("LOSS {id}\nbefore={original:?}\nafter={after:?}");
                        losses.push(id);
                    }
                    count += 1;
                }
            }
        }
    }
    for (name, original, entered, outside, saved_form) in [
        (
            "repeated macro checkpoints",
            ORDERED_MACROS.to_owned(),
            "(defn fresh [] 7)".to_owned(),
            ORDERED_MACROS.to_owned(),
            "(defn fresh [] 7)",
        ),
        (
            "earlier macro consumer before generating call",
            format!("(defmacro k [] '1)\n(defn first [] (k))\n{OLD_MK}\n(mk)\n"),
            format!("(begin {TAKEOVER_MK} (mk))"),
            "(defmacro k [] '1)\n(defn first [] (k))\n(mk)\n".to_owned(),
            TAKEOVER_MK,
        ),
    ] {
        let o = bare()
            .user(&original)
            .file("snapshots/.keep", "")
            .staged_output(&[
                Line(&entered),
                Observe(snapshot_paid),
                Line("1"),
                Observe(snapshot_idle),
                Remove("user.cl"),
                Line("1"),
            ]);
        let after = std::fs::read_to_string(o.tmpdir.join("user.cl")).unwrap_or_default();
        if !clean(&o)
            || !preserved_lines(&outside, &after)
            || !after.contains(saved_form)
            || !no_definition_preserved(&o)
            || after
                .find("(defmacro k")
                .zip(after.find("(defn first"))
                .is_none_or(|(definition, use_)| definition >= use_)
        {
            eprintln!(
                "LOSS {name}\nbefore={original:?}\nafter={after:?}\n{}",
                diagnostics(&o)
            );
            losses.push(name.to_owned());
        }
        count += 1;
    }
    eprintln!("SAVE GENERATOR: {count} cases, {} losses", losses.len());
}

#[cfg(unix)]
fn source_hashes(root: &std::path::Path, files: &[&str]) -> String {
    let output = std::process::Command::new("sha256sum")
        .current_dir(root)
        .args(files)
        .output()
        .expect("source hashes");
    assert!(output.status.success());
    String::from_utf8(output.stdout).unwrap()
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.4 — WS8 / FW1: failed extraction keeps every original byte.
// defect: class=partial-record-update locus=src/inline_mod.rs found=S130 owner=/dev
#[cfg(unix)]
#[test]
fn ws8_file_size_limit_keeps_child_parent_and_both_whole_in_each_mode() {
    let mut evidence = Evidence::default();
    for mode in ["run", "link", "repl"] {
        for shape in ["child", "parent", "both"] {
            let body = format!(
                ";; {}\n(defn c [] 4)\n",
                "C".repeat(if shape == "parent" { 0 } else { 10_000 })
            );
            let parent = format!(
                ";; {}\n(mod aa\n{body})\n(defn main [] (primitives/pure (user.aa/c)))\n",
                "P".repeat(if shape == "child" { 0 } else { 20_000 })
            );
            // Review's FW1 child: 10,016 bytes, whose old restore was truncated to 8,192.
            let old_child = format!(";; {}\n(defn c [] 3)\n", "O".repeat(9_998));
            assert_eq!(old_child.len(), 10_016);
            for limited in [false, true] {
                let cr = bare().user(&parent).file("user/aa.cl", &old_child);
                let before = source_hashes(&cr.tmpdir_path(), &["user.cl", "user/aa.cl"]);
                let cr = if limited {
                    cr.file_size_limit(8_192)
                } else {
                    cr
                };
                let out = match mode {
                    "run" => cr.run("user.cl").output(),
                    "link" => cr
                        .cli_flag("-o")
                        .cli_flag("program")
                        .link("user.cl")
                        .output(),
                    _ => cr.stdin("(user.aa/c)\n/quit\n").output(),
                };
                let after = source_hashes(&out.tmpdir, &["user.cl", "user/aa.cl"]);
                eprintln!(
                    "WS8 {mode} {shape} limited={limited}\nbefore:\n{before}after:\n{after}{}",
                    diagnostics(&out)
                );
                if limited {
                    evidence.check(
                        &format!("WS8 {mode} {shape} whole bytes"),
                        out.read_tmp("user.cl") == parent
                            && out.read_tmp("user/aa.cl") == old_child
                            && before == after,
                        diagnostics(&out),
                    );
                    evidence.check(
                        &format!("WS8 {mode} {shape} error"),
                        diagnostics(&out).contains("File too large")
                            && diagnostics(&out).contains("user"),
                        diagnostics(&out),
                    );
                } else {
                    evidence.check(
                        &format!("WS8 {mode} {shape} writable control"),
                        !diagnostics(&out).contains("error")
                            && out.status.code() == Some(if mode == "run" { 4 } else { 0 })
                            && (mode != "repl" || out.stdout.contains(":primitives/Int 4"))
                            && out.read_tmp("user/aa.cl") == format!("\n{body}"),
                        diagnostics(&out),
                    );
                }
            }
        }
    }
    evidence.finish();
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.4 — FW3 / WS5: saves preserve occupied temporary names and do not read leftovers.
// defect: class=partial-record-update locus=src/save.rs::atomic_write found=S130 owner=/dev
#[cfg(unix)]
#[test]
fn fw3_temporary_file_link_and_leftover_survive_cut_and_save() {
    use std::os::unix::fs::symlink;
    let mut evidence = Evidence::default();
    for mode in ["run", "link", "repl"] {
        for kind in ["file", "link", "leftover"] {
            let cr = bare()
                .user("(mod aa (defn c [] 4))\n(defn main [] (primitives/pure (user.aa/c)))\n")
                .file("notes.txt", "author's notes\n");
            let root = cr.tmpdir_path();
            let temp = if kind == "leftover" {
                "user.cl.999999.0.tmp"
            } else {
                "user.cl.tmp"
            };
            if kind == "link" {
                symlink("notes.txt", root.join(temp)).unwrap();
            } else {
                std::fs::write(root.join(temp), "(defn ghost [] 99)\n").unwrap();
            }
            let before = std::fs::read(root.join(temp)).unwrap();
            let out = match mode {
                "run" => cr.run("user.cl").output(),
                "link" => cr
                    .cli_flag("-o")
                    .cli_flag("program")
                    .link("user.cl")
                    .output(),
                _ => cr
                    .stdin("(defn saved [] 8)\n(ghost)\n(saved)\n/quit\n")
                    .output(),
            };
            let text = diagnostics(&out);
            evidence.check(
                &format!("FW3 {mode} {kind} bytes"),
                std::fs::read(out.tmpdir.join(temp)).ok().as_deref() == Some(before.as_slice())
                    && out.read_tmp("notes.txt") == "author's notes\n"
                    && (kind != "link"
                        || std::fs::read_link(out.tmpdir.join(temp)).ok().as_deref()
                            == Some(std::path::Path::new("notes.txt"))),
                &text,
            );
            evidence.check(
                &format!("FW3 {mode} {kind} loaded source"),
                out.status.code() == Some(if mode == "run" { 4 } else { 0 })
                    && (mode != "repl"
                        || (text.contains("undefined variable: ghost")
                            && out.stdout.contains(":primitives/Int 8")
                            && out.read_tmp("user.cl").contains("(defn saved [] 8)"))),
                &text,
            );
            eprintln!("FW3 {mode} {kind}\n{text}");
        }
    }
    evidence.finish();
}

#[cfg(unix)]
struct SavePermissions(std::path::PathBuf, std::fs::Permissions);
#[cfg(unix)]
impl SavePermissions {
    fn remember(path: std::path::PathBuf) -> Self {
        let permissions = std::fs::metadata(&path).unwrap().permissions();
        Self(path, permissions)
    }
}
#[cfg(unix)]
impl Drop for SavePermissions {
    fn drop(&mut self) {
        if self.0.exists() {
            let _ = std::fs::set_permissions(&self.0, self.1.clone());
        }
    }
}
#[cfg(unix)]
fn read_only(root: &std::path::Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(root, std::fs::Permissions::from_mode(0o500))
        .map_err(|e| e.to_string())
}
#[cfg(unix)]
fn writable(root: &std::path::Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(root, std::fs::Permissions::from_mode(0o700))
        .map_err(|e| e.to_string())
}
fn copy_failed_bytes(root: &std::path::Path) -> Result<(), String> {
    std::fs::copy(root.join("user.cl"), root.join("copies/failed.cl"))
        .map(|_| ())
        .map_err(|e| e.to_string())
}

const RL5_PARENT: &str = "; PARENT-KEEP\n(import [m [h]])\n(defn k [] (h))\n; END-KEEP\n";
const RL5_BROKEN: &str = "; BROKEN-KEEP\n(import [m [h]])\n(defn k [] (missing))\n; END-BROKEN\n";

#[cfg(unix)]
fn row11(leg: &str) {
    use super::e2e::Stage::*;
    let cr = bare()
        .user(RL5_PARENT)
        .file("m.cl", "(defn h [] 7)\n")
        .file("user/.keep", "");
    let _permissions = SavePermissions::remember(cr.tmpdir_path());
    let own_save = matches!(leg, "11d" | "11e");
    let mut stages = vec![Line("(k)")];
    if own_save {
        stages.extend([
            Write("user.cl", RL5_BROKEN.as_bytes()),
            LineUntilOutput("/sh true", "[errors: user.cl]"),
        ]);
    } else if leg != "control" {
        stages.extend([
            Write("m.cl", b"(defn h [] (missing))\n"),
            LineUntilOutput("/sh true", "[errors: m.cl]"),
        ]);
    }
    if leg == "11c" {
        stages.push(Observe(read_only));
    }
    stages.push(Line("(mod jj (defn c [] 4))"));
    if leg == "11c" {
        stages.extend([Observe(writable), Line("1")]);
    }
    if matches!(leg, "11b" | "11e") {
        stages.extend([Remove("user.cl"), Line("1")]);
    }
    stages.push(Line("/quit"));
    let mut o = cr.staged_output(&stages);
    let text = diagnostics(&o);
    let saved = std::fs::read_to_string(o.tmpdir.join("user.cl")).unwrap_or_default();
    let base = if leg == "11d" { RL5_BROKEN } else { RL5_PARENT };
    let mut e = Evidence::default();
    e.check(
        &format!("RL5 {leg} declaration once, every other byte kept"),
        saved.matches("(mod jj)").count() == 1 && saved.replace("(mod jj)\n\n", "") == base,
        format!("{saved:?}\n{text}"),
    );
    e.check(
        &format!("RL5 {leg} child body"),
        o.read_tmp("user/jj.cl") == "(defn c [] 4)",
        &text,
    );
    if leg == "11c" {
        e.check(
            "RL5 11c declaration error then silent retry",
            text.contains("the declaration is not saved")
                && text.contains("Permission denied")
                && !text.contains("the definition is not saved")
                && text.matches("Error: failed to save").count() == 1,
            &text,
        );
    } else if leg == "control" {
        e.check("RL5 control no error", clean(&o), &text);
    }
    for no_cache in [false, true] {
        let mut cr = o.run_again().file("m.cl", "(defn h [] 7)\n");
        if leg == "11d" {
            cr = cr.file("user.cl", &saved);
        }
        if no_cache {
            cr = cr.cli_flag("--no-cache");
        }
        let next = if leg == "11d" {
            cr.staged_output(&[
                Line("1"),
                Write("user.cl", format!("(mod jj)\n{RL5_PARENT}").as_bytes()),
                LineUntilOutput("/sh true", "[updated: user.cl]"),
                Line("(user.jj/c)"),
                Line("(k)"),
            ])
        } else {
            cr.stdin("(user.jj/c)\n(k)\n/quit\n").output()
        };
        e.check(
            &format!("RL5 {leg} restart no_cache={no_cache}"),
            next.status.success()
                && next.stdout.contains(":primitives/Int 4")
                && next.stdout.contains(":primitives/Int 7"),
            diagnostics(&next),
        );
        o = next;
    }
    e.finish();
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.9; repl/spec/15-session-persistence.md §15.1 — RL5 row 11a: a waiting parent keeps its typed child's declaration.
#[cfg(unix)]
#[test]
fn rl5_row11a_waiting_parent_keeps_typed_declaration() {
    row11("11a");
}
// spec: repl/spec/14-file-watching.md §14.9; spec/08-modules.md §8.2.2 — RL5 row 11b: a deleted waiting parent returns with its declaration and comments.
#[cfg(unix)]
#[test]
fn rl5_row11b_deleted_waiting_parent_returns_with_declaration() {
    row11("11b");
}
// spec: repl/spec/15-session-persistence.md §15.1; spec/08-modules.md §8.2.2 — RL5 row 11c: a failed declaration save is owed and retried after an expression.
#[cfg(unix)]
#[test]
fn rl5_row11c_failed_declaration_save_retries_after_expression() {
    row11("11c");
}
// spec: repl/spec/14-file-watching.md §14.9; spec/08-modules.md §8.2.2 — RL5 row 11d: only the declaration joins the user's broken save.
#[cfg(unix)]
#[test]
fn rl5_row11d_broken_own_save_keeps_every_other_byte() {
    row11("11d");
}
// spec: repl/spec/14-file-watching.md §14.9; spec/08-modules.md §8.2.2 — RL5 row 11e: deleting a broken save restores last compiled text and declaration.
#[cfg(unix)]
#[test]
fn rl5_row11e_deleted_broken_save_restores_held_declaration() {
    row11("11e");
}
// spec: repl/spec/15-session-persistence.md §15.1, §15.4 — RL5 row 11 control: one typed child changes the parent once; a later expression writes nothing.
#[cfg(unix)]
#[test]
fn rl5_row11_control_parent_changes_once() {
    row11("control");
    use super::e2e::Stage::*;
    fn stamp(root: &std::path::Path) -> Result<(), String> {
        let modified = std::fs::metadata(root.join("user.cl"))
            .unwrap()
            .modified()
            .unwrap();
        std::fs::write(root.join("stamp"), format!("{modified:?}")).map_err(|e| e.to_string())
    }
    fn changed(root: &std::path::Path) -> Result<(), String> {
        let old = std::fs::read_to_string(root.join("stamp")).unwrap();
        let now = format!(
            "{:?}",
            std::fs::metadata(root.join("user.cl"))
                .unwrap()
                .modified()
                .unwrap()
        );
        if now == old {
            Err("typed declaration did not move mtime".into())
        } else {
            stamp(root)
        }
    }
    fn unchanged(root: &std::path::Path) -> Result<(), String> {
        let old = std::fs::read_to_string(root.join("stamp")).unwrap();
        let now = format!(
            "{:?}",
            std::fs::metadata(root.join("user.cl"))
                .unwrap()
                .modified()
                .unwrap()
        );
        if now == old {
            Ok(())
        } else {
            Err("expression rewrote paid parent".into())
        }
    }
    let o = bare()
        .user(RL5_PARENT)
        .file("m.cl", "(defn h [] 7)\n")
        .staged_output(&[
            Observe(stamp),
            Line("(mod jj (defn c [] 4))"),
            Observe(changed),
            Line("1"),
            Observe(unchanged),
        ]);
    assert!(clean(&o), "{}", diagnostics(&o));
}

// spec: repl/spec/14-file-watching.md §14.9; spec/08-modules.md §8.2.2 — an unreadable never-compiled entry is not replaced by a typed child's declaration.
#[cfg(unix)]
#[test]
fn rl5_unreadable_never_compiled_entry_not_overwritten_by_child() {
    use super::e2e::Stage::*;
    use std::os::unix::fs::PermissionsExt;
    fn capture_and_open(root: &std::path::Path) -> Result<(), String> {
        let path = root.join("user.cl");
        let mode = std::fs::metadata(&path)
            .map_err(|e| e.to_string())?
            .permissions()
            .mode()
            & 0o777;
        std::fs::write(root.join("copies/mode"), mode.to_string()).map_err(|e| e.to_string())?;
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o600))
            .map_err(|e| e.to_string())?;
        std::fs::copy(&path, root.join("copies/after-child.cl"))
            .map(|_| ())
            .map_err(|e| e.to_string())
    }
    const ORIGINAL: &str = "; private\n(defn a [] 1)\n";
    let mut e = Evidence::default();
    for workers in ["1", "4"] {
        for no_cache in [false, true] {
            let label = format!("unreadable entry workers={workers} no_cache={no_cache}");
            let mut cr = bare()
                .user(ORIGINAL)
                .file("copies/.keep", "")
                .cli_flag("--priority-workers")
                .cli_flag(workers);
            if no_cache {
                cr = cr.cli_flag("--no-cache");
            }
            let path = cr.tmpdir_path().join("user.cl");
            let _permissions = SavePermissions::remember(path.clone());
            std::fs::set_permissions(path, std::fs::Permissions::from_mode(0)).unwrap();
            let mut o =
                cr.staged_output(&[Line("(mod jj (defn c [] 4))"), Observe(capture_and_open)]);
            e.check(
                &label,
                o.read_tmp("copies/after-child.cl") == ORIGINAL
                    && o.read_tmp("copies/mode") == "0"
                    && o.read_tmp("user.cl") == ORIGINAL,
                format!(
                    "mode={}, captured={:?}\n{}",
                    o.read_tmp("copies/mode"),
                    o.read_tmp("copies/after-child.cl"),
                    diagnostics(&o)
                ),
            );
            for restart_no_cache in [false, true] {
                let mut cr = o
                    .run_again()
                    .cli_flag("--priority-workers")
                    .cli_flag(workers);
                if restart_no_cache {
                    cr = cr.cli_flag("--no-cache");
                }
                o = cr.stdin("(a)\n/quit\n").output();
                e.check(
                    &format!("{label} restart no_cache={restart_no_cache}"),
                    clean(&o) && macro_answers(&o, &[1]),
                    diagnostics(&o),
                );
            }
        }
    }
    e.finish();
}

// spec: repl/spec/15-session-persistence.md §15.1 — every module whose save fails is reported on each turn, then paid without losing either definition.
#[cfg(unix)]
#[test]
fn wf2_every_modules_failed_save_is_reported() {
    use super::e2e::Stage::*;
    let mut e = Evidence::default();
    for workers in ["1", "4"] {
        for no_cache in [false, true] {
            let label = format!("all failed saves workers={workers} no_cache={no_cache}");
            let mut cr = bare()
                .user("(import [m [g]])\n")
                .file("m.cl", "(defn g [] 1)\n")
                .cli_flag("--priority-workers")
                .cli_flag(workers);
            if no_cache {
                cr = cr.cli_flag("--no-cache");
            }
            let _permissions = SavePermissions::remember(cr.tmpdir_path());
            let mut o = cr.staged_output(&[
                Observe(read_only),
                Line("(defn k [] 7)"),
                Line("/mod m"),
                Line("(defn j [] 8)"),
                Line("1"),
                Observe(writable),
                Line("1"),
                Line("(j)"),
                Line("/mod user"),
                Line("(k)"),
            ]);
            let prompt = ::regex::Regex::new(r"\d+\+\d+ms; \S+> ").unwrap();
            let turns: Vec<_> = prompt.split(&o.stdout).skip(1).collect();
            for index in [2, 3] {
                let turn = turns.get(index).copied().unwrap_or("");
                for module in ["m", "user"] {
                    let expected = format!(
                        "failed to save {}/{}.cl: Permission denied (os error 13); the definition is not saved; until saved, a reload from an existing backing file or a restart loses it.",
                        o.tmpdir.display(),
                        module
                    );
                    e.check(
                        &format!("{label} turn={index} {module} error once"),
                        turn.matches(&expected).count() == 1,
                        format!("expected={expected}\n{}", diagnostics(&o)),
                    );
                }
            }
            e.check(
                &format!("{label} silent payment and both saved"),
                turns.get(4).is_some_and(|s| !s.contains("failed to save"))
                    && o.read_tmp("user.cl").contains("(defn k [] 7)")
                    && o.read_tmp("m.cl").contains("(defn j [] 8)")
                    && macro_answers(&o, &[1, 1, 8, 7]),
                diagnostics(&o),
            );
            for restart_no_cache in [false, true] {
                let mut cr = o
                    .run_again()
                    .cli_flag("--priority-workers")
                    .cli_flag(workers);
                if restart_no_cache {
                    cr = cr.cli_flag("--no-cache");
                }
                o = cr.stdin("(m/j)\n(k)\n/quit\n").output();
                e.check(
                    &format!("{label} restart no_cache={restart_no_cache}"),
                    clean(&o) && macro_answers(&o, &[8, 7]),
                    diagnostics(&o),
                );
            }
        }
    }
    e.finish();
}

// spec: repl/spec/14-file-watching.md §14.9 — an unedited library file stays deleted even when its configured library directory is inside the project.
#[test]
fn rl5_in_project_library_file_stays_deleted() {
    use super::e2e::Stage::*;
    let mut e = Evidence::default();
    for workers in ["1", "4"] {
        for no_cache in [false, true] {
            for external in [false, true] {
                let label =
                    format!("library external={external} workers={workers} no_cache={no_cache}");
                let library = tempfile::tempdir().unwrap();
                let mut cr = bare()
                    .user("(import [m [g]])\n")
                    .cli_flag("--priority-workers")
                    .cli_flag(workers);
                let file = if external {
                    library.path().join("m.cl")
                } else {
                    cr.tmpdir_path().join("lib/m.cl")
                };
                std::fs::create_dir_all(file.parent().unwrap()).unwrap();
                std::fs::write(&file, "(defn g [] 1)\n").unwrap();
                cr = cr.env("CRANELISP_LIB", file.parent().unwrap().to_str().unwrap());
                if no_cache {
                    cr = cr.cli_flag("--no-cache");
                }
                let o = cr.staged_output(&[
                    Line("(g)"),
                    Remove(file.to_str().unwrap()),
                    Line("1"),
                    Line("/quit"),
                ]);
                e.check(
                    &label,
                    clean(&o) && macro_answers(&o, &[1, 1]) && !file.exists(),
                    format!("library exists={}\n{}", file.exists(), diagnostics(&o)),
                );
            }
        }
    }
    e.finish();
}
