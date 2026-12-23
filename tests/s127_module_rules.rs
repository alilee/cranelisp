mod helpers;
use helpers::e2e::{CrOutput, Cranelisp, PreludeVariant, Stage};

fn bare() -> Cranelisp {
    Cranelisp::new().with_prelude(PreludeVariant::None)
}
fn text(o: &CrOutput) -> String {
    format!("{}{}", o.stdout, o.stderr)
}
fn program(c: Cranelisp, forms: &str, expr: &str, mode: &str) -> CrOutput {
    match mode {
        "repl" => c.stdin(&format!("{forms}\n{expr}\n")).output(),
        "run" => c
            .file(
                "main.cl",
                &format!("{forms}\n(defn main [] (primitives/pure {expr}))\n"),
            )
            .run("main.cl")
            .output(),
        "link" => c
            .file(
                "main.cl",
                &format!("{forms}\n(defn main [] (primitives/pure {expr}))\n"),
            )
            .link_then_run("main.cl")
            .output(),
        _ => unreachable!(),
    }
}
fn refused(o: &CrOutput, mode: &str, names: &[&str]) {
    let t = text(o);
    assert_eq!(
        o.status.code(),
        Some(if mode == "repl" { 0 } else { 1 }),
        "{t}"
    );
    assert!(t.to_lowercase().contains("error"), "required refusal: {t}");
    for name in names {
        assert!(t.contains(name), "refusal must name {name}: {t}");
    }
    assert!(!t.contains(":primitives/Int 42"), "refused code ran: {t}");
}
fn value(o: &CrOutput, mode: &str, expected: i32) {
    if mode == "repl" {
        assert_eq!(o.status.code(), Some(0), "{}", text(o));
        assert!(
            o.stdout.contains(&format!(":primitives/Int {expected}")),
            "{}",
            text(o)
        );
        assert!(!text(o).to_lowercase().contains("error"), "{}", text(o));
    } else {
        assert_eq!(o.status.code(), Some(expected), "{}", text(o));
    }
}

fn check_definition_export_disjoint_refused(mode: &str, reversed: bool) {
    for reverse in [reversed] {
        let forms = if reverse {
            "(export [m [f]])\n(defn- f [:primitives/Int n] n)"
        } else {
            "(defn- f [:primitives/Int n] n)\n(export [m [f]])"
        };
        let o = if mode == "repl" {
            let (first, second) = forms.split_once('\n').unwrap();
            bare()
                .file("m.cl", "(defn f [] 23)\n")
                .stdin(&format!("{first}\n818181\n{second}\n919191\n0\n"))
                .output()
        } else {
            program(bare().file("m.cl", "(defn f [] 23)\n"), forms, "0", mode)
        };
        if mode == "repl" {
            assert!(
                helpers::e2e::marked_repl_turn(&o)
                    .to_lowercase()
                    .contains("error"),
                "refused turn: {}",
                text(&o)
            );
        }
        refused(&o, mode, &["f"]);
    }
}

// spec: spec/08-modules.md §8.1.1, §8.2.3, §8.4.0 — condition 48, mode parity.
// defect: class=silent-accept locus=src/imports.rs::install_exports found=S126 owner=/dev
#[test]
fn definition_export_disjoint_refused() {
    check_definition_export_disjoint_refused("run", false);
}

// spec: spec/08-modules.md §8.1.1, §8.2.3, §8.4.0 — condition 48, mode parity.
// defect: class=silent-accept locus=src/imports.rs::install_exports found=S126 owner=/dev
#[test]
fn definition_export_disjoint_refused_link() {
    check_definition_export_disjoint_refused("link", false);
}

// spec: spec/08-modules.md §8.1.1, §8.2.3, §8.4.0 — condition 48, mode parity.
// defect: class=silent-accept locus=src/imports.rs::install_exports found=S126 owner=/dev
#[test]
fn definition_export_disjoint_refused_repl() {
    check_definition_export_disjoint_refused("repl", false);
}

// spec: spec/08-modules.md §8.6.4 — condition 48 control; imports admit disjoint types.
#[test]
fn definition_import_disjoint_control() {
    value(
        &program(
            bare().file("m.cl", "(defn f [] 23)\n"),
            "(import [m [f]])\n(defn- f [:primitives/Int n] n)",
            "(primitives/add-i64 (f) (f 19))",
            "run",
        ),
        "run",
        42,
    );
}

fn subtree(child: &str) -> Cranelisp {
    bare()
        .file("p.cl", "(mod c)\n(defn- hid [] 42)\n")
        .file("p/c.cl", child)
}

// spec: spec/08-modules.md §8.7.3 — condition 49; bare and glob do not expose private ancestors.
#[test]
fn private_subtree_bare_name_needs_import() {
    for import in ["", "(import [p [*]])"] {
        let o = program(
            subtree(&format!("{import}\n(defn f [] (hid))\n")),
            "(import [p.c [f]])",
            "(f)",
            "run",
        );
        refused(&o, "run", &["hid"]);
    }
    value(
        &program(
            subtree("(import [p [hid]])\n(defn f [] (hid))\n"),
            "(import [p.c [f]])",
            "(f)",
            "run",
        ),
        "run",
        42,
    );
}

fn ancestor(child: &str, export: bool) -> Cranelisp {
    bare()
        .file(
            "p.cl",
            &format!(
                "(mod c)\n({} [z [g]])\n",
                if export { "export" } else { "import" }
            ),
        )
        .file("z.cl", "(defn g [] 42)\n")
        .file("p/c.cl", child)
}

// spec: spec/08-modules.md §8.7.3 — condition 49, an ancestor import is local.
// defect: class=silent-accept locus=src/imports.rs::collect_name found=S127 owner=/dev fixed=S127
// The fix deleted the historical locus.
#[test]
fn ancestor_import_not_importable_from_child_neg() {
    refused(
        &program(
            ancestor("(import [p [g]])\n(defn f [] (g))\n", false),
            "(import [p.c [f]])",
            "(f)",
            "run",
        ),
        "run",
        &["g", "p"],
    );
}

// spec: spec/08-modules.md §8.7.3 — condition 49, cannot re-export ancestor's import.
// defect: class=silent-accept locus=src/imports.rs::collect_name found=S127 owner=/dev fixed=S127
// The fix deleted the historical locus.
#[test]
fn ancestor_import_not_exportable_from_child_neg() {
    refused(
        &program(
            ancestor("(export [p [g]])\n", false),
            "(import [p.c [g]])",
            "(g)",
            "run",
        ),
        "run",
        &["g", "p"],
    );
}

// spec: spec/08-modules.md §8.7.3 — condition 49, qualification does not inherit imports.
#[test]
fn ancestor_import_not_qualified_from_child_neg() {
    refused(
        &program(
            ancestor("(defn f [] (p/g))\n", false),
            "(import [p.c [f]])",
            "(f)",
            "run",
        ),
        "run",
        &["g", "p"],
    );
}

// spec: spec/08-modules.md §8.7.3 — condition 49, direct import and export controls.
#[test]
fn ancestor_import_controls() {
    for (child, export) in [
        ("(import [z [g]])\n(defn f [] (g))\n", false),
        ("(import [p [g]])\n(defn f [] (g))\n", true),
    ] {
        value(
            &program(ancestor(child, export), "(import [p.c [f]])", "(f)", "run"),
            "run",
            42,
        );
    }
    refused(
        &program(ancestor("", false), "(import [p [g]])", "(g)", "run"),
        "run",
        &["g", "p"],
    );
}

fn private() -> Cranelisp {
    bare()
        .file("p.cl", "(mod- internal)\n")
        .file("p/internal.cl", "(defn leaf [] 42)\n")
}

// spec: spec/08-modules.md §8.2.3 — condition 49, outside export is gated.
// defect: class=silent-accept locus=src/process_form/dependency.rs::check_private_submodule_import found=S127 owner=/dev fixed=S127
// The fix deleted the historical locus.
#[test]
fn private_submodule_outside_export_not_allowed_neg() {
    refused(
        &program(
            private().file("x.cl", "(export [p.internal [leaf]])\n"),
            "(import [x [leaf]])",
            "(leaf)",
            "run",
        ),
        "run",
        &["internal", "leaf"],
    );
}

// spec: spec/08-modules.md §8.2.3 — condition 49, parent may export its private child's members.
#[test]
fn private_submodule_parent_export_control() {
    for expr in ["(leaf)", "(p/leaf)"] {
        value(
            &program(
                private().file("p.cl", "(mod- internal)\n(export [p.internal [leaf]])\n"),
                "(import [p [leaf]])",
                expr,
                "run",
            ),
            "run",
            42,
        );
    }
}

fn check_private_submodule_cold_import_not_allowed_neg(mode: &str) {
    refused(
        &program(private(), "(import [p.internal [leaf]])", "(leaf)", mode),
        mode,
        &["internal"],
    );
}

// spec: spec/08-modules.md §8.1.1, §8.2.3, §8.4.0 — condition 49, mode parity.
// defect: class=silent-accept locus=src/process_form/dependency.rs::check_private_submodule_import found=S127 owner=/dev fixed=S127
// The fix deleted the historical locus.
#[test]
fn private_submodule_cold_import_not_allowed_neg() {
    check_private_submodule_cold_import_not_allowed_neg("run");
}

// spec: spec/08-modules.md §8.1.1, §8.2.3, §8.4.0 — condition 49, mode parity.
// defect: class=silent-accept locus=src/process_form/dependency.rs::check_private_submodule_import found=S127 owner=/dev fixed=S127
// The fix deleted the historical locus.
#[test]
fn private_submodule_cold_import_not_allowed_neg_link() {
    check_private_submodule_cold_import_not_allowed_neg("link");
}

// spec: spec/08-modules.md §8.1.1, §8.2.3, §8.4.0 — condition 49, mode parity.
// defect: class=silent-accept locus=src/process_form/dependency.rs::check_private_submodule_import found=S127 owner=/dev fixed=S127
// The fix deleted the historical locus.
#[test]
fn private_submodule_cold_import_not_allowed_neg_repl() {
    check_private_submodule_cold_import_not_allowed_neg("repl");
}

// spec: spec/08-modules.md §8.2.3 — condition 49, cold qualified reference.
// defect: class=silent-accept locus=src/process_form/dependency.rs::check_private_submodule_import found=S127 owner=/dev fixed=S127
// The fix deleted the historical locus.
#[test]
fn private_submodule_cold_qualified_not_allowed_neg() {
    refused(
        &program(private(), "", "(p.internal/leaf)", "run"),
        "run",
        &["internal"],
    );
}

// spec: spec/08-modules.md §8.2.3 — condition 49, neither glob route bypasses privacy.
// defect: class=silent-accept locus=src/process_form/dependency.rs::check_private_submodule_import found=S127 owner=/dev fixed=S127
// The fix deleted the historical locus.
#[test]
fn private_submodule_outside_glob_not_allowed_neg() {
    for export in [false, true] {
        let c = if export {
            private().file("x.cl", "(export [p.internal [*]])\n")
        } else {
            private()
        };
        let forms = if export {
            "(import [x [leaf]])"
        } else {
            "(import [p.internal [*]])"
        };
        refused(&program(c, forms, "(leaf)", "run"), "run", &["internal"]);
    }
}

fn ancestor_level() -> Cranelisp {
    bare()
        .file("p.cl", "(mod- a)\n(mod x)\n")
        .file("p/a.cl", "(mod b)\n")
        .file("p/a/b.cl", "(defn leaf [] 42)\n")
}

// spec: spec/08-modules.md §8.2.3 — condition 49, every ancestor and subtree controls.
// defect: class=silent-accept locus=src/process_form/dependency.rs::check_private_submodule_import found=S127 owner=/dev fixed=S127
// The fix deleted the historical locus.
#[test]
fn private_submodule_ancestor_level_neg() {
    for (forms, expr) in [("(import [p.a.b [leaf]])", "(leaf)"), ("", "(p.a.b/leaf)")] {
        refused(
            &program(ancestor_level(), forms, expr, "run"),
            "run",
            &["a"],
        );
    }
}

// spec: spec/08-modules.md §8.2.3 — condition 49, siblings inside the subtree retain access.
#[test]
fn private_submodule_ancestor_level_subtree_control() {
    for (forms, expr) in [("(import [p.a.b [leaf]])", "(leaf)"), ("", "(p.a.b/leaf)")] {
        let c = ancestor_level().file("p/x.cl", &format!("{forms}\n(defn f [] {expr})\n"));
        value(&program(c, "(import [p.x [f]])", "(f)", "run"), "run", 42);
    }
}

// spec: spec/08-modules.md §8.2.3 — condition 49, search must not offer a closed subtree.
#[test]
fn private_submodule_ancestor_level_search_control() {
    let o = ancestor_level()
        .file("p/x.cl", "(defn visible-leaf [] 1)\n")
        .stdin("/search leaf\n")
        .output();
    assert!(
        o.stdout.contains("(import [p.x [visible-leaf]])"),
        "public search control: {}",
        text(&o)
    );
    assert!(
        !o.stdout.contains("(import [p.a.b [leaf]])"),
        "{}",
        text(&o)
    );
}

// spec: spec/08-modules.md §8.2.3 — condition 49, cache cannot preserve revoked access.
// defect: class=silent-accept locus=src/process_form/dependency.rs::check_private_submodule_import found=S127 owner=/dev fixed=S127
// The fix deleted the historical locus.
#[test]
fn private_submodule_cached_acceptance_revoked() {
    let first = program(
        private().file("p.cl", "(mod internal)\n"),
        "(import [p.internal [leaf]])",
        "(leaf)",
        "run",
    );
    value(&first, "run", 42);
    let second = first
        .run_again()
        .file("p.cl", "(mod- internal)\n")
        .run("main.cl")
        .output();
    refused(&second, "run", &["internal"]);
}

// spec: spec/08-modules.md §8.2.3; repl/spec/14-file-watching.md §14.6 — condition 49 live revocation and repair.
// defect: class=silent-accept locus=src/process_form/dependency.rs::check_private_submodule_import found=S127 owner=/dev fixed=S127
// The fix deleted the historical locus.
#[test]
fn private_submodule_cached_acceptance_revoked_repl() {
    let o = private()
        .file("p.cl", "(mod internal)\n")
        .user("(import [p.internal [leaf]])\n(defn f [] (leaf))\n")
        .staged_output(&[
            Stage::Line("(f)"),
            Stage::Write("p.cl", b"(mod- internal)\n"),
            Stage::Line("/sh true"),
            Stage::Line("(f)"),
            Stage::Write("p.cl", b"(mod internal)\n"),
            Stage::Line("/sh true"),
            Stage::Line("(f)"),
        ]);
    let t = text(&o);
    assert!(
        t.to_lowercase().contains("error") && t.contains("internal"),
        "revocation: {t}"
    );
    assert_eq!(
        o.stdout.matches(":primitives/Int 42").count(),
        2,
        "only before revocation and after repair: {t}"
    );
}

// spec: spec/08-modules.md §8.2.3 — condition 49, mod- closes child exports.
#[test]
fn private_submodule_closes_child_export() {
    let c = bare()
        .file("p.cl", "(mod- c)\n(defn- hid [] 42)\n")
        .file("p/c.cl", "(export [p [hid]])\n");
    refused(
        &program(c, "(import [p.c [hid]])", "(hid)", "run"),
        "run",
        &["c"],
    );
}

fn check_undeclared_child_not_accessible_neg(mode: &str, route: usize) {
    for (i, (forms, expr, extra)) in [
        ("(import [p.c [f]])", "(f)", false),
        ("", "(p.c/f)", false),
        ("(import [x [f]])", "(f)", true),
    ]
    .into_iter()
    .enumerate()
    {
        if i != route {
            continue;
        }
        let mut c = bare().file("p.cl", "").file("p/c.cl", "(defn f [] 42)\n");
        if extra {
            c = c.file("x.cl", "(export [p.c [f]])\n");
        }
        refused(&program(c, forms, expr, mode), mode, &["p", "c"]);
    }
}

// spec: spec/08-modules.md §8.1.1, §8.2.3, §8.4.0 — condition 52, mode parity.
#[test]
fn undeclared_child_not_accessible_neg() {
    check_undeclared_child_not_accessible_neg("run", 0);
}

// spec: spec/08-modules.md §8.1.1, §8.2.3, §8.4.0 — condition 52, mode parity.
#[test]
fn undeclared_child_not_accessible_neg_link() {
    check_undeclared_child_not_accessible_neg("link", 0);
}

// spec: spec/08-modules.md §8.1.1, §8.2.3, §8.4.0 — condition 52, mode parity.
#[test]
fn undeclared_child_not_accessible_neg_repl() {
    check_undeclared_child_not_accessible_neg("repl", 0);
}

// spec: spec/08-modules.md §8.1.1 — condition 52, declared-child control on all routes.
#[test]
fn undeclared_child_declared_control() {
    for mode in ["run", "link", "repl"] {
        for (forms, expr) in [
            ("(import [p.c [f]])", "(f)"),
            ("", "(p.c/f)"),
            ("(import [x [f]])", "(f)"),
        ] {
            value(
                &program(
                    bare()
                        .file("p.cl", "(mod c)\n")
                        .file("p/c.cl", "(defn f [] 42)\n")
                        .file("x.cl", "(export [p.c [f]])\n"),
                    forms,
                    expr,
                    mode,
                ),
                mode,
                42,
            );
        }
    }
}

// spec: spec/08-modules.md §8.1.1 — condition 52, every ancestor needs source and a declaration.
#[test]
fn child_without_parent_source_neg() {
    refused(
        &program(
            bare().file("p/c.cl", "(defn f [] 42)\n"),
            "(import [p.c [f]])",
            "(f)",
            "run",
        ),
        "run",
        &["p"],
    );
}

fn parent(broken: bool) -> Cranelisp {
    bare()
        .file(
            "p.cl",
            if broken {
                "(mod c)\n(defn broken [] (primitives/add-i64 true 1))\n"
            } else {
                "(mod c)\n(defn broken [] 1)\n"
            },
        )
        .file("p/c.cl", "(defn f [] 42)\n")
}

fn check_parent_failure_reported_through_child(mode: &str, route: usize) {
    for (i, (forms, expr)) in [("(import [p.c [f]])", "(f)"), ("", "(p.c/f)")]
        .into_iter()
        .enumerate()
    {
        if i != route {
            continue;
        }
        let o = program(parent(true), forms, expr, mode);
        let t = text(&o);
        assert!(
            t.contains("p.cl") && t.contains("expected") && t.contains("Bool"),
            "parent diagnostic: {t}"
        );
        if mode != "repl" {
            assert_eq!(o.status.code(), Some(1), "{t}");
        } else {
            assert!(
                !t.contains(":primitives/Int 42"),
                "failed parent must prevent value: {t}"
            );
        }
    }
}

// spec: spec/08-modules.md §8.1.1, §8.2.3, §8.4.0 — condition 52, mode parity.
#[test]
fn parent_failure_reported_through_child() {
    check_parent_failure_reported_through_child("run", 0);
}

// spec: spec/08-modules.md §8.1.1, §8.2.3, §8.4.0 — condition 52, mode parity.
#[test]
fn parent_failure_reported_through_child_link() {
    check_parent_failure_reported_through_child("link", 0);
}

// spec: spec/08-modules.md §8.1.1, §8.2.3, §8.4.0 — condition 52, mode parity.
#[test]
fn parent_failure_reported_through_child_repl() {
    check_parent_failure_reported_through_child("repl", 0);
}

// spec: spec/08-modules.md §8.1.1 — condition 52, repaired parent's control.
#[test]
fn parent_failure_repaired_control() {
    for mode in ["run", "link", "repl"] {
        for (forms, expr) in [("(import [p.c [f]])", "(f)"), ("", "(p.c/f)")] {
            value(&program(parent(false), forms, expr, mode), mode, 42);
        }
    }
}

// spec: repl/spec/14-file-watching.md §14.5, §14.6 — condition 52 /mod parent lock and repair.
#[test]
fn mod_child_with_failing_parent_locks() {
    let o = parent(true).staged_output(&[
        Stage::Line("/mod p.c"),
        Stage::Line("(f)"),
        Stage::Line("/sh printf '(mod c)\\n(defn broken [] 1)\\n' > p.cl"),
        Stage::Line("(f)"),
        Stage::Line("/mod p.c"),
        Stage::Line("(f)"),
    ]);
    clauses(
        &o,
        &[
            (parent_error(turn(&o, 0), "p"), "failed /mod names parent"),
            (
                turn(&o, 1).contains("p.cl")
                    && turn(&o, 1).contains("locked")
                    && no_value(turn(&o, 1)),
                "f refused while locked",
            ),
            (
                prompt_after(&o, 0, "user"),
                "failed /mod leaves user current",
            ),
            (
                undefined(turn(&o, 3), "f"),
                "repair leaves f undefined in user",
            ),
            (prompt_after(&o, 3, "user"), "repair leaves user current"),
            (
                clean(turn(&o, 4)) && prompt_after(&o, 4, "p.c"),
                "explicit second /mod switches",
            ),
            (
                int(turn(&o, 5), 42) && clean(turn(&o, 5)),
                "child callable after explicit switch",
            ),
            (
                o.stdout.matches(":primitives/Int 42").count() == 1,
                "42 printed once",
            ),
        ],
    );
}

// spec: repl/spec/14-file-watching.md §14.5 — condition 52 startup dependency parent lock.
#[test]
fn startup_child_with_failing_parent_locks() {
    let o = parent(true)
        .user("(import [p.c [f]])\n(defn g [] (f))\n")
        .stdin("(g)\n(defn other [] 3)\n")
        .output();
    let t = text(&o);
    assert!(
        t.contains("p.cl") && t.to_lowercase().contains("locked"),
        "{t}"
    );
    assert!(
        !t.contains(":primitives/Int 42") && !t.contains("user/other"),
        "{t}"
    );
}

// spec: spec/08-modules.md §8.1.1 — condition 52, qualified route in run.
#[test]
fn undeclared_child_not_accessible_neg_qualified_run() {
    check_undeclared_child_not_accessible_neg("run", 1);
}

// spec: spec/08-modules.md §8.1.1 — condition 52, export route in run.
#[test]
fn undeclared_child_not_accessible_neg_export_run() {
    check_undeclared_child_not_accessible_neg("run", 2);
}

// spec: spec/08-modules.md §8.1.1 — condition 52, qualified route in link.
#[test]
fn undeclared_child_not_accessible_neg_qualified_link() {
    check_undeclared_child_not_accessible_neg("link", 1);
}

// spec: spec/08-modules.md §8.1.1 — condition 52, export route in link.
#[test]
fn undeclared_child_not_accessible_neg_export_link() {
    check_undeclared_child_not_accessible_neg("link", 2);
}

// spec: spec/08-modules.md §8.1.1 — condition 52, qualified route in repl.
#[test]
fn undeclared_child_not_accessible_neg_qualified_repl() {
    check_undeclared_child_not_accessible_neg("repl", 1);
}

// spec: spec/08-modules.md §8.1.1 — condition 52, export route in repl.
#[test]
fn undeclared_child_not_accessible_neg_export_repl() {
    check_undeclared_child_not_accessible_neg("repl", 2);
}

// spec: spec/08-modules.md §8.1.1 — condition 52, qualified route in run.
#[test]
fn parent_failure_reported_through_child_qualified_run() {
    check_parent_failure_reported_through_child("run", 1);
}

// spec: spec/08-modules.md §8.1.1 — condition 52, qualified route in link.
#[test]
fn parent_failure_reported_through_child_qualified_link() {
    check_parent_failure_reported_through_child("link", 1);
}

// spec: spec/08-modules.md §8.1.1 — condition 52, qualified route in repl.
#[test]
fn parent_failure_reported_through_child_qualified_repl() {
    check_parent_failure_reported_through_child("repl", 1);
}

// spec: spec/08-modules.md §8.1.1 — condition 52, every ancestor must declare the next segment.
#[test]
fn child_without_parent_source_neg_undeclared_middle() {
    let c = bare()
        .file("a.cl", "(mod b)\n")
        .file("a/b.cl", "")
        .file("a/b/c.cl", "(defn f [] 42)\n");
    refused(
        &program(c, "(import [a.b.c [f]])", "(f)", "run"),
        "run",
        &["b", "c"],
    );
}

// spec: spec/08-modules.md §8.4.0 — condition 48 reverse declaration order, run.
// defect: class=silent-accept locus=src/imports.rs::install_exports found=S126 owner=/dev
#[test]
fn definition_export_disjoint_refused_export_first_run() {
    check_definition_export_disjoint_refused("run", true);
}

// spec: spec/08-modules.md §8.4.0 — condition 48 reverse declaration order, link.
// defect: class=silent-accept locus=src/imports.rs::install_exports found=S126 owner=/dev
#[test]
fn definition_export_disjoint_refused_export_first_link() {
    check_definition_export_disjoint_refused("link", true);
}

// spec: spec/08-modules.md §8.4.0 — condition 48 reverse declaration order, repl.
// defect: class=silent-accept locus=src/imports.rs::install_exports found=S126 owner=/dev
#[test]
fn definition_export_disjoint_refused_export_first_repl() {
    check_definition_export_disjoint_refused("repl", true);
}

// spec: spec/08-modules.md §8.4.0 — condition 48, local first on a separate REPL input.
// defect: class=silent-accept locus=src/imports.rs::install_exports found=S126 owner=/dev
#[test]
fn definition_export_separate_inputs_refused_definition_first() {
    let o = bare()
        .file("m.cl", "(defn f [] 23)\n")
        .stdin("(defn f [] 11)\n818181\n(export [m [f]])\n919191\n(f)\n")
        .output();
    let t = text(&o);
    assert!(
        helpers::e2e::marked_repl_turn(&o)
            .to_lowercase()
            .contains("error"),
        "second input must be refused: {t}"
    );
    assert!(
        o.stdout.contains(":primitives/Int 11") && !o.stdout.contains(":primitives/Int 23"),
        "first declaration survives: {t}"
    );
}

// spec: spec/08-modules.md §8.2.3 — condition 49, private ancestor closes qualified references too.
// defect: class=silent-accept locus=src/process_form/dependency.rs::check_private_submodule_import found=S127 owner=/dev fixed=S127
// The fix deleted the historical locus.
#[test]
fn private_submodule_ancestor_level_qualified_neg() {
    refused(
        &program(ancestor_level(), "", "(p.a.b/leaf)", "run"),
        "run",
        &["a"],
    );
}

fn retirement(control: bool, dependent: bool) -> CrOutput {
    let mut c = bare()
        .file("p.cl", "(mod c)\n(defn keep [] 1)\n")
        .file("p/c.cl", "(defn f [] 42)\n");
    if dependent {
        c = c
            .file("q.cl", "(defn h [] (p.c/f))\n")
            .user("(import [q [h]])\n");
    }
    let saved: &[u8] = if control {
        b"(mod c)\n(defn keep [] 2)\n"
    } else {
        b"(defn keep [] 2)\n"
    };
    c.staged_output(&[
        Stage::Line("(p/keep)"),
        Stage::Line(if dependent { "(h)" } else { "(p.c/f)" }),
        Stage::Write("p.cl", saved),
        Stage::Line("/sh true"),
        Stage::Line("818181"),
        Stage::Line("(p/keep)"),
        Stage::Line(if dependent { "(h)" } else { "(p.c/f)" }),
        Stage::Line("919191"),
        Stage::Write("p.cl", b"(mod c)\n(defn keep [] 2)\n"),
        Stage::Line("/sh true"),
        Stage::Line(if dependent { "(h)" } else { "(p.c/f)" }),
    ])
}

// spec: spec/08-modules.md §8.1.1 — condition 52, a save removes access to the child.
// spec: repl/spec/14-file-watching.md §14.2 — reload sees changed declarations.
#[test]
fn s127_removed_declaration_retires_child() {
    let o = retirement(false, false);
    let t = helpers::e2e::marked_repl_turn(&o);
    assert!(
        o.stdout.contains(":primitives/Int 1"),
        "parent loaded: {}",
        text(&o)
    );
    assert!(
        t.contains(":primitives/Int 2"),
        "save observed: {}",
        text(&o)
    );
    assert!(
        t.to_lowercase().contains("error") && !t.contains(":primitives/Int 42"),
        "child retired: {}",
        text(&o)
    );
    assert_eq!(
        o.stdout.matches(":primitives/Int 42").count(),
        2,
        "before removal and after repair: {}",
        text(&o)
    );
}

// spec: spec/08-modules.md §8.1.1 — condition 65, C-ONE-TEXT-PER-PLAN: the loaded parent must declare its child.
// spec: repl/spec/14-file-watching.md §14.2 — a save during reload cannot leave a child absent from the loaded text.
// defect: class=split-read locus=src/session_v4/retire.rs::retire_undeclared_children found=S129 owner=/dev
#[test]
fn s129_reload_neg_child_not_declared_by_loaded_parent() {
    // The import orders a's rebuild before p's; 900 changed bodies keep that
    // rebuild open across the late save without exceeding 1,024 definitions.
    let mut a = String::new();
    let mut a2 = String::new();
    for n in 0..900 {
        a.push_str(&format!("(defn g{n} [] {n})\n"));
        a2.push_str(&format!("(defn g{n} [] {})\n", n + 1000));
    }
    a.push_str("(defn x [] 1)\n");
    a2.push_str("(defn x [] 2)\n");
    let o = bare()
        .file("a.cl", &a)
        .file("p.cl", "(import [a [x]])\n(mod c)\n(defn keep [] (x))\n")
        .file("p/c.cl", "(defn f [] 42)\n")
        .file("alt/a2.cl", &a2)
        .file("alt/pT1.cl", "(import [a [x]])\n(mod c)\n(defn keep [] 10)\n")
        .file("alt/pT2.cl", "(import [a [x]])\n(defn keep [] 20)\n")
        .staged_output(&[
            Stage::Line("(p/keep)"),
            Stage::Line("(p.c/f)"),
            Stage::Line("/sh cp alt/a2.cl a.cl; cp alt/pT1.cl p.cl; (sleep 0.4; cp alt/pT2.cl p.cl) >/dev/null 2>&1 &"),
            Stage::Line("/sh sleep 2"),
            Stage::Line("(p/keep)"),
            Stage::Line("(p.c/f)"),
        ]);
    assert!(
        int(turn(&o, 0), 1) && int(turn(&o, 1), 42),
        "precondition not reached: parent and child must load before the saves: {}",
        text(&o)
    );
    assert!(
        int(turn(&o, 4), 20),
        "C-ONE-TEXT-PER-PLAN clause 1 precondition not reached: p/keep must answer 20 from the last saved text: {}",
        text(&o)
    );
    let child = turn(&o, 5);
    assert!(
        child.to_lowercase().contains("error") && !int(child, 42),
        "C-ONE-TEXT-PER-PLAN clause 2 failed after clause 1 held (p/keep answered 20): p.c/f must be refused and must not answer 42: {}",
        text(&o)
    );
    o.assert_ok();
}

// spec: repl/spec/14-file-watching.md §14.5, §14.6 — condition 52, dependent locks until restoration.
#[test]
fn s127_removed_declaration_fails_dependent_until_restored() {
    let o = retirement(false, true);
    let t = text(&o);
    let before_save = t.split("[updated: p.cl]").next().unwrap();
    assert!(
        before_save.contains(":primitives/Int 1") && before_save.contains(":primitives/Int 42"),
        "parent and child loaded before save: {t}"
    );
    let after_restore = t
        .rsplit_once("[updated: p.cl]")
        .expect("restoring save observed")
        .1;
    assert!(
        after_restore.contains(":primitives/Int 42"),
        "child callable after restoring declaration: {t}"
    );
    assert!(
        t.contains("q.cl") && t.to_lowercase().contains("locked"),
        "dependent lock: {t}"
    );
    assert_eq!(
        o.stdout.matches(":primitives/Int 42").count(),
        2,
        "before removal and after repair: {t}"
    );
}

// spec: spec/08-modules.md §8.1.1 — condition 52, retaining the declaration preserves access.
#[test]
fn s127_removed_declaration_kept_control() {
    let o = retirement(true, false);
    let t = helpers::e2e::marked_repl_turn(&o);
    assert!(
        o.stdout.contains(":primitives/Int 1") && t.contains(":primitives/Int 2"),
        "parent reloaded: {}",
        text(&o)
    );
    assert_eq!(
        o.stdout.matches(":primitives/Int 42").count(),
        3,
        "{}",
        text(&o)
    );
    assert!(!text(&o).to_lowercase().contains("error"), "{}", text(&o));
}

fn check_ancestor_is_no_dependency_edge(mode: &str) {
    let c = bare()
        .file(
            "p.cl",
            "(mod c)\n(mod d)\n(import [p.c [f]])\n(defn run [] (f))\n",
        )
        .file("p/c.cl", "(defn f [] (p.d/g))\n")
        .file("p/d.cl", "(defn g [] 42)\n");
    let o = program(c, "", "(p/run)", mode);
    value(&o, mode, 42);
    assert!(
        !text(&o).to_lowercase().contains("circular"),
        "{}",
        text(&o)
    );
}

// spec: spec/08-modules.md §8.2.3 — condition 49 safety fence, ancestors add no cycle edge.
#[test]
fn s127_ancestor_is_no_dependency_edge() {
    check_ancestor_is_no_dependency_edge("run");
}

// spec: spec/08-modules.md §8.2.3 — condition 49 safety fence, ancestors add no cycle edge.
#[test]
fn s127_ancestor_is_no_dependency_edge_repl() {
    check_ancestor_is_no_dependency_edge("repl");
}

fn turn(o: &CrOutput, index: usize) -> &str {
    turn_text(&o.stdout, index).unwrap_or_else(|| panic!("missing turn {index}: {}", text(o)))
}
fn turn_text(stdout: &str, index: usize) -> Option<&str> {
    ::regex::Regex::new(r"\d+\+\d+ms; \S+> ")
        .unwrap()
        .split(stdout)
        .nth(index + 1)
}
fn clean(t: &str) -> bool {
    let t = t.to_lowercase();
    !t.contains("error") && !t.contains("warning") && !t.contains("locked")
}
fn int(t: &str, n: i32) -> bool {
    t.lines()
        .any(|l| l.trim() == format!(":primitives/Int {n}"))
}
fn no_value(t: &str) -> bool {
    !t.lines()
        .any(|l| l.trim_start().starts_with(":primitives/"))
}
fn parent_error(t: &str, name: &str) -> bool {
    let named = t.contains(&format!("{name}.cl"))
        || t.split(|c: char| !c.is_alphanumeric()).any(|s| s == name);
    named && t.contains("expected") && t.contains("Bool")
}
fn clauses(o: &CrOutput, checks: &[(bool, &str)]) {
    check_clauses(o, checks, 0);
    assert!(o.stderr.is_empty(), "unexpected stderr: {}", text(o));
}
fn check_clauses(o: &CrOutput, checks: &[(bool, &str)], expected_exit: i32) {
    let failures: Vec<_> = checks
        .iter()
        .filter(|(ok, _)| !ok)
        .map(|(_, label)| *label)
        .collect();
    assert!(
        failures.is_empty(),
        "clauses failed: {}\n{}",
        failures.join("; "),
        text(o)
    );
    assert_eq!(o.status.code(), Some(expected_exit), "{}", text(o));
}
fn saved(o: &CrOutput, path: &str) -> String {
    std::fs::read_to_string(o.tmpdir.join(path)).unwrap_or_default()
}
fn continuation(o: &CrOutput, start: usize) {
    clauses(
        o,
        &[
            (
                int(turn(o, start), 3) && clean(turn(o, start)),
                "unrelated expression yields 3 without diagnostic",
            ),
            (
                turn(o, start + 1).contains("user/other") && clean(turn(o, start + 1)),
                "unrelated definition succeeds without diagnostic",
            ),
            (
                int(turn(o, start + 2), 3) && clean(turn(o, start + 2)),
                "unrelated call yields 3 without diagnostic",
            ),
            (
                saved(o, "user.cl").matches("(defn other").count() == 1,
                "other persisted exactly once",
            ),
        ],
    );
}
fn refused_input(c: Cranelisp, form: &str, name: &str) -> CrOutput {
    let o = c.staged_output(&[
        Stage::Line(form),
        Stage::Line("(primitives/add-i64 1 2)"),
        Stage::Line("(defn other [] 3)"),
        Stage::Line("(other)"),
    ]);
    continuation(&o, 1);
    clauses(
        &o,
        &[
            (
                parent_error(turn(&o, 0), name),
                "refusal names failing module and its type error",
            ),
            (no_value(turn(&o, 0)), "refused form prints no value"),
            (
                !saved(&o, "user.cl").contains(&format!("[{name}")),
                "refused import is not persisted",
            ),
        ],
    );
    o
}

// spec: spec/08-modules.md §8.5.4 — input-only refusal; control: repl_parent_load_controls.
#[test]
fn repl_import_failing_parent_refused_input_only() {
    refused_input(parent(true), "(import [p.c [f]])", "p");
}
// spec: spec/08-modules.md §8.5.4 — input-only refusal; control: repl_parent_load_controls.
#[test]
fn repl_qualified_reference_failing_parent_refused_input_only() {
    refused_input(parent(true), "(p.c/f)", "p");
}
fn broken_module(broken: bool) -> Cranelisp {
    bare().file("d.cl", "(defn k [] 9)\n").file(
        "b.cl",
        if broken {
            "(import [d [k]])\n(defn x [] 7)\n(defn broken [] (primitives/add-i64 true 1))\n"
        } else {
            "(import [d [k]])\n(defn x [] 7)\n"
        },
    )
}
// spec: spec/08-modules.md §8.5.4 — requested-module failure, import route.
#[test]
fn repl_failing_requested_module_refused_input_only() {
    refused_input(broken_module(true), "(import [b [x]])", "b");
}
// spec: spec/08-modules.md §8.5.4 — requested-module failure, qualified route.
#[test]
fn repl_failing_requested_module_refused_input_only_qualified() {
    refused_input(broken_module(true), "(b/x)", "b");
}
// spec: spec/08-modules.md §8.5.4 — no loaded definitions or watcher registrations survive refusal.
#[test]
fn repl_refused_turn_leaves_nothing_loaded() {
    let o = parent(true).staged_output(&[
        Stage::Line("(p.c/f)"),
        Stage::Line("/sig p.c/f"),
        Stage::Line("/sh printf '(defn f [] 43)\\n' > p/c.cl"),
        Stage::Line("/sh printf '(mod c)\\n(defn bad [] (primitives/add-i64 false 2))\\n' > p.cl"),
    ]);
    clauses(
        &o,
        &[
            (
                !turn(&o, 1).contains(":(Fn"),
                "refused child has no signature",
            ),
            (
                !(turn(&o, 2).contains("[updated:") || turn(&o, 2).contains("[errors:")),
                "child save has no watcher report",
            ),
            (
                !(turn(&o, 3).contains("[updated:") || turn(&o, 3).contains("[errors:")),
                "parent save has no watcher report",
            ),
        ],
    );
}
// spec: spec/08-modules.md §8.5.4 — compiled dependency is discarded; control: repl_compiled_dependency_watch_control.
#[test]
fn repl_refused_import_discards_compiled_dependency() {
    let o = broken_module(true).staged_output(&[
        Stage::Line("(import [b [x]])"),
        Stage::Line("/sig d/k"),
        Stage::Line("/sh printf '(defn k [] 10)\\n' > d.cl"),
    ]);
    clauses(
        &o,
        &[
            (
                parent_error(turn(&o, 0), "b"),
                "requested module refusal is located",
            ),
            (
                !turn(&o, 1).contains(":(Fn"),
                "compiled dependency has no signature",
            ),
            (
                !(turn(&o, 2).contains("[updated:") || turn(&o, 2).contains("[errors:")),
                "discarded dependency save has no watcher report",
            ),
        ],
    );
}
// spec: repl/spec/14-file-watching.md §14.3 — successful import retains dependency watching.
#[test]
fn repl_compiled_dependency_watch_control() {
    let o = broken_module(false).staged_output(&[
        Stage::Line("(import [b [x]])"),
        Stage::Line("/sig d/k"),
        Stage::Line("/sh printf '(defn k [] 10)\\n' > d.cl"),
    ]);
    clauses(
        &o,
        &[
            (turn(&o, 1).contains("d/k"), "dependency signature"),
            (
                turn(&o, 2).contains("[updated: d.cl]") && clean(turn(&o, 2)),
                "successful dependency stays watched",
            ),
        ],
    );
}
// spec: spec/08-modules.md §8.5.4 — refused form may be retried after repair.
#[test]
fn repl_refused_turn_succeeds_after_parent_is_fixed() {
    let o = parent(true)
        .env("CRANELISP_MODULE_TRACE", "1")
        .staged_output(&[
            Stage::Line("(p.c/f)"),
            Stage::Line("/sh printf '(mod c)\\n(defn broken [] 1)\\n' > p.cl"),
            Stage::Line("(p.c/f)"),
            Stage::Line("(import [p.c [f]])"),
            Stage::Line("(f)"),
        ]);
    check_clauses(
        &o,
        &[
            (
                parent_error(turn(&o, 0), "p") && no_value(turn(&o, 0)),
                "first reference refused",
            ),
            (
                !(turn(&o, 1).contains("[updated:") || turn(&o, 1).contains("[errors:")),
                "discarded parent is not watched",
            ),
            (
                int(turn(&o, 2), 42) && clean(turn(&o, 2)),
                "repaired reference yields 42",
            ),
            (clean(turn(&o, 3)), "repaired import succeeds"),
            (
                int(turn(&o, 4), 42) && clean(turn(&o, 4)),
                "imported call yields 42",
            ),
            (
                o.stderr.lines().all(|line| {
                    line.starts_with("module-trace:") || line.starts_with("index: could not index ")
                }),
                "stderr contains only module trace",
            ),
        ],
        0,
    );
}
// spec: spec/08-modules.md §8.5.4 — successful parent load controls for import and qualification.
#[test]
fn repl_parent_load_controls() {
    for form in ["(import [p.c [f]])", "(p.c/f)"] {
        let o = parent(false).staged_output(&[
            Stage::Line(form),
            Stage::Line("(import [p.c [f]])"),
            Stage::Line("(f)"),
        ]);
        clauses(
            &o,
            &[
                (clean(&text(&o)), "no diagnostic on successful load"),
                (int(turn(&o, 2), 42), "imported call yields 42"),
                (
                    form.starts_with("(import") || int(turn(&o, 0), 42),
                    "qualified reference yields 42",
                ),
                (
                    saved(&o, "user.cl").matches("(import [p.c [f]])").count() == 1,
                    "import persisted once",
                ),
            ],
        );
    }
}

const SAVE_X_PARENT: &str = "/sh printf '(defn xf [] (p.c/f))\\n' > x.cl";
const FIX_P: &str = "/sh printf '(mod c)\\n(defn broken [] 1)\\n' > p.cl";
fn save_parent_fixture(good: bool) -> Cranelisp {
    parent(!good)
        .file("x.cl", "(defn xf [] 1)\n")
        .file("y.cl", "(import [x [xf]])\n(defn yf [] (xf))\n")
        .file("z.cl", "(defn zf [] 5)\n")
}
fn save_parent(good: bool, idle: bool, tail: &[Stage<'_>]) -> CrOutput {
    let mut stages = vec![
        Stage::Line("/mod y"),
        Stage::Line("(yf)"),
        Stage::Line("/mod z"),
        Stage::Line("(zf)"),
        Stage::Line("/mod"),
    ];
    if idle {
        stages.extend([
            Stage::Write("x.cl", b"(defn xf [] (p.c/f))\n"),
            Stage::Wait(std::time::Duration::from_millis(700)),
        ]);
    } else {
        stages.push(Stage::Line(SAVE_X_PARENT));
    }
    stages.extend_from_slice(tail);
    let o = save_parent_fixture(good).staged_output(&stages);
    clauses(
        &o,
        &[
            (
                int(turn(&o, 1), 1) && clean(turn(&o, 1)),
                "setup y yields 1",
            ),
            (
                int(turn(&o, 3), 5) && clean(turn(&o, 3)),
                "setup z yields 5",
            ),
        ],
    );
    o
}
// spec: repl/spec/14-file-watching.md §14.5 — save-route exception; control: save_first_loading_parent_control.
#[test]
fn save_first_loading_failing_parent_reports_and_continues() {
    let o = save_parent(
        false,
        false,
        &[
            Stage::Line("(primitives/add-i64 1 2)"),
            Stage::Line("(defn other [] 3)"),
            Stage::Line("(z/zf)"),
        ],
    );
    clauses(
        &o,
        &[
            (
                turn(&o, 5).contains("[errors: x.cl]") && parent_error(turn(&o, 5), "p"),
                "save reports failed x rebuild with parent type error",
            ),
            (
                int(turn(&o, 6), 3) && clean(turn(&o, 6)),
                "unrelated expression succeeds",
            ),
            (
                turn(&o, 7).contains("user/other") && clean(turn(&o, 7)),
                "unrelated definition succeeds",
            ),
            (
                int(turn(&o, 8), 5) && clean(turn(&o, 8)),
                "unrelated loaded module call succeeds",
            ),
        ],
    );
}
// spec: repl/spec/14-file-watching.md §14.5 — failed rebuild and its dependent are unavailable.
#[test]
fn save_first_loading_failing_parent_refuses_related_turns() {
    let o = save_parent(
        false,
        false,
        &[
            Stage::Line("(x/xf)"),
            Stage::Line("(y/yf)"),
            Stage::Line("/mod y"),
            Stage::Line("(primitives/add-i64 1 1)"),
        ],
    );
    clauses(
        &o,
        &[
            (
                no_value(turn(&o, 6)) && turn(&o, 6).contains("x.cl"),
                "x call refused naming x.cl",
            ),
            (
                no_value(turn(&o, 7)) && turn(&o, 7).contains("x.cl"),
                "dependent y call refused naming x.cl",
            ),
            (
                no_value(turn(&o, 9)) && turn(&o, 9).contains("x.cl"),
                "code in dependent y refused naming x.cl",
            ),
        ],
    );
}
// spec: repl/spec/14-file-watching.md §14.5 — save-route exception
// spec: design/int/repl-lifecycle.md §1.3.1 — Turn admission
// defect: class=admission-only-guard locus=src/repl/mod.rs::process_commands found=S129 owner=/dev
#[test]
fn s129_held_neg_code_commands_refused_beside_held_module() {
    let o = save_parent(
        false,
        false,
        &[
            Stage::Line("/mod y"),
            Stage::Line("(primitives/add-i64 1 1)"),
            Stage::Line("/time (primitives/add-i64 1 2)"),
            Stage::Line("/mem (primitives/add-i64 1 2)"),
            Stage::Line("/time (yf)"),
            Stage::Line("/mod x"),
            Stage::Line("/time (primitives/add-i64 1 2)"),
            Stage::Line("/mem (primitives/add-i64 1 2)"),
            Stage::Line("/time (defn sneaky [] 7)"),
            Stage::Line("/sig sneaky"),
        ],
    );
    assert!(
        turn(&o, 5).contains("[errors: x.cl]"),
        "precondition: save reports [errors: x.cl]: {}",
        text(&o)
    );
    assert!(
        no_value(turn(&o, 7)) && turn(&o, 7).contains("x.cl"),
        "precondition: plain turn in y refused naming x.cl: {}",
        text(&o)
    );
    clauses(
        &o,
        &[
            (
                no_value(turn(&o, 8)) && turn(&o, 8).contains("x.cl"),
                "y /time primitive refused naming x.cl without a value",
            ),
            (
                no_value(turn(&o, 9)) && turn(&o, 9).contains("x.cl"),
                "y /mem primitive refused naming x.cl without a value",
            ),
            (
                no_value(turn(&o, 10))
                    && turn(&o, 10).contains("x.cl")
                    && !turn(&o, 10).contains("undefined variable"),
                "y /time yf refused at admission, not resolution",
            ),
            (
                no_value(turn(&o, 12)) && turn(&o, 12).contains("x.cl"),
                "x /time primitive refused naming x.cl without a value",
            ),
            (
                no_value(turn(&o, 13)) && turn(&o, 13).contains("x.cl"),
                "x /mem primitive refused naming x.cl without a value",
            ),
            (
                !turn(&o, 14)
                    .lines()
                    .any(|line| line.trim_start().starts_with(':')),
                "x /time definition refused without an echo",
            ),
            (
                turn(&o, 15).to_lowercase().contains("unknown") && turn(&o, 15).contains("sneaky"),
                "sneaky remains unknown",
            ),
        ],
    );
}

// spec: repl/spec/14-file-watching.md §14.5 — save-route exception
// spec: design/int/repl-lifecycle.md §1.3.1 — Turn admission
#[test]
fn s129_held_code_commands_run_in_unrelated_module_control() {
    let o = save_parent(
        false,
        false,
        &[
            Stage::Line("/mod z"),
            Stage::Line("/time (primitives/add-i64 1 2)"),
            Stage::Line("/mem (primitives/add-i64 1 2)"),
            Stage::Line("/mem (zf)"),
        ],
    );
    assert!(
        turn(&o, 5).contains("[errors: x.cl]"),
        "precondition: save reports [errors: x.cl]: {}",
        text(&o)
    );
    clauses(
        &o,
        &[
            (
                turn(&o, 7).contains(":primitives/Int 3 (") && clean(turn(&o, 7)),
                "unrelated /time primitive answers 3",
            ),
            (
                int(turn(&o, 8), 3) && clean(turn(&o, 8)),
                "unrelated /mem primitive answers 3",
            ),
            (
                int(turn(&o, 9), 5) && clean(turn(&o, 9)),
                "unrelated /mem zf answers 5",
            ),
        ],
    );
}

// spec: repl/spec/14-file-watching.md §14.5 — failed save is never regenerated by an unrelated definition.
#[test]
fn save_first_loading_failing_parent_keeps_saved_file() {
    let o = save_parent(false, false, &[Stage::Line("(defn other [] 3)")]);
    clauses(
        &o,
        &[
            (
                saved(&o, "x.cl") == "(defn xf [] (p.c/f))\n",
                "saved bytes retained",
            ),
            (
                clean(turn(&o, 6)) && turn(&o, 6).contains("user/other"),
                "unrelated definition admitted",
            ),
        ],
    );
}
// spec: repl/spec/14-file-watching.md §14.5, §14.6 — repairing the parent rebuilds the failed module and its dependent.
#[test]
fn save_first_loading_failing_parent_recovers_on_parent_fix() {
    let o = save_parent(
        false,
        false,
        &[
            Stage::Line(FIX_P),
            Stage::Line("(x/xf)"),
            Stage::Line("(y/yf)"),
        ],
    );
    let t = turn(&o, 6);
    clauses(
        &o,
        &[
            (
                t.find("[updated: p.cl]")
                    .zip(t.find("[updated: x.cl]"))
                    .is_some_and(|(p, x)| p < x),
                "repair updates parent before x",
            ),
            (int(turn(&o, 7), 42) && clean(turn(&o, 7)), "x recovers"),
            (int(turn(&o, 8), 42) && clean(turn(&o, 8)), "y recovers"),
        ],
    );
}
// spec: repl/spec/14-file-watching.md §14.5, §14.6 — dropping the reference releases the held parent.
#[test]
fn save_first_loading_failing_parent_released_by_dropping_reference() {
    let o = save_parent(
        false,
        false,
        &[
            Stage::Line("/sh printf '(defn xf [] 1)\\n' > x.cl"),
            Stage::Line("(x/xf)"),
            Stage::Line(
                "/sh printf '(mod c)\\n(defn bad [] (primitives/add-i64 false 2))\\n' > p.cl",
            ),
        ],
    );
    clauses(
        &o,
        &[
            (
                turn(&o, 6).contains("[updated: x.cl]") && clean(turn(&o, 6)),
                "dropping reference rebuilds x",
            ),
            (
                int(turn(&o, 7), 1) && clean(turn(&o, 7)),
                "x yields original value",
            ),
            (
                !(turn(&o, 8).contains("[updated:") || turn(&o, 8).contains("[errors:")),
                "released parent no longer watched",
            ),
        ],
    );
}
// spec: repl/spec/14-file-watching.md §14.5 — direct import is outside the ancestor exception.
#[test]
fn save_directly_importing_held_parent_locks_neg() {
    let o = save_parent(
        false,
        false,
        &[
            Stage::Line("/sh printf '(import [p [broken]])\\n(defn zf [] 5)\\n' > z.cl"),
            Stage::Line("(primitives/add-i64 1 2)"),
        ],
    );
    clauses(
        &o,
        &[(
            turn(&o, 7).to_lowercase().contains("locked")
                && turn(&o, 7).contains("p.cl")
                && no_value(turn(&o, 7)),
            "direct import of held parent locks naming p.cl",
        )],
    );
}
// spec: repl/spec/14-file-watching.md §14.5 — idle save is observed before code admission.
#[test]
fn save_first_loading_failing_parent_idle_leg() {
    let o = save_parent(
        false,
        true,
        &[
            Stage::Line("(primitives/add-i64 1 2)"),
            Stage::Line("(x/xf)"),
        ],
    );
    let after = o.stdout.split_once("user> ").unwrap().1;
    clauses(
        &o,
        &[
            (
                after
                    .find("[errors: x.cl]")
                    .zip(after.find(":primitives/Int 3"))
                    .is_some_and(|(e, v)| e < v),
                "idle failure reported before unrelated value",
            ),
            (int(turn(&o, 5), 3), "unrelated expression succeeds"),
            (
                no_value(turn(&o, 6)) && turn(&o, 6).contains("x.cl"),
                "related expression refused",
            ),
        ],
    );
}
// spec: repl/spec/14-file-watching.md §14.3 — good parent save-route control.
#[test]
fn save_first_loading_parent_control() {
    let o = save_parent(true, false, &[Stage::Line("(x/xf)")]);
    clauses(
        &o,
        &[
            (
                turn(&o, 5).contains("[updated: x.cl]") && clean(turn(&o, 5)),
                "save rebuilds x without diagnostic",
            ),
            (
                int(turn(&o, 6), 42) && clean(turn(&o, 6)),
                "rebuilt x yields 42",
            ),
        ],
    );
}

fn active_retirement(entry: &str, descendant: bool, idle: bool, keep: bool) -> CrOutput {
    let current = if descendant { "p.c.d" } else { "p.c" };
    let c = parent(false).file("main.cl", "(defn m [] 6)\n");
    let c = if descendant {
        c.file("p/c.cl", "(mod d)\n")
            .file("p/c/d.cl", "(defn g [] 8)\n")
    } else {
        c
    };
    let c = if entry == "main" {
        c.cli_flag("main")
    } else {
        c
    };
    let command = format!("/mod {current}");
    let mut stages = vec![
        Stage::Line(&command),
        Stage::Line(if descendant { "(g)" } else { "(f)" }),
    ];
    let bytes: &[u8] = if keep {
        b"(mod c)\n(defn keep [] 2)\n"
    } else {
        b"(defn keep [] 2)\n"
    };
    if idle {
        stages.extend([
            Stage::Write("p.cl", bytes),
            Stage::Wait(std::time::Duration::from_millis(700)),
        ]);
    } else {
        stages.push(Stage::Line(if keep {
            "/sh printf '(mod c)\\n(defn keep [] 2)\\n' > p.cl"
        } else {
            "/sh printf '(defn keep [] 2)\\n' > p.cl"
        }));
    }
    if keep || idle {
        stages.push(Stage::Line("(f)"));
    } else if entry == "main" {
        stages.push(Stage::Line("(m)"));
    } else {
        stages.extend([Stage::Line("(defn here [] 1)"), Stage::Line("(here)")]);
    }
    let o = c.staged_output(&stages);
    clauses(
        &o,
        &[(
            int(turn(&o, 1), if descendant { 8 } else { 42 }) && clean(turn(&o, 1)),
            "setup active module evaluates",
        )],
    );
    o
}
fn retirement_warning(o: &CrOutput, from: &str, to: &str) {
    let after = o
        .stdout
        .split_once(if from == "p.c.d" {
            ":primitives/Int 8"
        } else {
            ":primitives/Int 42"
        })
        .unwrap()
        .1;
    let warning = after
        .lines()
        .find(|l| l.to_lowercase().contains("warning") && l.contains(from) && l.contains(to));
    clauses(
        o,
        &[
            (
                warning.is_some(),
                "retirement warning names retired module and destination",
            ),
            (
                after.contains(&format!("; {to}> ")),
                "next prompt names destination",
            ),
            (
                ::regex::Regex::new(r"\d+\+\d+ms; \S+> ")
                    .unwrap()
                    .find_iter(&o.stdout)
                    .nth(3)
                    .is_some_and(|p| p.as_str().contains(&format!("; {to}> "))),
                "next prompt after save names destination",
            ),
        ],
    );
}
// spec: repl/spec/14-file-watching.md §14.2 — active retirement switches to user and preserves child bytes.
#[test]
fn retired_active_module_switches_to_entry_with_warning() {
    let o = active_retirement("user", false, false, false);
    retirement_warning(&o, "p.c", "user");
    clauses(
        &o,
        &[
            (
                saved(&o, "p/c.cl") == "(defn f [] 42)\n",
                "child backing file unchanged",
            ),
            (
                saved(&o, "user.cl").matches("(defn here").count() == 1,
                "new definition written to entry once",
            ),
            (
                int(turn(&o, 4), 1) && clean(turn(&o, 4)),
                "entry definition callable",
            ),
        ],
    );
}
// spec: repl/spec/14-file-watching.md §14.2 — named entry is the destination, not always user.
#[test]
fn retired_active_module_goes_to_named_entry() {
    let o = active_retirement("main", false, false, false);
    retirement_warning(&o, "p.c", "main");
    clauses(
        &o,
        &[(
            int(turn(&o, 3), 6) && clean(turn(&o, 3)),
            "named entry callable",
        )],
    );
}
// spec: repl/spec/14-file-watching.md §14.2 — ancestor retirement also switches an active descendant.
#[test]
fn retired_active_descendant_switches_too() {
    let o = active_retirement("user", true, false, false);
    retirement_warning(&o, "p.c.d", "user");
}
// spec: repl/spec/14-file-watching.md §14.2 — idle retirement precedes the next turn's module choice.
#[test]
fn retired_active_module_idle_leg() {
    let o = active_retirement("user", false, true, false);
    let after = o.stdout.split_once(":primitives/Int 42").unwrap().1;
    clauses(
        &o,
        &[
            (
                after.contains("p.c")
                    && after.contains("user")
                    && after.to_lowercase().contains("warning"),
                "idle retirement warning",
            ),
            (
                after
                    .find("warning")
                    .or_else(|| after.find("Warning"))
                    .zip(after.find("undefined"))
                    .is_some_and(|(w, e)| w < e),
                "warning precedes next turn refusal",
            ),
            (
                no_value(turn(&o, 2)) && turn(&o, 2).to_lowercase().contains("error"),
                "f refused in user without 42",
            ),
            (o.stdout.trim_end().ends_with("user>"), "user prompt"),
        ],
    );
}
// spec: repl/spec/14-file-watching.md §14.2 — retaining the declaration preserves the active module.
#[test]
fn retired_active_module_control() {
    let o = active_retirement("user", false, false, true);
    clauses(
        &o,
        &[
            (
                clean(turn(&o, 2)) && clean(turn(&o, 3)),
                "no retirement diagnostic",
            ),
            (int(turn(&o, 3), 42), "child remains callable"),
            (
                o.stdout.trim_end().ends_with("p.c>"),
                "prompt stays in child",
            ),
        ],
    );
}
fn dotted(user: Option<&str>) -> Cranelisp {
    let c = bare()
        .cli_flag("a.b")
        .file("a.cl", "(mod b)\n")
        .file("a/b.cl", "(defn bf [] 1)\n");
    match user {
        Some(source) => c.user(source),
        None => c,
    }
}
fn dotted_retirement(user: Option<&str>, loaded: bool, keep: bool, tail: &[Stage<'_>]) -> CrOutput {
    let mut stages = vec![Stage::Line("(bf)")];
    if loaded {
        stages.extend([Stage::Line("/mod user"), Stage::Line("/mod")]);
    }
    stages.push(Stage::Line(if keep {
        "/sh printf '(mod b)\\n(defn a [] 2)\\n' > a.cl"
    } else {
        "/sh printf '(defn a [] 2)\\n' > a.cl"
    }));
    stages.extend_from_slice(tail);
    let o = dotted(user).staged_output(&stages);
    clauses(
        &o,
        &[(
            int(turn(&o, 0), 1) && clean(turn(&o, 0)),
            "dotted entry setup evaluates",
        )],
    );
    o
}
fn dotted_fallback(o: &CrOutput, save_turn: usize) {
    let report = turn(o, save_turn);
    clauses(
        o,
        &[
            (
                report.contains("a.b")
                    && report.contains("user")
                    && (report.to_lowercase().contains("warning")
                        || report.to_lowercase().contains("error")),
                "fallback diagnostic names entry and user",
            ),
            (
                ::regex::Regex::new(r"\d+\+\d+ms; \S+> ")
                    .unwrap()
                    .find_iter(&o.stdout)
                    .nth(save_turn + 1)
                    .is_some_and(|p| p.as_str().contains("; user> ")),
                "first fallback prompt names user",
            ),
            (
                o.stdout.trim_end().ends_with("user>"),
                "fallback leaves user current",
            ),
        ],
    );
}
// spec: repl/spec/14-file-watching.md §14.2 — retired dotted entry uses already loaded user.
#[test]
fn retired_dotted_entry_goes_to_loaded_user() {
    let o = dotted_retirement(Some("(defn u [] 5)\n"), true, false, &[Stage::Line("(u)")]);
    dotted_fallback(&o, 3);
    clauses(
        &o,
        &[(
            int(turn(&o, 4), 5) && clean(turn(&o, 4)),
            "loaded user callable",
        )],
    );
}
// spec: repl/spec/14-file-watching.md §14.2 — fallback loads a file-backed user.
#[test]
fn retired_dotted_entry_loads_file_backed_user() {
    let o = dotted_retirement(Some("(defn u [] 5)\n"), false, false, &[Stage::Line("(u)")]);
    dotted_fallback(&o, 1);
    clauses(
        &o,
        &[(
            int(turn(&o, 2), 5) && clean(turn(&o, 2)),
            "file-backed user callable",
        )],
    );
}
// spec: repl/spec/14-file-watching.md §14.2 — fallback creates absent user with persistence support.
#[test]
fn retired_dotted_entry_creates_empty_user() {
    let o = dotted_retirement(
        None,
        false,
        false,
        &[
            Stage::Line("/list"),
            Stage::Line("(defn n [] 1)"),
            Stage::Line("(n)"),
        ],
    );
    dotted_fallback(&o, 1);
    clauses(
        &o,
        &[
            (
                turn(&o, 2).contains("(no definitions)")
                    && !turn(&o, 2).contains("bf")
                    && clean(turn(&o, 2)),
                "new user lists no definition",
            ),
            (
                turn(&o, 3).contains("user/n") && clean(turn(&o, 3)),
                "definition admitted in new user",
            ),
            (
                int(turn(&o, 4), 1) && clean(turn(&o, 4)),
                "new user definition callable",
            ),
            (
                saved(&o, "user.cl").matches("(defn n").count() == 1,
                "new user backing file contains n once",
            ),
        ],
    );
}
// spec: repl/spec/14-file-watching.md §14.2; repl/spec/03-slash-commands.md §3.9 — no other event creates absent user.
#[test]
fn dotted_entry_never_creates_user_otherwise_neg() {
    let o = dotted(None).staged_output(&[Stage::Line("/mod user"), Stage::Line("(bf)")]);
    clauses(
        &o,
        &[
            (
                (turn(&o, 0).to_lowercase().contains("unknown")
                    || turn(&o, 0).to_lowercase().contains("not found"))
                    && turn(&o, 0).contains("user"),
                "unknown user reported",
            ),
            (o.stdout.trim_end().ends_with("a.b>"), "entry stays current"),
            (
                int(turn(&o, 1), 1) && clean(turn(&o, 1)),
                "entry still callable",
            ),
            (
                !o.tmpdir.join("user.cl").exists(),
                "no user backing file created",
            ),
        ],
    );
}
// spec: repl/spec/14-file-watching.md §14.2 — keeping dotted entry declaration does not fall back.
#[test]
fn retired_dotted_entry_control() {
    let o = dotted_retirement(None, false, true, &[Stage::Line("(bf)")]);
    clauses(
        &o,
        &[
            (
                clean(turn(&o, 1)) && clean(turn(&o, 2)),
                "no fallback diagnostic",
            ),
            (
                o.stdout.trim_end().ends_with("a.b>"),
                "dotted entry stays current",
            ),
            (int(turn(&o, 2), 1), "entry remains callable"),
            (
                !o.tmpdir.join("user.cl").exists(),
                "control creates no user",
            ),
        ],
    );
}
// spec: repl/spec/14-file-watching.md §14.2, §14.5 — user ruling: failing fallback locks with user current.
#[test]
fn retired_dotted_entry_failing_user_locks() {
    let o = dotted_retirement(
        Some("(defn bad [] (primitives/add-i64 true 1))\n"),
        false,
        false,
        &[Stage::Line("(primitives/add-i64 1 2)")],
    );
    dotted_fallback(&o, 1);
    clauses(
        &o,
        &[
            (
                turn(&o, 2).contains("user.cl")
                    && turn(&o, 2).to_lowercase().contains("locked")
                    && no_value(turn(&o, 2)),
                "failed fallback locks naming user.cl",
            ),
            (
                saved(&o, "user.cl") == "(defn bad [] (primitives/add-i64 true 1))\n",
                "failed user bytes preserved",
            ),
        ],
    );
}

fn begin_parent(good: bool, macro_first: bool) -> CrOutput {
    let form = if macro_first {
        "(begin (defmacro seven [] (macros/SexpInt 7)) (defn g [] (p.c/f)))"
    } else {
        "(begin (defn h [] 1) (p.c/f))"
    };
    parent(!good).staged_output(&[
        Stage::Line(form),
        Stage::Line(if macro_first { "(seven)" } else { "(h)" }),
        Stage::Line(if macro_first { "(g)" } else { "(h)" }),
        Stage::Line("(primitives/add-i64 1 2)"),
    ])
}
// spec: spec/08-modules.md §8.5.4; spec/05-definitions.md §5.13.2; spec/09-macros.md §9.12.1 — completed macro stays; failed definition does not publish.
#[test]
fn begin_refusal_is_per_form() {
    let o = begin_parent(false, true);
    clauses(
        &o,
        &[
            (
                parent_error(turn(&o, 0), "p") && !turn(&o, 0).contains("user/g"),
                "failed definition refused naming parent",
            ),
            (
                int(turn(&o, 1), 7) && clean(turn(&o, 1)),
                "completed macro survives",
            ),
            (
                turn(&o, 2).contains("g")
                    && turn(&o, 2).contains("undefined")
                    && no_value(turn(&o, 2)),
                "failed g remains undefined",
            ),
            (
                int(turn(&o, 3), 3) && clean(turn(&o, 3)),
                "session continues unlocked",
            ),
        ],
    );
}
// spec: spec/08-modules.md §8.5.4; spec/05-definitions.md §5.13.2 — successful definition survives a later refused expression.
#[test]
fn begin_successful_definition_survives_later_refusal() {
    let o = begin_parent(false, false);
    clauses(
        &o,
        &[
            (
                parent_error(turn(&o, 0), "p") && no_value(turn(&o, 0)),
                "later expression refused without value",
            ),
            (
                int(turn(&o, 1), 1) && clean(turn(&o, 1)),
                "successful definition remains callable",
            ),
            (
                int(turn(&o, 3), 3) && clean(turn(&o, 3)),
                "session continues unlocked",
            ),
        ],
    );
}
// spec: spec/05-definitions.md §5.13.2; spec/09-macros.md §9.12.1 — successful begin control.
#[test]
fn begin_refusal_control() {
    let o = begin_parent(true, true);
    clauses(
        &o,
        &[
            (
                turn(&o, 0).contains("user/g") && clean(turn(&o, 0)),
                "macro and definition accepted",
            ),
            (int(turn(&o, 1), 7) && clean(turn(&o, 1)), "macro yields 7"),
            (
                int(turn(&o, 2), 42) && clean(turn(&o, 2)),
                "definition yields 42",
            ),
            (
                int(turn(&o, 3), 3) && clean(turn(&o, 3)),
                "unrelated expression yields 3",
            ),
        ],
    );
    let o = begin_parent(true, false);
    clauses(
        &o,
        &[
            (
                int(turn(&o, 0), 42) && clean(turn(&o, 0)),
                "successful definition and expression control",
            ),
            (
                int(turn(&o, 1), 1) && clean(turn(&o, 1)),
                "definition remains callable",
            ),
        ],
    );
}

// spec: AGENTS.md — Assurance: the per-turn observer excludes neighboring diagnostics and detects the wrong value.
#[test]
fn s127_turn_clause_observer_controls() {
    let transcript = "Error: startup\n0+0ms; user> :primitives/Int 43\n1+0ms; p.c> Error: p.cl expected Int, got Bool\n1+0ms; user> :primitives/Int 42\n1+0ms; user> ";
    let first = turn_text(transcript, 0).unwrap();
    let refused = turn_text(transcript, 1).unwrap();
    let last = turn_text(transcript, 2).unwrap();
    assert!(clean(first) && int(first, 43) && !int(first, 42));
    assert!(!no_value(first) && !parent_error(first, "p"));
    assert!(!clean(refused) && no_value(refused) && parent_error(refused, "p"));
    for wrong in [
        "Error: q.cl expected Int, got Bool",
        "Error: p.cl missing file",
        "p.cl expected Int, got String",
    ] {
        assert!(!parent_error(wrong, "p"), "{wrong}");
    }
    assert!(clean(last) && int(last, 42) && !int(last, 4));
    assert!(turn_text(transcript, 4).is_none());
}

fn retired_entry_bare_mod(o: &CrOutput) {
    let report = turn(o, 2).to_lowercase();
    clauses(
        o,
        &[
            (
                report.contains("a.b")
                    && (report.contains("unknown")
                        || report.contains("not found")
                        || report.contains("unavailable")),
                "bare /mod reports original entry unavailable",
            ),
            (
                ::regex::Regex::new(r"\d+\+\d+ms; \S+> ")
                    .unwrap()
                    .find_iter(&o.stdout)
                    .nth(3)
                    .is_some_and(|p| p.as_str().contains("; user> ")),
                "bare /mod leaves user current",
            ),
            (
                int(turn(o, 3), 5) && clean(turn(o, 3)),
                "user callable without diagnostic after bare /mod",
            ),
        ],
    );
}

// spec: repl/spec/03-slash-commands.md §3.9 — bare /mod reports a retired original entry and preserves the current module.
#[test]
fn retired_dotted_entry_bare_mod_reports_entry_unavailable() {
    let o = dotted_retirement(
        Some("(defn u [] 5)\n"),
        false,
        false,
        &[Stage::Line("/mod"), Stage::Line("(u)")],
    );
    retired_entry_bare_mod(&o);
    dotted_fallback(&o, 1);
}

// spec: repl/spec/03-slash-commands.md §3.9 — bare /mod returns to the original entry once its declaration is restored.
#[test]
fn retired_dotted_entry_bare_mod_returns_after_restore() {
    let o = dotted_retirement(
        Some("(defn u [] 5)\n"),
        false,
        false,
        &[
            Stage::Line("/mod"),
            Stage::Line("(u)"),
            Stage::Line("/sh printf '(mod b)\\n(defn a [] 2)\\n' > a.cl"),
            Stage::Line("/mod"),
            Stage::Line("(bf)"),
        ],
    );
    clauses(
        &o,
        &[
            (
                clean(turn(&o, 5)),
                "restored entry switch has no diagnostic",
            ),
            (
                o.stdout.trim_end().ends_with("a.b>"),
                "restored original entry current",
            ),
            (
                int(turn(&o, 6), 1) && clean(turn(&o, 6)),
                "restored entry callable",
            ),
        ],
    );
    retired_entry_bare_mod(&o);
}

fn prompt_after(o: &CrOutput, index: usize, module: &str) -> bool {
    ::regex::Regex::new(r"\d+\+\d+ms; \S+> ")
        .unwrap()
        .find_iter(&o.stdout)
        .nth(index + 1)
        .is_some_and(|p| p.as_str().ends_with(&format!("; {module}> ")))
}
fn undefined(t: &str, name: &str) -> bool {
    t.contains("undefined") && t.contains(name) && no_value(t)
}
fn begin_fixture(good: bool) -> Cranelisp {
    parent(!good).file("p/c.cl", "(defn f [] 5)\n(deftype T [:primitives/Int v])\n")
}
fn begin_case(good: bool, setup: &[&str], form: &str, tail: &[&str]) -> CrOutput {
    let stages: Vec<_> = setup
        .iter()
        .copied()
        .chain([form])
        .chain(tail.iter().copied())
        .map(Stage::Line)
        .collect();
    begin_fixture(good).staged_output(&stages)
}
fn check_four_members(definition: bool) {
    let form = if definition {
        "(begin (defmacro seven [] (macros/SexpInt 7)) (defn h [] 1) (seven) (defn g [] (p.c/f)))"
    } else {
        "(begin (defmacro seven [] (macros/SexpInt 7)) (defn h [] 1) (seven) (p.c/f))"
    };
    let o = begin_case(
        false,
        &[],
        form,
        &["(seven)", "(h)", "(g)", "(primitives/add-i64 1 2)"],
    );
    clauses(
        &o,
        &[
            (
                parent_error(turn(&o, 0), "p"),
                "refusal names failing parent",
            ),
            (
                int(turn(&o, 1), 7) && clean(turn(&o, 1)),
                "checkpoint survives",
            ),
            (
                if definition {
                    undefined(turn(&o, 2), "h")
                } else {
                    int(turn(&o, 2), 1) && clean(turn(&o, 2))
                },
                "h follows refused form's category",
            ),
            (undefined(turn(&o, 3), "g"), "g not published"),
            (
                int(turn(&o, 4), 3) && clean(turn(&o, 4)),
                "session unlocked",
            ),
        ],
    );
    let c = begin_case(true, &[], form, &[if definition { "(g)" } else { "(h)" }]);
    clauses(
        &c,
        &[
            (clean(turn(&c, 0)), "compiling parent control accepted"),
            (
                int(turn(&c, if definition { 1 } else { 0 }), 5),
                "control yields 5",
            ),
        ],
    );
}
// spec: spec/05-definitions.md §5.13.2; spec/08-modules.md §8.5.4; spec/09-macros.md §9.12.1 — expression refusal keeps earlier cluster and checkpoint.
#[test]
fn begin_four_members_expression_refused() {
    check_four_members(false);
}
// spec: spec/05-definitions.md §5.13.2; spec/08-modules.md §8.5.4; spec/09-macros.md §9.12.1 — definition refusal rejects the whole cluster.
#[test]
fn begin_four_members_definition_refused() {
    check_four_members(true);
}

// spec: spec/09-macros.md §9.3.4 — a generated macro is visible only after its checkpoint.
#[test]
fn begin_generated_macro_not_visible_before_its_position() {
    let setup = ["(defmacro make-m [] '(defmacro m [] (macros/SexpInt 7)))"];
    let o = begin_case(
        true,
        &setup,
        "(begin (primitives/add-i64 (m) 1) (make-m))",
        &["(m)"],
    );
    clauses(
        &o,
        &[
            (
                undefined(turn(&o, 1), "m"),
                "earlier m is an unresolved ordinary name",
            ),
            (
                undefined(turn(&o, 2), "m"),
                "the stop leaves the later checkpoint unpublished",
            ),
        ],
    );
    let c = begin_case(
        true,
        &setup,
        "(begin (make-m) (primitives/add-i64 (m) 1))",
        &[],
    );
    clauses(
        &c,
        &[(
            int(turn(&c, 1), 8) && clean(turn(&c, 1)),
            "reversed order expands m",
        )],
    );
}

// spec: spec/09-macros.md §9.6.1 — a generated definition retains its redefinition restriction.
#[test]
fn begin_generated_definition_keeps_redefinition_refusal() {
    let setup = ["(defmacro mk [] '(defn k [] 1))"];
    let o = begin_case(true, &setup, "(begin (mk) (defn k [] 2))", &["(k)"]);
    clauses(
        &o,
        &[
            (
                turn(&o, 1).contains("redefinition")
                    && turn(&o, 1).contains("k")
                    && !clean(turn(&o, 1)),
                "generated redefinition refused",
            ),
            (!int(turn(&o, 2), 2), "replacement did not publish"),
        ],
    );
    let c = begin_case(true, &setup, "(begin (mk))", &["(k)"]);
    clauses(
        &c,
        &[(
            int(turn(&c, 2), 1) && clean(turn(&c, 2)),
            "generated definition control callable",
        )],
    );
}

// spec: spec/09-macros.md §9.6.1; repl/spec/15-session-persistence.md §15.4 — persist the authored macro call and restore its generated definition.
#[test]
fn begin_generated_definition_saved_as_the_call() {
    let o = bare()
        .file("q.cl", "(defmacro mk [] '(defn k [] 1))\n")
        .user("(import [q [mk]])\n")
        .staged_output(&[
            Stage::Line("(begin (mk) (defn other [] 3))"),
            Stage::Line("(k)"),
        ]);
    let source = saved(&o, "user.cl");
    clauses(
        &o,
        &[
            (
                source.contains("(mk)")
                    && source.contains("(defn other [] 3)")
                    && !source.contains("(defn k"),
                "file keeps call and other, never generated k",
            ),
            (
                int(turn(&o, 1), 1) && clean(turn(&o, 1)),
                "generated k callable before restart",
            ),
        ],
    );
    let restarted = o.run_again().stdin("(k)\n(other)\n").output();
    clauses(
        &restarted,
        &[
            (
                int(turn(&restarted, 0), 1) && clean(turn(&restarted, 0)),
                "restart regenerates k",
            ),
            (int(turn(&restarted, 1), 3), "restart restores other"),
        ],
    );
}

// spec: spec/05-definitions.md §5.13.2; spec/08-modules.md §8.5.4 — expression-only begin stops at refused member.
#[test]
fn begin_expression_only_members() {
    let o = begin_case(
        false,
        &[],
        "(begin 1 (primitives/add-i64 1 2))",
        &["(begin 1 (p.c/f) 9)", "(primitives/add-i64 1 2)"],
    );
    clauses(
        &o,
        &[
            (
                int(turn(&o, 0), 3) && clean(turn(&o, 0)),
                "last expression is result",
            ),
            (
                parent_error(turn(&o, 1), "p") && !int(turn(&o, 1), 9),
                "refusal stops before 9",
            ),
            (
                int(turn(&o, 2), 3) && clean(turn(&o, 2)),
                "session unlocked",
            ),
        ],
    );
}

// spec: spec/05-definitions.md §5.13.2; spec/08-modules.md §8.5.4; spec/09-macros.md §9.6 — expanded form determines refusal boundary.
#[test]
fn begin_macro_call_member_refused() {
    for definition in [false, true] {
        let setup = [if definition {
            "(defmacro wrap [] '(defn g [] (p.c/f)))"
        } else {
            "(defmacro wrap [] '(p.c/f))"
        }];
        let o = begin_case(false, &setup, "(begin (defn h [] 1) (wrap))", &["(h)"]);
        clauses(
            &o,
            &[
                (
                    parent_error(turn(&o, 1), "p"),
                    "expanded form refused naming p",
                ),
                (
                    if definition {
                        undefined(turn(&o, 2), "h")
                    } else {
                        int(turn(&o, 2), 1) && clean(turn(&o, 2))
                    },
                    "only expression refusal keeps h",
                ),
            ],
        );
    }
}

// spec: spec/05-definitions.md §5.13.2; spec/08-modules.md §8.5.4 — annotation load occurs before later definition publication.
#[test]
fn begin_annotation_load_refused_before_later_definition() {
    for good in [false, true] {
        let o = begin_case(
            good,
            &[],
            "(begin (defn h [] 1) :p.c/T 1 (defn g [] 2))",
            &["(h)", "(g)", "(primitives/add-i64 1 2)"],
        );
        clauses(
            &o,
            &[
                (
                    if good {
                        turn(&o, 0).contains("type mismatch") && !turn(&o, 0).contains("p.cl")
                    } else {
                        parent_error(turn(&o, 0), "p")
                    },
                    "load refusal distinguished from ordinary mismatch",
                ),
                (
                    int(turn(&o, 1), 1) && clean(turn(&o, 1)),
                    "earlier h publishes",
                ),
                (
                    undefined(turn(&o, 2), "g"),
                    "first failed member prevents later g publication",
                ),
                (
                    int(turn(&o, 3), 3) && clean(turn(&o, 3)),
                    "session unlocked",
                ),
            ],
        );
    }
}

// spec: spec/05-definitions.md §5.13.2; spec/08-modules.md §8.5.4; spec/09-macros.md §9.6 — refusal inside an emitted definition rejects cluster.
#[test]
fn begin_generated_definition_load_refused_refuses_cluster() {
    let setup = ["(defmacro make-g [] '(defn g [] (p.c/f)))"];
    let o = begin_case(
        false,
        &setup,
        "(begin (defn h [] 1) (make-g))",
        &["(h)", "(g)"],
    );
    clauses(
        &o,
        &[
            (
                parent_error(turn(&o, 1), "p"),
                "generated definition refused naming parent",
            ),
            (
                undefined(turn(&o, 2), "h") && undefined(turn(&o, 3), "g"),
                "neither definition publishes",
            ),
        ],
    );
    let c = begin_case(true, &setup, "(begin (defn h [] 1) (make-g))", &["(g)"]);
    clauses(
        &c,
        &[(
            int(turn(&c, 2), 5) && clean(turn(&c, 2)),
            "generated g control callable",
        )],
    );
}

// spec: spec/05-definitions.md §5.13.2; spec/08-modules.md §8.5.4; spec/09-macros.md §9.12.1 — later checkpoint waits for earlier annotation discovery.
#[test]
fn begin_later_checkpoint_not_published_after_refused_annotation() {
    for good in [false, true] {
        let o = begin_case(
            good,
            &[],
            "(begin :p.c/T 1 (defmacro later [] (macros/SexpInt 7)))",
            &["(later)"],
        );
        clauses(
            &o,
            &[
                (
                    if good {
                        turn(&o, 0).contains("type mismatch")
                    } else {
                        parent_error(turn(&o, 0), "p")
                    },
                    "annotation reports intended refusal",
                ),
                (
                    undefined(turn(&o, 1), "later"),
                    "failed annotation prevents later checkpoint publication",
                ),
            ],
        );
    }
}

// spec: spec/05-definitions.md §5.13.2; spec/08-modules.md §8.5.4; spec/09-macros.md §9.6 — nested emitted definition rejects cluster too.
#[test]
fn begin_nested_generated_definition_refuses_cluster() {
    let setup = [
        "(defmacro inner [] '(defn g [] (p.c/f)))",
        "(defmacro make-g [] '(inner))",
    ];
    for good in [false, true] {
        let o = begin_case(
            good,
            &setup,
            "(begin (defn h [] 1) (make-g))",
            &["(h)", "(g)"],
        );
        clauses(
            &o,
            &[
                (
                    if good {
                        clean(turn(&o, 2))
                    } else {
                        parent_error(turn(&o, 2), "p")
                    },
                    "nested expansion reaches parent",
                ),
                (
                    if good {
                        int(turn(&o, 3), 1) && int(turn(&o, 4), 5)
                    } else {
                        undefined(turn(&o, 3), "h") && undefined(turn(&o, 4), "g")
                    },
                    "nested definition uses whole-cluster boundary",
                ),
            ],
        );
    }
}

// spec: spec/09-macros.md §9.6; spec/05-definitions.md §5.13.2 — second load gap retains all intervening expansion output.
#[test]
fn begin_double_gap_keeps_all_output() {
    let o = bare()
        .file("r1.cl", "(defmacro mk-a [] '(defn a [] 1))\n")
        .file("r2.cl", "(defmacro mk-b [] '(defn b [] 3))\n")
        .staged_output(&[
            Stage::Line("(defmacro both [] '(begin (r1/mk-a) (defn mid [] 2) (r2/mk-b)))"),
            Stage::Line("(begin (both))"),
            Stage::Line("(a)"),
            Stage::Line("(mid)"),
            Stage::Line("(b)"),
        ]);
    clauses(
        &o,
        &[
            (clean(turn(&o, 1)), "two gaps resume without diagnostic"),
            (
                int(turn(&o, 2), 1) && clean(turn(&o, 2)),
                "first output retained",
            ),
            (
                int(turn(&o, 3), 2) && clean(turn(&o, 3)),
                "middle output retained",
            ),
            (
                int(turn(&o, 4), 3) && clean(turn(&o, 4)),
                "last output retained",
            ),
        ],
    );
}

// spec: spec/05-definitions.md §5.13.2; spec/08-modules.md §8.5.4; spec/09-macros.md §9.6 — emitted expression refusal discards its whole member.
#[test]
fn begin_refused_emitted_expression_refuses_its_member_whole() {
    let o = begin_case(
        false,
        &["(defmacro both [] '(begin (defn a [] 1) (p.c/f)))"],
        "(begin (defn h [] 1) (both))",
        &["(h)", "(a)"],
    );
    clauses(
        &o,
        &[
            (
                parent_error(turn(&o, 1), "p"),
                "emitted expression refused naming parent",
            ),
            (
                int(turn(&o, 2), 1) && clean(turn(&o, 2)),
                "earlier member h kept",
            ),
            (
                undefined(turn(&o, 3), "a"),
                "definition from refused member discarded",
            ),
        ],
    );
}

fn trait_writer(child: bool) -> Cranelisp {
    let home = if child { "p.traits" } else { "t" };
    let c = bare().file(
        if child { "p/traits.cl" } else { "t.cl" },
        "(deftrait Score (score [self] primitives/Int))\n",
    );
    c.file("p.cl", &format!("{}(import [{home} [Score]])\n(impl Score primitives/Int (defn score [x] 17))\n(defn value [] ({home}/score 0))\n",
        if child { "(mod traits)\n" } else { "" }))
        .file("main.cl", "(import [p [value]])\n(defn main [] (primitives/pure (value)))\n")
        .env("CRANELISP_MODULE_TRACE", "1")
}
fn cache_value(o: &CrOutput, expected: i32) {
    assert_eq!(o.status.code(), Some(expected), "{}", text(o));
    assert!(!text(o).to_lowercase().contains("error"), "{}", text(o));
}
// spec: spec/08-modules.md §8.1.1; design/int/s127-module-load-drive.md §2.2 — restore writer once when its trait home is a child.
#[test]
fn cached_writer_with_child_trait_home_restores_once() {
    for child in [true, false] {
        let cold = trait_writer(child).run("main.cl").output();
        cache_value(&cold, 17);
        let warm = cold
            .run_again()
            .env("CRANELISP_MODULE_TRACE", "1")
            .run("main.cl")
            .output();
        cache_value(&warm, 17);
        assert_eq!(
            warm.stderr
                .lines()
                .filter(|line| *line == "module-trace: cache hit (.meta valid) for p")
                .count(),
            1,
            "child={child}: writer restored exactly once: {}",
            text(&warm)
        );
    }
}

// spec: spec/08-modules.md §8.1.1; design/int/s127-module-load-drive.md §2.2 — warm trait-home load still requires declaration by its parent.
#[test]
fn cached_trait_home_undeclared_on_warm_run_neg() {
    for remove in [false, true] {
        let cold = bare().file("h.cl", "(mod traits)\n")
            .file("h/traits.cl", "(deftrait Score (score [self] primitives/Int))\n")
            .file("w.cl", "(import [h.traits [Score]])\n(impl Score primitives/Int (defn score [x] 17))\n(defn value [] (h.traits/score 0))\n")
            .file("main.cl", "(import [w [value]])\n(defn main [] (primitives/pure (value)))\n")
            .run("main.cl").output();
        cache_value(&cold, 17);
        assert!(
            cold.tmp_exists(".cranelisp-cache/w.meta.json"),
            "writer cached"
        );
        if remove {
            std::fs::write(cold.tmpdir.join("h.cl"), "").unwrap();
        }
        let warm = cold
            .run_again()
            .env("CRANELISP_MODULE_TRACE", "1")
            .run("main.cl")
            .output();
        if remove {
            let t = text(&warm);
            assert!(
                warm.status.code() == Some(1)
                    && t.contains("h")
                    && t.contains("§8.1.1")
                    && t.contains("does not declare"),
                "undeclared home refused: {t}"
            );
            assert!(
                !t.contains(":primitives/Int 17"),
                "refused program yields no value: {t}"
            );
        } else {
            cache_value(&warm, 17);
            assert!(
                warm.stderr.contains("cache hit (.meta valid) for w"),
                "untouched control restores writer: {}",
                text(&warm)
            );
        }
    }
}

fn undeclared_report(t: &str, parent: &str) -> bool {
    t.contains(parent)
        && t.contains("§8.1.1")
        && (t.contains("has no source file") || t.contains("does not declare"))
}
// spec: spec/08-modules.md §8.1.1 — a child needs its declaring parent.
// spec: repl/spec/14-file-watching.md §14.5, §14.6 — save after parent creation retries a refused entry.
// defect: class=wrong-reject locus=src/session_v4/lifecycle.rs found=S127 owner=/dev fixed=S127
#[test]
fn refused_dotted_entry_save_stays_refused() {
    // `a_generation_of_a_superseded_registration_is_not_published` and `a_stale_publication_resuming_after_a_fresh_close_is_refused` pin the fix; a new RED needs a trace of a load claim before the hold (ACT-1127), whose falsifier this is, not its repro.
    let o = bare()
        .cli_flag("text.str")
        .file("text/str.cl", "(defn s [] 1)\n")
        .staged_output(&[
            Stage::Line("/sh printf '(defn s [] 3)\\n' > text/str.cl"),
            Stage::Line("(s)"),
            Stage::Line("/sh printf '(mod str)\\n' > text.cl"),
            Stage::Line("(s)"),
            Stage::Line("/sh printf '; recovery save\\n(defn s [] 3)\\n' > text/str.cl"),
            Stage::Line("(s)"),
        ]);
    clauses(
        &o,
        &[
            (
                undeclared_report(turn(&o, 0), "text") && !turn(&o, 0).contains("[updated:"),
                "own save reports same parent error without update",
            ),
            (
                no_value(turn(&o, 1)) && turn(&o, 1).contains("locked"),
                "own save leaves expression refused",
            ),
            (
                no_value(turn(&o, 3)) && turn(&o, 3).contains("locked"),
                "creating parent alone leaves lock",
            ),
            (
                saved(&o, "text.cl").contains("(mod str)")
                    && saved(&o, "text/str.cl").contains("recovery save"),
                "parent and changed entry bytes reached their fixture files",
            ),
            (
                int(turn(&o, 5), 3) && clean(turn(&o, 5)),
                "entry save after creating parent clears lock",
            ),
        ],
    );

    let control = bare()
        .cli_flag("text.str")
        .file("text/str.cl", "(defn s [] 1)\n")
        .staged_output(&[
            Stage::Line("/sh printf '(mod str)\\n' > text.cl"),
            Stage::Line("(s)"),
            Stage::Line("/sh printf '(defn s [] 3)\\n' > text/str.cl"),
            Stage::Line("(s)"),
        ]);
    clauses(
        &control,
        &[
            (
                no_value(turn(&control, 1)) && turn(&control, 1).contains("locked"),
                "control: creating parent before any save leaves lock",
            ),
            (
                turn(&control, 2).contains("[updated:") && clean(turn(&control, 2)),
                "control: first entry save after parent creation succeeds",
            ),
            (
                int(turn(&control, 3), 3) && clean(turn(&control, 3)),
                "control: entry callable without a preceding refused save",
            ),
        ],
    );
}

// spec: spec/08-modules.md §8.1.1; repl/spec/03-slash-commands.md §3.9; repl/spec/14-file-watching.md §14.6 — refused child save cannot clear missing declaration.
#[test]
fn refused_child_save_stays_refused() {
    let o = bare()
        .cli_flag("text.str")
        .file("text.cl", "(defn t [] 1)\n")
        .file("text/str.cl", "(defn s [] 2)\n")
        .staged_output(&[
            Stage::Line("/sh printf '(defn s [] 4)\\n' > text/str.cl"),
            Stage::Line("(s)"),
            Stage::Line("/sh printf '(mod str)\\n(defn t [] 1)\\n' > text.cl"),
            Stage::Line("(s)"),
        ]);
    clauses(
        &o,
        &[
            (
                undeclared_report(turn(&o, 0), "text") && !turn(&o, 0).contains("[updated:"),
                "own save reports same undeclaring parent without update",
            ),
            (
                no_value(turn(&o, 1)) && turn(&o, 1).contains("locked"),
                "own save leaves entry locked",
            ),
            (
                turn(&o, 2).contains("[updated:") && clean(turn(&o, 2)),
                "declaring parent save succeeds",
            ),
            (
                int(turn(&o, 3), 4) && clean(turn(&o, 3)),
                "parent save clears lock and loads saved child value",
            ),
        ],
    );
}

// spec: spec/08-modules.md §8.1.1; repl/spec/03-slash-commands.md §3.9; repl/spec/14-file-watching.md §14.1 — an undeclared target is unknown, unlocked and unwatched.
#[test]
fn mod_onto_undeclared_child_is_unknown_module() {
    let o = bare()
        .file("x.cl", "(defn x [] 1)\n")
        .file("x/y.cl", "(defn f [] 2)\n")
        .staged_output(&[
            Stage::Line("/mod x.y"),
            Stage::Line("(primitives/add-i64 1 2)"),
            Stage::Line("/sh printf '(defn f [] 4)\\n' > x/y.cl"),
            Stage::Line("/sh printf '(mod y)\\n(defn x [] 1)\\n' > x.cl"),
            Stage::Line("/mod x.y"),
            Stage::Line("(f)"),
        ]);
    clauses(
        &o,
        &[
            (
                undeclared_report(turn(&o, 0), "x")
                    && turn(&o, 0).contains("x.y")
                    && prompt_after(&o, 0, "user"),
                "/mod reports unavailable child and parent, leaves prompt in user",
            ),
            (
                int(turn(&o, 1), 3) && clean(turn(&o, 1)),
                "unknown module leaves session unlocked",
            ),
            (
                turn(&o, 2).trim().is_empty() && saved(&o, "x/y.cl").contains("(defn f [] 4)"),
                "unwatched child save changes bytes without reporting",
            ),
            (
                clean(turn(&o, 4)) && prompt_after(&o, 4, "x.y"),
                "parent save permits explicit switch",
            ),
            (
                int(turn(&o, 5), 4) && clean(turn(&o, 5)),
                "saved child callable after parent repair",
            ),
        ],
    );
}

// spec: spec/08-modules.md §8.1.1; repl/spec/14-file-watching.md §14.5 — missing-parent lock asks for the parent file.
#[test]
fn undeclared_entry_report_names_the_parent() {
    let o = bare()
        .cli_flag("text.str")
        .file("text/str.cl", "(defn s [] 1)\n")
        .staged_output(&[Stage::Line("(s)")]);
    let startup = o.stdout.split_once("ms; ").unwrap().0;
    clauses(
        &o,
        &[
            (
                startup.contains("[errors: str.cl]") && undeclared_report(startup, "text"),
                "entry notice carries diagnostic naming parent",
            ),
            (
                turn(&o, 0).contains("text.cl")
                    && turn(&o, 0).contains("(mod str)")
                    && turn(&o, 0).contains("locked")
                    && no_value(turn(&o, 0)),
                "lock asks for parent file",
            ),
            (
                !startup.contains("a version that compiles")
                    && !turn(&o, 0).contains("a version that compiles"),
                "neither diagnostic asks for a compiling version",
            ),
        ],
    );
}

// spec: spec/08-modules.md §8.1.1; repl/spec/14-file-watching.md §14.6 — missing declaration diagnostic names the declaring file and repair.
#[test]
fn undeclared_entry_report_names_the_declaring_file() {
    for declared in [false, true] {
        let o = bare()
            .cli_flag("text.str")
            .file(
                "text.cl",
                if declared {
                    "(mod str)\n"
                } else {
                    "(defn t [] 2)\n"
                },
            )
            .file("text/str.cl", "(defn s [] 1)\n")
            .staged_output(&[
                Stage::Line("(s)"),
                Stage::Line("/sh printf '(mod str)\\n(defn t [] 2)\\n' > text.cl"),
                Stage::Line("(s)"),
            ]);
        let startup = o.stdout.split_once("ms; ").unwrap().0;
        clauses(
            &o,
            &[
                (
                    if declared {
                        !startup.contains("[errors:") && int(turn(&o, 0), 1)
                    } else {
                        startup.contains("text.cl")
                            && startup.contains("(mod str)")
                            && no_value(turn(&o, 0))
                    },
                    "notice distinguishes undeclared from declared control",
                ),
                (
                    int(turn(&o, 2), 1) && clean(turn(&o, 2)),
                    "declaring-file save releases lock",
                ),
            ],
        );
    }
}

// spec: repl/spec/03-slash-commands.md §3.9; repl/spec/14-file-watching.md §14.5 — ancestor-only failure locks without switching and unloads child watch.
#[test]
fn mod_with_only_an_ancestor_failed_leaves_active_module() {
    for good in [false, true] {
        let o = parent(!good).staged_output(&[
            Stage::Line("/mod p.c"),
            Stage::Line("/sh printf '(defn f [] 43)\\n' > p/c.cl"),
        ]);
        clauses(
            &o,
            &[
                (
                    if good {
                        clean(turn(&o, 0)) && prompt_after(&o, 0, "p.c")
                    } else {
                        parent_error(turn(&o, 0), "p") && prompt_after(&o, 0, "user")
                    },
                    "only successful load switches",
                ),
                (
                    if good {
                        turn(&o, 1).contains("[updated: c.cl]")
                    } else {
                        !turn(&o, 1).contains("[updated:") && !turn(&o, 1).contains("[errors:")
                    },
                    "failed child's watch removed",
                ),
            ],
        );
    }
}

fn notices(t: &str) -> Vec<&str> {
    t.lines()
        .filter(|line| {
            line.starts_with("[updated:")
                || line.starts_with("[errors:")
                || line.starts_with("[stale:")
        })
        .collect()
}
// spec: spec/09-macros.md §9.6; repl/spec/14-file-watching.md §14.2 — kept prefix keeps its macro lookup dependency.
#[test]
fn begin_kept_prefix_keeps_macro_dependency() {
    let mut observed = Vec::new();
    for good in [true, false] {
        let o = begin_fixture(good)
            .file("q.cl", "(defmacro make [n] `(defn ~n [] 1))\n")
            .staged_output(&[
                Stage::Line("(begin (q/make h) (p.c/f))"),
                Stage::Line("(h)"),
                Stage::Line("/sh printf '(defmacro make [n] `(defn ~n [] 2))\\n' > q.cl"),
            ]);
        clauses(
            &o,
            &[
                (
                    if good {
                        int(turn(&o, 0), 5)
                    } else {
                        parent_error(turn(&o, 0), "p")
                    },
                    "last member follows parent outcome",
                ),
                (int(turn(&o, 1), 1) && clean(turn(&o, 1)), "kept h callable"),
                (turn(&o, 2).contains("[updated: q.cl]"), "save q observed"),
            ],
        );
        observed.push(notices(turn(&o, 2)).join("\n"));
    }
    assert_eq!(
        observed[0], observed[1],
        "kept prefix notices equal compiling control"
    );
}

// spec: spec/09-macros.md §9.12.1; spec/08-modules.md §8.5.4; repl/spec/14-file-watching.md §14.2 — checkpoint dependency survives a later refused definition.
#[test]
fn checkpoint_dependency_survives_later_refusal() {
    for good in [false, true] {
        let o = begin_fixture(good).file("q.cl", "(defn seven [] 7)\n")
            .staged_output(&[
                Stage::Line("(defmacro both [] '(begin (defmacro m2 [] (macros/SexpInt (q/seven))) (defn g [:p.c/T x] x)))"),
                Stage::Line("(both)"), Stage::Line("(m2)"),
                Stage::Line(if good { "(p.c/v (g (p.c/T 5)))" } else { "(primitives/add-i64 1 2)" }),
                Stage::Line("/sh printf '(defn seven [] 8)\\n' > q.cl"),
            ]);
        clauses(
            &o,
            &[
                (
                    if good {
                        clean(turn(&o, 1))
                    } else {
                        parent_error(turn(&o, 1), "p")
                    },
                    "definition follows parent outcome",
                ),
                (
                    int(turn(&o, 2), 7) && clean(turn(&o, 2)),
                    "published m2 callable",
                ),
                (
                    turn(&o, 4).contains("[updated: q.cl]"),
                    "checkpoint retains q watch",
                ),
                (
                    int(turn(&o, 3), if good { 5 } else { 3 }) && clean(turn(&o, 3)),
                    "control definition callable or refused session unlocked",
                ),
            ],
        );
    }
}

// spec: spec/08-modules.md §8.6.4 — either violated rule may refuse an overlapping definition/export pair.
#[test]
fn s127_definition_export_overlapping_pair_refused() {
    for mode in ["run", "repl"] {
        let o = program(
            bare()
                .file("m.cl", "(defn f [] 23)\n")
                .file("x.cl", "(defn- f [] 11)\n(export [m [f]])\n"),
            "",
            "(x/f)",
            mode,
        );
        let t = text(&o);
        assert_eq!(
            o.status.code(),
            Some(if mode == "run" { 1 } else { 0 }),
            "{t}"
        );
        assert!(
            t.to_lowercase().contains("error") && !t.contains(":primitives/Int 23"),
            "pair refused without value: {t}"
        );
    }
}

// spec: spec/09-macros.md §9.6.1 — generated origin survives publication into a later turn.
#[test]
fn begin_generated_definition_origin_survives_to_later_turn() {
    let o = bare().staged_output(&[
        Stage::Line("(defmacro mk [] '(defn k [] 1))"),
        Stage::Line("(begin (mk) (defn other [] 3))"),
        Stage::Line("(defn k [] 2)"),
        Stage::Line("(k)"),
        Stage::Line("(defn other [] 4)"),
        Stage::Line("(other)"),
    ]);
    clauses(
        &o,
        &[
            (
                clean(turn(&o, 0)) && clean(turn(&o, 1)),
                "origin fixture publishes",
            ),
            (
                turn(&o, 2).contains("cannot redefine")
                    && turn(&o, 2).contains("k")
                    && !clean(turn(&o, 2))
                    && no_value(turn(&o, 2)),
                "later written redefinition refused",
            ),
            (
                int(turn(&o, 3), 1) && clean(turn(&o, 3)),
                "generated k keeps original value",
            ),
            (
                clean(turn(&o, 4)) && int(turn(&o, 5), 4) && clean(turn(&o, 5)),
                "written other remains redefinable control",
            ),
        ],
    );
}

fn macro_only_reentry(call: &str) {
    let factory = "(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 11)) (defmacro b [] (macros/SexpInt 22))))";
    let initial = bare().user("").staged_output(&[
        Stage::Line(factory),
        Stage::Line(call),
        Stage::Line("(a)"),
        Stage::Line("(b)"),
    ]);
    clauses(
        &initial,
        &[
            (
                clean(turn(&initial, 0)) && clean(turn(&initial, 1)),
                "factory setup accepted",
            ),
            (
                int(turn(&initial, 2), 11) && clean(turn(&initial, 2)),
                "initial a expands",
            ),
            (
                int(turn(&initial, 3), 22) && clean(turn(&initial, 3)),
                "initial b expands",
            ),
        ],
    );
    let source = saved(&initial, "user.cl");
    let restarted = initial
        .run_again()
        .staged_output(&[Stage::Line("(a)"), Stage::Line("(b)")]);
    // The restart observes persistence independently of the live reentry below.
    let live = bare().user("").staged_output(&[
        Stage::Line(factory),
        Stage::Line(call),
        Stage::Line("(defmacro factory [] '(defmacro a [] (macros/SexpInt 33)))"),
        Stage::Line(call),
        Stage::Line("(a)"),
        Stage::Line("(b)"),
    ]);
    let persistence_ok = source
        .lines()
        .filter(|line| line.trim() == "(factory)")
        .count()
        == 1
        && !source.contains("\n(defmacro a")
        && !source.contains("\n(defmacro b");
    clauses(
        &live,
        &[
            (
                persistence_ok,
                "authored factory member saved once, no emitted definitions",
            ),
            (
                int(turn(&restarted, 0), 11) && clean(turn(&restarted, 0)),
                "restart restores a",
            ),
            (
                int(turn(&restarted, 1), 22) && clean(turn(&restarted, 1)),
                "restart restores b",
            ),
            (
                clean(turn(&live, 0)) && clean(turn(&live, 1)) && clean(turn(&live, 2)),
                "live setup accepted",
            ),
            (
                !clean(turn(&live, 3)) && turn(&live, 3).contains("b") && no_value(turn(&live, 3)),
                "shrinking reentry refused naming b",
            ),
            (
                int(turn(&live, 4), 11) && clean(turn(&live, 4)),
                "refusal preserves a",
            ),
            (
                int(turn(&live, 5), 22) && clean(turn(&live, 5)),
                "refusal preserves b",
            ),
        ],
    );
    assert_eq!(restarted.status.code(), Some(0), "{}", text(&restarted));
    assert!(restarted.stderr.is_empty(), "{}", text(&restarted));
}

// spec: spec/09-macros.md §9.6.1; repl/spec/15-session-persistence.md §15.4 — macro-only output retains the authored entry and shrinking-reentry guard.
// defect: class=silent-accept locus=src/process_form/begin_split.rs found=S127 owner=/dev
#[test]
fn begin_macro_only_member_keeps_shrinking_refusal() {
    macro_only_reentry("(begin (factory))");
}

// spec: spec/09-macros.md §9.6.1; repl/spec/15-session-persistence.md §15.4 — bare-call control refuses shrinking macro-only output.
#[test]
fn begin_macro_only_member_bare_call_control() {
    macro_only_reentry("(factory)");
}

// spec: spec/05-definitions.md §5.13.2; spec/08-modules.md §8.5.4; spec/09-macros.md §9.12.1 — discovery resumes after waiting for a mount owner before a later checkpoint.
// defect: class=routing-misclassify locus=src/process_form/begin_split.rs found=S127 owner=/dev
#[test]
fn begin_discovery_completes_after_mount_owner_wait() {
    for good in [true, false] {
        let c = bare().file(
            "p.cl",
            if good {
                "(mod ghost)\n"
            } else {
                "(defn marker [] 3)\n"
            },
        );
        let c = if good {
            c.file("p/ghost.cl", "(deftype T [:primitives/Int v])\n")
        } else {
            c
        };
        let o = c.staged_output(&[
            Stage::Line("(begin :p.ghost/T 1 (defmacro later [] (macros/SexpInt 7)))"),
            Stage::Line("(later)"),
        ]);
        clauses(
            &o,
            &[
                (
                    if good {
                        turn(&o, 0).contains("type mismatch")
                    } else {
                        !clean(turn(&o, 0))
                            && turn(&o, 0).contains("p.ghost")
                            && no_value(turn(&o, 0))
                    },
                    "annotation names absent module, or control reaches typecheck",
                ),
                (
                    undefined(turn(&o, 1), "later"),
                    "annotation failure after discovery prevents later checkpoint publication",
                ),
            ],
        );
    }
}

fn check_generated_macro_user_reentry(call: &str, macro_value: i32, body: &str, expected: i32) {
    let replacement = format!(
        "(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt {macro_value})) (defn f [] {body})))"
    );
    let o = bare().user("").staged_output(&[
        Stage::Line(
            "(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 11)) (defn f [] (a))))",
        ),
        Stage::Line(call),
        Stage::Line("(f)"),
        Stage::Line("(a)"),
        Stage::Line(&replacement),
        Stage::Line(call),
        Stage::Line("(f)"),
        Stage::Line("(a)"),
    ]);
    clauses(
        &o,
        &[
            (
                clean(turn(&o, 0)) && clean(turn(&o, 1)),
                "first factory entry accepted",
            ),
            (
                int(turn(&o, 2), 11) && clean(turn(&o, 2)),
                "first f uses initial a: 11",
            ),
            (
                int(turn(&o, 3), 11) && clean(turn(&o, 3)),
                "first a expands to 11",
            ),
            (
                clean(turn(&o, 4)) && clean(turn(&o, 5)),
                "factory replacement and re-entry accepted",
            ),
            (
                int(turn(&o, 6), expected) && clean(turn(&o, 6)),
                "re-entered f uses the newly emitted body and current a",
            ),
            (
                int(turn(&o, 7), macro_value) && clean(turn(&o, 7)),
                "re-entered a expands to its current value",
            ),
        ],
    );
}

// spec: spec/09-macros.md §9.3.4, §9.6 — S127 evidence delta §19.13; emitted a checkpoints before emitted f on begin re-entry.
// defect: class=partial-record-update locus=src/ found=S127 owner=/dev
#[test]
fn reentered_begin_call_expands_with_its_new_macro() {
    check_generated_macro_user_reentry("(begin (factory))", 33, "(a)", 33);
}

// spec: spec/09-macros.md §9.3.4, §9.6 — S127 evidence delta §19.13; emitted a checkpoints before emitted f on bare-call re-entry.
// defect: class=partial-record-update locus=src/ found=S127 owner=/dev
#[test]
fn reentered_bare_call_expands_with_its_new_macro() {
    check_generated_macro_user_reentry("(factory)", 33, "(a)", 33);
}

// spec: spec/09-macros.md §9.3.4, §9.6 — S127 evidence delta §19.13 control; initial expansion and replacement of f with unchanged a.
#[test]
fn reentered_call_first_entry_and_unchanged_macro_control() {
    check_generated_macro_user_reentry("(begin (factory))", 11, "(primitives/add-i64 (a) 1)", 12);
    let o = bare().user("").staged_output(&[
        Stage::Line("(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 11)) (defn f [] (a))))"),
        Stage::Line("(factory)"),
        Stage::Line("(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 11)) (defn f [] (primitives/add-i64 (a) 1))))"),
        Stage::Line("(factory)"),
        Stage::Line("(f)"),
    ]);
    clauses(
        &o,
        &[
            (
                clean(turn(&o, 2)) && clean(turn(&o, 3)),
                "bare re-entry accepted",
            ),
            (
                int(turn(&o, 4), 12) && clean(turn(&o, 4)),
                "bare re-entry replaces f with unchanged a",
            ),
        ],
    );
}

// spec: spec/09-macros.md §9.3.4, §9.6, §9.12.1 — a bare call checkpoints its generated macro before building its later definition, REPL and batch.
#[test]
fn bare_call_generated_macro_visible_to_later_form_of_its_output() {
    let forms = "(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 11)) (defn f [] (a))))\n(factory)";
    for mode in ["repl", "run"] {
        let o = program(bare().user(""), forms, "(f)", mode);
        value(&o, mode, 11);
        assert!(clean(&text(&o)), "mode={mode}: {}", text(&o));
    }
}

// spec: spec/09-macros.md §9.3.4, §9.6, §9.12.1 — a generated macro is visible to the later expression of its output.
// defect: class=wrong-reject locus=src/ found=S127 owner=/dev
// Control: the same output entered through begin checkpoints a before the expression.
#[test]
fn bare_call_generated_macro_visible_to_later_expression() {
    for call in ["(begin (factory))", "(factory)"] {
        let o = bare().user("").staged_output(&[
            Stage::Line("(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 11)) (a)))"),
            Stage::Line(call),
        ]);
        clauses(
            &o,
            &[
                (clean(turn(&o, 0)), "factory accepted"),
                (
                    int(turn(&o, 1), 11) && clean(turn(&o, 1)),
                    "call yields 11 after a checkpoints",
                ),
            ],
        );
    }
}

// spec: spec/09-macros.md §9.3.4, §9.6, §9.12.1 — a later nested call's generated definition uses the preceding generated macro.
// defect: class=wrong-reject locus=src/ found=S127 owner=/dev
// Control: the same nested output entered through begin checkpoints a before mk-f.
#[test]
fn bare_call_generated_macro_visible_to_nested_call() {
    for call in ["(begin (factory))", "(factory)"] {
        let o = bare().user("").staged_output(&[
            Stage::Line("(defmacro mk-f [] '(defn f [] (a)))"),
            Stage::Line(
                "(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 11)) (mk-f)))",
            ),
            Stage::Line(call),
            Stage::Line("(f)"),
        ]);
        clauses(
            &o,
            &[
                (clean(turn(&o, 0)) && clean(turn(&o, 1)), "macros accepted"),
                (clean(turn(&o, 2)), "factory entry accepted"),
                (
                    int(turn(&o, 3), 11) && clean(turn(&o, 3)),
                    "nested output f uses a: 11",
                ),
            ],
        );
    }
}

// spec: spec/09-macros.md §9.3.4, §9.6, §9.12.1 — re-entry expands the emitted expression with the newly checkpointed macro.
// defect: class=partial-record-update locus=src/ found=S127 owner=/dev
// Control: the same replacement entered through begin yields 33.
#[test]
fn reentered_bare_call_with_expression_uses_its_new_macro() {
    for call in ["(begin (factory))", "(factory)"] {
        let o = bare().user("").staged_output(&[
            Stage::Line("(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 11)) (a)))"),
            Stage::Line(call),
            Stage::Line("(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 33)) (a)))"),
            Stage::Line(call),
        ]);
        clauses(
            &o,
            &[
                (
                    clean(turn(&o, 0)) && clean(turn(&o, 2)),
                    "factory definitions accepted",
                ),
                (
                    int(turn(&o, 3), 33) && clean(turn(&o, 3)),
                    "re-entry yields new a: 33",
                ),
            ],
        );
    }
}

fn snapshot_user_file(root: &std::path::Path, capture: &str) -> Result<(), String> {
    // Both captures belong to this case's private temporary project.
    std::fs::copy(root.join("user.cl"), root.join(capture))
        .map(|_| ())
        .map_err(|e| format!("snapshot user.cl to {capture}: {e}"))
}

fn refusal_file_unchanged(o: &CrOutput) -> bool {
    let before = std::fs::read(o.tmpdir.join("before.bin")).expect("before refusal");
    let after = std::fs::read(o.tmpdir.join("after.bin")).expect("after refusal");
    !before.is_empty() && before == after
}

// spec: spec/09-macros.md §9.6.1 — shrinking output with an expression is refused naming the omitted macro and keeps checkpointed a and the prior b, with the backing file unchanged.
#[test]
fn begin_shrinking_output_with_expression_refused_as_shrinking() {
    let o = bare().user("").staged_output(&[
        Stage::Line("(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 11)) (defmacro b [] (macros/SexpInt 22)) (a)))"),
        Stage::Line("(begin (factory))"),
        Stage::Line("(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 33)) (a)))"),
        Stage::Observe(|root| snapshot_user_file(root, "before.bin")),
        Stage::Line("(begin (factory))"),
        Stage::Observe(|root| snapshot_user_file(root, "after.bin")),
        Stage::Line("(a)"),
        Stage::Line("(b)"),
    ]);
    clauses(
        &o,
        &[
            (
                refusal_file_unchanged(&o),
                "refusal leaves backing file byte-identical",
            ),
            (
                clean(turn(&o, 0))
                    && int(turn(&o, 1), 11)
                    && clean(turn(&o, 1))
                    && clean(turn(&o, 2)),
                "initial output and replacement factory accepted",
            ),
            (
                !clean(turn(&o, 3))
                    && turn(&o, 3).contains("b")
                    && turn(&o, 3).contains("§9.6.1")
                    && no_value(turn(&o, 3)),
                "shrinking re-entry refused naming dropped b",
            ),
            (
                int(turn(&o, 4), 33) && clean(turn(&o, 4)),
                "refusal keeps checkpointed a: 33",
            ),
            (
                int(turn(&o, 5), 22) && clean(turn(&o, 5)),
                "refusal preserves b: 22",
            ),
        ],
    );
}

fn nested_definition_reentry(call: &str, shrinking: bool) {
    let nested = if shrinking {
        "'(begin)"
    } else {
        "'(defn f [] (a))"
    };
    let mk_f = format!("(defmacro mk-f [] {nested})");
    let o = bare().user("").staged_output(&[
        Stage::Line(&mk_f),
        Stage::Line(
            "(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 11)) (defn f [] (a))))",
        ),
        Stage::Line(call),
        Stage::Line("(a)"),
        Stage::Line("(f)"),
        Stage::Line("/sexp f"),
        Stage::Line("(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 33)) (mk-f)))"),
        Stage::Observe(|root| snapshot_user_file(root, "before.bin")),
        Stage::Line(call),
        Stage::Observe(|root| snapshot_user_file(root, "after.bin")),
        Stage::Line("(a)"),
        Stage::Line("(f)"),
        Stage::Line("/sexp f"),
    ]);
    clauses(
        &o,
        &[
            (
                !shrinking || refusal_file_unchanged(&o),
                "refusal leaves backing file byte-identical",
            ),
            (
                !shrinking
                    || (clean(turn(&o, 5))
                        && clean(turn(&o, 10))
                        && turn(&o, 5).trim() == turn(&o, 10).trim()),
                "refusal preserves f's record",
            ),
            ((0..3).all(|i| clean(turn(&o, i))), "first entry accepted"),
            (
                int(turn(&o, 3), 11) && clean(turn(&o, 3)),
                "initial a is 11",
            ),
            (
                int(turn(&o, 4), 11) && clean(turn(&o, 4)),
                "initial f is 11",
            ),
            (clean(turn(&o, 6)), "replacement factory accepted"),
            (
                if shrinking {
                    !clean(turn(&o, 7))
                        && turn(&o, 7).contains("§9.6.1")
                        && turn(&o, 7).contains("f")
                        && no_value(turn(&o, 7))
                } else {
                    clean(turn(&o, 7))
                },
                "entry-end guard accepts restored f or refuses dropped f",
            ),
            (
                int(turn(&o, 8), 33) && clean(turn(&o, 8)),
                "a keeps its successful checkpoint: 33",
            ),
            (
                int(turn(&o, 9), if shrinking { 11 } else { 33 }) && clean(turn(&o, 9)),
                "f uses the checkpoint of its accepted entry",
            ),
        ],
    );
}

// spec: spec/09-macros.md §9.3.4, §9.6, §9.6.1 — S127 §19.16; nested output restores f and must use the new a.
// defect: class=partial-record-update locus=src/ found=S127 owner=/dev
#[test]
fn reentered_begin_call_with_nested_definition_uses_its_new_macro() {
    nested_definition_reentry("(begin (factory))", false);
}

// spec: spec/09-macros.md §9.3.4, §9.6, §9.6.1 — S127 §19.16; bare twin of the nested-definition re-entry.
// defect: class=partial-record-update locus=src/ found=S127 owner=/dev
#[test]
fn reentered_bare_call_with_nested_definition_uses_its_new_macro() {
    nested_definition_reentry("(factory)", false);
}

fn nested_definition_first_entry(call: &str) {
    let o = bare().user("").staged_output(&[
        Stage::Line("(defmacro mk-f [] '(defn f [] (a)))"),
        Stage::Line("(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 33)) (mk-f)))"),
        Stage::Line(call),
        Stage::Line("(a)"),
        Stage::Line("(f)"),
    ]);
    clauses(
        &o,
        &[
            (
                (0..3).all(|i| clean(turn(&o, i))),
                "first nested entry accepted",
            ),
            (
                int(turn(&o, 3), 33) && clean(turn(&o, 3)),
                "first-entry a is 33",
            ),
            (
                int(turn(&o, 4), 33) && clean(turn(&o, 4)),
                "first-entry f is 33",
            ),
        ],
    );
}

// spec: spec/09-macros.md §9.3.4, §9.6 — S127 §19.16; first-entry control for held re-entry checkpoints.
#[test]
fn reentered_call_with_nested_definition_first_entry_control() {
    nested_definition_first_entry("(begin (factory))");
}

// spec: spec/09-macros.md §9.3.4, §9.6 — S127 §19.16; bare first-entry twin, also §19.15 case (a).
// defect: class=wrong-reject locus=src/ found=S127 owner=/dev
#[test]
fn reentered_bare_call_with_nested_definition_first_entry_control() {
    nested_definition_first_entry("(factory)");
}

// spec: spec/09-macros.md §9.6.1 — S127 §19.16; completed shrinking entry keeps checkpointed a and preserves f and the backing file.
#[test]
fn reentered_call_with_nested_definition_shrinking_twin() {
    nested_definition_reentry("(begin (factory))", true);
}

// spec: spec/09-macros.md §9.6.1 — S127 §19.16; bare completed shrinking entry keeps checkpointed a and preserves f and the backing file.
#[test]
fn reentered_bare_call_with_nested_definition_shrinking_twin() {
    nested_definition_reentry("(factory)", true);
}

fn refused_before_entry_end(call: &str) {
    let o = bare().user("").staged_output(&[
        Stage::Line("(defmacro needs-arg [x] x)"),
        Stage::Line("(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 11)) (defmacro b [] (macros/SexpInt 22))))"),
        Stage::Line(call),
        Stage::Line("(a)"),
        Stage::Line("(b)"),
        Stage::Line("(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 33)) (needs-arg)))"),
        Stage::Line(call),
        Stage::Line("(a)"),
        Stage::Line("(b)"),
    ]);
    clauses(
        &o,
        &[
            (
                (0..3).all(|i| clean(turn(&o, i))) && clean(turn(&o, 5)),
                "macros and first entry accepted",
            ),
            (
                int(turn(&o, 3), 11)
                    && clean(turn(&o, 3))
                    && int(turn(&o, 4), 22)
                    && clean(turn(&o, 4)),
                "initial checkpoints live",
            ),
            (
                !clean(turn(&o, 6))
                    && turn(&o, 6).contains("needs-arg")
                    && !turn(&o, 6).contains("§9.6.1")
                    && no_value(turn(&o, 6)),
                "expansion failure reported instead of shrinkage",
            ),
            (
                int(turn(&o, 7), 33) && clean(turn(&o, 7)),
                "successful a checkpoint survives later expansion failure",
            ),
            (
                int(turn(&o, 8), 22) && clean(turn(&o, 8)),
                "previous b checkpoint remains live",
            ),
        ],
    );
}

// spec: spec/09-macros.md §9.12.1, §9.6.1 — S127 §19.16; refusal before entry end keeps successful checkpoints.
// defect: class=partial-record-update locus=src/ found=S127 owner=/dev
#[test]
fn reentered_call_refused_before_entry_end_keeps_its_checkpoints() {
    refused_before_entry_end("(begin (factory))");
}

// spec: spec/09-macros.md §9.12.1, §9.6.1 — S127 §19.16; bare refusal before entry end keeps successful checkpoints.
// defect: class=partial-record-update locus=src/ found=S127 owner=/dev
#[test]
fn reentered_bare_call_refused_before_entry_end_keeps_its_checkpoints() {
    refused_before_entry_end("(factory)");
}

const SPLICED_GENERATED_MACRO: &str =
    "(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 11)) (defn f [] (a))))\n(factory)";

// spec: spec/09-macros.md §9.3.4, §9.6, §9.12.1 — S127 §19.16; linked output uses the generated checkpoint.
#[test]
fn spliced_generated_macro_link() {
    let o = program(bare(), SPLICED_GENERATED_MACRO, "(f)", "link");
    value(&o, "link", 11);
    assert!(clean(&text(&o)), "{}", text(&o));
}

// spec: spec/09-macros.md §9.3.4, §9.6, §9.12.1 — S127 §19.16; restarting against one cache preserves the generated checkpoint.
#[test]
fn spliced_generated_macro_cached_restart() {
    let cold = program(bare(), SPLICED_GENERATED_MACRO, "(f)", "run");
    value(&cold, "run", 11);
    assert!(clean(&text(&cold)), "{}", text(&cold));
    assert!(
        cold.tmp_exists(".cranelisp-cache/main.meta.json"),
        "entry module cached"
    );
    let warm = cold
        .run_again()
        .env("CRANELISP_MODULE_TRACE", "1")
        .file(
            "driver.cl",
            "(import [main []])\n(defn main [] (main/main))\n",
        )
        .run("driver.cl")
        .output();
    value(&warm, "run", 11);
    assert!(clean(&text(&warm)), "{}", text(&warm));
    assert!(
        warm.stderr
            .lines()
            .any(|line| line == "module-trace: cache hit (.meta valid) for main"),
        "warm leg restores cached main: {}",
        text(&warm)
    );
}

// spec: spec/09-macros.md §9.3.4, §9.6; repl/spec/15-session-persistence.md §15.4 — S127 §19.16; save the call once and regenerate on restart.
// defect: class=partial-record-update locus=src/ found=S127 owner=/dev
#[test]
fn spliced_generated_macro_saved_as_the_call() {
    let (factory, call) = SPLICED_GENERATED_MACRO.split_once('\n').unwrap();
    let initial = bare().user("").staged_output(&[
        Stage::Line(factory),
        Stage::Line(call),
        Stage::Line("(f)"),
    ]);
    clauses(
        &initial,
        &[
            (
                clean(turn(&initial, 0)) && clean(turn(&initial, 1)),
                "first entry accepted",
            ),
            (
                int(turn(&initial, 2), 11) && clean(turn(&initial, 2)),
                "live f yields 11",
            ),
        ],
    );
    let source = saved(&initial, "user.cl");
    let restarted = initial.run_again().staged_output(&[Stage::Line("(f)")]);
    clauses(
        &restarted,
        &[
            (
                source.lines().filter(|l| l.trim() == call).count() == 1,
                &format!("authored call persisted exactly once: {source}"),
            ),
            (
                !source.contains("\n(defmacro a") && !source.contains("\n(defn f"),
                "generated forms not persisted",
            ),
            (
                int(turn(&restarted, 0), 11) && clean(turn(&restarted, 0)),
                "restart regenerates f: 11",
            ),
        ],
    );
    assert_eq!(
        source.lines().filter(|l| l.trim() == call).count(),
        1,
        "{source}"
    );
}

fn nested_call_batch(mode: &str) {
    let forms = "(defmacro mk-f [] '(defn f [] (a)))\n(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 11)) (mk-f)))\n(factory)";
    let o = program(bare(), forms, "(f)", mode);
    value(&o, mode, 11);
    assert!(clean(&text(&o)), "{mode}: {}", text(&o));
}

// spec: spec/09-macros.md §9.3.4, §9.6, §9.12.1 — S127 §19.16; case (a)'s nested-call file uses the preceding checkpoint.
// defect: class=wrong-reject locus=src/ found=S127 owner=/dev
// Control: bare_call_generated_macro_visible_to_nested_call's begin leg.
#[test]
fn bare_call_generated_macro_visible_to_nested_call_run() {
    nested_call_batch("run");
}

// spec: spec/09-macros.md §9.3.4, §9.6, §9.12.1 — S127 §19.16; case (a)'s linked nested call uses the preceding checkpoint.
// defect: class=wrong-reject locus=src/ found=S127 owner=/dev
// Control: bare_call_generated_macro_visible_to_nested_call's begin leg.
#[test]
fn bare_call_generated_macro_visible_to_nested_call_link() {
    nested_call_batch("link");
}

// spec: spec/appendix-c-nfr.md §C.7 — S127 evidence delta section 19.17; sibling splices with no definitions consume no source-nesting stack.
// spec: spec/09-macros.md §9.6 — sibling splicing calls.
#[test]
fn sibling_splicing_calls_do_not_exhaust_the_stack() {
    let forms = format!(
        "(defmacro splice [] '(begin))\n{}",
        "(splice)\n".repeat(1_000)
    );
    let o = program(bare(), &forms, "11", "run");
    value(&o, "run", 11);
    assert!(clean(&text(&o)), "{}", text(&o));
}

// spec: spec/09-macros.md §9.6; repl/spec/05-error-presentation.md §5.5 — S127 §19.17 diagnostic observer; QA has not allocated an expected outcome.
#[test]
fn file_call_emitting_an_expression_diagnostic() {
    let o = program(bare(), "(defmacro emit [] '(begin 1))\n(emit)", "0", "run");
    eprintln!(
        "file_call_emitting_an_expression_diagnostic: status={:?}\nstdout:\n{}\nstderr:\n{}",
        o.status, o.stdout, o.stderr
    );
}

fn file_expression_refusal(forms: &str) {
    let o = program(bare(), forms, "0", "run");
    let t = text(&o);
    let located = t.lines().any(|line| {
        let mut parts = line.splitn(4, ':');
        parts.next().is_some_and(|file| file.ends_with("main.cl"))
            && parts
                .next()
                .and_then(|n| n.parse::<usize>().ok())
                .is_some_and(|n| n > 0)
            && parts
                .next()
                .and_then(|n| n.parse::<usize>().ok())
                .is_some_and(|n| n > 0)
            && parts
                .next()
                .is_some_and(|message| message.trim_start().starts_with("error:"))
    });
    eprintln!("file expression status={:?}\n{t}", o.status.code());
    check_clauses(
        &o,
        &[
            (
                o.status.code() == Some(1),
                "file expression refused, exit 1",
            ),
            (located, "refusal located in main.cl with line and column"),
            (
                !t.contains("__expr") && !t.contains("(expression)"),
                "refusal names no internal __expr symbol",
            ),
        ],
        1,
    );
    o.assert_no_internal_artifacts();
}

// spec: spec/02-grammar.md §2.1 — S127 §19.18; file expressions are interactive-only.
// defect: class=silent-accept locus=src/ found=S127 owner=/dev
#[test]
fn file_top_level_expression_refused_neg() {
    file_expression_refusal("1");
}

// spec: spec/02-grammar.md §2.1 — S127 §19.18; emitted file expressions are interactive-only.
// defect: class=silent-accept locus=src/ found=S127 owner=/dev
#[test]
fn file_top_level_expression_refused_neg_emitted() {
    file_expression_refusal("(defmacro emit [] '(begin 1))\n(emit)");
}

// spec: spec/02-grammar.md §2.1 — S127 §19.18; two written file expressions receive a source-level refusal.
// defect: class=wrong-diagnostic locus=src/ found=S127 owner=/dev
#[test]
fn file_two_top_level_expressions_diagnostic_neg() {
    file_expression_refusal("1\n2");
}

// spec: spec/02-grammar.md §2.1 — S127 §19.18; two emitted file expressions receive a source-level refusal.
// defect: class=wrong-diagnostic locus=src/ found=S127 owner=/dev
#[test]
fn file_two_top_level_expressions_diagnostic_neg_emitted() {
    file_expression_refusal("(defmacro emit [] '(begin 1))\n(emit)\n(emit)");
}

fn expression_load_gap(mode: &str) {
    let o = program(
        bare().file("dep.cl", "(defn value [] 42)\n"),
        "(defmacro one [] (macros/SexpInt 1))\n(defn g [] (primitives/add-i64 (one) (dep/value)))",
        "(g)",
        mode,
    );
    value(&o, mode, 43);
    assert!(clean(&text(&o)), "{}", text(&o));
}

// spec: spec/09-macros.md §9.3.3 — S127 §19.18; expression expansion survives a module-load gap.
// spec: spec/08-modules.md §8.5.4 — qualified reference loads dep before g runs.
#[test]
fn expression_position_expansion_survives_a_load_gap() {
    expression_load_gap("run");
}

// spec: spec/09-macros.md §9.3.3 — S127 §19.18; REPL expression expansion survives a module-load gap.
// spec: spec/08-modules.md §8.5.4 — qualified reference loads dep before g runs.
#[test]
fn expression_position_expansion_survives_a_load_gap_repl() {
    expression_load_gap("repl");
}

// spec: spec/09-macros.md §9.6.1, §9.12.1 — distinguish dropped b from checkpointed a kept in effect.
// defect: class=wrong-diagnostic locus=src/ found=S127 owner=/dev
#[test]
fn shrinking_reentry_diagnostic_names_the_macros_kept() {
    let outputs: Vec<_> = ["(begin (factory))", "(factory)"].into_iter().map(|call| {
        let o = bare().user("").staged_output(&[
            Stage::Line("(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 11)) (defmacro b [] (macros/SexpInt 22)) (a)))"),
            Stage::Line(call),
            Stage::Line("(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 33)) (a)))"),
            Stage::Line(call),
            Stage::Line("(a)"),
        ]);
        (call, o)
    }).collect();
    let mut failed = Vec::new();
    for (call, o) in &outputs {
        eprintln!("{call}: {}", text(o));
        let diagnostic = turn(o, 3);
        let kept_a = ::regex::Regex::new(
            r"(?i)(?:kept|retained|remain[^ ]*|in effect)[^\n]*[`'](?:user/)?a[`']|[`'](?:user/)?a[`'][^\n]*(?:kept|retained|remain[^ ]*|in effect)"
        ).unwrap();
        for (holds, label) in [
            ((0..3).all(|i| clean(turn(&o, i))), "setup accepted"),
            (
                !clean(diagnostic)
                    && diagnostic.contains("`b`")
                    && diagnostic.contains("no longer defines"),
                "refusal names b as dropped",
            ),
            (
                kept_a.is_match(diagnostic),
                "refusal names a as kept in effect, distinct from dropped b",
            ),
            (
                int(turn(o, 4), 33) && clean(turn(o, 4)),
                "checkpointed a returns 33 after the refusal",
            ),
        ] {
            if !holds {
                failed.push(format!("{call}: {label}"));
            }
        }
        assert_eq!(o.status.code(), Some(0), "{}", text(o));
        assert!(o.stderr.is_empty(), "{}", text(o));
    }
    assert!(failed.is_empty(), "clauses failed: {}", failed.join("; "));
}

// spec: spec/09-macros.md §9.6.1 — no kept-macro claim when no macro checkpoint precedes refusal.
#[test]
fn shrinking_reentry_without_a_checkpointed_macro_names_none_kept_control() {
    for call in ["(begin (factory))", "(factory)"] {
        let o = bare().user("").staged_output(&[
            Stage::Line("(defmacro factory [] '(begin (defn f [] 11) (defn b [] 22)))"),
            Stage::Line(call),
            Stage::Line("(defmacro factory [] '(defn f [] 33))"),
            Stage::Line(call),
            Stage::Line("(f)"),
            Stage::Line("(b)"),
        ]);
        let diagnostic = turn(&o, 3);
        clauses(
            &o,
            &[
                ((0..3).all(|i| clean(turn(&o, i))), "setup accepted"),
                (
                    !clean(diagnostic)
                        && diagnostic.contains("`b`")
                        && diagnostic.contains("no longer defines"),
                    "refusal names dropped b",
                ),
                (
                    !diagnostic.contains("kept")
                        && !diagnostic.contains("in effect")
                        && !diagnostic.contains("retained"),
                    "refusal claims no macros kept",
                ),
                (
                    int(turn(&o, 4), 11)
                        && clean(turn(&o, 4))
                        && int(turn(&o, 5), 22)
                        && clean(turn(&o, 5)),
                    "prior functions remain live",
                ),
            ],
        );
    }
}

// spec: spec/05-definitions.md §5.13.2
// defect: class=failure-kind-keyed-stop locus=src/eval.rs::process_begin found=S130 owner=/dev
#[test]
fn begin_type_error_stops_later_members() {
    let one_error = |t: &str| {
        t.lines()
            .filter(|line| line.trim_start().starts_with("Error:"))
            .count()
            == 1
    };
    let mut failures = Vec::new();
    for (member, lookup, name) in [
        ("(defmacro after [] (macros/SexpInt 2))", "(after)", "after"),
        ("(defn after2 [] 2)", "(after2)", "after2"),
        ("(deftype After3 K3)", "K3", "K3"),
    ] {
        for bad in [false, true] {
            let mid = if bad {
                "(primitives/add-i64 true 1)"
            } else {
                "(primitives/add-i64 1 1)"
            };
            let form = format!("(begin (defn before [] 1) {mid} {member})");
            let o = begin_case(true, &[], &form, &["(before)", lookup]);
            let t = turn(&o, 0);
            if bad {
                assert!(
                    !one_error(&format!("{t}\n{}", turn(&o, 2))),
                    "two genuine diagnostics must fail the one-error check: {}",
                    text(&o)
                );
            }
            if !(int(turn(&o, 1), 1)
                && if bad {
                    one_error(t) && undefined(turn(&o, 2), name)
                } else {
                    clean(t) && clean(turn(&o, 2))
                })
            {
                failures.push(text(&o));
            }
        }
    }
    for bad in [false, true] {
        let arg = if bad { "true" } else { "1" };
        let o = begin_case(
            true,
            &[],
            &format!(
                "(begin (defn x [] (primitives/add-i64 {arg} 1)) (defmacro lm [] (macros/SexpInt 2)))"
            ),
            &["(lm)"],
        );
        if if bad {
            !undefined(turn(&o, 1), "lm")
        } else {
            !int(turn(&o, 1), 2)
        } {
            failures.push(text(&o));
        }
    }
    let o = bare().user("(defn seed [] 9)\n").stdin("(begin (defn before [] 1) (primitives/add-i64 true 1) (defmacro after [] (macros/SexpInt 2)))\n/quit\n").output();
    let saved = o.read_tmp("user.cl");
    if !saved.contains("(defn before") || saved.contains("(defmacro after") {
        failures.push(format!("backing file: {saved}"));
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

// spec: spec/05-definitions.md §5.13.2
// defect: class=failure-kind-keyed-stop locus=src/eval.rs::process_begin found=S130 owner=/dev
#[test]
fn single_form_expansion_stops_at_its_failed_form() {
    let o = begin_case(
        true,
        &[
            r#"(defmacro mk [] '(begin (primitives/add-i64 true 1) (defmacro z [] (macros/SexpInt 5))))"#,
        ],
        r#"(mk)"#,
        &[r#"(z)"#],
    );
    clauses(
        &o,
        &[(
            !clean(turn(&o, 1)) && undefined(turn(&o, 2), "z"),
            "stop and retention clauses",
        )],
    );
}

// spec: spec/05-definitions.md §5.13.2
// defect: class=failure-kind-keyed-stop locus=src/eval.rs::process_begin found=S130 owner=/dev
#[test]
fn begin_stop_leaves_a_reference_across_it_undefined() {
    let o = begin_case(
        true,
        &[],
        r#"(begin (defn f [] (g)) (primitives/add-i64 true 1) (defn g [] 1))"#,
        &[r#"(f)"#, r#"(g)"#],
    );
    clauses(
        &o,
        &[(
            !clean(turn(&o, 0)) && undefined(turn(&o, 1), "f") && undefined(turn(&o, 2), "g"),
            "stop and retention clauses",
        )],
    );
}

// spec: spec/05-definitions.md §5.13.2
// defect: class=failure-kind-keyed-stop locus=src/eval.rs::process_begin found=S130 owner=/dev
#[test]
fn begin_two_failing_definitions_stop_at_the_first() {
    let o = begin_case(
        true,
        &[],
        r#"(begin (defn a [] (primitives/add-i64 true 1)) (defmacro mid [] (macros/SexpInt 3)) (defn c [] (primitives/add-i64 false 1)))"#,
        &[r#"(mid)"#],
    );
    clauses(
        &o,
        &[(
            !clean(turn(&o, 0)) && undefined(turn(&o, 1), "mid"),
            "stop and retention clauses",
        )],
    );
}

// spec: spec/05-definitions.md §5.13.2
#[test]
fn begin_expression_before_its_definition_still_answers() {
    let o = begin_case(true, &[], r#"(begin (g) (defn g [] 1))"#, &[]);
    clauses(
        &o,
        &[(
            clean(turn(&o, 0)) && int(turn(&o, 0), 1),
            "stop and retention clauses",
        )],
    );
}

// spec: spec/05-definitions.md §5.13.2
#[test]
fn begin_macro_expansion_error_keeps_earlier_and_stops_later() {
    let o = begin_case(
        true,
        &[],
        r#"(begin (defmacro ok6 [] (macros/SexpInt 6)) (defmacro ex [x] (macros/SexpInt 1)) (ex) (defmacro m7 [] (macros/SexpInt 7)))"#,
        &[r#"(ok6)"#, r#"(m7)"#],
    );
    clauses(
        &o,
        &[(
            !clean(turn(&o, 0)) && int(turn(&o, 1), 6) && undefined(turn(&o, 2), "m7"),
            "stop and retention clauses",
        )],
    );
}

// spec: spec/05-definitions.md §5.13.2
// defect: class=failure-kind-keyed-stop locus=src/eval.rs::process_begin found=S130 owner=/dev
#[test]
fn begin_stop_keeps_a_redefined_macros_prior_meaning() {
    let mut failures = Vec::new();
    for bad in [false, true] {
        let arg = if bad { "true" } else { "1" };
        let o = begin_case(
            true,
            &["(defmacro m [] (macros/SexpInt 1))"],
            &format!("(begin (primitives/add-i64 {arg} 1) (defmacro m [] (macros/SexpInt 2)))"),
            &["(m)"],
        );
        if !int(turn(&o, 2), if bad { 1 } else { 2 }) {
            failures.push(text(&o));
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

// spec: spec/05-definitions.md §5.13.2; spec/08-modules.md §8.6.7
// defect: class=failure-kind-keyed-stop locus=src/eval.rs::process_begin found=S130 owner=/dev
#[test]
fn begin_stop_leaves_no_module_loaded_by_a_later_member() {
    let mut failures = Vec::new();
    for bad in [false, true] {
        let middle = if bad {
            "(primitives/add-i64 true 1) "
        } else {
            ""
        };
        let o = bare()
            .env("CRANELISP_NO_LENIENT", "1")
            .file(
                "base.cl",
                "(deftype T T0)\n(deftrait Tr (v [x] primitives/Int))\n",
            )
            .file(
                "extra.cl",
                "(import [base [T T0 Tr v]])\n(impl Tr T (defn v [x] 7))\n(defn value [] (v T0))\n",
            )
            .file(
                "other.cl",
                "(import [base [T T0 Tr v]])\n(impl Tr T (defn v [x] 9))\n(defn v2 [] (v T0))\n",
            )
            .staged_output(&[
                Stage::Line(&format!("(begin {middle}(extra/value))")),
                Stage::Line("(other/v2)"),
            ]);
        let ok = if bad {
            !clean(turn(&o, 0)) && int(turn(&o, 1), 9) && clean(turn(&o, 1))
        } else {
            int(turn(&o, 0), 7) && turn(&o, 1).contains("conflicting")
        };
        if !ok {
            failures.push(text(&o));
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}
