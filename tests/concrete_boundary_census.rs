use std::{fs, path::Path, process::Command};

fn census(root: &Path) -> (bool, String) {
    // read-only on project_root: checker input and executable, no production writes.
    let checker =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/scripts/concrete_boundary_check.py");
    let out = Command::new("python3")
        .arg(checker)
        .arg("--root")
        .arg(root)
        .output()
        .unwrap();
    (
        out.status.success(),
        format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ),
    )
}

// spec: AGENTS.md — Assurance: R18 concreteness cannot be fabricated or its witness discarded.
#[test]
fn s125_nc2_production_concrete_boundary_census() {
    // read-only on project_root: production source census.
    let (ok, report) = census(Path::new(env!("CARGO_MANIFEST_DIR")));
    assert!(ok, "{report}");
}

// spec: AGENTS.md — Assurance: each instrument must detect a planted fault and accept its absence.
#[test]
fn s125_nc2_detection_proof() {
    let root = tempfile::tempdir().unwrap();
    let src = root.path().join("src");
    fs::create_dir(&src).unwrap();
    let path = src.join("main.rs");
    let sound = r#"
        fn check(t: &Type) { let witness = ConcreteType::from_type(t)?; }
        fn predicate(t: &Type) { if ConcreteType::from_type(t).is_ok() {} }
        // let _ = ConcreteType::from_type(t); Type::default();
        const TEXT: &str = r"Type::default()";
        #[cfg(test)] mod tests { fn fabricated() { Type::default(); } }
        #[cfg(test)] mod external;
    "#;
    fs::write(&path, sound).unwrap();
    fs::write(
        src.join("external.rs"),
        "fn unit() { Type::default(); test_support::lenient_from_expr(); }",
    )
    .unwrap();
    assert!(
        census(root.path()).0,
        "clean code, comments, literals and test modules excluded"
    );
    for (fault, reason) in [
        ("ConcreteType::from_type(t);", "unchecked-call"),
        ("ConcreteType::from_type(t).ok();", "unchecked-call"),
        ("let _ = ConcreteType::from_type(t);", "discarded-witness"),
        (
            "let x = ConcreteType::from_type(t).unwrap_or_default();",
            "erased-witness-error",
        ),
        ("let x = Type::default();", "type-default"),
        ("let x = ConcreteType::default();", "type-default"),
        ("let x = maybe.unwrap_or(Type::Int);", "fallback-type"),
        (
            "let x = maybe.unwrap_or_else(|| ConcreteType::Int);",
            "fallback-type",
        ),
        ("let x: Type = Default::default();", "typed-default"),
        (
            "let x: ConcreteType = maybe.unwrap_or_default();",
            "typed-default",
        ),
    ] {
        fs::write(&path, format!("{sound}\nfn fault() {{ {fault} }}")).unwrap();
        let (ok, report) = census(root.path());
        assert!(
            !ok && report.contains(reason),
            "plant {fault} must fail for {reason}: {report}"
        );
        fs::write(&path, sound).unwrap();
        assert!(census(root.path()).0, "negative leg after removing {fault}");
    }
    for gate in [
        "test",
        "all(test, debug_assertions)",
        r#"any(test, feature = "test-support")"#,
    ] {
        for item in [
            "fn walk() { test_support::lenient_from_expr(); let x = t.unwrap_or(ConcreteType::Int); }",
            "impl X { GATE fn walk() { test_support::lenient_from_expr(); let x = t.unwrap_or(ConcreteType::Int); } }",
            "mod external;",
        ] {
            let gated = if item.contains("GATE") {
                item.replace("GATE", &format!("#[cfg({gate})]"))
            } else {
                format!("#[cfg({gate})] {item}")
            };
            fs::write(
                &path,
                if item == "mod external;" {
                    gated
                } else {
                    format!("{sound}\n{gated}")
                },
            )
            .unwrap();
            let (ok, report) = census(root.path());
            assert!(ok, "gated {gate}: {report}");
            let ungated = item.replace("GATE", "");
            fs::write(
                &path,
                if item == "mod external;" {
                    ungated
                } else {
                    format!("{sound}\n{ungated}")
                },
            )
            .unwrap();
            let (ok, report) = census(root.path());
            assert!(!ok, "ungated item must be reported: {report}");
            fs::write(&path, sound).unwrap();
            assert!(census(root.path()).0);
        }
    }
    for gate in [
        r#"feature = "test-support""#,
        r#"feature = "other""#,
        "not(test)",
        r#"any(test, feature = "other")"#,
    ] {
        fs::write(
            &path,
            format!("{sound}\n#[cfg({gate})] fn walk() {{ test_support::lenient_from_expr(); }}"),
        )
        .unwrap();
        let (ok, report) = census(root.path());
        assert!(
            !ok && report.contains("production-lenient-walk"),
            "production cfg {gate}: {report}"
        );
        fs::write(&path, sound).unwrap();
        assert!(census(root.path()).0);
    }
    for (source, expected) in [
        ("fn caller() { test_support::lenient_from_expr(); }", false),
        (
            "#[cfg(test)] mod unit { fn caller() { test_support::lenient_from_expr(); } }",
            true,
        ),
    ] {
        fs::write(&path, format!("{sound}\n{source}")).unwrap();
        let (ok, report) = census(root.path());
        assert_eq!(ok, expected, "{report}");
        fs::write(&path, sound).unwrap();
        assert!(census(root.path()).0);
    }
}
