use super::*;

fn paths(names: &[&str]) -> Vec<ModuleFullPath> {
    names
        .iter()
        .map(|name| ModuleFullPath::from(*name))
        .collect()
}

// design/int/s127-module-load-drive.md §2.3, §2.6 — the discard set is what
// the turn registered since its reference point, deepest first, so no child
// outlives its parent's table.
#[test]
fn registered_since_is_the_new_modules_deepest_first() {
    let before: HashSet<ModuleFullPath> = paths(&["user", "d"]).into_iter().collect();
    let since = registered_since(&before, paths(&["p", "user", "p.c.e", "d", "p.c", "q"]));
    assert_eq!(since, paths(&["p.c.e", "p.c", "p", "q"]));
}

// spec §8.5.4 edge 5 — the refusal names where the failure began: the reset
// module no dependency refused, with its own error and location.
#[test]
fn root_failure_names_the_unrefused_module() {
    let error = |text: &str| CranelispError::ModuleError {
        message: text.to_string(),
        location: ErrorLocation::from_span(cranelisp_types::Span::new(3, 9)),
    };
    let reset = vec![
        ResetModule {
            module: ModuleFullPath::from("z"),
            failure_dependencies: BTreeSet::new(),
            refusing_dependency: Some(ModuleFullPath::from("p")),
            error: Some(error("dependency 'p' failed")),
            cycle: None,
            missing: Vec::new(),
        },
        ResetModule {
            module: ModuleFullPath::from("p"),
            failure_dependencies: BTreeSet::new(),
            refusing_dependency: None,
            error: Some(error("expected Int, got Bool")),
            cycle: None,
            missing: Vec::new(),
        },
    ];
    let refusal = root_failure(&reset).expect("a failure").to_string();
    assert!(
        refusal.contains("'p' failed") && refusal.contains("got Bool"),
        "{refusal}"
    );
    assert!(!refusal.contains("'z'"), "{refusal}");
}

// design/int/s127-module-load-drive.md §2.1, repl-lifecycle.md §1.3.1 *State*
// — the undeclared cause names the first ancestor with no source, or whose
// table does not declare the next segment; an ancestor with a source and no
// table decides nothing, and a declared path has no undeclared ancestor.
#[test]
fn undeclared_ancestor_is_the_first_prefix_that_refuses() {
    use super::super::types::UndeclaredAncestor;
    let module = ModuleFullPath::from("a.b.c");
    let has_source = |sources: &'static [&'static str]| {
        move |m: &ModuleFullPath| {
            if sources.contains(&m.as_ref()) {
                Ok(())
            } else {
                Err(std::path::PathBuf::from(format!("{m}.cl")))
            }
        }
    };
    let tables = |declared: &'static [(&'static str, &'static str)],
                  loaded: &'static [&'static str]| {
        move |m: &ModuleFullPath, segment: &str| {
            loaded.contains(&m.as_ref()).then(|| {
                declared
                    .iter()
                    .any(|(parent, child)| *parent == m.as_ref() && *child == segment)
            })
        }
    };
    let declared_all = tables(&[("a", "b"), ("a.b", "c")], &["a", "a.b"]);
    assert_eq!(
        undeclared_ancestor(&module, has_source(&["a", "a.b"]), declared_all),
        None
    );
    assert_eq!(
        undeclared_ancestor(&module, has_source(&["a"]), tables(&[("a", "b")], &["a"])),
        Some(UndeclaredAncestor::NoSource {
            ancestor: ModuleFullPath::from("a.b"),
            segment: "c".to_string(),
            expected: std::path::PathBuf::from("a.b.cl"),
        })
    );
    assert_eq!(
        undeclared_ancestor(
            &module,
            has_source(&["a", "a.b"]),
            tables(&[("a", "b")], &["a", "a.b"])
        ),
        Some(UndeclaredAncestor::NotDeclaring {
            ancestor: ModuleFullPath::from("a.b"),
            segment: "c".to_string(),
        })
    );
    assert_eq!(
        undeclared_ancestor(&module, has_source(&["a", "a.b"]), tables(&[], &[])),
        None,
        "an ancestor with a source and no table decides nothing"
    );
}

// design/int/s127-module-load-drive.md §2.3 (*The save route*) — a newly
// failed module the failed attempt reaches over its recorded edges is what
// it failed against; one it does not reach is an ancestor failure. The split
// reads edges only, so listing the failures in either order gives one answer.
#[test]
fn ancestor_failures_are_the_newly_failed_the_attempt_does_not_reach() {
    let edges = |module: &ModuleFullPath| -> BTreeSet<ModuleFullPath> {
        match module.as_ref() {
            "x" => paths(&["d"]).into_iter().collect(),
            "d" => paths(&["e"]).into_iter().collect(),
            _ => BTreeSet::new(),
        }
    };
    for order in [&["e", "p", "d"][..], &["p", "d", "e"][..]] {
        let newly: BTreeSet<ModuleFullPath> = paths(order).into_iter().collect();
        assert_eq!(
            ancestor_failures(&ModuleFullPath::from("x"), &newly, edges),
            paths(&["p"]).into_iter().collect::<BTreeSet<_>>(),
            "{order:?}"
        );
    }
    let none: BTreeSet<ModuleFullPath> = paths(&["d"]).into_iter().collect();
    assert!(ancestor_failures(&ModuleFullPath::from("x"), &none, edges).is_empty());
}
