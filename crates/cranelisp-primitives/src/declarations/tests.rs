use std::collections::{BTreeSet, HashSet};
use std::fs;
use std::path::Path;

use cranelisp_types::{
    CallableOrigin, Life, ModuleFullPath, Realization, ResultMode, SymbolTable, Type,
};

use super::{PrimitiveDecl, build_table, declarations, harvest_shims};
use crate::abi_facts::{AbiKind, abi_kinds_for, result_kind_for};

// spec: design/primitives/primitives.md §2.4 — the private Rust shim types and
// the declaration's language type project the same ABI ownership facts while
// the exported wrapper stays raw i64.
#[test]
fn shim_abi_kinds_match_declared_facts() {
    for row in declarations() {
        match row {
            PrimitiveDecl::UserExtern {
                scheme,
                abi_param_kinds,
                abi_result_kind,
                ..
            } => {
                assert_eq!(abi_param_kinds, abi_kinds_for(&scheme.ty));
                assert_eq!(abi_result_kind, result_kind_for(&scheme.ty));
            }
            PrimitiveDecl::HarvestExtern {
                name,
                abi_param_kinds,
                abi_result_kind,
                ..
            } => match name {
                "neq-i64" | "neq-f64" | "neq-bool" => {
                    assert_eq!(abi_param_kinds, [AbiKind::Scalar, AbiKind::Scalar]);
                    assert_eq!(abi_result_kind, AbiKind::Scalar);
                }
                "sconcat" => {
                    assert_eq!(
                        abi_param_kinds,
                        [AbiKind::OwnedHandle, AbiKind::OwnedHandle]
                    );
                    assert_eq!(abi_result_kind, AbiKind::OwnedHandle);
                }
                other => panic!("unexpected harvest-only ABI exemption {other}"),
            },
            PrimitiveDecl::UserInline { .. } => {}
        }
    }
}

#[test]
fn production_inventory_projects_both_ways() {
    let declarations = declarations();
    let mut table = SymbolTable::<(), ()>::new_with_params(ModuleFullPath::from("test"));
    build_table(&mut table, &declarations);
    let harvest = harvest_shims(&declarations);

    let declared_users: HashSet<_> = declarations
        .iter()
        .filter_map(|row| match row {
            PrimitiveDecl::UserExtern { name, .. } | PrimitiveDecl::UserInline { name, .. } => {
                Some(*name)
            }
            PrimitiveDecl::HarvestExtern { .. } => None,
        })
        .collect();
    let table_names: HashSet<_> = table.all_symbols().map(|(name, _)| name.as_ref()).collect();
    assert_eq!(declared_users, table_names);

    let declared_externs: HashSet<_> = declarations
        .iter()
        .filter_map(|row| match row {
            PrimitiveDecl::UserExtern { name, .. } | PrimitiveDecl::HarvestExtern { name, .. } => {
                Some(*name)
            }
            PrimitiveDecl::UserInline { .. } => None,
        })
        .collect();
    let harvested: HashSet<_> = harvest.keys().copied().collect();
    assert_eq!(declared_externs, harvested);
}

#[test]
fn all_three_legal_variants_have_the_expected_got_shape() {
    let declarations = declarations();
    let mut table = SymbolTable::<(), ()>::new_with_params(ModuleFullPath::from("test"));
    build_table(&mut table, &declarations);

    let mut seen = [false; 3];
    for row in &declarations {
        match row {
            PrimitiveDecl::UserExtern { name, shim, .. } => {
                seen[0] = true;
                let slot = table.get(name).unwrap().callable_got_slot().unwrap();
                assert_eq!(table.got.load_slot(slot), *shim);
            }
            PrimitiveDecl::UserInline { name, .. } => {
                seen[1] = true;
                assert!(table.get(name).unwrap().callable_got_slot().is_none());
            }
            PrimitiveDecl::HarvestExtern { name, .. } => {
                seen[2] = true;
                assert!(table.get(name).is_none());
            }
        }
    }
    assert_eq!(seen, [true; 3]);
}

#[test]
fn every_callable_declaration_has_ownership_and_primitive_kind() {
    let declarations = declarations();
    let mut table = SymbolTable::<(), ()>::new_with_params(ModuleFullPath::from("test"));
    build_table(&mut table, &declarations);
    for row in declarations {
        let (name, ownership) = match row {
            PrimitiveDecl::UserExtern {
                name, ownership, ..
            }
            | PrimitiveDecl::UserInline {
                name, ownership, ..
            } => (name, ownership),
            PrimitiveDecl::HarvestExtern { .. } => continue,
        };
        assert!(!ownership.param_modes.is_empty());
        let callable = table.get(name).unwrap().callable().unwrap();
        assert!(matches!(callable.origin, CallableOrigin::RustPrimitive));
        assert!(matches!(
            callable.arm.life,
            Life::Inline {
                mode_summary: Some(_)
            } | Life::Concrete {
                realization: Realization::ExternShim { .. },
                mode_summary: Some(_),
                ..
            }
        ));
    }
}

// spec: design/primitives/primitives.md §3.2 — every positional fact a row
// carries (its parameter names, and its ownership summary's per-parameter
// vectors and result index) has exactly the arity of the row's scheme. The
// backend takes a callable's arity from `param_names`; a short `param_modes`
// would misindex ownership at the consume seam with no diagnostic.
#[test]
fn every_callable_row_matches_its_scheme_arity() {
    for row in declarations() {
        let (name, scheme, param_names, ownership) = match row {
            PrimitiveDecl::UserExtern {
                name,
                scheme,
                param_names,
                ownership,
                ..
            }
            | PrimitiveDecl::UserInline {
                name,
                scheme,
                param_names,
                ownership,
                ..
            } => (name, scheme, param_names, ownership),
            PrimitiveDecl::HarvestExtern { .. } => continue,
        };
        let Type::Fn(params, _) = &scheme.ty else {
            panic!("{name}: a callable row's scheme must be a function type");
        };
        let arity = params.len();
        assert_eq!(param_names.len(), arity, "{name}: param_names");
        assert_eq!(ownership.param_modes.len(), arity, "{name}: param_modes");
        for (vector, len) in [
            ("param_flow", ownership.param_flow.len()),
            ("spark_ops", ownership.spark_ops.len()),
        ] {
            assert!(len == 0 || len == arity, "{name}: {vector} has {len}");
        }
        if let ResultMode::ProjectionOf(i) | ResultMode::AliasOf(i) | ResultMode::MayAliasOf(i) =
            ownership.result
        {
            assert!(i < arity, "{name}: result names parameter {i}");
        }
    }
}

#[test]
#[should_panic(expected = "duplicate primitive declaration")]
fn duplicate_callable_name_hard_fails_table_construction() {
    let mut declarations = declarations();
    let duplicate = declarations
        .iter()
        .find(|row| matches!(row, PrimitiveDecl::UserExtern { .. }))
        .unwrap()
        .clone();
    declarations.push(duplicate);
    let mut table = SymbolTable::<(), ()>::new_with_params(ModuleFullPath::from("test"));
    build_table(&mut table, &declarations);
}

#[test]
#[should_panic(expected = "duplicate harvested primitive")]
fn duplicate_extern_name_hard_fails_harvest() {
    let mut declarations = declarations();
    let duplicate = declarations
        .iter()
        .find(|row| matches!(row, PrimitiveDecl::UserExtern { .. }))
        .unwrap()
        .clone();
    declarations.push(duplicate);
    let _ = harvest_shims(&declarations);
}

#[test]
fn primitive_function_exports_exist_only_in_the_declaration_macro() {
    fn visit(path: &Path, hits: &mut Vec<(String, String)>) {
        for entry in fs::read_dir(path).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                visit(&path, hits);
            } else if path.extension().and_then(|ext| ext.to_str()) == Some("rs") {
                for line in fs::read_to_string(&path).unwrap().lines() {
                    if line.trim_start().starts_with("#[unsafe(export_name") {
                        hits.push((path.display().to_string(), line.trim().to_owned()));
                    }
                }
            }
        }
    }

    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut hits = Vec::new();
    visit(&root, &mut hits);
    assert_eq!(
        hits.len(),
        3,
        "unexpected direct export attributes: {hits:?}"
    );
    assert_eq!(
        hits.iter()
            .filter(|(path, _)| path.ends_with("declaration_macro.rs"))
            .count(),
        2,
        "both primitive wrapper export templates must live in declaration_macro.rs"
    );
    assert!(
        hits.iter().any(|(path, line)| {
            path.ends_with("lib.rs") && line.contains("__cranelisp_got_primitives")
        }),
        "the static GOT slab must be the sole direct non-macro export"
    );
}

/// Compile one declaration fixture under `ui/` with the crate's edition. Short
/// error format puts each diagnostic on one line.
fn compile_ui_fixture(case: &str, out_dir: &Path) -> std::process::Output {
    std::process::Command::new("rustc")
        .arg("--edition=2024")
        .arg("--error-format=short")
        .arg(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("src/declarations/ui")
                .join(case),
        )
        .arg("--out-dir")
        .arg(out_dir)
        .output()
        .unwrap()
}

fn ui_out_dir(tag: &str) -> std::path::PathBuf {
    let out_dir = std::env::temp_dir().join(format!(
        "cranelisp-primitives-ui-{tag}-{}",
        std::process::id()
    ));
    fs::create_dir_all(&out_dir).unwrap();
    out_dir
}

/// The distinct error messages in short-format rustc stderr, without their
/// locations or the closing "aborting" summary.
fn distinct_errors(stderr: &str) -> BTreeSet<&str> {
    stderr
        .lines()
        .filter_map(|line| match line.split_once(": error") {
            Some((location, _)) => Some(&line[location.len() + 2..]),
            None => line.starts_with("error").then_some(line),
        })
        .filter(|message| !message.starts_with("error: aborting due to"))
        .collect()
}

// spec: design/primitives/primitives.md §2.4 — each malformed row fails to
// compile on exactly its intended diagnostics. The shim tokens are tied to the
// body in both directions: a parameter token that contradicts the body's
// parameter and a result token that contradicts the body's result, for the
// ordinary and the harvest form. One violated bound may be reported at several
// expansion sites (`from_abi` and `AbiHandle::KIND`), so repeats of an
// expected message are admitted; any other error fails the case.
#[test]
fn malformed_declaration_rows_do_not_compile() {
    let out_dir = ui_out_dir("fail");
    for (case, expected) in [
        (
            "extern_without_shim.rs",
            &["error: no rules expected `metadata`: no rules expected this token in macro call"]
                as &[&str],
        ),
        (
            "harvest_only_inline.rs",
            &["error: no rules expected `metadata`: no rules expected this token in macro call"],
        ),
        (
            "callable_without_ownership.rs",
            &["error: no rules expected `}`: no rules expected this token in macro call"],
        ),
        (
            "typed_shim_body_mismatch.rs",
            &["error[E0308]: mismatched types: expected `Owned`, found `i64`"],
        ),
        (
            "typed_shim_result_mismatch.rs",
            &["error[E0308]: mismatched types: expected `i64`, found `Owned`"],
        ),
        (
            "harvest_shim_result_mismatch.rs",
            &["error[E0308]: mismatched types: expected `Owned`, found `i64`"],
        ),
        (
            "borrowed_shim_token.rs",
            &[
                "error[E0277]: the trait bound `Borrowed<'static>: AbiHandle` is not satisfied: \
                 unsatisfied trait bound",
            ],
        ),
    ] {
        let output = compile_ui_fixture(case, &out_dir);
        assert!(!output.status.success(), "{case} unexpectedly compiled");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            distinct_errors(&stderr),
            expected.iter().copied().collect::<BTreeSet<_>>(),
            "{case} failed for the wrong reason; stderr:\n{stderr}"
        );
    }
    fs::remove_dir_all(out_dir).unwrap();
}

// spec: design/primitives/primitives.md §2.4 — the negative leg of the
// compile-fail cases: rows of both shim forms whose parameter and result
// tokens match their bodies, for each ABI kind, compile with the same fixture
// scaffolding.
#[test]
fn matching_declaration_rows_compile() {
    let out_dir = ui_out_dir("pass");
    let output = compile_ui_fixture("typed_shim_rows_match.rs", &out_dir);
    assert!(
        output.status.success(),
        "matching rows failed to compile:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    fs::remove_dir_all(out_dir).unwrap();
}
