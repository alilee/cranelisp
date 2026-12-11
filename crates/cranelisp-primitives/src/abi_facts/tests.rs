use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

fn production_sources() -> BTreeMap<PathBuf, String> {
    fn visit(root: &Path, path: &Path, sources: &mut BTreeMap<PathBuf, String>) {
        for entry in std::fs::read_dir(path).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                if path
                    .file_name()
                    .is_some_and(|name| name == "tests" || name == "ui")
                {
                    continue;
                }
                visit(root, &path, sources);
            } else if path.extension().is_some_and(|extension| extension == "rs")
                && path.file_name().is_some_and(|name| name != "tests.rs")
            {
                sources.insert(
                    path.strip_prefix(root).unwrap().to_path_buf(),
                    std::fs::read_to_string(path).unwrap(),
                );
            }
        }
    }

    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut sources = BTreeMap::new();
    visit(&root, &root, &mut sources);
    sources
}

fn function_name(line: &str) -> Option<&str> {
    let rest = line.split_once("fn ")?.1;
    let end = rest
        .find(|character: char| !(character.is_ascii_alphanumeric() || character == '_'))
        .unwrap_or(rest.len());
    (end != 0).then_some(&rest[..end])
}

fn token_sites(sources: &BTreeMap<PathBuf, String>, token: &str) -> BTreeMap<String, usize> {
    let mut sites = BTreeMap::new();
    for (path, source) in sources {
        let mut current_function = "<module>";
        for line in source.lines() {
            if let Some(name) = function_name(line) {
                current_function = name;
            }
            let trimmed = line.trim_start();
            if !line.contains(token)
                || trimmed.starts_with("use ")
                || trimmed.contains(&format!("fn {token}"))
            {
                continue;
            }
            let key = format!("{}::{current_function}", path.display());
            *sites.entry(key).or_insert(0) += line.matches(token).count();
        }
    }
    sites
}

fn abi_handle_conversion_sites(
    sources: &BTreeMap<PathBuf, String>,
    method: &str,
) -> BTreeMap<String, usize> {
    let tokens = [
        format!("AbiHandle::{method}("),
        format!("AbiHandle>::{method}("),
        format!(".{method}("),
    ];
    let mut sites = BTreeMap::new();
    for (path, source) in sources {
        let mut current_function = "<module>";
        for line in source.lines() {
            if let Some(name) = function_name(line) {
                current_function = name;
            }
            let count = tokens
                .iter()
                .map(|token| line.matches(token).count())
                .sum::<usize>();
            if count != 0 {
                let key = format!("{}::{current_function}", path.display());
                *sites.entry(key).or_insert(0) += count;
            }
        }
    }
    sites
}

fn expected(entries: &[(&str, usize)]) -> BTreeMap<String, usize> {
    entries
        .iter()
        .map(|(site, count)| ((*site).to_owned(), *count))
        .collect()
}

// spec: design/primitives/primitives.md §2.4 — every raw
// adoption, retained-child projection and storage exit belongs to an exact
// approved function/site. The census is recursive and excludes test sources.
#[test]
fn typed_consume_trusted_base_matches_exact_production_callers() {
    let sources = production_sources();

    let unexpected_abi_handle_files = sources
        .iter()
        .filter_map(|(path, source)| {
            (source.contains("AbiHandle")
                && path != Path::new("abi_facts.rs")
                && path != Path::new("declaration_macro.rs"))
            .then(|| path.clone())
        })
        .collect::<Vec<_>>();
    assert_eq!(unexpected_abi_handle_files, Vec::<PathBuf>::new());
    // A shim boundary kind exists only through this implementing set, so a
    // borrowed (or any third) kind cannot be adopted by a wrapper.
    let abi_handle_kinds = sources[Path::new("abi_facts.rs")]
        .lines()
        .filter_map(|line| line.strip_prefix("impl AbiHandle for "))
        .map(|header| header.trim_end_matches(" {"))
        .collect::<Vec<_>>();
    assert_eq!(abi_handle_kinds, ["i64", "Owned"]);
    assert_eq!(
        abi_handle_conversion_sites(&sources, "from_abi"),
        expected(&[
            ("abi_facts.rs::test_owned", 1),
            ("declaration_macro.rs::<module>", 2),
        ])
    );
    assert_eq!(
        abi_handle_conversion_sites(&sources, "into_abi"),
        expected(&[("declaration_macro.rs::<module>", 2)])
    );

    assert_eq!(
        token_sites(&sources, "Owned::from_abi("),
        expected(&[
            ("abi_facts.rs::from_abi", 1),
            ("abi_facts.rs::adopt_produced_value", 1),
        ])
    );
    assert_eq!(
        token_sites(&sources, "Borrowed::from_abi("),
        expected(&[("abi_facts.rs::test_borrowed", 1)])
    );
    // Child views are intrinsics' `Borrowed::field`; primitives keeps no
    // child-view adapter of its own.
    assert_eq!(token_sites(&sources, "borrowed_field"), expected(&[]));
    assert_eq!(
        token_sites(&sources, "adopt_produced_value("),
        expected(&[
            ("adt.rs::adt_node", 1),
            ("bool.rs::bool_to_string", 1),
            ("float.rs::float_to_string", 1),
            ("int.rs::int_to_string", 1),
            ("int.rs::option_int", 1),
            ("marshal.rs::alloc_runtime_string", 1),
            ("marshal.rs::build_runtime_list", 1),
            ("string.rs::str_char_at", 1),
            ("string.rs::str_concat", 1),
            ("string.rs::str_join", 1),
            ("string.rs::str_replace", 1),
            ("string.rs::str_split", 1),
            ("string.rs::str_substring", 1),
            ("string.rs::str_to_lower", 1),
            ("string.rs::str_to_upper", 1),
            ("string.rs::str_trim", 1),
        ])
    );
    // The owner-to-raw exit into an ADT field happens only inside the one
    // ADT node constructor.
    assert_eq!(
        token_sites(&sources, ".into_raw()"),
        expected(&[("abi_facts.rs::into_abi", 1), ("adt.rs::adt_node", 1)])
    );
    assert_eq!(
        token_sites(&sources, ".to_owned()"),
        expected(&[
            ("marshal.rs::quote_sexp_build", 2),
            ("marshal.rs::shallow_rc_inc", 1),
        ])
    );

    let wrappers = &sources[Path::new("declaration_macro.rs")];
    assert_eq!(
        wrappers
            .matches("pub(crate) extern \"C\" fn $shim($($arg: i64),*) -> i64")
            .count(),
        1
    );
    assert_eq!(
        wrappers
            .matches("pub(crate) extern \"C\" fn $hshim($($harg: i64),*) -> i64")
            .count(),
        1
    );
}

// spec: design/primitives/primitives.md §2.4 — every String read goes through
// intrinsics' `read_string_as_str`; primitives names no String layout item and
// does no arithmetic on the String's representation offsets.
#[test]
fn string_text_is_read_only_through_intrinsics() {
    let sources = production_sources();
    for layout_token in ["HeapString", "LEN_OFFSET", "DATA_OFFSET"] {
        assert_eq!(
            token_sites(&sources, layout_token),
            expected(&[]),
            "production source names String layout item `{layout_token}`"
        );
    }
}

/// Every way production Rust can turn a word into an addressed memory access.
/// A local layout copy is harmless until it addresses memory, so the census
/// keys on these operations, not on how an offset is spelled.
const MEMORY_ADDRESSING_OPERATIONS: [&str; 18] = [
    ".add(",
    ".sub(",
    ".offset(",
    "byte_add",
    "byte_sub",
    "byte_offset",
    ".field(",
    "ptr::read",
    "ptr::write",
    "ptr::copy",
    ".read(",
    ".write(",
    "_unaligned",
    "_volatile",
    "as *const",
    "as *mut",
    "transmute",
    "provenance",
];

// spec: design/primitives/primitives.md §2.4 — every heap node primitives
// builds or reads goes through `adt.rs` on intrinsics' `HeapAdt`: no other
// production file allocates a node or addresses memory, whatever an offset is
// called or however it is computed.
#[test]
fn adt_layout_is_taken_only_from_heap_adt() {
    let sources = production_sources();
    assert_eq!(
        token_sites(&sources, "alloc_with_rc("),
        expected(&[("adt.rs::adt_node", 1)])
    );
    for operation in MEMORY_ADDRESSING_OPERATIONS {
        let outside_adt: BTreeMap<_, _> = token_sites(&sources, operation)
            .into_iter()
            .filter(|(site, _)| !site.starts_with("adt.rs::"))
            .collect();
        // The macro's two casts take a shim function's address; they address
        // no memory.
        let allowed = match operation {
            "as *const" => expected(&[("declaration_macro.rs::declarations", 2)]),
            _ => expected(&[]),
        };
        assert_eq!(
            outside_adt, allowed,
            "production source addresses memory outside adt.rs with `{operation}`"
        );
    }
}

// spec: design/primitives/primitives.md §2.5 and invariant 15 — no body
// raises: production source names no intrinsics panic item, so row PN-1's
// removal of the panic entry leaves primitives compiling.
#[test]
fn no_body_names_an_intrinsics_panic_item() {
    let sources = production_sources();
    for panic_token in ["runtime_panic", "intrinsics::panic"] {
        assert_eq!(
            token_sites(&sources, panic_token),
            expected(&[]),
            "production source names the panic item `{panic_token}`"
        );
    }
}

// spec: design/primitives/primitives.md §2.4 and invariant 17 — primitives
// holds no tag-or-block test: a walk ends at its type's field-less constructor
// tag, and every general skip of a field-less tag is intrinsics'. Imports and
// comments count, so an aliased import cannot hide the name.
#[test]
fn no_production_source_names_the_tag_threshold() {
    let sites: BTreeMap<String, usize> = production_sources()
        .into_iter()
        .filter_map(|(path, source)| {
            let count = source.matches("NULLARY_TAG_THRESHOLD").count();
            (count != 0).then(|| (path.display().to_string(), count))
        })
        .collect();
    assert_eq!(
        sites,
        expected(&[]),
        "production source names `NULLARY_TAG_THRESHOLD`"
    );
}
