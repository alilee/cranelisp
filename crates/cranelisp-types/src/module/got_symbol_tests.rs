//! The GOT data symbol's mint: injective by round trip, with its fixed points
//! and its sentinel (safety register R4; row GS-1).

use super::*;

const PREFIX: &str = "__cranelisp_got_";

/// The symbol a source module at `path` takes: its heap table's answer.
fn symbol(path: &str) -> String {
    SymbolTable::new(ModuleFullPath::from(path))
        .got_data_symbol()
        .to_string()
}

/// A table at `path` over a fresh exported slab named `exported_as`.
fn static_backed(path: &str, exported_as: &str) -> SymbolTable {
    let slab: &'static [std::sync::atomic::AtomicPtr<u8>; crate::GOT_TABLE_SIZE] =
        Box::leak(Box::new(std::array::from_fn(|_| {
            std::sync::atomic::AtomicPtr::new(std::ptr::null_mut())
        })));
    let mut table = SymbolTable::new(ModuleFullPath::from(path));
    table.got = Arc::new(GotTable::with_static_backing(
        slab,
        LinkerSymbol::from(exported_as),
    ));
    table
}

/// The symbol's part after the prefix.
fn image(path: &str) -> String {
    symbol(path)
        .strip_prefix(PREFIX)
        .expect("every GOT symbol carries the prefix")
        .to_string()
}

/// The escape's inverse, written from its grammar and not from the encoder:
/// `__` is `_`, `_d` is `.`, `_h` is `-`, `_u` with six hex digits is that
/// codepoint, and any other character is itself. `None` when `_` begins no
/// legal pair, which is what makes an image decode one way only.
fn decode(image: &str) -> Option<String> {
    let mut path = String::new();
    let mut rest = image.chars();
    while let Some(ch) = rest.next() {
        if ch != '_' {
            path.push(ch);
            continue;
        }
        match rest.next()? {
            '_' => path.push('_'),
            'd' => path.push('.'),
            'h' => path.push('-'),
            'u' => {
                let hex: String = rest.by_ref().take(6).collect();
                if hex.len() != 6 {
                    return None;
                }
                path.push(char::from_u32(u32::from_str_radix(&hex, 16).ok()?)?);
            }
            _ => return None,
        }
    }
    Some(path)
}

/// Paths that exercise every escape, alone and adjacent.
const CORPUS: &[&str] = &[
    "user",
    "prelude",
    "primitives",
    "a.b",
    "a_b",
    "a-b",
    "a__b",
    "a_.b",
    "a._b",
    "a_d",
    "ad",
    "a_h",
    "a_u000041",
    "core.numerics",
    "x.y_z-w",
    "_",
    "__",
    "_entry",
    "entry",
    "é",
    "a b",
    "a.é_b",
    "d",
    "h",
    "u",
];

/// Paths at the border of the platform exports' prefix.
const PLATFORM_CORPUS: &[&str] = &[
    "platform",
    "platformx",
    "platform.x",
    "platform_x",
    "platform-x",
    "platform.a_b",
    "platform.a.b",
    "platform.d",
    "platform é",
    "platforms.x",
    "my.platform.x",
];

fn assert_round_trips(paths: &[&str]) {
    for path in paths {
        let image = image(path);
        assert_eq!(
            decode(&image).as_deref(),
            Some(*path),
            "`{path}` minted `{image}`, which does not decode to it"
        );
    }
}

fn assert_pairwise_distinct(paths: &[&str]) {
    for (i, a) in paths.iter().enumerate() {
        for b in &paths[i + 1..] {
            assert_ne!(symbol(a), symbol(b), "`{a}` and `{b}` share a GOT symbol");
        }
    }
}

// spec: design/arch/safety-invariants.md §4 R4 — the mint is injective
#[test]
fn every_path_round_trips_through_its_symbol() {
    assert_round_trips(CORPUS);
    assert_pairwise_distinct(CORPUS);
}

// spec: design/arch/safety-invariants.md §4 R4 — `a.b` and `a_b` stay apart
#[test]
fn a_dot_and_an_underscore_take_different_symbols() {
    assert_ne!(symbol("a.b"), symbol("a_b"));
}

// The `primitives` literal is an `export_name` every linked binary resolves.
#[test]
fn an_alphanumeric_path_is_its_own_image() {
    for path in ["user", "prelude", "primitives", "platformx", "a1B2"] {
        assert_eq!(image(path), path);
    }
    assert_eq!(symbol("primitives"), "__cranelisp_got_primitives");
}

#[test]
fn the_entry_sentinel_is_outside_every_path_image() {
    assert_eq!(symbol(""), "__cranelisp_got__entry");
    assert_eq!(decode("_entry"), None, "no path's image is the sentinel");
    assert_ne!(symbol("_entry"), symbol(""));
    assert_ne!(symbol("entry"), symbol(""));
}

// The cache linker recognises a GOT atom by this prefix.
#[test]
fn every_symbol_carries_the_prefix_and_only_symbol_characters() {
    for path in CORPUS.iter().chain(PLATFORM_CORPUS).chain([""].iter()) {
        let symbol = symbol(path);
        assert!(symbol.starts_with(PREFIX), "{symbol}");
        assert!(
            symbol
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_'),
            "{symbol}"
        );
    }
}

// spec: spec/08-modules.md §8.9.3 — colliding encodings are kept apart
#[test]
fn two_modules_under_platform_take_different_symbols() {
    assert_ne!(symbol("platform.a_b"), symbol("platform.a.b"));
}

// spec: spec/08-modules.md §8.9.3 — colliding encodings are kept apart
#[test]
fn every_path_beside_the_platform_prefix_round_trips() {
    assert_round_trips(PLATFORM_CORPUS);
    assert_pairwise_distinct(PLATFORM_CORPUS);
}

// Every platform's export begins `__cranelisp_got_platform_`; no source
// module's symbol may, whatever the platform is named.
#[test]
fn no_source_module_symbol_begins_with_the_platform_export_prefix() {
    for path in CORPUS.iter().chain(PLATFORM_CORPUS) {
        let image = image(path);
        assert!(
            !image.starts_with("platform_"),
            "`{path}` minted `{image}`, inside the platform exports' names"
        );
    }
    // The two the residual named: a platform `dx` or `hx` against these.
    assert_ne!(symbol("platform.x"), "__cranelisp_got_platform_dx");
    assert_ne!(symbol("platform-x"), "__cranelisp_got_platform_hx");
    assert_eq!(image("platform.a_b"), "_u000070latform_da__b");
    assert_eq!(image("platform.a.b"), "_u000070latform_da_db");
}

#[test]
fn a_static_backed_table_answers_the_symbol_it_was_given() {
    let platform = static_backed("platform.x", "__cranelisp_got_platform_x");
    assert_eq!(
        platform.got_data_symbol().as_ref(),
        "__cranelisp_got_platform_x"
    );
    // The same path with no export is a source module, and takes another.
    assert_ne!(symbol("platform.x"), "__cranelisp_got_platform_x");

    // The answer is the export's, whatever the path.
    let elsewhere = static_backed("a.b", "__cranelisp_got_platform_x");
    assert_eq!(
        elsewhere.got_data_symbol().as_ref(),
        "__cranelisp_got_platform_x"
    );
}

#[test]
fn a_copy_of_a_static_backed_table_answers_the_same_symbol() {
    let platform = static_backed("platform.x", "__cranelisp_got_platform_x");
    assert_eq!(
        platform.clone().got_data_symbol(),
        platform.got_data_symbol()
    );
}

// The `primitives` table is built over its export; a heap table at that path
// would take the same symbol, so the literal has one spelling either way.
#[test]
fn the_primitives_export_literal_is_its_tables_answer() {
    let primitives = static_backed("primitives", "__cranelisp_got_primitives");
    assert_eq!(
        primitives.got_data_symbol().as_ref(),
        "__cranelisp_got_primitives"
    );
    assert_eq!(symbol("primitives"), "__cranelisp_got_primitives");
}
