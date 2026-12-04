//! The inline shortcut stands only for a primitive whose result is a bare
//! word (`design/backend/backend.md` §7.1). Its emission returns one `Int`,
//! `Float` or `Bool` word, so a shortcut for a primitive whose declaration
//! returns anything else would change that primitive's result
//! representation.
//!
//! The backend does not depend on `cranelisp-primitives` (BC §4a invariant
//! 3), so the census reads the declaration rows from that crate's source.
//! Blind spot: a row whose result is spelled through a helper that yields a
//! word (for example a local `fn int() -> Type`) reads as not a word, which
//! fails loudly rather than silently.

use std::path::Path;

use super::{INLINE_PRIMITIVES, is_known_builtin, try_emit_inline_primitive};

/// The row-opening keywords of `primitive_declarations!`.
const ROW_KINDS: [&str; 3] = ["user_extern {", "user_inline {", "harvest_only {"];

/// The result spellings that are one bare word.
const WORD_RESULTS: [&str; 3] = ["Type::Int", "Type::Float", "Type::Bool"];

/// What a primitive's declaration row says its result is.
#[derive(Debug, PartialEq, Eq)]
enum Declared {
    /// The result type its scheme spells.
    Scheme(String),
    /// A dispatch-only row with no scheme: the return its shim spells.
    Shim(String),
    /// No row names the primitive.
    Missing,
}

impl Declared {
    fn is_word(&self) -> bool {
        match self {
            Declared::Scheme(result) => WORD_RESULTS.contains(&result.as_str()),
            Declared::Shim(ret) => ret == "i64",
            Declared::Missing => false,
        }
    }
}

/// Each declaration row's text, split where a row opens.
fn rows(declarations: &str) -> Vec<String> {
    let mut rows: Vec<String> = Vec::new();
    for line in declarations.lines() {
        if ROW_KINDS.contains(&line.trim()) {
            rows.push(String::new());
        } else if let Some(row) = rows.last_mut() {
            row.push_str(line.trim());
            row.push('\n');
        }
    }
    rows
}

/// The row of `name`: the one whose `name:` field spells it.
fn row_of<'a>(rows: &'a [String], name: &str) -> Option<&'a str> {
    let field = format!("name: \"{name}\",");
    rows.iter()
        .find(|row| row.lines().next() == Some(field.as_str()))
        .map(String::as_str)
}

/// What the row of `name` declares its result to be.
fn declared_result(rows: &[String], name: &str) -> Declared {
    let Some(row) = row_of(rows, name) else {
        return Declared::Missing;
    };
    if let Some(ty) = row
        .split_once("\nty: ")
        .map(|(_, rest)| rest.split("\nparam_names:").next().unwrap_or(rest))
    {
        let result = ty
            .rsplit_once("Box::new(")
            .map_or(ty, |(_, result)| result)
            .trim_end()
            .trim_end_matches(',')
            .trim_end_matches(')')
            .to_string();
        let opened = result.matches('(').count();
        let closed = result.matches(')').count();
        // A nested result such as `option(Type::Int)` keeps its own closers.
        let result = format!("{result}{}", ")".repeat(opened.saturating_sub(closed)));
        return Declared::Scheme(result);
    }
    let ret = row
        .split_once(") -> ")
        .and_then(|(_, rest)| rest.split_whitespace().next())
        .unwrap_or_default();
    Declared::Shim(ret.to_string())
}

/// The shortcuts in `names` whose declared result is not a bare word.
fn non_word_shortcuts(names: &[&str], declarations: &str) -> Vec<String> {
    let rows = rows(declarations);
    names
        .iter()
        .filter_map(|name| {
            let declared = declared_result(&rows, name);
            (!declared.is_word()).then(|| format!("{name}: {declared:?}"))
        })
        .collect()
}

fn declarations() -> String {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../cranelisp-primitives/src/declarations.rs");
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
}

// spec: design/backend/backend.md §7.1 — every inline shortcut stands for a
// primitive declared to return `Int`, `Float` or `Bool`.
#[test]
fn every_inline_shortcut_returns_a_bare_word() {
    let declarations = declarations();
    let rows = rows(&declarations);
    assert_eq!(
        declared_result(&rows, "add-i64"),
        Declared::Scheme("Type::Int".into()),
        "the census reads a scheme's result"
    );
    assert_eq!(
        declared_result(&rows, "neq-i64"),
        Declared::Shim("i64".into()),
        "the census reads a dispatch-only row's shim"
    );
    assert_eq!(
        non_word_shortcuts(&INLINE_PRIMITIVES, &declarations),
        Vec::<String>::new()
    );
}

// spec: design/backend/backend.md §7.1 — detection proof: `div-i64` planted
// back in the shortcut set is found, by its `(Option Int)` result; a name no
// row declares is found too. The real set stays silent (the test above).
#[test]
fn the_census_detects_a_planted_division_shortcut() {
    let declarations = declarations();
    let mut planted = INLINE_PRIMITIVES.to_vec();
    planted.push("div-i64");
    assert_eq!(
        non_word_shortcuts(&planted, &declarations),
        ["div-i64: Scheme(\"option(Type::Int)\")"]
    );
    assert_eq!(
        non_word_shortcuts(&["no-such-primitive"], &declarations),
        ["no-such-primitive: Missing"]
    );
}

// spec: design/backend/backend.md §7.1 — the shortcut set and the inline
// dispatch agree: every listed name is lowered inline, and division and the
// robust Vec forms are not.
#[test]
fn the_shortcut_set_is_the_inline_dispatch() {
    use cranelift::prelude::*;
    let mut func = cranelift_codegen::ir::Function::new();
    let mut fctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut func, &mut fctx);
    let entry = builder.create_block();
    builder.switch_to_block(entry);
    let a = builder.ins().iconst(types::I64, 1);
    let lowers = |builder: &mut FunctionBuilder, name: &str| {
        try_emit_inline_primitive(builder, name, &[a, a], cranelisp_types::Span::SYNTHETIC)
            .is_some()
    };
    for name in INLINE_PRIMITIVES {
        assert!(lowers(&mut builder, name), "{name} is lowered inline");
        assert!(is_known_builtin(name));
    }
    for name in ["div-i64", "vec-get", "vec-set", "parse-int"] {
        assert!(!lowers(&mut builder, name), "{name} is not lowered inline");
        assert!(!is_known_builtin(name));
    }
}
