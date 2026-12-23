//! Step 11's rows (TL2, text only): a binder that begins `__` is named
//! (typecheck §12), a parameter's late refusal keeps the conformance prefix
//! (traits §3.11), and an inherited default from another text is placed at
//! the `impl` (traits §4.2).

use cranelisp_types::{ModuleFullPath, Span};

use crate::checker::TestFixture;
use crate::program::dispatch_test_support::{refusal, turn_in};
use crate::program::test_support::{seed_glob_import, tc_with_prims};

/// The span of the first `needle` in `source`.
fn at(source: &str, needle: &str) -> Span {
    let start = source.find(needle).expect("needle") as u32;
    Span::new(start, start + needle.len() as u32)
}

// spec: design/typecheck/typecheck.md §12, "A binder that begins `__` is
// named" — the pair, and a clause of a family.
#[test]
fn tp1_a_binder_that_begins_with_underscores_is_named() {
    for name in ["k", "__k"] {
        for main in [
            format!("(defn main [] ((fn [{name}] (cst {name})) []))"),
            format!("(defn main ([] ((fn [{name}] (cst {name})) [])) ([y] y))"),
        ] {
            let source = format!("(defn cst [x] 3)\n{main}\n");
            let (message, span) = refusal(&source);
            let named = format!("ambiguous type: the parameter `{name}` in ");
            assert!(message.starts_with(&named), "{message}");
            assert!(message.contains("remains unpinned"), "{message}");
            let use_ = source.rfind(name).expect("the use") as u32;
            assert_eq!(span, Span::new(use_, use_ + name.len() as u32), "{message}");
        }
    }
}

// spec: design/typecheck/traits.md §3.11, "A written parameter's bound that
// the signature does not guarantee" — the refusal at settlement has the
// prefix the refusal at the form has: one program, one text.
#[test]
fn tp2_a_late_parameter_refusal_keeps_the_prefix() {
    let setup = "(deftype (Box a) (Bx [:a v]))\n\
         (deftrait V (vv [self] primitives/Int))\n\
         (impl V primitives/Int (defn vv [x] 1))\n\
         (deftrait E (ee [self] primitives/Int))\n\
         (deftrait W (ww [self] primitives/Int))\n";
    let bound = "(impl E (Box a) (defn ee [x] (match x [(Bx v) (vv v)])))\n";
    let subject = "(impl W (Box primitives/Bool) (defn ww [:E x] 5))\n";
    let mut texts = Vec::new();
    for late in [false, true] {
        let source = if late {
            format!("{setup}{subject}{bound}")
        } else {
            format!("{setup}{bound}{subject}")
        };
        let (message, span) = refusal(&source);
        assert!(
            message.starts_with("impl of trait `W` for `test/Box`: method `ww` does not conform: "),
            "late={late}: {message}"
        );
        assert_eq!(
            span,
            at(&source, "(defn ww [:E x] 5)"),
            "late={late}: {message}"
        );
        texts.push(message);
    }
    assert_eq!(texts[0], texts[1]);
}

/// The trait `Z`, whose default calls `Y`'s method, which only `Int` has.
const TRAITS: &str = "(deftrait Y (yy [self] primitives/Int))\n\
     (impl Y primitives/Int (defn yy [x] 5))\n\
     (deftrait Z (zz [self] (yy self)))\n";

/// The refusal of `source` as one staged cluster of `test`, after `lib`
/// holds `library` and an earlier turn of `test` holds `before`.
fn staged_refusal(library: &str, before: &str, source: &str) -> (String, Span) {
    let mut tc: TestFixture = tc_with_prims();
    if !library.is_empty() {
        turn_in(&mut tc, "lib", library).expect("the library");
        tc.set_current_module(ModuleFullPath::from("test"));
        seed_glob_import(&mut tc, &ModuleFullPath::from("lib"));
    }
    if !before.is_empty() {
        turn_in(&mut tc, "test", before).expect("the earlier turn");
    }
    match crate::program::dispatch_test_support::staged_turn_in(&tc, "test", source) {
        Err((message, span)) => (message, span),
        Ok(_) => panic!("accepted:\n{source}"),
    }
}

// spec: design/typecheck/traits.md §4.2, "A default from another text is
// placed at the `impl`" — DC1 (an imported trait; a trait from an earlier
// turn, with a staging table) and DC2 (the cluster's own trait: at its
// default).
#[test]
fn tp3_an_inherited_default_from_another_text_is_at_the_impl() {
    let padding = format!("(defn padpad [] \"{}\")\n", "x".repeat(180));
    let implementation = "(impl Z primitives/String)";
    let text = "impl of trait `Z` for `primitives/String`: method `zz` does not conform: ";
    // DC1, imported.
    let source = format!("{padding}{implementation}\n");
    let (message, span) = staged_refusal(TRAITS, "", &source);
    assert!(message.starts_with(text), "{message}");
    assert_eq!(span, at(&source, implementation), "imported: {message}");
    // DC1, an earlier turn.
    let (message, span) = staged_refusal("", TRAITS, &source);
    assert!(message.starts_with(text), "{message}");
    assert_eq!(span, at(&source, implementation), "earlier turn: {message}");
    // DC2, this cluster's trait: at the default as written.
    let source = format!("{TRAITS}{implementation}\n");
    let (message, span) = staged_refusal("", "", &source);
    assert!(message.starts_with(text), "{message}");
    assert_eq!(span, at(&source, "(yy self)"), "own trait: {message}");
}

// spec: design/typecheck/traits.md §4.2 — DC3: a warning in an inherited
// copy from an imported trait is placed at the `impl` form. No pass raises a
// warning inside a body today, so the warning is planted at a copy span of
// the checked implementation and passed through the exit's relocation.
#[test]
fn tp4_a_warning_in_an_imported_default_is_at_the_impl() {
    let mut tc: TestFixture = tc_with_prims();
    turn_in(&mut tc, "lib", TRAITS).expect("the library");
    tc.set_current_module(ModuleFullPath::from("test"));
    seed_glob_import(&mut tc, &ModuleFullPath::from("lib"));
    let source = format!(
        "(defn padpad [] \"{}\")\n(impl Z primitives/Int)\n",
        "x".repeat(180)
    );
    turn_in(&mut tc, "test", &source).expect("the implementation");
    let implementation = at(&source, "(impl Z primitives/Int)");
    let copies: Vec<Span> = tc.state.default_copy_spans.keys().copied().collect();
    assert!(!copies.is_empty(), "the default was copied");
    let mut warnings: Vec<cranelisp_types::Warning> = copies
        .iter()
        .map(|span| cranelisp_types::Warning {
            kind: cranelisp_types::WarningKind::Other,
            message: String::from("w"),
            span: *span,
        })
        .collect();
    crate::traits::relocate_warnings(&tc.state, &mut warnings);
    assert!(
        warnings
            .iter()
            .all(|warning| warning.span == implementation),
        "{warnings:?}"
    );
}
