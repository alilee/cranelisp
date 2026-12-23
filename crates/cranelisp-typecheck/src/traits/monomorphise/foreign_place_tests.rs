//! Rows TL-a to TL-g of `design/typecheck/traits.md` §7.0.10: a refusal in
//! an instance whose template is not one of this cluster's bodies is placed
//! at the demand's site and names the definition that refused.

use cranelisp_types::{ModuleFullPath, Span};

use crate::checker::TestFixture;
use crate::program::dispatch_test_support::turn_in;
use crate::program::test_support::{seed_glob_import, tc_with_prims};

/// The library: `e1` and the family `ea` refuse at every instance, since
/// `(dd Nn)` leaves the option's element undecided.
const LIB: &str = "(deftype (Opt a) Nn (Sm [:a v]))\n\
     (deftrait D (dd [self] primitives/Int))\n\
     (impl D (Opt a) (defn dd [x] 7))\n\
     (defn e1 [x] (dd Nn))\n\
     (defn ea ([x] (dd Nn)) ([x y] 0))\n\
     (defn p1 [x] (dd Nn))\n\
     (defn p2 [x] (p1 x))\n\
     (deftrait Z (zz [self] 7))\n\
     (impl Z primitives/Int)\n\
     (defn g1 [x] (zz x))\n\
     (defn g2 [x] (g1 x))\n";

/// The refusal of `source` as one staged cluster of `test`, after `lib` and
/// an earlier turn `before` of `test`.
fn refusal(before: &str, source: &str) -> (String, Span, Option<String>) {
    let mut tc: TestFixture = tc_with_prims();
    turn_in(&mut tc, "lib", LIB).expect("the library");
    tc.set_current_module(ModuleFullPath::from("test"));
    seed_glob_import(&mut tc, &ModuleFullPath::from("lib"));
    if !before.is_empty() {
        turn_in(&mut tc, "test", before).expect("the earlier turn");
    }
    let module = ModuleFullPath::from("test");
    let entries = cranelisp_frontend::parse(source)
        .expect("parse")
        .iter()
        .flat_map(|sexp| cranelisp_frontend::build_form(sexp).expect("build"))
        .collect();
    let mut staging = cranelisp_types::SymbolTable::new_with_params(module.clone());
    let checked = crate::check_forms(
        entries,
        &mut crate::SymbolTableAccess::cluster(&tc.modules, &mut staging, module),
        &tc.modules,
        &tc.module_aliases,
        &tc.prelude_fallback,
    );
    match checked {
        Err(crate::CheckError::TypeError { message, location }) => (
            message,
            location.span,
            location.fq().map(ToString::to_string),
        ),
        other => panic!("expected a type refusal: {other:?}"),
    }
}

/// The span of the first `needle` in `source`.
fn at(source: &str, needle: &str) -> Span {
    let start = source.find(needle).expect("needle") as u32;
    Span::new(start, start + needle.len() as u32)
}

fn phrase(name: &str) -> String {
    format!("(while instantiating `{name}` for this use)")
}

// spec: design/typecheck/traits.md §7.0.10 (TL1), row TL-a — an imported
// definition's refusal is at the importing call and names it once.
#[test]
fn tl_a_an_imported_definition_is_refused_at_the_call() {
    let source = ";; padding padding padding padding padding\n(defn main [] (e1 3))\n";
    let (message, span, fq) = refusal("", source);
    assert_eq!(span, at(source, "(e1 3)"), "{message}");
    // The ambiguity names its instance already, so it takes no phrase.
    assert!(message.contains("ambiguous"), "{message}");
    assert!(!message.contains("while instantiating"), "{message}");
    assert_eq!(message.matches("lib/e1").count(), 1, "{message}");
    assert_eq!(fq.as_deref(), Some("lib/e1"));
}

// spec: design/typecheck/traits.md §7.0.10 (TL1), row TL-b — a clause is
// named by its family.
#[test]
fn tl_b_an_imported_clause_is_named_by_its_family() {
    let source = ";; padding padding padding padding padding\n(defn main [] (ea 3))\n";
    let (message, span, fq) = refusal("", source);
    assert_eq!(span, at(source, "(ea 3)"), "{message}");
    assert_eq!(fq.as_deref(), Some("lib/ea"), "{message}");
}

// spec: design/typecheck/traits.md §7.0.10 (TL1), row TL-c — a template of
// this cluster keeps its refusal in its own body, with no phrase.
#[test]
fn tl_c_a_template_of_this_cluster_is_not_moved() {
    let source = "(deftype (Op a) Mm (Sn [:a v]))\n\
         (deftrait E (ee [self] primitives/Int))\n\
         (impl E (Op a) (defn ee [x] 7))\n\
         (defn f1 [x] (ee Mm))\n(defn main [] (f1 3))\n";
    let (message, span, _) = refusal("", source);
    assert!(
        at(source, "(defn f1 [x] (ee Mm))").start <= span.start,
        "{message}"
    );
    assert!(
        span.end <= at(source, "(defn f1 [x] (ee Mm))").end,
        "{message}"
    );
    assert!(!message.contains("while instantiating"), "{message}");
}

// spec: design/typecheck/traits.md §7.0.10 (TL1), row TL-d — through a
// chain of foreign templates the refusal rests at this cluster's call and
// names the innermost definition.
#[test]
fn tl_d_a_foreign_chain_rests_at_the_call() {
    let source = ";; padding padding padding padding padding\n(defn main [] (p2 3))\n";
    let (message, span, fq) = refusal("", source);
    assert_eq!(span, at(source, "(p2 3)"), "{message}");
    assert_eq!(fq.as_deref(), Some("lib/p1"), "{message}");
    assert!(!message.contains("lib/p2"), "{message}");
}

// spec: design/typecheck/traits.md §7.0.10 (TL1), row TL-e — a cluster's own
// template calling a foreign one: the place is the call in its body.
#[test]
fn tl_e_an_own_template_calling_a_foreign_one() {
    let source = "(defn mine [x] (p1 x))\n(defn main [] (mine 3))\n";
    let (message, span, fq) = refusal("", source);
    assert_eq!(span, at(source, "(p1 x)"), "{message}");
    assert_eq!(fq.as_deref(), Some("lib/p1"), "{message}");
}

// spec: design/typecheck/traits.md §7.0.10 (TL1), row TL-f — a template
// from an earlier turn is not this cluster's.
#[test]
fn tl_f_a_template_from_an_earlier_turn_is_foreign() {
    let before = "(deftype (Op a) Mm (Sn [:a v]))\n\
         (deftrait E (ee [self] primitives/Int))\n\
         (impl E (Op a) (defn ee [x] 7))\n\
         (defn f1 [x] (ee Mm))\n";
    let source = ";; padding padding padding padding padding padding padding padding\n\
         (defn main [] (f1 3))\n";
    let (message, span, fq) = refusal(before, source);
    assert_eq!(span, at(source, "(f1 3)"), "{message}");
    assert_eq!(fq.as_deref(), Some("test/f1"), "{message}");
}

// spec: design/typecheck/traits.md §7.0.10 (TL1), row TL-g — a refusal that
// names no definition gains the phrase and the identity once, at the first
// level that moves it; an outer level moves the place alone. The fixed
// internal texts take the place and not the phrase.
// (No source in this tier raises an unnamed refusal inside a foreign
// recheck: a determined mismatch is refused at the call, before the mint.)
#[test]
fn tl_g_the_phrase_is_added_once() {
    use cranelisp_types::{CranelispError, ErrorLocation, FQSymbol, Symbol};

    use super::{ForeignPlace, MINT_INSIDE_ITSELF};

    let level = |start: u32, name: &str| ForeignPlace {
        site: Span::new(start, start + 6),
        template: FQSymbol {
            module: ModuleFullPath::from("lib"),
            symbol: Symbol::from(name),
        },
        named: format!("`lib/{name}`"),
    };
    let refusal = |message: &str| CranelispError::TypeError {
        message: message.to_string(),
        location: ErrorLocation::from_span(Span::new(900, 910)),
    };
    let moved = level(50, "p2").place(level(20, "p1").place(refusal("type mismatch")));
    assert_eq!(moved.span(), Span::new(50, 56));
    assert_eq!(
        moved.message(),
        format!("type mismatch {}", phrase("lib/p1"))
    );
    assert_eq!(
        moved.location().fq().map(ToString::to_string).as_deref(),
        Some("lib/p1")
    );

    let internal = level(20, "p1").place(refusal(MINT_INSIDE_ITSELF));
    assert_eq!(
        (internal.span(), internal.message()),
        (Span::new(20, 26), MINT_INSIDE_ITSELF)
    );
}
