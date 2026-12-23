//! Per-submodule test module for `registry.rs` — the write-side: a parsed
//! `TraitDecl` becomes symbol-table state (`ActiveConstraints` + per-method
//! `Def`s). Relocated verbatim from the pooled `traits/tests.rs` (S102 FIXME
//! 0497 de-pool), now a sibling of the code it exercises so attribution is
//! structural, per METHOD §2.2 / Principle 23.

use cranelisp_types::ReferenceScope;
use cranelisp_types::{Binding, Decl, FQSymbol, Symbol, TraitName, TypeName};

use super::*;
use crate::checker::TestFixture;
use crate::traits::test_helpers::*;
use cranelisp_types::TraitHead;

fn parsed_trait(source: &str) -> TraitDecl {
    let sexps = cranelisp_frontend::parse(source).expect("trait source parses");
    match cranelisp_frontend::build_form(&sexps[0])
        .expect("trait source builds")
        .remove(0)
    {
        cranelisp_types::ParsedEntry::TraitDecl { decl } => decl,
        other => panic!("expected trait declaration, got {other:?}"),
    }
}

// spec: 07-traits §7.1 — a resolvable bare type tail classifies as required.
#[test]
fn classifier_records_required_type_tail() {
    let mut tc = tf_prims();
    crate::program::test_support::seed_glob_import(
        &mut tc,
        &cranelisp_types::ModuleFullPath::from("primitives"),
    );
    tc.register_trait_decl_self(&parsed_trait("(deftrait T (m [x] Int))"))
        .unwrap();
    let decl = tc.lookup_trait_decl(&TraitName::from("T")).unwrap();
    assert!(matches!(
        decl.methods[0].kind,
        TraitMethodKind::Required { .. }
    ));
}

// spec: 07-traits §7.1, §7.1.5; spec/08-modules.md §8.9.1 (defect 1097) — a
// tail is a return type iff it resolves as a type: an unimported bare `Int`
// does not, so it is a default body, never a scalar by its spelling.
#[test]
fn classifier_unimported_bare_scalar_tail_is_a_default_body() {
    let mut tc = tf_prims();
    tc.register_trait_decl_self(&parsed_trait("(deftrait T (m [x] Int))"))
        .unwrap();
    let decl = tc.lookup_trait_decl(&TraitName::from("T")).unwrap();
    assert!(
        matches!(decl.methods[0].kind, TraitMethodKind::Default { .. }),
        "{:?}",
        decl.methods[0].kind
    );
}

// spec: 07-traits §7.1, §7.1.5 — an ordinary expression tail is a default.
#[test]
fn classifier_records_unannotated_default_body() {
    let mut tc = tf_prims();
    tc.register_trait_decl_self(&parsed_trait("(deftrait T (m [x] x))"))
        .unwrap();
    let decl = tc.lookup_trait_decl(&TraitName::from("T")).unwrap();
    assert!(matches!(
        decl.methods[0].kind,
        TraitMethodKind::Default {
            result_constraint: None,
            ..
        }
    ));
}

// spec: 07-traits §7.1 — an annotated tail bypasses type-tail classification.
#[test]
fn classifier_records_annotated_default_constraint() {
    let mut tc = tf_prims();
    crate::program::test_support::seed_glob_import(
        &mut tc,
        &cranelisp_types::ModuleFullPath::from("primitives"),
    );
    tc.register_trait_decl_self(&parsed_trait("(deftrait T (m [x] :Int 1))"))
        .unwrap();
    let decl = tc.lookup_trait_decl(&TraitName::from("T")).unwrap();
    assert!(matches!(
        decl.methods[0].kind,
        TraitMethodKind::Default {
            result_constraint: Some(_),
            ..
        }
    ));
}

// spec: 07-traits §7.1.1 — a default's bare parameter supplies dispatch.
#[test]
fn default_occurrence_accepts_bare_parameter() {
    let mut tc = tf_prims();
    tc.register_trait_decl_self(&parse_trait_decl("(deftrait T (m [x] x))"))
        .unwrap();
}

// spec: 07-traits §7.1.1 — an annotated default may dispatch by `self` result.
#[test]
fn default_occurrence_accepts_self_result_constraint() {
    let mut tc = tf_prims();
    crate::program::test_support::seed_glob_import(
        &mut tc,
        &cranelisp_types::ModuleFullPath::from("primitives"),
    );
    tc.register_trait_decl_self(&parse_trait_decl("(deftrait T (m [:Int x] :self x))"))
        .unwrap();
}

// spec: 07-traits §7.1.1 — body references do not create dispatch positions.
#[test]
fn default_body_self_reference_does_not_satisfy_occurrence() {
    let mut tc = tf_prims();
    let err = tc
        .register_trait_decl_self(&parse_trait_decl("(deftrait T (m [:Int x] :Bool self))"))
        .unwrap_err();
    assert!(
        err.message()
            .contains("no occurrence of the implementing type"),
        "{err:?}"
    );
    assert!(tc.lookup_trait_decl(&TraitName::from("T")).is_none());
}

// spec: 07-traits §7.1 — an unknown type-looking tail takes the body branch;
// the non-raising recognizer emits no type-expression diagnostic.
#[test]
fn unknown_type_looking_tail_classifies_as_default_body() {
    let mut tc = tf_prims();
    tc.register_trait_decl_self(&parse_trait_decl("(deftrait T (m [x] MissingType))"))
        .unwrap();
    let decl = tc.lookup_trait_decl(&TraitName::from("T")).unwrap();
    assert!(matches!(
        decl.methods[0].kind,
        TraitMethodKind::Default { .. }
    ));
}

// spec: 07-traits §7.1 — the canonical resolver rejects malformed applied
// scalar types, so the non-raising classifier takes the expression branch.
#[test]
fn malformed_applied_type_tail_classifies_as_default_body() {
    let mut tc = tf_prims();
    tc.register_trait_decl_self(&parse_trait_decl("(deftrait T (m [x] (Int Bool)))"))
        .unwrap();
    let decl = tc.lookup_trait_decl(&TraitName::from("T")).unwrap();
    assert!(matches!(
        decl.methods[0].kind,
        TraitMethodKind::Default { .. }
    ));
}

// spec: 07-traits §7.1 — probing is transactional and never advances the
// session's shared fresh-variable allocator.
#[test]
fn type_tail_probe_does_not_mint_shared_ids() {
    use std::sync::atomic::Ordering;

    let tc = tf_prims();
    let decl = parse_trait_decl("(deftrait T (m [:(Fn [a] a) x] (Fn [a] a)))");
    let tail = cranelisp_frontend::parse_type_expr("(Fn [a] a)").unwrap();
    let before = tc.next_id.load(Ordering::Relaxed);
    assert!(tc.env().probe_trait_sig_type_expr(
        &decl.methods[0].params,
        &tail,
        &tc.state.current_module,
        &decl.head,
        decl.methods[0].span,
    ));
    assert_eq!(tc.next_id.load(Ordering::Relaxed), before);
}

// spec: 07-traits §7.1 — classification depends on whether the one trailing
// element resolves as a type; an unrelated bad parameter is diagnosed later
// and must not reclassify a valid HKT return tail as a default body.
#[test]
fn hkt_type_tail_probe_ignores_unrelated_parameter_resolution_error() {
    let tc = tf_prims();
    let decl = parsed_trait("(deftrait (Functor f) (fmap [:(Fn [a] b) func :(Bogus a) x] (f b)))");
    let tail = cranelisp_frontend::parse_type_expr("(f b)").unwrap();
    assert!(tc.env().probe_trait_sig_type_expr(
        &decl.methods[0].params,
        &tail,
        &tc.state.current_module,
        &decl.head,
        decl.methods[0].span,
    ));
}

// spec: 07-traits §7.1 — the same independent-tail rule applies to a
// conventional trait; a bad annotated parameter cannot reclassify `self`.
#[test]
fn conventional_type_tail_probe_ignores_unrelated_parameter_resolution_error() {
    let tc = tf_prims();
    let decl = parsed_trait("(deftrait T (m [:(Bogus a) x y] self))");
    let tail = cranelisp_frontend::parse_type_expr("self").unwrap();
    assert!(tc.env().probe_trait_sig_type_expr(
        &decl.methods[0].params,
        &tail,
        &tc.state.current_module,
        &decl.head,
        decl.methods[0].span,
    ));
}

// spec: 07-traits §7.1 — no traits registered at startup
#[test]
fn test_no_traits_at_startup() {
    let tc = tf();
    // No traits should be discoverable via lookup
    assert!(
        tc.lookup_trait_decl(&TraitName::from("TestTrait"))
            .is_none()
    );
}

// spec: 07-traits §7.3 — no impls registered at startup
#[test]
fn test_no_impls_at_startup() {
    let tc = tf();
    // No impls should be discoverable via has_impl
    assert!(!tc.has_impl(&TraitName::from("Num"), &TypeName::from("Int")));
}

fn bound(name: &str) -> cranelisp_types::TraitBound {
    cranelisp_types::TraitBound {
        trait_name: test_fqtn_trait(name),
        binding: None,
    }
}

// spec: 03-types §3.6.1 — constraint detection: add and get trait constraints
#[test]
fn test_active_constraints_add_and_get() {
    let mut ac = ActiveConstraints::default();
    ac.add(0, bound("Num"), Span::SYNTHETIC);
    assert_eq!(ac.get(0).map(|v| v.len()), Some(1));
    assert!(ac.get(1).is_none());
}

// spec: 03-types §3.6.2 — constraint propagation: duplicate adds are
// idempotent; traits §1.5: re-adding a present bound keeps its first span.
#[test]
fn test_active_constraints_add_is_idempotent() {
    let at = |start| Span {
        start,
        end: start + 1,
    };
    let mut ac = ActiveConstraints::default();
    ac.add(0, bound("Num"), at(1));
    ac.add(0, bound("Num"), at(2));
    ac.add(0, bound("Eq"), at(3));
    ac.add(0, bound("Eq"), at(4));
    let traits = ac.get(0).unwrap();
    assert_eq!(traits.len(), 2, "duplicate adds should be ignored");
    assert_eq!(traits[0].trait_name.name.as_ref(), "Num");
    assert_eq!(traits[1].trait_name.name.as_ref(), "Eq");
    let mut spans: Vec<_> = ac
        .all_with_spans()
        .map(|(_, bound, span)| (bound.trait_name.name.to_string(), span.start))
        .collect();
    spans.sort();
    assert_eq!(spans, vec![("Eq".to_string(), 3), ("Num".to_string(), 1)]);
}

// spec: 03-types §3.6.2 — constraint state can be cleared
#[test]
fn test_active_constraints_clear() {
    let mut ac = ActiveConstraints::default();
    ac.add(0, bound("Num"), Span::SYNTHETIC);
    ac.clear();
    assert!(ac.constraints.is_empty());
}

// spec: 07-traits §7.1 — deftrait registers trait and methods in symbol table
#[test]
fn test_register_trait_decl() {
    let mut tc = tf_prims();
    let decl = make_test_trait_decl();
    tc.register_trait_decl_self(&decl).unwrap();

    // Trait should be discoverable via SymbolTable lookup
    assert!(
        tc.lookup_trait_decl(&TraitName::from("TestTrait"))
            .is_some()
    );
    // Method should be reverse-mapped via trait_origin on ModuleEntry::Def
    assert_eq!(
        tc.method_to_trait(&Symbol::from("test-op")),
        Some(TraitName::from("TestTrait"))
    );
    // Trait should be in symbol table
    assert!(matches!(
        tc.symbol_table().get("TestTrait"),
        Some(Binding {
            declaration: Decl::Trait(_),
            ..
        })
    ));
}

// spec: 07-traits §7.1 — a genuinely-DIFFERENT redeclaration of the same
// trait name is an error. The conflicting decl shares the name `TestTrait`
// but declares a different method (`other-op` instead of `test-op`), so it
// is NOT the idempotent retry re-submission accommodated below — it must be
// rejected.
#[test]
fn test_register_conflicting_duplicate_trait_fails() {
    let mut tc = tf_prims();
    let decl = make_test_trait_decl();
    tc.register_trait_decl_self(&decl).unwrap();

    // Same name, DIFFERENT method set — a real conflict.
    let mut conflicting = make_test_trait_decl();
    conflicting.methods[0].name = Symbol::from("other-op");
    let err = tc.register_trait_decl_self(&conflicting).unwrap_err();
    assert!(err.message().contains("already defined"));
}

// spec: spec/08-modules.md §8.2 — S86 D3. Re-registering the IDENTICAL trait
// declaration is idempotent (a no-op), NOT an "already defined" error. The
// cluster orchestration retries a module's typecheck from the top with no
// saved resume index when a declared `(mod child)` submodule must load, so a
// trait-defining module's `(deftrait …)` is re-submitted unchanged on the
// retry pass; the registration must absorb the re-submission the same way
// `register_type_def` upserts. Before the D3 fix this errored
// `trait TestTrait already defined`.
#[test]
fn test_register_identical_trait_twice_is_idempotent() {
    let mut tc = tf_prims();
    let decl = make_test_trait_decl();
    tc.register_trait_decl_self(&decl).unwrap();
    // Identical re-submission (the retry-from-top shape) must succeed.
    tc.register_trait_decl_self(&decl)
        .expect("identical re-registration must be idempotent (S86 D3)");
    // The trait is still registered exactly once and resolvable.
    assert!(
        tc.lookup_trait_decl(&TraitName::from("TestTrait"))
            .is_some()
    );
}

// =================== §7.1.1 occurrence rule (S115 W4, FIXME 0709) ============
//
// The registration seam's accept/reject triple. The reject is DECLARATION-TIME
// (Principle 18 — enforced where the malformed form is representable), so the
// downstream `undefined function: zed` codegen leak is closed with no use-site
// work: an unregistered trait has no method to call.

/// A conventional (bare-head) trait `T` with one method `m` of the given
/// parameter list and return type — the occurrence-rule fixture.
fn occurrence_decl(
    trait_name: &str,
    method: &str,
    params: Vec<(Symbol, cranelisp_types::TypeExpr)>,
    ret_type: cranelisp_types::TypeExpr,
) -> cranelisp_types::TraitDecl {
    cranelisp_types::TraitDecl {
        name: TraitName::from(trait_name),
        docstring: None,
        head: TraitHead::Plain,
        methods: vec![cranelisp_types::UnresolvedTraitMethodSig {
            name: Symbol::from(method),
            docstring: None,
            params,
            tail: type_expr_sexp(ret_type),
            span: cranelisp_types::Span::SYNTHETIC,
            hkt_param_index: None,
        }],
        visibility: cranelisp_types::Visibility::Public,
        span: cranelisp_types::Span::SYNTHETIC,
    }
}

fn named_ty(n: &str) -> cranelisp_types::TypeExpr {
    cranelisp_types::TypeExpr::Named(cranelisp_types::TypeRef::new(
        None,
        TypeName::from(n),
        ReferenceScope::Enclosing,
    ))
}

/// Lower a predicate-only required-method fixture to the classified carrier.
/// These tests deliberately use type heads absent from the fixture world, so
/// they cannot go through declaration registration without testing resolution
/// instead of the occurrence predicate.
fn required_method(decl: &TraitDecl) -> TraitMethodSig {
    let method = &decl.methods[0];
    TraitMethodSig {
        name: method.name.clone(),
        docstring: method.docstring.clone(),
        params: method.params.clone(),
        kind: TraitMethodKind::Required {
            ret_type: cranelisp_frontend::parse_type_expr(&method.tail.format_flat())
                .expect("required-method fixture tail is a type expression"),
        },
        span: method.span,
        hkt_param_index: method.hkt_param_index,
    }
}

// spec: spec/07-traits.md §7.1.1 — a NULLARY method mentioning the implementing
// type nowhere (`(zed [] Int)`) has nothing to dispatch on and MUST be rejected
// at declaration, with the spec-pinned reason substring.
#[test]
fn occurrence_rule_rejects_nullary_method_with_no_self_occurrence() {
    let mut tc = tf_prims();
    let decl = occurrence_decl("Zeroable", "zed", vec![], named_ty("Int"));
    let err = tc
        .register_trait_decl_self(&decl)
        .expect_err("a nullary no-occurrence method MUST be rejected at declaration");
    assert!(
        err.message()
            .contains("no occurrence of the implementing type"),
        "the diagnostic MUST carry the §7.1.1 reason (never the §7.2.3 \
         'not a type constructor' HK wording); got: {}",
        err.message()
    );
    // The reject fires BEFORE the write — nothing is registered, so the
    // downstream `(zed)` call can never reach codegen (the F-D2 leak's closure).
    assert!(
        tc.lookup_trait_decl(&TraitName::from("Zeroable")).is_none(),
        "a rejected declaration MUST NOT leave a partially-written trait entry"
    );
    assert!(
        tc.symbol_table().get("zed").is_none(),
        "a rejected declaration MUST NOT register its method binding"
    );
}

// spec: spec/07-traits.md §7.1.1 — GREEN boundary (a): `self` in RETURN position
// satisfies the occurrence rule, so the return-type-dispatched form
// `(zed [] self)` stays accepted; its resolution is at USE (§3.3.3 ascription /
// §3.11 ambiguity), never at declaration.
#[test]
fn occurrence_rule_accepts_nullary_self_return_method() {
    let mut tc = tf_prims();
    let decl = occurrence_decl("Zero", "z", vec![], cranelisp_types::TypeExpr::SelfType);
    tc.register_trait_decl_self(&decl)
        .expect("`(z [] self)` satisfies the occurrence rule via its return type");
    assert!(tc.lookup_trait_decl(&TraitName::from("Zero")).is_some());
}

// spec: spec/07-traits.md §7.1.1 — GREEN boundary (b): a BARE parameter is the
// implementing type, so `(size [x] Int)` satisfies the rule even with a concrete
// return. The reject must fire on the CONJUNCTION (no param occurrence ∧ no self
// return), never on "concrete return" alone.
#[test]
fn occurrence_rule_accepts_bare_param_method_with_concrete_return() {
    let mut tc = tf_prims();
    let decl = occurrence_decl(
        "Sizeable",
        "size",
        vec![(Symbol::from("x"), cranelisp_types::TypeExpr::SelfType)],
        named_ty("Int"),
    );
    tc.register_trait_decl_self(&decl)
        .expect("a bare param carries the occurrence — concrete return is fine");
    assert!(tc.lookup_trait_decl(&TraitName::from("Sizeable")).is_some());
}

// spec: spec/07-traits.md §7.1.1 "The occurrence rule is broad, not a nullary
// corner" [S115] — THE RULED SCOPE fence (was the W4 shipped-scope fence for
// FIXME 0770; re-decided by the user's 2026-07-21 ruling, widened at S115 W8).
// The rule is scoped by OCCURRENCE, not by parameter count: `(convert [:String s]
// Int)` mentions the implementing type nowhere — no bare param, no `:self`
// annotation, no `self` return — and is REJECTED on exactly the same ground as
// the nullary `(zed [] Int)`, with the same spec-pinned reason substring. A
// non-empty parameter list does not rescue it: with no explicit-qualification
// call syntax in the language, nothing could ever dispatch it, and accepting it
// only defers the fault to a misleading call-site `no impl of trait …` (0805).
// This cell is the deliberate record of the scope; a future narrowing must
// re-decide it, not silently pass.
#[test]
fn occurrence_rule_rejects_annotated_param_method_with_no_self_occurrence() {
    let mut tc = tf_prims();
    let decl = occurrence_decl(
        "Convertible",
        "convert",
        vec![(Symbol::from("s"), named_ty("String"))],
        named_ty("Int"),
    );
    let err = tc.register_trait_decl_self(&decl).expect_err(
        "the occurrence rule is scoped by OCCURRENCE, not parameter count — an \
         all-annotated non-`self` signature MUST be rejected at any arity (§7.1.1)",
    );
    assert!(
        err.message()
            .contains("no occurrence of the implementing type"),
        "the reject MUST carry the §7.1.1 reason substring at every arity, not \
         only the nullary one; got: {}",
        err.message()
    );
    // Reject-before-write, exactly as in the nullary column: no trait entry and
    // no method binding, so the accepted-impl-then-misleading-call-site leak
    // (0805) is closed at the declaration.
    assert!(
        tc.lookup_trait_decl(&TraitName::from("Convertible"))
            .is_none(),
        "a rejected declaration MUST NOT leave a partially-written trait entry"
    );
    assert!(
        tc.symbol_table().get("convert").is_none(),
        "a rejected declaration MUST NOT register its method binding"
    );
}

// spec: spec/07-traits.md §7.1.1 [S115] — the arity column generalises: a
// TWO-parameter all-annotated signature (`(cvt2 [:String s :Int n] Bool)`, the
// second live-probe shape in FIXME 0805) is rejected identically. Arity is not
// the discriminator; occurrence is.
#[test]
fn occurrence_rule_rejects_multi_annotated_param_method_at_higher_arity() {
    let mut tc = tf_prims();
    let decl = occurrence_decl(
        "Conv2",
        "cvt2",
        vec![
            (Symbol::from("s"), named_ty("String")),
            (Symbol::from("n"), named_ty("Int")),
        ],
        named_ty("Bool"),
    );
    let err = tc
        .register_trait_decl_self(&decl)
        .expect_err("no occurrence at arity 2 MUST be rejected too");
    assert!(
        err.message()
            .contains("no occurrence of the implementing type"),
        "got: {}",
        err.message()
    );
}

// spec: spec/07-traits.md §7.1.1 [S115] "Method-level type variables are
// unaffected" — the widened rule bites ONLY on the ABSENCE of the implementing
// type; it places no restriction on other type variables. A signature mixing a
// method-level type variable with a bare (implementing-type) parameter stays
// ACCEPTED. This is the over-reach guard on the widening: the ruling must not
// take the §7.1.4 method-level-type-variable forms with it.
#[test]
fn occurrence_rule_accepts_method_type_vars_when_self_also_occurs() {
    let mut tc = tf_prims();
    let decl = occurrence_decl(
        "Mappable",
        "map-val",
        vec![
            (
                Symbol::from("f"),
                cranelisp_types::TypeExpr::FnType(
                    vec![cranelisp_types::TypeExpr::TypeVar(Symbol::from("a"))],
                    Box::new(cranelisp_types::TypeExpr::TypeVar(Symbol::from("b"))),
                ),
            ),
            (Symbol::from("x"), cranelisp_types::TypeExpr::SelfType),
        ],
        cranelisp_types::TypeExpr::SelfType,
    );
    tc.register_trait_decl_self(&decl).expect(
        "method-level type variables are legal wherever the implementing type \
         also occurs (§7.1.1 [S115])",
    );
    assert!(tc.lookup_trait_decl(&TraitName::from("Mappable")).is_some());
}

// spec: spec/07-traits.md §7.1.1 — the occurrence may be NESTED: `(Option self)`
// in return position mentions the implementing type ("It may appear in return
// types and in applied type positions"), so the predicate must search the type
// expression tree, not just its head.
#[test]
fn occurrence_rule_accepts_self_nested_in_applied_or_fn_type() {
    // Asserted at the PREDICATE (the applied/`Fn` head types are not in the
    // prims fixture world, so a full registration would fail on type resolution
    // for an unrelated reason and could not discriminate).
    let applied = occurrence_decl(
        "Maybeish",
        "mk",
        vec![],
        cranelisp_types::TypeExpr::Applied(
            cranelisp_types::TypeRef::new(
                None,
                TypeName::from("Option"),
                ReferenceScope::Enclosing,
            ),
            vec![cranelisp_types::TypeExpr::SelfType],
        ),
    );
    assert!(
        method_mentions_self(&required_method(&applied), |_| false),
        "`(Option self)` in return position is an occurrence"
    );
    let fn_ty = occurrence_decl(
        "Mapper",
        "mk",
        vec![(
            Symbol::from("f"),
            cranelisp_types::TypeExpr::FnType(
                vec![cranelisp_types::TypeExpr::SelfType],
                Box::new(named_ty("Int")),
            ),
        )],
        named_ty("Int"),
    );
    assert!(
        method_mentions_self(&required_method(&fn_ty), |_| false),
        "`:(Fn [self] Int)` in parameter position is an occurrence"
    );
    // NEGATIVE: nothing anywhere in the tree.
    let none = occurrence_decl("Nope", "n", vec![], named_ty("Int"));
    assert!(
        !method_mentions_self(&required_method(&none), |_| false),
        "a signature with no `self` anywhere has no occurrence"
    );
}

// spec: 03-types §3.4.1 — trait method scheme carries trait constraint
#[test]
fn test_trait_method_has_constrained_scheme() {
    let mut tc = tf_prims();
    let decl = make_test_trait_decl();
    tc.register_trait_decl_self(&decl).unwrap();

    let table = tc.symbol_table();
    let candidates = table.name_candidates(&Symbol::from("test-op"));
    assert_eq!(candidates.len(), 1, "bare method has one candidate");
    assert_eq!(
        candidates[0].source,
        FQSymbol {
            module: tc.state.current_module.clone(),
            symbol: Symbol::from("TestTrait.test-op"),
        },
        "the bare spelling projects the canonical trait-member identity"
    );

    if let Some(record) = table
        .get("TestTrait.test-op")
        .and_then(Binding::trait_method)
    {
        let scheme = &record.scheme;
        assert_eq!(
            scheme.type_vars.len(),
            1,
            "test-op should have 1 quantified var"
        );
        assert!(
            !scheme.constraints.is_empty(),
            "test-op should have TestTrait constraint"
        );
        let var_id = scheme.type_vars[0];
        let traits = scheme.constraints.get(&var_id).unwrap();
        assert_eq!(traits.len(), 1);
        assert_eq!(traits[0].trait_name.name.as_ref(), "TestTrait");
    } else {
        panic!("test-op should be registered");
    }
}

// spec: pipeline-orchestration §5 — no core traits at startup (Decision 17 eliminated)
#[test]
fn test_no_core_traits_at_startup() {
    let tc = tf();
    // Traits come from prelude .cl files, NOT compiler builtins.
    // No traits should be discoverable via SymbolTable lookup.
    assert!(
        tc.lookup_trait_decl(&TraitName::from("Num")).is_none(),
        "no traits should be registered at startup"
    );
    assert!(
        !tc.has_impl(&TraitName::from("Num"), &TypeName::from("Int")),
        "no impls should be registered at startup"
    );
}

// spec: pipeline-orchestration §5 — operator symbols NOT in symbol table at startup
#[test]
fn test_no_operators_at_startup() {
    let tc = tf();
    let ops = ["+", "-", "*", "/", "=", "!=", "<", ">", "<=", ">="];
    for op in ops {
        assert!(
            tc.symbol_table().get(op).is_none(),
            "operator {op} should NOT be in symbol table at startup"
        );
    }
}

// ---------------------------------------------------------------------------
// S112 — kind derived ONCE at declaration; the never-applied `(X a)` head is a
// declaration-time reject (spec §7.1/§7.2.1; `design/typecheck/hkt.md` §5.1).
// ---------------------------------------------------------------------------

use cranelisp_types::{Span, TraitDecl, TypeExpr, TypeRef};

/// `(deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))` — a
/// genuinely higher-kinded trait: the con_var `f` is APPLIED in the method sig.
fn functor_decl() -> TraitDecl {
    TraitDecl {
        name: TraitName::from("Functor"),
        docstring: None,
        head: TraitHead::Constructor(Symbol::from("f")),
        methods: vec![cranelisp_types::UnresolvedTraitMethodSig {
            name: Symbol::from("fmap"),
            docstring: None,
            params: vec![
                (
                    Symbol::from("func"),
                    TypeExpr::FnType(
                        vec![TypeExpr::TypeVar(Symbol::from("a"))],
                        Box::new(TypeExpr::TypeVar(Symbol::from("b"))),
                    ),
                ),
                (
                    Symbol::from("x"),
                    TypeExpr::Applied(
                        TypeRef::new(None, TypeName::from("f"), ReferenceScope::Enclosing),
                        vec![TypeExpr::TypeVar(Symbol::from("a"))],
                    ),
                ),
            ],
            tail: type_expr_sexp(TypeExpr::Applied(
                TypeRef::new(None, TypeName::from("f"), ReferenceScope::Enclosing),
                vec![TypeExpr::TypeVar(Symbol::from("b"))],
            )),
            span: Span::SYNTHETIC,
            hkt_param_index: None,
        }],
        visibility: cranelisp_types::Visibility::Public,
        span: Span::SYNTHETIC,
    }
}

// spec: 07-traits §7.1/§7.2.1 — NEGATIVE. A parenthesized head whose con_var is
// NEVER applied is malformed and rejected AT `deftrait` (declaration time), not
// at impl time. `(deftrait (Zeroable a) (zed [] :a))` — `a` bare in the return,
// never `(a …)`. The diagnostic names the con_var and points at the bare-head +
// `self` fix.
#[test]
fn deftrait_never_applied_head_var_rejected_at_declaration() {
    let mut tc = tf_prims();
    let decl = TraitDecl {
        name: TraitName::from("Zeroable"),
        docstring: None,
        head: TraitHead::Constructor(Symbol::from("a")),
        methods: vec![cranelisp_types::UnresolvedTraitMethodSig {
            name: Symbol::from("zed"),
            docstring: None,
            params: vec![],
            tail: type_expr_sexp(TypeExpr::TypeVar(Symbol::from("a"))), // bare `a`, never applied
            span: Span::SYNTHETIC,
            hkt_param_index: None,
        }],
        visibility: cranelisp_types::Visibility::Public,
        span: Span::SYNTHETIC,
    };
    let err = tc
        .register_trait_decl_self(&decl)
        .expect_err("a never-applied `(Zeroable a)` head is malformed (§7.2.1)");
    let msg = err.message();
    assert!(
        msg.contains("Zeroable"),
        "diagnostic names the trait: {msg}"
    );
    assert!(msg.contains('a'), "diagnostic names the con_var: {msg}");
    assert!(
        msg.contains("self"),
        "diagnostic points at the bare-head + self fix: {msg}"
    );
    // And nothing registered.
    assert!(tc.lookup_trait_decl(&TraitName::from("Zeroable")).is_none());
}

// spec: 07-traits §7.2 — POSITIVE (kind-derivation collapse, HKT side). A trait
// whose con_var IS applied `(f a)` registers via the HKT path — `register_hkt_trait`
// sets `hkt_param_index: Some(_)` on the stored method sig, the observable that
// the declaration-derived kind routed correctly (no usage re-scan downstream).
#[test]
fn deftrait_applied_con_var_registers_as_hkt() {
    let mut tc = tf_prims();
    tc.register_trait_decl_self(&functor_decl())
        .expect("an applied-con_var trait is genuinely HKT and must register");
    let info = tc
        .lookup_trait_decl(&TraitName::from("Functor"))
        .expect("Functor registered");
    assert!(
        matches!(&info.head, TraitHead::Constructor(con) if con.as_ref() == "f"),
        "HKT: a constructor head"
    );
    assert_eq!(
        info.methods[0].hkt_param_index,
        Some(1),
        "register_hkt_trait set the dispatch param index (x at idx 1)"
    );
}

// spec: 07-traits §7.1 — POSITIVE (kind-derivation collapse, conventional side).
// A bare-head `self` trait registers via the conventional path and NEVER routes
// to `register_hkt_trait` — empty `type_params`, `hkt_param_index: None`.
#[test]
fn deftrait_bare_head_registers_conventional_not_hkt() {
    let mut tc = tf_prims();
    tc.register_trait_decl_self(&make_nullary_return_poly_trait_decl())
        .expect("a bare-head self trait registers conventionally");
    let info = tc
        .lookup_trait_decl(&TraitName::from("NullaryRP"))
        .expect("NullaryRP registered");
    assert!(
        matches!(info.head, TraitHead::Plain),
        "conventional: a plain head"
    );
    assert_eq!(
        info.methods[0].hkt_param_index, None,
        "the conventional path never sets hkt_param_index"
    );
}

// spec: spec/07-traits.md §7.2.2 (S125-Q3); design/typecheck/hkt.md §4 step 4
// (ACT-0985 item 3) — a higher-kinded method whose constructor variable
// occurs only in its result is refused at the method, with no impl or call.
// Control: `fmap` applies `f` in a parameter and records that index.
#[test]
fn hkt_method_with_result_only_constructor_variable_is_refused_at_the_method() {
    let decl = parsed_trait("(deftrait (Applic f) (inject [:a x] (f a)))");
    let method_span = decl.methods[0].span;
    let mut tc = tc_with_prims();
    let error = tc
        .register_trait_decl_self(&decl)
        .expect_err("a result-only constructor variable is refused");
    assert_eq!(error.span(), method_span, "located at the method: {error}");
    let message = error.to_string();
    for needle in ["inject", "`f`", "parameter"] {
        assert!(message.contains(needle), "missing {needle}: {message}");
    }

    let functor = parsed_trait("(deftrait (Functor f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))");
    let mut control = tc_with_prims();
    control
        .register_trait_decl_self(&functor)
        .expect("fmap applies `f` in its second parameter");
}

// --- ACT-0985 ruling "A": a bound on a caller-chosen method variable
// (traits §3.3.5; the §3.3.7 cells for `qa`, here at module grain) ---

fn check_source(source: &str) -> Result<(), String> {
    let mut tc = tc_with_prims();
    let forms = cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
        .expect("build");
    tc.check_program_self(&forms)
        .map(|_| ())
        .map_err(|error| error.message().to_string())
}

const DISP_WORLD: &str = "(deftrait Disp (disp [x] primitives/Int))\n\
     (deftype IB (Ib [:primitives/Int v]))\n\
     (deftype SB (Sb [:primitives/String v]))\n\
     (deftype ND Nd)\n\
     (impl Disp IB (defn disp [x] 1))\n\
     (impl Disp SB (defn disp [x] 2))\n";

// spec: spec/03-types.md §3.9.2, spec/07-traits.md §7.3.6 — cells A1, A2, A6:
// a trait method parameter's bound, bare or qualified, is part of the
// method's contract: calls at two `Disp` types are accepted and a call at a
// type with no `Disp` impl is refused at the call.
#[test]
fn a_method_variable_bound_is_part_of_the_methods_contract() {
    for spelling in ["Disp", "test/Disp"] {
        let world = format!(
            "{DISP_WORLD}(deftrait ShowW (show-with [:{spelling} y x] primitives/Int))\n\
             (impl ShowW IB (defn show-with [y x] (disp y)))\n"
        );
        check_source(&format!(
            "{world}(defn f [] (primitives/add-i64 (show-with (Ib 0) (Ib 0)) (show-with (Sb \"a\") (Ib 0))))"
        ))
        .unwrap_or_else(|message| panic!("{spelling}: {message}"));
        let message = check_source(&format!("{world}(defn g [] (show-with Nd (Ib 0)))"))
            .expect_err("no Disp impl for ND");
        assert!(
            message.contains("Disp") && message.contains("ND"),
            "{message}"
        );
    }
}

// spec: spec/07-traits.md §7.4.1 — cell A3: with two variables bounded by
// the method's own trait, the call dispatches on the receiver `x`, not on
// `y`.
#[test]
fn a_method_bounded_by_its_own_trait_dispatches_on_the_receiver() {
    check_source(&format!(
        "{DISP_WORLD}(deftrait Eq2 (eq-with [:Eq2 y x] primitives/Int))\n\
         (impl Eq2 IB (defn eq-with [y x] 10))\n\
         (impl Eq2 SB (defn eq-with [y x] 20))\n\
         (defn f [] (primitives/add-i64 (eq-with (Ib 0) (Sb \"x\")) (eq-with (Sb \"x\") (Ib 0))))"
    ))
    .unwrap_or_else(|message| panic!("{message}"));
}

// spec: spec/03-types.md §3.9.2 — cell A7: an argument on a plain trait's
// bound is a located refusal naming the trait, through the one bound
// resolver, not the retired `<trait-bounds>` or empty-module diagnostics.
#[test]
fn an_applied_bound_on_a_plain_trait_method_variable_is_refused() {
    let message = check_source(&format!(
        "{DISP_WORLD}(deftrait ShowA (show-a [:(Disp a) y x] primitives/Int))"
    ))
    .expect_err("Disp takes no argument");
    assert!(
        message.contains("Disp")
            && !message.contains("<trait-bounds>")
            && !message.contains("from module ``"),
        "{message}"
    );
}

// spec: spec/07-traits.md §7.1, spec/08-modules.md §8.2 — cell A3's
// registration order: a trait whose method fails to resolve leaves no trait
// behind, so the trait's name stays free and a re-submission meets the same
// error rather than "already defined"; the corrected declaration registers.
#[test]
fn a_trait_whose_method_fails_to_resolve_is_not_left_registered() {
    let mut tc = tf_prims();
    let bad = parsed_trait("(deftrait Two (one [x] x) (two [:Nope y x] x))");
    let first = tc
        .register_trait_decl_self(&bad)
        .expect_err("Nope is unknown");
    assert!(first.message().contains("Nope"), "{}", first.message());
    assert!(
        tc.lookup_trait_decl(&TraitName::from("Two")).is_none(),
        "no half-registered trait"
    );
    let retry = tc
        .register_trait_decl_self(&bad)
        .expect_err("still unknown");
    assert_eq!(retry.message(), first.message());

    tc.register_trait_decl_self(&parsed_trait(
        "(deftrait Two (one [x] x) (two [:Two y x] x))",
    ))
    .expect("the trait's own name bounds a method variable");
    assert!(tc.lookup_trait_decl(&TraitName::from("Two")).is_some());
}

// ---- Row IV-1 at registration (traits §3.3.1, §3.3.7 "For traits/registry") ----

/// `source` checked, then each of `later` checked as a later cluster of the
/// same module.
fn check_in_turns(source: &str, later: &[&str]) -> (TestFixture, Vec<Result<(), String>>) {
    let mut tc = tc_with_prims();
    let check = |tc: &mut TestFixture, source: &str| {
        let forms =
            cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
                .expect("build");
        tc.check_program_self(&forms)
            .map(|_| ())
            .map_err(|error| error.message().to_string())
    };
    check(&mut tc, source).unwrap_or_else(|message| panic!("{source}: {message}"));
    let results = later.iter().map(|source| check(&mut tc, source)).collect();
    (tc, results)
}

fn method_record(tc: &TestFixture, name: &str) -> cranelisp_types::TraitMethodRecord {
    tc.symbol_table()
        .get(name)
        .and_then(Binding::trait_method)
        .cloned()
        .unwrap_or_else(|| panic!("{name} is a method record"))
}

/// The binding of `record`'s bound by its own trait on its receiver.
fn receiver_binding(record: &cranelisp_types::TraitMethodRecord) -> Option<Type> {
    record
        .scheme
        .constraints
        .get(&record.receiver())
        .into_iter()
        .flatten()
        .find(|bound| bound.trait_name == record.trait_name)
        .and_then(|bound| bound.binding.clone())
}

const LOOKUP_TWO: &str = "(deftrait (Lookup [a]) (contains? [:a needle stack] primitives/Bool) \
     (first [stack] a))";

// spec: spec/07-traits.md §7.1, §7.3.6 — traits §3.3.7: an `ImplFixed` head
// registers with one binder shared across its method records: `contains?`'s
// needle and `first`'s result are the receiver's binding, one variable.
// The never-applied rejection, which is the `Constructor` head's, does not
// fire although `a` is never applied.
#[test]
fn an_impl_fixed_head_registers_with_its_binder_shared_across_records() {
    let (tc, _) = check_in_turns(LOOKUP_TWO, &[]);
    let contains = method_record(&tc, "Lookup.contains?");
    let first = method_record(&tc, "Lookup.first");
    let Some(Type::Var(beta)) = receiver_binding(&contains) else {
        panic!("contains? binds its receiver: {contains:?}");
    };
    assert_eq!(receiver_binding(&first), Some(Type::Var(beta)), "{first:?}");
    assert!(
        matches!(&contains.scheme.ty, Type::Fn(params, _)
            if params == &vec![Type::Var(beta), Type::Var(contains.receiver())]),
        "{contains:?}"
    );
    assert!(
        matches!(&first.scheme.ty, Type::Fn(params, ret)
            if params == &vec![Type::Var(first.receiver())] && **ret == Type::Var(beta)),
        "{first:?}"
    );
}

// spec: spec/07-traits.md §7.1.6; repl/spec.md §18.6 — traits §3.3.7 and
// "Interface identity": a redeclaration with the binder renamed is the same
// interface; one that moves the binder, so `first` returns a method-local
// variable rather than the binder, is refused and the first trait stays live.
#[test]
fn a_renamed_binder_is_the_same_interface_and_a_moved_one_is_not() {
    let (_, results) = check_in_turns(
        LOOKUP_TWO,
        &[
            "(deftrait (Lookup [b]) (contains? [:b needle stack] primitives/Bool) (first [stack] b))",
        ],
    );
    results[0].clone().expect("renamed binder accepted");

    let (tc, results) = check_in_turns(
        LOOKUP_TWO,
        &[
            "(deftrait (Lookup [a]) (contains? [:a needle stack] primitives/Bool) (first [stack] c))",
        ],
    );
    let message = results[0].clone().expect_err("moved binder refused");
    assert!(message.contains("Lookup"), "{message}");
    let first = method_record(&tc, "Lookup.first");
    assert!(
        matches!(&first.scheme.ty, Type::Fn(_, ret) if Some((**ret).clone()) == receiver_binding(&first)),
        "the first trait stays live: {first:?}"
    );
}

// spec: spec/07-traits.md §7.1.6 — traits §3.3.7 cell R7: moving the receiver
// between two parameters bounded by the trait itself is a changed interface,
// although the two schemes are equal under plain renaming; the first trait
// stays live. Its control renames `y`.
#[test]
fn a_redeclaration_that_moves_the_receiver_is_refused() {
    let first = "(deftrait Eq2 (eq-with [:Eq2 y x] primitives/Int))";
    let (tc, results) = check_in_turns(
        first,
        &["(deftrait Eq2 (eq-with [x :Eq2 y] primitives/Int))"],
    );
    let message = results[0].clone().expect_err("moved receiver refused");
    assert!(message.contains("Eq2"), "{message}");
    let record = method_record(&tc, "Eq2.eq-with");
    assert!(
        matches!(&record.scheme.ty, Type::Fn(params, _)
            if params.get(1) == Some(&Type::Var(record.receiver()))),
        "the first trait stays live: {record:?}"
    );

    let (_, results) = check_in_turns(
        first,
        &["(deftrait Eq2 (eq-with [:Eq2 z x] primitives/Int))"],
    );
    results[0].clone().expect("renamed control accepted");
}

// spec: spec/07-traits.md §7.4.1 — traits §3.3.7: each head kind's records
// name their receiver through `receiver()`: the implementing-type variable
// for `Plain` and `ImplFixed`, the constructor variable for `Constructor`.
#[test]
fn each_head_kind_names_its_receiver() {
    let (tc, _) = check_in_turns(
        &format!(
            "(deftrait Disp (disp [x] primitives/Int))\n{LOOKUP_TWO}\n\
             (deftrait (Fun f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))"
        ),
        &[],
    );
    let disp = method_record(&tc, "Disp.disp");
    assert!(
        matches!(&disp.scheme.ty, Type::Fn(params, _) if params == &vec![Type::Var(disp.receiver())]),
        "{disp:?}"
    );
    let contains = method_record(&tc, "Lookup.contains?");
    assert!(
        matches!(&contains.scheme.ty, Type::Fn(params, _)
            if params.get(1) == Some(&Type::Var(contains.receiver()))),
        "{contains:?}"
    );
    let fmap = method_record(&tc, "Fun.fmap");
    assert!(
        matches!(&fmap.scheme.ty, Type::Fn(params, _)
            if matches!(params.get(1), Some(Type::TyConApp(head, _)) if *head == fmap.receiver())),
        "{fmap:?}"
    );
}

// spec: spec/07-traits.md §7.1.1 — traits §3.3.1: `self` written as a
// bound's argument types no value, so `:(Lookup self) b` is not an occurrence
// of the implementing type; the method is refused for the occurrence reason.
#[test]
fn a_bound_argument_self_is_not_an_occurrence() {
    let message = check_source(
        "(deftrait (Lookup [a]) (contains? [:a needle stack] primitives/Bool) \
         (bad [:(Lookup self) b] primitives/Bool))",
    )
    .expect_err("no occurrence");
    assert!(
        message.contains("no occurrence of the implementing"),
        "{message}"
    );
}

// spec: spec/03-types.md §3.9.4 — traits §3.3.7 bound resolver: a bound type
// variable in a trait method's result tail joins the record's scheme on its
// subject, beside the receiver's own bound.
#[test]
fn a_bound_type_variable_in_a_result_tail_joins_the_records_scheme() {
    let (tc, _) = check_in_turns(
        "(deftrait Disp (disp [x] primitives/Int))\n\
         (deftrait Mk (mk [x] (Fn [:Disp a] a)))",
        &[],
    );
    let mk = method_record(&tc, "Mk.mk");
    let Type::Fn(_, ret) = &mk.scheme.ty else {
        panic!("{mk:?}");
    };
    let Type::Fn(inner, _) = &**ret else {
        panic!("{mk:?}");
    };
    let [Type::Var(a)] = inner.as_slice() else {
        panic!("{mk:?}");
    };
    let on_a: Vec<_> = mk
        .scheme
        .constraints
        .get(a)
        .into_iter()
        .flatten()
        .map(|bound| bound.trait_name.name.to_string())
        .collect();
    assert_eq!(on_a, vec!["Disp".to_string()], "{mk:?}");
    assert!(mk.scheme.type_vars.contains(a), "{mk:?}");
}

// spec: spec/07-traits.md §7.1.6; repl/spec.md §18.6 — traits §2 "Interface
// identity": a `Constructor` head is compared by its resolved schemes, not
// by method names and arities. A changed result type of the same arity is
// refused and the first trait stays live; a renamed constructor variable
// and a renamed method-local variable are the same interface.
#[test]
fn a_constructor_head_redeclaration_is_compared_by_its_schemes() {
    let first = "(deftrait (Fun f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))";
    let (tc, results) = check_in_turns(
        first,
        &["(deftrait (Fun f) (fmap [:(Fn [a] b) g :(f a) x] (f a)))"],
    );
    let message = results[0].clone().expect_err("a changed result is refused");
    assert!(message.contains("Fun"), "{message}");
    let fmap = method_record(&tc, "Fun.fmap");
    assert!(
        matches!(&fmap.scheme.ty, Type::Fn(params, ret)
            if matches!((&params[0], &**ret),
                (Type::Fn(_, b), Type::TyConApp(_, args)) if args.first() == Some(&**b))),
        "the first trait stays live: {fmap:?}"
    );

    let (_, results) = check_in_turns(
        first,
        &["(deftrait (Fun h) (fmap [:(Fn [c] d) g :(h c) x] (h d)))"],
    );
    results[0].clone().expect("renamed variables accepted");
}

// spec: spec/07-traits.md §7.1.6 — traits §2 "Interface identity": visibility
// is part of the interface, so a redeclaration that changes it is refused and
// the first trait keeps its visibility. The control repeats the visibility.
#[test]
fn a_redeclaration_that_changes_visibility_is_refused() {
    for (first, changed) in [
        (
            "(deftrait Disp (disp [x] primitives/Int))",
            "(deftrait- Disp (disp [x] primitives/Int))",
        ),
        (
            "(deftrait- Disp (disp [x] primitives/Int))",
            "(deftrait Disp (disp [x] primitives/Int))",
        ),
        (
            "(deftrait (Fun f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))",
            "(deftrait- (Fun f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))",
        ),
    ] {
        let (tc, results) = check_in_turns(first, &[changed, first]);
        let message = results[0].clone().expect_err(changed);
        assert!(message.contains("already defined"), "{changed}: {message}");
        results[1]
            .clone()
            .expect("the control repeats the visibility");
        let name = if first.contains("Fun") { "Fun" } else { "Disp" };
        let live = tc
            .symbol_table()
            .get(name)
            .expect("trait stays live")
            .visibility;
        let expected = if first.contains("deftrait-") {
            cranelisp_types::Visibility::Private
        } else {
            cranelisp_types::Visibility::Public
        };
        assert_eq!(live, expected, "{first}");
    }
}

// ---- Row RT-1: an equivalent redeclaration is staged (traits §2) ----

/// `first`, then each of `later`, checked as clusters of module `test` into a
/// fresh staging table that is published on success, as the binary commits a
/// turn. Each later result carries the staging table the cluster wrote.
type ClusterOutcome = Result<cranelisp_types::SymbolTable<(), ()>, String>;

fn retrait_clusters(first: &str, later: &[&str]) -> (TestFixture, Vec<ClusterOutcome>) {
    let tc = crate::program::test_support::tc_with_prims();
    let module = tc.state.current_module.clone();
    let cluster = |source: &str| {
        let entries: Vec<_> = cranelisp_frontend::parse(source)
            .expect("parse")
            .iter()
            .flat_map(|sexp| cranelisp_frontend::build_form(sexp).expect("build"))
            .collect();
        let mut staging = cranelisp_types::SymbolTable::<(), ()>::new_with_params(module.clone());
        let result = {
            let mut ctx = crate::cluster::SymbolTableAccess::cluster(
                &tc.modules,
                &mut staging,
                module.clone(),
            );
            crate::form::check_forms(
                entries,
                &mut ctx,
                &tc.modules,
                &tc.module_aliases,
                &tc.prelude_fallback,
            )
        };
        match result {
            Ok(_) => {
                crate::checker::test_support::publish_held_impl_shells(&mut staging);
                let published = staging.clone();
                tc.modules
                    .get_mut(&module)
                    .expect("live module")
                    .publish_staged(staging, &[])
                    .unwrap_or_else(|error| panic!("{source}: publication refused: {error:?}"));
                Ok(published)
            }
            Err(error) => Err(format!("{error:?}")),
        }
    };
    cluster(first).unwrap_or_else(|message| panic!("{first}: {message}"));
    let results = later.iter().map(|source| cluster(source)).collect();
    (tc, results)
}

fn live_trait(tc: &TestFixture, name: &str) -> cranelisp_types::TraitRecord {
    match tc
        .symbol_table()
        .get(name)
        .map(|binding| &binding.declaration)
    {
        Some(Decl::Trait(record)) => record.clone(),
        other => panic!("{name} is a trait: {other:?}"),
    }
}

// spec: spec/07-traits.md §7.1.6; repl/spec.md §18.6 — traits §2, row RT-1:
// a redeclaration of the same interface found in the live table is staged
// with the trait record and every method record, so its publication replaces
// the live ones. Renamed binder, renamed constructor and method-local
// variables, and a respelled scalar are each the same interface.
#[test]
fn an_equivalent_redeclaration_of_a_live_trait_stages_its_records() {
    for (first, again, methods) in [
        (
            LOOKUP_TWO,
            "(deftrait (Lookup [b]) (contains? [:b needle stack] primitives/Bool) (first [stack] b))",
            &["Lookup.contains?", "Lookup.first"][..],
        ),
        (
            "(deftrait (Fun f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))",
            "(deftrait (Fun h) (fmap [:(Fn [c] d) g :(h c) x] (h d)))",
            &["Fun.fmap"][..],
        ),
        (
            "(deftrait Sz (sz [x :Int n] Int))",
            "(deftrait Sz (sz [x :primitives/Int n] primitives/Int))",
            &["Sz.sz"][..],
        ),
    ] {
        let (_, results) = retrait_clusters(first, &[again]);
        let staging = results[0]
            .as_ref()
            .unwrap_or_else(|message| panic!("{again}: {message}"));
        let trait_name = methods[0].split('.').next().expect("trait");
        assert!(
            matches!(
                staging.get(trait_name).map(|binding| &binding.declaration),
                Some(Decl::Trait(_))
            ),
            "{again}: the trait record is staged"
        );
        for method in methods {
            assert!(
                staging
                    .get(method)
                    .and_then(Binding::trait_method)
                    .is_some(),
                "{again}: {method} is staged"
            );
        }
    }
}

// spec: repl/spec.md §18.6 — row RT-1: the re-established trait's documentation
// and default template are the second declaration's once published.
#[test]
fn a_republished_trait_carries_the_second_documentation_and_default_body() {
    let (tc, results) = retrait_clusters(
        r#"(deftrait Dc "first doc" (dm "m one" [x] 1))"#,
        &[r#"(deftrait Dc "second doc" (dm "m two" [x] 2))"#],
    );
    results[0]
        .clone()
        .expect("equivalent redeclaration accepted");
    let record = live_trait(&tc, "Dc");
    assert_eq!(record.docstring.as_deref(), Some("second doc"));
    let method = &record.info.methods[0];
    assert_eq!(method.docstring.as_deref(), Some("m two"));
    let body = format!("{:?}", method_default_body(method).expect("a default"));
    assert!(body.contains("value: 2"), "{body}");
    assert_eq!(
        method_record(&tc, "Dc.dm").docstring.as_deref(),
        Some("m two")
    );
}

// spec: spec/07-traits.md §7.1.6 — row RT-1: a second equivalent declaration
// in one unpublished cluster finds the first in staging and writes nothing.
#[test]
fn a_second_equivalent_declaration_in_one_cluster_writes_nothing() {
    let (_, results) = retrait_clusters(
        "(deftrait Disp (disp [x] primitives/Int))",
        &["(deftrait Two (two [x] 1)) (deftrait Two (two [y] 1))"],
    );
    let staging = results[0].as_ref().expect("both declarations accepted");
    assert!(
        staging
            .get("Two.two")
            .and_then(Binding::trait_method)
            .is_some()
    );
}

// spec: spec/07-traits.md §7.1.6, §7.12.1; repl/spec.md §18.6 — traits §2,
// "A default keeps its inferred type", row TD7: whether each method is
// required or has a default is compared before the head is read, so a
// default added or removed, with and without a written result, is refused as
// a changed interface, and one added to a higher-kinded trait is refused
// without a panic. The first trait stays live; the control repeats it.
#[test]
fn td7_a_changed_classification_is_refused_before_the_head() {
    let disp = "(deftrait Disp (disp [x] primitives/Int))";
    let defaulted = "(deftrait Disp (disp [x] 7))";
    let annotated = "(deftrait Disp (disp [x] :primitives/Int 7))";
    let fun = "(deftrait (Fun f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))";
    let fun_default = "(deftrait (Fun f) (fmap [:(Fn [a] b) g :(f a) x] x))";
    for (first, changed, first_has_default) in [
        (disp, defaulted, false),
        (disp, annotated, false),
        (defaulted, disp, true),
        (annotated, disp, true),
        (fun, fun_default, false),
    ] {
        let (tc, results) = check_in_turns(first, &[changed, first]);
        let message = results[0].clone().expect_err(changed);
        assert!(message.contains("already defined"), "{changed}: {message}");
        results[1]
            .clone()
            .expect("the control repeats the first trait");
        let name = if first == fun { "Fun" } else { "Disp" };
        let method = if first == fun {
            "Fun.fmap"
        } else {
            "Disp.disp"
        };
        let live = tc
            .lookup_trait_decl(&TraitName::from(name))
            .expect("the trait stays live");
        assert_eq!(
            method_default_body(&live.methods[0]).is_some(),
            first_has_default,
            "{first}: the first classification stays live"
        );
        method_record(&tc, method);
    }
}

mod default_keeps_type_tests;
