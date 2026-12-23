use super::*;
mod bare_bound_tests;

use crate::builtins::FixtureBuilder;
use crate::program::test_support::{seed_glob_import, seed_specific_import};
use cranelisp_types::ReferenceScope;
use cranelisp_types::{
    Binding, CallableArmDraft, CallableOrigin, Decl, DefnVariant, FQTraitName, MacroClauseDraft,
    ModuleFullPath, MonoDefnVariant, MonoExpr, Scheme, Sexp, Span, Symbol, TraitMethodRecord, Type,
    Visibility,
};

/// Empty fixture (FIXME 0243 narrowing). The module-locality / resolution /
/// prelude-fallback tests in this file build their OWN modules and seed
/// exactly the entries they need (via `seed_value` / direct inserts); the
/// startup-negative tests assert the heavy world is NOT present. Neither
/// consults the `full()` seeded primitives/macros/IO, so an empty builder
/// is both minimal and the most honest starting position.
fn tf() -> TestFixture {
    TestFixture::with_content(FixtureBuilder::new())
}

/// Fixture seeding builtin type names + the Ring 0/1/3 primitive `Def`s
/// (FIXME 0243 narrowing). The trait-impl-resolution / dispatch-fallback
/// tests glob-import `primitives` into a module and reference `add-i64` /
/// `Int` in impl bodies, so both the builtin type name `Int` and the
/// `add-i64` `Def` must exist in the `primitives` module.
fn tf_prims() -> TestFixture {
    TestFixture::with_content(
        FixtureBuilder::new()
            .with_builtin_type_names()
            .with_primitives(),
    )
}

/// Fixture seeding the synthetic `macros` module (Sexp/SList ADTs +
/// sconcat) — FIXME 0243 narrowing. The qualified-sum-ctor-resolution test
/// resolves `macros/SList.SCons`, so the `macros` module must be present;
/// `with_macros_sexp()` requires `with_builtin_type_names()` first
/// (bootstrap order — Sexp/SList fields reference builtin scalars).
fn tf_macros() -> TestFixture {
    TestFixture::with_content(
        FixtureBuilder::new()
            .with_builtin_type_names()
            .with_macros_sexp(),
    )
}

// --- Module-scoped type environments ---

// spec: 08-modules §8.13 — default REPL module is "user"
#[test]
fn test_default_module_is_user() {
    let tf = tf();
    assert_eq!(tf.state.current_module.as_ref(), "user");
}

// spec: 11-stdlib §11.1, 08-modules §8.9 — special-form metadata lives at
// root `""` only (Principle 17 amendment, FIXME 0193). Regular modules
// are empty after ensure_module_exists.
#[test]
fn test_bare_module_has_root_contents_only() {
    // This test VALIDATES the fully-seeded world: special forms at root
    // `""`, primitives + builtin type names in `primitives`, IO, and the
    // `macros` module — while asserting NONE of them leak into a bare
    // module. It must keep `full()` (FIXME 0243: explicitly NOT narrowed —
    // narrowing would defeat the test's purpose).
    let mut tf = TestFixture::new();
    tf.set_current_module(ModuleFullPath::from("bare"));

    // --- Special forms live at root `""` ---
    let root_path = ModuleFullPath::from("");
    let root_table = tf.modules.get(&root_path).expect("root \"\" should exist");
    assert!(root_table.get("if").is_some(), "if should be at root \"\"");
    assert!(
        root_table.get("let").is_some(),
        "let should be at root \"\""
    );
    assert!(
        root_table.get("defn").is_some(),
        "defn should be at root \"\""
    );
    assert!(root_table.get("fn").is_some(), "fn should be at root \"\"");
    assert!(
        root_table.get("match").is_some(),
        "match should be at root \"\""
    );
    assert!(
        root_table.get("deftype").is_some(),
        "deftype should be at root \"\""
    );
    assert!(
        root_table.get("deftrait").is_some(),
        "deftrait should be at root \"\""
    );
    assert!(
        root_table.get("impl").is_some(),
        "impl should be at root \"\""
    );
    assert!(
        root_table.get("defmacro").is_some(),
        "defmacro should be at root \"\""
    );
    drop(root_table);

    // --- Bare module is empty (no special forms seeded — FIXME 0193) ---
    assert!(
        tf.symbol_table().get("if").is_none(),
        "if not seeded into bare modules"
    );
    assert!(
        tf.symbol_table().get("let").is_none(),
        "let not seeded into bare modules"
    );

    // --- NOT available without import (spec §8.9.1) ---
    assert!(tf.symbol_table().get("Int").is_none(), "Int needs import");
    assert!(tf.symbol_table().get("Bool").is_none(), "Bool needs import");
    assert!(
        tf.symbol_table().get("Float").is_none(),
        "Float needs import"
    );
    assert!(
        tf.symbol_table().get("String").is_none(),
        "String needs import"
    );
    assert!(
        tf.symbol_table().get("add-i64").is_none(),
        "add-i64 needs import"
    );
    assert!(
        tf.symbol_table().get("str-concat").is_none(),
        "str-concat needs import"
    );
    assert!(tf.symbol_table().get("bind").is_none(), "bind needs import");
    assert!(
        tf.symbol_table().get("SexpSym").is_none(),
        "SexpSym needs import"
    );
    assert!(tf.symbol_table().get("+").is_none(), "+ needs prelude");
    assert!(
        tf.symbol_table().get("TestResult").is_none(),
        "TestResult needs import"
    );
    assert!(
        tf.symbol_table().get("discover-tests").is_none(),
        "discover-tests needs import"
    );
    assert!(
        tf.symbol_table().get("run-test").is_none(),
        "run-test needs import"
    );

    // Primitives ARE in the primitives synthetic module.
    let prims_path = ModuleFullPath::from("primitives");
    let prims_table = tf.modules.get(&prims_path).unwrap();
    assert!(
        prims_table.get("add-i64").is_some(),
        "add-i64 in primitives"
    );
    assert!(prims_table.get("Int").is_some(), "Int in primitives");
    assert!(prims_table.get("Bool").is_some(), "Bool in primitives");
    // NOTE: TestResult / discover-tests / run-test are no longer seeded by
    // the typecheck test fixture — the test-infrastructure synthetic
    // assembly left typecheck's bounded context (facade §"Builtin
    // registration — removed from typecheck"; FIXME 0242). The `*-is-none`
    // assertions above still hold (they were never auto-imported into user).
}

// spec: 08-modules §8.9 — new modules are empty; special forms live at
// root `""` (Principle 17 amendment, FIXME 0193).
#[test]
fn test_set_current_module_creates_new() {
    let mut tf = tf();
    tf.set_current_module(ModuleFullPath::from("math"));
    assert_eq!(tf.state.current_module.as_ref(), "math");
    assert!(
        tf.symbol_table().get("if").is_none(),
        "special forms at root \"\", not seeded"
    );
    assert!(tf.symbol_table().get("Int").is_none());
    assert!(tf.symbol_table().get("add-i64").is_none());
    assert!(tf.symbol_table().get("+").is_none());
}

// spec: 08-modules §8.6 — switching modules preserves existing module state.
// Per FIXME 0193 amendment: `user` has no special status.
#[test]
fn test_switch_back_to_user_preserves_builtins() {
    let mut tf = tf();
    tf.set_current_module(ModuleFullPath::from("other"));
    tf.set_current_module(ModuleFullPath::from("user"));
    assert!(
        tf.symbol_table().get("if").is_none(),
        "user not architecturally privileged"
    );
    assert!(tf.symbol_table().get("add-i64").is_none());
}

// spec: 08-modules §8.6 — modules have independent symbol tables
#[test]
fn test_modules_are_independent() {
    let mut tf = tf();
    // Define something in user
    tf.symbol_table_mut()
        .declare(
            Symbol::from("user-only"),
            crate::scheme::mono(Type::Int),
            vec![],
            None,
            0,
            CallableOrigin::Plain,
            Visibility::Public,
        )
        .unwrap();

    // Switch to another module — shouldn't see user-only
    tf.set_current_module(ModuleFullPath::from("other"));
    assert!(tf.symbol_table().get("user-only").is_none());

    // Switch back — should see it again
    tf.set_current_module(ModuleFullPath::from("user"));
    assert!(tf.symbol_table().get("user-only").is_some());
}

// --- Cross-module name resolution ---

fn seed_module(tf: &mut TestFixture, path: &str, entries: Vec<(&str, Visibility)>) {
    tf.set_current_module(ModuleFullPath::from(path));
    for (name, vis) in entries {
        tf.symbol_table_mut()
            .declare(
                Symbol::from(name),
                crate::scheme::mono(Type::Int),
                vec![],
                None,
                0,
                CallableOrigin::Plain,
                vis,
            )
            .unwrap();
    }
}

fn callable_scheme() -> Scheme {
    crate::scheme::mono(Type::Fn(Vec::new(), Box::new(Type::Int)))
}

fn dummy_arm(name: &str) -> CallableArmDraft {
    let ast = DefnVariant {
        params: Vec::new(),
        body: cranelisp_types::Expr::IntLit {
            value: 0,
            span: Span::SYNTHETIC,
            inferred_type: Some(Box::new(Type::Int)),
        },
        span: Span::SYNTHETIC,
    };
    let view = MonoDefnVariant {
        name: Symbol::from(name),
        params: Vec::new(),
        body: MonoExpr::IntLit {
            value: 0,
            span: Span::SYNTHETIC,
            ty: cranelisp_types::ConcreteType::Int,
        },
        span: Span::SYNTHETIC,
        mode_summary: None,
    };
    CallableArmDraft::concrete_body(callable_scheme(), Vec::new(), ast, view, Vec::new())
}

fn seed_expansion_only_binding(tf: &mut TestFixture, module: &str, parent: &str) {
    tf.set_current_module(ModuleFullPath::from(module));
    let mut table = tf.symbol_table_mut();
    table
        .install_macro(
            Symbol::from(parent),
            None,
            1,
            Sexp::Symbol(
                "source-form".into(),
                Span::SYNTHETIC,
                ReferenceScope::Enclosing,
            ),
            vec![MacroClauseDraft::new(Vec::new(), None, dummy_arm(parent))],
            Visibility::Public,
        )
        .unwrap();
}

// design/int/s117-conformance-recovery.md §2.1; QA MC-9 — every spelling route reaches the
// same value projection. These deliberately-public synthetic rows prove the
// rejection is semantic, not an incidental privacy failure. Names are
// arbitrary and carry no generated-name convention.
#[test]
fn expansion_only_bindings_are_absent_from_every_language_value_route() {
    let mut tf = tf();

    seed_expansion_only_binding(&mut tf, "garden", "violet-orbit");
    seed_expansion_only_binding(&mut tf, "garden.branch", "quiet-meadow");
    seed_expansion_only_binding(&mut tf, "library", "winter-sun");
    seed_expansion_only_binding(&mut tf, "faraway", "summer-cloud");

    tf.set_current_module(ModuleFullPath::from("garden"));
    seed_specific_import(&mut tf, &ModuleFullPath::from("library"), &["winter-sun"]);

    for (index, written) in [
        // bare
        "violet-orbit",
        // self-qualified
        "garden/violet-orbit",
        // child-qualified
        "branch/quiet-meadow",
        // imported
        "winter-sun",
        // fully qualified
        "faraway/summer-cloud",
    ]
    .into_iter()
    .enumerate()
    {
        let (scheme, _) = tf.env().lookup(&tf.state, written).expect("lookup");
        assert!(
            scheme.is_none(),
            "expansion-only binding {written} entered the language value namespace"
        );

        let start = 10_000 + (index as u32 * 10);
        let mut value =
            cranelisp_types::Expr::var(Symbol::from(written), Span::new(start, start + 1));
        assert!(
            tf.infer_expr_for_test(&mut value).is_err(),
            "expansion-only binding {written} typechecked as a value"
        );

        let mut call = cranelisp_types::Expr::Apply {
            callee: Box::new(cranelisp_types::Expr::var(
                Symbol::from(written),
                Span::new(start + 2, start + 3),
            )),
            args: Vec::new(),
            span: Span::new(start + 2, start + 4),
            resolved_call: None,
            inferred_type: None,
        };
        assert!(
            tf.infer_expr_for_test(&mut call).is_err(),
            "expansion-only binding {written} typechecked as a call"
        );
    }
}

// MC-9 controls — the projection excludes only expansion-only declarations.
// Ordinary callables, overload groups and trait methods keep their established
// value/call admission behavior.
#[test]
fn language_value_projection_retains_non_macro_callable_kinds() {
    let mut table = cranelisp_types::SymbolTable::new(ModuleFullPath::from("garden"));
    table
        .declare(
            Symbol::from("clear-water"),
            callable_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            Visibility::Public,
        )
        .unwrap();
    let ordinary = table.get("clear-water").unwrap().clone();
    table
        .install_overloaded(
            Symbol::from("warm-river"),
            None,
            0,
            vec![dummy_arm("warm-river")],
            Visibility::Public,
        )
        .unwrap();
    let overload = table.get("warm-river").unwrap().clone();
    let trait_method = Binding::new(
        Decl::TraitMethod({
            let renderable = FQTraitName::new(
                ModuleFullPath::from("garden"),
                cranelisp_types::TraitName::from("Renderable"),
            );
            let receiver = 0;
            let scheme = Scheme {
                type_vars: vec![receiver],
                constraints: std::collections::HashMap::from([(
                    receiver,
                    vec![cranelisp_types::TraitBound {
                        trait_name: renderable.clone(),
                        binding: None,
                    }],
                )]),
                ty: Type::Fn(vec![Type::Var(receiver)], Box::new(Type::Int)),
            };
            TraitMethodRecord::new(scheme, receiver, Vec::new(), None, renderable)
                .expect("the scheme quantifies and bounds its receiver")
        }),
        Visibility::Public,
    );

    for binding in [&ordinary, &overload, &trait_method] {
        assert!(
            crate::candidate_selection::is_value_candidate(binding),
            "non-macro callable kind was removed from the value projection"
        );
    }
}

// spec: 08-modules §8.5 — qualified name resolves public symbol in target module
#[test]
fn test_resolve_qualified_public() {
    let mut tf = tf();
    seed_module(&mut tf, "math", vec![("add", Visibility::Public)]);
    tf.set_current_module(ModuleFullPath::from("user"));

    let result = tf
        .resolve_qualified(&ModuleFullPath::from("math"), "add")
        .unwrap();
    assert!(result.is_some());
}

// spec: 08-modules §8.7 — private symbol access denied from outside module
#[test]
fn test_resolve_qualified_private_denied() {
    let mut tf = tf();
    seed_module(&mut tf, "math", vec![("internal", Visibility::Private)]);
    tf.set_current_module(ModuleFullPath::from("user"));

    let result = tf.resolve_qualified(&ModuleFullPath::from("math"), "internal");
    assert!(result.is_err());
    assert!(result.unwrap_err().message().contains("private"));
}

// spec: 08-modules §8.7 — private symbol accessible from child module in subtree
#[test]
fn test_resolve_qualified_private_allowed_in_subtree() {
    let mut tf = tf();
    seed_module(&mut tf, "math", vec![("internal", Visibility::Private)]);
    tf.set_current_module(ModuleFullPath::from("math.test"));

    let result = tf
        .resolve_qualified(&ModuleFullPath::from("math"), "internal")
        .unwrap();
    assert!(result.is_some());
}

// spec: 08-modules §8.6 — qualified lookup returns None for nonexistent symbol
#[test]
fn test_resolve_qualified_not_found() {
    let mut tf = tf();
    seed_module(&mut tf, "math", vec![("add", Visibility::Public)]);
    tf.set_current_module(ModuleFullPath::from("user"));

    let result = tf
        .resolve_qualified(&ModuleFullPath::from("math"), "nonexistent")
        .unwrap();
    assert!(result.is_none());
}

// spec: 08-modules §8.6 — qualified lookup on unknown module returns None
#[test]
fn test_resolve_qualified_unknown_module() {
    let tf = tf();
    let result = tf
        .resolve_qualified(&ModuleFullPath::from("unknown"), "foo")
        .unwrap();
    assert!(result.is_none());
}

// --- Import processing ---
//
// Import/export *registration* is no longer a typecheck concern (facade
// `typecheck.md` §"Import/export registration is not a typecheck
// concern"). The orchestrator's import installer lands `ModuleEntry::Import`
// edges and `ModuleAliases` entries directly; typecheck only *consumes*
// them during resolution. The former glob/specific/ambiguity/alias-only
// registration tests (`test_import_glob`, `test_import_specific`,
// `test_import_specific_private_error`, `test_import_specific_not_found_error`,
// `test_import_unknown_module_error`, `test_import_chain_resolution`,
// `test_import_ambiguity`, `test_import_same_source_not_ambiguous`,
// `test_import_alias_only`) exercised that deleted registration surface and
// were removed with it. Consumption of already-installed import edges is
// covered by `test_resolve_qualified_*` (below) and the chain-follow tests
// elsewhere in this module.

// --- subtree visibility (§8.7.3) ---
//
// The typecheck-local `is_in_subtree` helper retired at S76 — the
// §8.7.3 visibility/subtree check now lives in the types-owned resolution
// primitive (`cranelisp_types::resolve`), unit-tested there
// (`resolve::tests::private_inaccessible_outside_subtree`). The
// typecheck-side `resolve_qualified` path that consumes it is covered by
// the alias-resolution tests below + the e2e module-resolution suite.

// --- Alias resolution in resolve_qualified ---

// spec: 08-modules §8.3 — qualified resolution follows module alias
#[test]
fn test_resolve_qualified_uses_alias() {
    let mut tf = tf();
    seed_module(&mut tf, "core.option", vec![("Some", Visibility::Public)]);
    tf.set_current_module(ModuleFullPath::from("main"));

    // §8.6.6 longest-prefix-match: the session alias table is keyed by the
    // full alias path; querying `opt` matches the `opt` key and substitutes
    // its target `core.option` before resolution restarts.
    tf.module_aliases.insert(
        cranelisp_types::module_alias_key(&ModuleFullPath::from("main"), "opt"),
        cranelisp_types::ModuleAliasEntry::new(
            ModuleFullPath::from("core.option"),
            Visibility::Public,
            Span::SYNTHETIC,
        ),
    );

    let result = tf
        .resolve_qualified(&ModuleFullPath::from("opt"), "Some")
        .unwrap();
    assert!(
        result.is_some(),
        "resolve_qualified should resolve 'opt/Some' via alias"
    );
}

// spec: 08-modules §8.5 — direct qualified path works without alias
#[test]
fn test_resolve_qualified_without_alias_unchanged() {
    let mut tf = tf();
    seed_module(&mut tf, "math", vec![("add", Visibility::Public)]);
    tf.set_current_module(ModuleFullPath::from("main"));

    let result = tf
        .resolve_qualified(&ModuleFullPath::from("math"), "add")
        .unwrap();
    assert!(result.is_some());
}

// spec: 08-modules §8.6.4 — a qualified reference whose absolute module IS
// loaded but whose MEMBER is absent yields an HONEST member-not-found: no
// phantom `<current>.<qualifier>` child gap escapes `lookup` (FIXME 0513,
// CS-II-0). A qualified spelling probes only its written module
// (design/typecheck/typecheck.md §3.6), so the unloaded `user.primitives` is
// never consulted.
#[test]
fn qualified_lookup_loaded_module_missing_member_has_no_phantom_child_gap() {
    let mut tf = tf();
    // `primitives` is a real, loaded module carrying `known` — but NOT
    // `nosuchfn`. `user.primitives` is never created (the phantom child).
    seed_module(&mut tf, "primitives", vec![("known", Visibility::Public)]);
    tf.set_current_module(ModuleFullPath::from("user"));

    let (scheme, gap) = tf
        .env()
        .lookup(&tf.state, "primitives/nosuchfn")
        .expect("lookup");
    assert!(scheme.is_none(), "the missing member does not resolve");
    // 0571 (supersedes FIXME 0513's gap-less arm): a loaded-module member
    // miss now yields the gap UNCONDITIONALLY — but naming the REAL abs
    // module (`primitives`), NOT the phantom `user.primitives` child. INT
    // decides from the module's live state (present + terminal ⇒ the honest
    // "module X has no member Y"). The 0513 invariant that HELD is preserved:
    // no phantom CHILD gap escapes.
    match gap {
        Some(cranelisp_types::ResolutionGap::SymbolTypechecked(fq)) => {
            assert_eq!(
                fq.module.as_ref(),
                "primitives",
                "the gap names the REAL abs module, never the phantom \
                     `user.primitives` child; got {fq:?}",
            );
            assert_eq!(fq.symbol.as_ref(), "nosuchfn");
        }
        other => panic!(
            "a loaded-module member miss must yield the honest abs-module gap \
                 (0571), got {other:?}",
        ),
    }

    // Control: the loaded member still resolves through the same arm.
    let (scheme, gap) = tf
        .env()
        .lookup(&tf.state, "primitives/known")
        .expect("lookup");
    assert!(scheme.is_some(), "the present member resolves");
    assert!(gap.is_none(), "a winning candidate carries no gap");
}

// spec: 08-modules §8.6.6 — a qualified reference whose absolute module is
// itself UNKNOWN to the session still surfaces the precise cross-module gap
// (the FIXME-0513 reorder must not swallow a genuine unknown-module gap).
#[test]
fn qualified_lookup_unknown_absolute_module_still_surfaces_gap() {
    let mut tf = tf();
    tf.set_current_module(ModuleFullPath::from("user"));

    let (scheme, gap) = tf.env().lookup(&tf.state, "ghost/foo").expect("lookup");
    assert!(scheme.is_none());
    assert!(
        matches!(
            gap,
            Some(cranelisp_types::ResolutionGap::SymbolTypechecked(_))
        ),
        "an unknown absolute module surfaces its own SymbolTypechecked gap, got {gap:?}",
    );
}

// spec: 08-modules §8.6.6; design/typecheck/typecheck.md §7.3 (defect 1082)
// — the member-absent gap names the module resolution probed: the written
// qualifier after one alias substitution, never the alias itself.
#[test]
fn qualified_member_miss_through_an_alias_gaps_on_the_aliased_module() {
    let mut tf = tf();
    seed_module(&mut tf, "z", vec![("known", Visibility::Public)]);
    tf.set_current_module(ModuleFullPath::from("user"));
    tf.module_aliases.insert(
        cranelisp_types::module_alias_key(&ModuleFullPath::from("user"), "zz"),
        cranelisp_types::ModuleAliasEntry::new(
            ModuleFullPath::from("z"),
            Visibility::Public,
            Span::SYNTHETIC,
        ),
    );

    let (scheme, gap) = tf.env().lookup(&tf.state, "zz/nope").expect("lookup");
    assert!(scheme.is_none(), "the missing member does not resolve");
    match gap {
        Some(cranelisp_types::ResolutionGap::SymbolTypechecked(fq)) => {
            assert_eq!(
                (fq.module.as_ref(), fq.symbol.as_ref()),
                ("z", "nope"),
                "the gap names the aliased module, not the written alias"
            );
        }
        other => panic!("a member miss yields its gap, got {other:?}"),
    }
}

// --- Builtin seeding in new modules ---

// spec: 08-modules §8.9 — new module is empty (Principle 17 amendment,
// FIXME 0193). Special forms at root `""`, not seeded.
#[test]
fn test_new_module_does_not_have_primitives() {
    let mut tf = tf();
    tf.set_current_module(ModuleFullPath::from("mymod"));
    assert!(
        tf.symbol_table().get("add-i64").is_none(),
        "add-i64 needs import"
    );
    assert!(tf.symbol_table().get("bind").is_none(), "bind needs import");
    assert!(
        tf.symbol_table().get("if").is_none(),
        "special forms at root \"\""
    );
    assert!(tf.symbol_table().get("Int").is_none(), "Int needs import");
}

// --- Fresh variable generation ---

// spec: pipeline-v3.md §3.4.3 — AtomicU32 TypeId allocation is monotonic
#[test]
fn test_fresh_var_ids_are_monotonic() {
    let tf = tf();
    let env = tf.env();
    let (_, id1) = env.fresh_var_id();
    let (_, id2) = env.fresh_var_id();
    let (_, id3) = env.fresh_var_id();
    assert!(id1 < id2);
    assert!(id2 < id3);
}

// spec: pipeline-v3.md §3.4.3 — fresh_var returns unique Var types
#[test]
fn test_fresh_var_returns_unique_vars() {
    let tf = tf();
    let env = tf.env();
    let v1 = env.fresh_var();
    let v2 = env.fresh_var();
    assert_ne!(v1, v2);
    assert!(matches!(v1, Type::Var(_)));
    assert!(matches!(v2, Type::Var(_)));
}

// -----------------------------------------------------------------
// Sprint 61 Wave 3 step 3e'' — H6 atomic `ensure_module_exists`
// -----------------------------------------------------------------
//
// These tests exercise the new `entry().or_insert_with(...)` +
// hoisted-seed implementation per /arch mini-review §3d''.
//
// Per `design/int/heisenbug-race-closure.md §3d''` Test authoring
// requirements (2): narrow regression guard for concurrent ensures
// on the same path — exactly one thread builds, others observe
// the pre-existing table intact.
//
// Tests use `TestFixture` which already populates `user` with
// special forms so the seed clone is non-trivial.

// Per Principle 17 amendment (FIXME 0193): `ensure_module_exists` creates
// an empty `SymbolTable`. Special forms live at root `""` only.
#[test]
fn ensure_module_exists_creates_empty_table() {
    let tf = tf();
    let path = ModuleFullPath::from("fresh-mod-a");
    assert!(
        tf.modules.get(&path).is_none(),
        "precondition: module absent"
    );
    tf.env().ensure_module_exists(&path);
    let guard = tf.modules.get(&path).expect("module must be present");
    assert!(
        guard.get("if").is_none(),
        "special forms not seeded (FIXME 0193) — live at root \"\""
    );
    assert!(
        guard.get("defn").is_none(),
        "special forms not seeded (FIXME 0193) — live at root \"\""
    );
    assert!(
        guard.get("Int").is_none(),
        "builtin types must NOT leak via ensure"
    );
}

#[test]
fn ensure_module_exists_on_populated_table_preserves_entries() {
    // Simulates the post-populate-then-ensure scenario that H6's
    // pre-fix code broke: another code path populated
    // `modules[helper]` with a real symbol; a concurrent
    // `ensure_module_exists(helper)` on the REPL thread must NOT
    // overwrite the table.
    let tf = tf();
    let path = ModuleFullPath::from("fresh-mod-b");

    // Pre-seed with a user-visible symbol (emulating what the
    // priority worker does in handle_typecheck_work_shared after
    // its own ensure + typecheck).
    tf.env().ensure_module_exists(&path);
    {
        let mut guard = tf.modules.get_mut(&path).unwrap();
        guard
            .declare(
                Symbol::from("helper-val"),
                crate::scheme::mono(Type::Int),
                vec![],
                None,
                0,
                CallableOrigin::Plain,
                Visibility::Public,
            )
            .unwrap();
    }

    // Second ensure — pre-fix, this OVERWROTE the populated table.
    // Post-fix, the `Entry::Occupied` path fires and the table is
    // left untouched.
    tf.env().ensure_module_exists(&path);

    let guard = tf.modules.get(&path).expect("module still present");
    assert!(
        guard.get("helper-val").is_some(),
        "pre-existing helper-val MUST NOT be overwritten by second ensure \
             (H6 regression guard — design/int/heisenbug-race-closure.md §8.3)"
    );
    // Per FIXME 0193: special forms NOT seeded into regular modules.
    assert!(
        guard.get("if").is_none(),
        "special forms live at root \"\", not seeded into regular modules"
    );
}

#[test]
fn ensure_module_exists_concurrent_same_path_emits_exactly_one_created() {
    // Stress the atomicity: spawn N threads each calling
    // `ensure_module_exists(same_path)` concurrently. Exactly one
    // Created emission, N-1 AlreadyPresent emissions, and the
    // table ends up present with special forms seeded.
    //
    // Observability: install a test-local counting hook on the
    // trace slot. Because `install_symbol_table_ensure_hook` is
    // backed by a `OnceLock` (process-global, first-install wins),
    // the hook may already be installed by a sibling test or a
    // higher-level binary run. To make the assertion robust to
    // test-execution order we spy via a dedicated atomic counter
    // keyed off the module path in the forwarding hook below.

    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering as AOrd};
    use std::thread;

    // Global counters: one per outcome, scoped to this test's path.
    static CREATED: AtomicUsize = AtomicUsize::new(0);
    static ALREADY_PRESENT: AtomicUsize = AtomicUsize::new(0);
    // Install a forwarding hook on first call. This is idempotent
    // on the OnceLock slot — subsequent tests' installs are
    // no-ops. Routing is keyed by a well-known path the test owns.
    fn test_counting_hook(
        module: &ModuleFullPath,
        outcome: crate::trace::SymbolTableEnsureOutcome,
    ) {
        if module.as_ref() == CONCURRENT_PATH {
            match outcome {
                crate::trace::SymbolTableEnsureOutcome::Created => {
                    CREATED.fetch_add(1, AOrd::Relaxed);
                }
                crate::trace::SymbolTableEnsureOutcome::AlreadyPresent => {
                    ALREADY_PRESENT.fetch_add(1, AOrd::Relaxed);
                }
            }
        }
    }
    const CONCURRENT_PATH: &str = "concurrent-ensure-path";
    crate::trace::install_symbol_table_ensure_hook(test_counting_hook);

    CREATED.store(0, AOrd::Relaxed);
    ALREADY_PRESENT.store(0, AOrd::Relaxed);

    // Concurrency test over `ensure_module_exists` only — needs no seeded
    // world (FIXME 0243 narrowing).
    let tf = Arc::new(tf());
    let path = ModuleFullPath::from(CONCURRENT_PATH);
    assert!(tf.modules.get(&path).is_none());

    const N: usize = 8;
    let barrier = Arc::new(std::sync::Barrier::new(N));
    let mut handles = Vec::with_capacity(N);
    for _ in 0..N {
        let tf_cl = tf.clone();
        let barrier_cl = barrier.clone();
        let path_cl = path.clone();
        handles.push(thread::spawn(move || {
            barrier_cl.wait();
            tf_cl.env().ensure_module_exists(&path_cl);
        }));
    }
    for h in handles {
        h.join().unwrap();
    }

    // Post-condition: the table is present and empty. Special forms
    // live at root `""` (FIXME 0193).
    let guard = tf.modules.get(&path).expect("module must be present");
    assert!(
        guard.get("if").is_none(),
        "special forms at root \"\", not seeded under concurrency"
    );

    // Sink invariants (only valid if our hook was the active
    // install — OnceLock ordering permitting). If another forwarding
    // hook had already won the install race in a prior test, the
    // counters stay at 0 and the invariant degrades to
    // "post-condition observed via the fixture". Guard with a
    // conditional assertion so the test remains deterministic
    // regardless of execution order.
    let created = CREATED.load(AOrd::Relaxed);
    let already = ALREADY_PRESENT.load(AOrd::Relaxed);
    if created + already > 0 {
        assert_eq!(
            created, 1,
            "exactly ONE Created emission for a concurrent ensure on the same \
                 path (H6 invariant — any >1 is the race signature). \
                 observed: created={created} already_present={already}"
        );
        assert_eq!(
            already,
            N - 1,
            "the other N-1 threads must each emit AlreadyPresent"
        );
    }
}

// -----------------------------------------------------------------
// Wave 3a-α redo Sub-D — Pattern B trait-home + chain-follow tests
// -----------------------------------------------------------------
//
// These tests guard Decision 45 (Pattern B) and Principle 17 (per-symbol
// chain-follow as THE navigation primitive) for `TraitImpl` writes and
// lookups. See `design/typecheck/traits.md §1.3` and
// `design/typecheck/typecheck.md §3.3`.

use cranelisp_types::{
    Defn, Expr, FQSymbol, FQTypeName, TraitDecl, TraitImpl, TraitName, TypeName,
};

/// Make a unary trait `T` over type parameter `a` with one method `op`
/// (`(Fn [a a] a)`). Used by Pattern B / chain-follow tests below.
fn make_unary_trait_decl(name: &str, method: &str) -> TraitDecl {
    crate::traits::test_helpers::parse_trait_decl(&format!(
        "(deftrait {name} ({method} [lhs rhs] self))"
    ))
}

/// Make a concrete `(impl T Int (defn op [lhs rhs] (add-i64 lhs rhs)))`.
fn make_int_op_impl(trait_name: &str, method: &str) -> TraitImpl {
    TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            None,
            TraitName::from(trait_name),
            ReferenceScope::Enclosing,
        ),
        target: cranelisp_types::TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from(method),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("lhs"), None), (Symbol::from("rhs"), None)],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("add-i64"), Span::SYNTHETIC)),
                    args: vec![
                        Expr::var(Symbol::from("lhs"), Span::SYNTHETIC),
                        Expr::var(Symbol::from("rhs"), Span::SYNTHETIC),
                    ],
                    span: Span::SYNTHETIC,
                    resolved_call: None,
                    inferred_type: None,
                },
                span: Span::SYNTHETIC,
            }],
            visibility: Visibility::Public,
            span: Span::SYNTHETIC,
        }],
        span: Span::SYNTHETIC,
    }
}

// spec: arch Decision 45 Pattern B + slice §1.A α15 — `ModuleEntry::TraitImpl`
// writes target the trait's defining module H, NOT the writer's module M.
// Set up: trait T declared in H; M imports T from H; register impl from M's
// perspective; assert the impl entry lands in H's symbol table and is
// absent from M's.
#[test]
fn test_trait_impl_write_lands_in_trait_home_not_writer() {
    let mut tf = tf_prims();

    // Need primitives imported into M so the impl body (`add-i64`) and
    // the bare type name `Int` are resolvable.
    let home = ModuleFullPath::from("home_h");
    let writer = ModuleFullPath::from("writer_m");

    // 1. Declare trait T in H.
    tf.set_current_module(home.clone());
    seed_glob_import(&mut tf, &ModuleFullPath::from("primitives"));
    tf.register_trait_decl_self(&make_unary_trait_decl("PatternBTrait", "pb-op"))
        .unwrap();

    // 2. Switch to writer M; import T from H + primitives glob.
    tf.set_current_module(writer.clone());
    seed_glob_import(&mut tf, &ModuleFullPath::from("primitives"));
    seed_specific_import(&mut tf, &home, &["PatternBTrait", "pb-op"]);

    // Sanity: M sees T via Import binding (terminal resolves to TraitDecl in H).
    let (_term, term_home) = tf
        .env()
        .resolve_terminal_entry_and_home(&writer, "PatternBTrait")
        .expect("M's Import of PatternBTrait should chain-follow to H");
    assert_eq!(
        term_home, home,
        "chain-follow of `PatternBTrait` from writer M should land at trait home H"
    );

    // 3. Register impl from M's perspective.
    tf.register_trait_impl_self(&make_int_op_impl("PatternBTrait", "pb-op"))
        .unwrap();

    // 4. Assert ModuleEntry::TraitImpl lands in H, not M.
    let expected_key = Symbol::from("impl$primitives/Int$home_h/PatternBTrait");

    let home_table = tf
        .modules
        .get(&home)
        .expect("H's symbol table should exist");
    let h_entry = home_table.get(expected_key.as_ref());
    assert!(
        matches!(
            h_entry.map(|binding| &binding.declaration),
            Some(cranelisp_types::Decl::ImplShell(_))
        ),
        "Pattern B: TraitImpl MUST be written to H (trait's home), \
             key `{expected_key}`; got {h_entry:?}"
    );
    if let Some(cranelisp_types::Decl::ImplShell(shell)) = h_entry.map(|b| &b.declaration) {
        assert_eq!(
            shell.trait_name.module, home,
            "trait_name FQ module should be H"
        );
        assert_eq!(shell.trait_name.name.as_ref(), "PatternBTrait");
        assert_eq!(
            shell.impl_type.module.as_ref(),
            "primitives",
            "Int resolves to primitives"
        );
        assert_eq!(shell.impl_type.name.as_ref(), "Int");
    }
    drop(home_table);

    // Negative: writer M's table MUST NOT contain ANY TraitImpl entry
    // for PatternBTrait — and no synthetic `impl$...$home_h/PatternBTrait`
    // key in particular.
    let writer_table = tf
        .modules
        .get(&writer)
        .expect("M's symbol table should exist");
    assert!(
        writer_table.get(expected_key.as_ref()).is_none(),
        "Pattern A regression: TraitImpl MUST NOT appear in writer module M's table"
    );
    for (key, entry) in writer_table.all_symbols() {
        if let cranelisp_types::Decl::ImplShell(shell) = &entry.declaration {
            panic!(
                "writer M contains an unexpected TraitImpl entry `{key}` for trait `{}` \
                     — Pattern B requires it to live in the trait's home module H, not M",
                shell.trait_name
            );
        }
    }
}

// spec: arch Decision 45 + Principle 17 + slice §1.A α5/α6/α7 — impl
// resolution uses per-symbol chain-follow on `Import`/`Reexport`
// bindings to find the trait's home, then probes ONLY that one module
// for the synthetic `impl$...` key. No universe scan, no closure walk.
//
// Set up a re-export chain: L declares trait T; M imports T from L and
// re-exports it; N imports T from M (so N's binding is an `Import`
// pointing at M's `Reexport` pointing at L's `TraitDecl`). Place the
// impl at L (trait's home, per Pattern B). Place "decoy" TraitImpl
// entries in two unrelated modules (D1 and D2) that a universe scan
// would erroneously pick up. From N's view, `has_impl_with_state(T,
// Int)` MUST return true (chain-follow finds the L-resident impl), and
// the decoys MUST be ignored.
#[test]
fn test_impl_resolution_chain_follows_not_universe_scans() {
    let mut tf = tf_prims();

    let l = ModuleFullPath::from("chain_l");
    let m = ModuleFullPath::from("chain_m");
    let n = ModuleFullPath::from("chain_n");
    let d1 = ModuleFullPath::from("decoy_d1");
    let d2 = ModuleFullPath::from("decoy_d2");

    // 1. L declares trait T (with primitives glob so the impl body
    //    can resolve add-i64).
    tf.set_current_module(l.clone());
    seed_glob_import(&mut tf, &ModuleFullPath::from("primitives"));
    tf.register_trait_decl_self(&make_unary_trait_decl("ChainTrait", "ch-op"))
        .unwrap();
    // L also owns the impl — write from L's perspective (Pattern B:
    // chain-follow is depth-zero because writer == trait home).
    tf.register_trait_impl_self(&make_int_op_impl("ChainTrait", "ch-op"))
        .unwrap();

    // 2. M imports T from L AND re-exports it. We construct the
    //    `Reexport` entry directly (matches what `register_exports`
    //    builds in the prod pipeline).
    tf.set_current_module(m.clone());
    seed_specific_import(&mut tf, &l, &["ChainTrait"]);
    // Overwrite the `Import` with a `Reexport` on M so N's import sees
    // a `Reexport` edge — the chain becomes N(Import) → M(Reexport) → L(TraitDecl).
    tf.symbol_table_mut()
        .expose_candidate(
            Symbol::from("ChainTrait"),
            FQSymbol {
                module: l.clone(),
                symbol: Symbol::from("ChainTrait"),
            },
            Visibility::Public,
        )
        .unwrap();

    // 3. N imports T from M.
    tf.set_current_module(n.clone());
    seed_specific_import(&mut tf, &m, &["ChainTrait"]);

    // Sanity: from N, chain-follow lands at L (the trait's home).
    let (_term, home_via_n) = tf
        .env()
        .resolve_terminal_entry_and_home(&n, "ChainTrait")
        .expect("chain-follow from N should reach L");
    assert_eq!(
        home_via_n, l,
        "chain-follow of `ChainTrait` from N must terminate at L (chain length 2)"
    );

    // 4. Place decoy TraitImpl entries in D1 and D2. A universe scan
    //    would erroneously match these; chain-follow MUST ignore them
    //    because it probes ONLY the trait's home (L).
    for decoy_path in [&d1, &d2] {
        // Ensure the module exists so a write succeeds.
        tf.env().ensure_module_exists(decoy_path);
        let mut tbl = tf
            .modules
            .get_mut(decoy_path)
            .expect("decoy module just ensured");
        let decoy = cranelisp_types::WrittenTraitImpl::new(
            cranelisp_types::FQTraitName::new(decoy_path.clone(), TraitName::from("ChainTrait")),
            FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("Int")),
            decoy_path.clone(),
            vec![cranelisp_types::ImplMethod {
                name: Symbol::from("ch-op"),
                source: cranelisp_types::ImplMethodSource::Written,
            }],
            Visibility::Public,
            Symbol::from("ChainTrait.Int"),
        );
        tbl.stage_trait_impl_shell(&decoy).unwrap().commit();
    }

    // 5. From N's view, has_impl_with_state MUST find the L-resident
    //    impl via chain-follow (positive). The decoy entries are
    //    structurally identical but live in unrelated modules; if the
    //    resolver were doing a universe scan it would still find one,
    //    so the positive does not by itself prove chain-follow. The
    //    negative below tightens the assertion.
    let n_state = CheckState::new(n.clone());
    let env = tf.env();
    assert!(
        env.has_impl_with_state(
            &n_state,
            &TraitName::from("ChainTrait"),
            &TypeName::from("Int")
        ),
        "impl resolution from N should chain-follow N → M → L and find the L-resident impl"
    );

    // Negative: lookup against a trait name that DOES NOT have an
    // import binding in N MUST return false. If the resolver were
    // doing a universe scan over `self.modules`, the decoys (whose
    // synthetic key embeds `chain_l/ChainTrait`) could be matched by
    // name alone; chain-follow refuses because the starting module N
    // has no `UnknownTrait` binding to follow.
    assert!(
        !env.has_impl_with_state(
            &n_state,
            &TraitName::from("UnknownTrait"),
            &TypeName::from("Int")
        ),
        "no `UnknownTrait` import in N → chain-follow must fail and decoys MUST NOT be matched \
             (a universe scan would falsely hit the decoy entries)"
    );

    // Negative: probing the writer module N directly for the synthetic
    // impl key MUST find nothing — the entry lives in L only.
    let n_table = tf.modules.get(&n).expect("N's symbol table should exist");
    let impl_key = cranelisp_types::trait_impl_key(
        &FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("Int")),
        &cranelisp_types::FQTraitName::new(l.clone(), TraitName::from("ChainTrait")),
    );
    assert!(
        n_table.get(impl_key.as_ref()).is_none(),
        "N's symbol table MUST NOT carry the impl entry (it lives in L per Pattern B)"
    );
}

// spec: 08-modules §8.6.4 prelude-as-implicit-import + arch Decision 45 +
// FIXME 0315 — trait-method dispatch + impl discovery fall back to the
// implicit-prelude fallback. A bare operator (`+`) backed by a
// prelude `deftrait Num` + `impl Num Int` must resolve from a user
// module that does NOT import the trait, GATED on the per-module
// prelude-fallback bit. With the bit OFF (prelude refusal / selective
// import), resolution must fail — proving the fallback is the bit, not a
// name-key.
#[test]
fn test_trait_method_dispatch_falls_back_to_prelude_outer_scope() {
    let mut tf = tf_prims();

    let prelude = ModuleFullPath::from("prelude");
    let user = ModuleFullPath::from("user");

    // 1. Prelude declares trait `Num` (method `+`) and `impl Num Int`.
    //    Glob primitives into prelude so the impl body (`add-i64`) and
    //    the bare type name `Int` resolve there.
    tf.set_current_module(prelude.clone());
    seed_glob_import(&mut tf, &ModuleFullPath::from("primitives"));
    tf.register_trait_decl_self(&make_unary_trait_decl("Num", "+"))
        .unwrap();
    tf.register_trait_impl_self(&make_int_op_impl("Num", "+"))
        .unwrap();

    // 2. Switch to `user`. It does NOT import `Num` — the only path to
    //    the trait is the implicit-prelude fallback. Prove the
    //    pre-fallback state first: with the bit OFF, the bare `+` is
    //    invisible (this is the regression FIXME 0315 captured).
    tf.set_current_module(user.clone());
    assert!(
        tf.method_to_trait(&Symbol::from("+")).is_none(),
        "bit OFF: bare `+` must not resolve to a trait without an explicit \
             import or the prelude fallback"
    );
    assert!(
        !tf.has_impl(&TraitName::from("Num"), &TypeName::from("Int")),
        "bit OFF: `impl Num Int` lives in prelude and must be invisible \
             without the fallback"
    );

    // 3. Turn the prelude-fallback bit ON for `user` (what
    //    `inject_prelude_if_needed` does for an ordinary entry module).
    tf.prelude_fallback.insert(user.clone(), true);

    // method→trait origin now resolves via the prelude fallback.
    assert_eq!(
        tf.method_to_trait(&Symbol::from("+")),
        Some(TraitName::from("Num")),
        "bit ON: bare `+` resolves to prelude trait `Num` via the prelude fallback"
    );
    // impl discovery now finds the prelude-resident `impl Num Int`.
    assert!(
        tf.has_impl(&TraitName::from("Num"), &TypeName::from("Int")),
        "bit ON: `impl Num Int` is discovered through the prelude fallback"
    );

    // Full dispatch of `(+ Int Int)` resolves (the FIXME 0315 repro).
    let resolved = tf
        .try_resolve_trait_method_self(
            &Symbol::from("+"),
            &crate::traits::test_helpers::method_type(&[Type::Int, Type::Int]),
            Span::SYNTHETIC,
        )
        .expect("dispatch must not error")
        .expect("`(+ Int Int)` must resolve to a ResolvedCall via prelude");
    // The dispatch to the prelude's `Num` impl for Int proves the prelude
    // trait and impl were both discovered through the fallback.
    match resolved {
        cranelisp_types::ResolvedCall::TraitMethod {
            trait_name,
            impl_type,
            ..
        } => {
            assert_eq!(trait_name.module.as_ref(), "prelude");
            assert_eq!(impl_type.name.as_ref(), "Int");
        }
        other => panic!("expected the prelude's Num impl for Int; got {other:?}"),
    }
}

// spec: arch Principle 17 + slice §1.A α1/α2/α3 — short-name lookup is
// current-module-only. If `foo` is absent from the current module's
// symbol table, the lookup fails — no fallback to primitives, no
// closure walk, no universe scan. With a `(import [M [foo]])` binding
// in N, the same lookup chain-follows the per-symbol Import edge to M.
#[test]
fn test_short_name_lookup_is_current_module_only() {
    let mut tf = tf();

    let m = ModuleFullPath::from("home_m");
    let n = ModuleFullPath::from("consumer_n");

    // 1. Register a TypeDef for `Foo` in M.
    tf.set_current_module(m.clone());
    tf.register_type_def_self(
        &TypeName::from("Foo"),
        &None,
        &[],
        &[cranelisp_types::ConstructorDef {
            name: Symbol::from("MkFoo"),
            docstring: None,
            fields: vec![],
            span: Span::SYNTHETIC,
        }],
        Visibility::Public,
        Span::SYNTHETIC,
    )
    .unwrap();

    // 2. From N (no import of M.Foo), short-name lookup of Foo MUST fail.
    tf.set_current_module(n.clone());
    let result_no_import = tf
        .env()
        .lookup_type_def_in_module(&n, &TypeName::from("Foo"));
    assert!(
        result_no_import.is_none(),
        "current-module-only short-name lookup MUST fail when `Foo` is not bound in N \
             (Principle 17: no fallback, no closure walk, no universe scan)"
    );

    // Negative: also confirm that short-name `lookup` (Scheme variant)
    // does not silently chain into M.
    let n_state = CheckState::new(n.clone());
    assert!(
        tf.env()
            .lookup(&n_state, "Foo")
            .expect("lookup")
            .0
            .is_none(),
        "Scheme-flavoured lookup of `Foo` from N MUST also fail without an Import"
    );

    // 3. Now inject a per-symbol Import binding into N for M.Foo.
    //    Manual insert mirrors what `register_imports` would build for
    //    a Specific import (TypeDef entries are public-by-default here).
    tf.symbol_table_mut()
        .expose_candidate(
            Symbol::from("Foo"),
            FQSymbol {
                module: m.clone(),
                symbol: Symbol::from("Foo"),
            },
            Visibility::Private,
        )
        .unwrap();

    // 4. The same short-name lookup now chain-follows N(Import) → M(TypeDef)
    //    and succeeds — reach is per-binding, not per-resolver.
    let result_after_import = tf
        .env()
        .lookup_type_def_in_module(&n, &TypeName::from("Foo"));
    assert!(
        result_after_import.is_some(),
        "after injecting `ModuleEntry::Import {{ source: M/Foo }}` into N, \
             chain-follow should resolve `Foo` to M's TypeDef"
    );
    let info = result_after_import.unwrap();
    assert_eq!(info.name.module, m, "resolved Foo's FQ module should be M");
    assert_eq!(info.name.name.as_ref(), "Foo");
}

// spec: 03-types §3.5.1 — instantiation must rename bound vars apart from
// the scheme's own bound vars even when the fresh-var counter has NOT been
// advanced past them (FIXME 0279/0295 cross-module instantiation collision).
//
// The scheme `forall t1. (Fn [t1] t1)` (an imported polymorphic identity)
// instantiated while `next_id == 1` previously built the identity self-map
// `{1 -> Var(1)}`, which made `apply` recurse forever (compiler stack
// overflow). The collision-free `fresh_instantiation_subst` must produce a
// genuinely fresh, NON-colliding var instead.
#[test]
fn test_instantiate_no_self_map_when_counter_collides() {
    use std::collections::HashMap;
    let tf = tf();
    // Force the counter to collide with the scheme's bound var id (1).
    tf.set_next_id(1);

    let scheme = Scheme {
        type_vars: vec![1],
        constraints: HashMap::new(),
        ty: Type::Fn(vec![Type::Var(1)], Box::new(Type::Var(1))),
    };

    // Must terminate (no overflow) and produce a fresh, non-colliding var.
    let inst = tf.instantiate_scheme(&scheme);
    match inst {
        Type::Fn(params, ret) => {
            assert_eq!(params.len(), 1);
            let pv = match (&params[0], &*ret) {
                (Type::Var(a), Type::Var(b)) if a == b => *a,
                other => panic!("expected (Fn [tN] tN) with one shared var, got {other:?}"),
            };
            assert_ne!(
                pv, 1,
                "instantiated var must be renamed apart from the scheme's bound var (no self-map)"
            );
        }
        other => panic!("expected a function type, got {other}"),
    }
}

// --- S78 §2.7: implicit-prelude fallback ---

/// Seed a public value `name` (a zero-arg `UserFn` of type `Int`) into
/// module `path`. Returns the fixture to the previously-current module is
/// the caller's job.
fn seed_value(tf: &mut TestFixture, path: &str, name: &str) {
    tf.set_current_module(ModuleFullPath::from(path));
    tf.symbol_table_mut()
        .declare(
            Symbol::from(name),
            crate::scheme::mono(Type::Int),
            vec![],
            None,
            0,
            CallableOrigin::Plain,
            Visibility::Public,
        )
        .unwrap();
}

/// Turn the prelude-fallback bit ON for `module`.
fn set_fallback_on(tf: &TestFixture, module: &str) {
    tf.prelude_fallback
        .insert(ModuleFullPath::from(module), true);
}

// spec: 08-modules §8.6.4 / §8.8.1 — the implicit prelude is an implicit
// `(import [prelude [*]])`, resolved via the prelude fallback (not an
// "outer scope"). With the fallback bit ON, a bare name absent from module
// M's own table resolves against the `prelude` module's table (value/scheme path).
#[test]
fn prelude_fallback_resolves_bare_value_when_bit_on() {
    let mut tf = tf();
    // prelude defines `map`; M does not.
    seed_value(&mut tf, "prelude", "map");
    let m = ModuleFullPath::from("app");
    tf.set_current_module(m.clone());
    set_fallback_on(&tf, "app");

    let state = CheckState::new(m.clone());
    let (scheme, _gap) = tf.env().lookup(&state, "map").expect("lookup");
    assert!(
        scheme.is_some(),
        "bare `map` must resolve via the prelude fallback when the bit is ON"
    );
}

// spec: 08-modules §8.6.4 — bit OFF ⇒ no implicit prelude fallback. A
// module that refuses/references prelude (or simply has the bit unset)
// does NOT see prelude names by bare reference.
#[test]
fn prelude_fallback_absent_when_bit_off() {
    let mut tf = tf();
    seed_value(&mut tf, "prelude", "map");
    let m = ModuleFullPath::from("app_off");
    tf.set_current_module(m.clone());
    // No `set_fallback_on` — bit is absent (== OFF).

    let state = CheckState::new(m.clone());
    let (scheme, _gap) = tf.env().lookup(&state, "map").expect("lookup");
    assert!(
        scheme.is_none(),
        "bare `map` must NOT resolve when the prelude-fallback bit is OFF/absent"
    );
}

// spec: 08-modules §8.6.1, §8.6.4 — module and implicit-prelude declarations
// with distinct terminal identities coexist as candidates.
#[test]
fn prelude_fallback_unions_local_and_prelude_candidates() {
    let mut tf = tf();
    seed_value(&mut tf, "prelude", "map");
    let m = ModuleFullPath::from("app_shadow");
    seed_value(&mut tf, "app_shadow", "map");
    tf.set_current_module(m.clone());
    set_fallback_on(&tf, "app_shadow");

    let state = CheckState::new(m.clone());
    let mut candidates: Vec<String> = tf
        .env()
        .scope_resolve_candidates(&state, "map", Span::SYNTHETIC)
        .expect("both candidate sources resolve")
        .into_iter()
        .map(|resolved| resolved.canonical.to_string())
        .collect();
    candidates.sort();
    assert_eq!(candidates, ["app_shadow/map", "prelude/map"]);
}

// spec: 08-modules §8.6.4 — the DEF-EVENT routes through the shared
// `check_binding_addition` predicate (FIXME 0516). A `defn` whose bare name
// is already bound by an explicit import in the current module is a
// compile-time collision; the diagnostic names the FQ remedy.
#[test]
fn local_definition_may_coexist_with_import_candidate() {
    let mut tf = tf();
    // M defines `measure`; N imports it, then N tries to define it locally.
    seed_value(&mut tf, "m", "measure");
    let n = ModuleFullPath::from("n");
    tf.set_current_module(n.clone());
    tf.symbol_table_mut()
        .expose_candidate(
            Symbol::from("measure"),
            FQSymbol {
                module: ModuleFullPath::from("m"),
                symbol: Symbol::from("measure"),
            },
            Visibility::Private,
        )
        .unwrap();
    tf.symbol_table_mut()
        .declare(
            Symbol::from("measure"),
            crate::scheme::mono(Type::Int),
            vec![],
            None,
            0,
            CallableOrigin::Plain,
            Visibility::Public,
        )
        .expect("local binding and import candidate coexist");
    assert_eq!(
        tf.symbol_table()
            .name_candidates(&Symbol::from("measure"))
            .len(),
        2
    );
}

// spec: 08-modules §8.6.4 — the module's OWN prior definition is ordinary
// redefinition (the shared predicate's Def-over-Def arm returns Ok).
#[test]
fn symbol_table_allows_own_redefinition() {
    let mut tf = tf();
    let m = ModuleFullPath::from("appredef");
    seed_value(&mut tf, "appredef", "measure");
    tf.set_current_module(m.clone());
    tf.symbol_table_mut()
        .declare(
            Symbol::from("measure"),
            crate::scheme::mono(Type::Int),
            vec![],
            None,
            0,
            CallableOrigin::Plain,
            Visibility::Public,
        )
        .expect("redefining the module's own prior def is allowed");
}

// spec: 08-modules §8.6.4 — primitives reach user code VIA prelude's
// re-export, resolved THROUGH the fallback (not a name-key). prelude holds
// an `Import` edge to a primitive; a bare reference in M falls back to
// prelude, then chain-follows the re-export to the canonical entry.
#[test]
fn prelude_fallback_chain_follows_reexport_to_primitive() {
    let mut tf = tf();
    // `prims` defines the canonical `add-i64`.
    seed_value(&mut tf, "prims", "add-i64");
    // prelude re-exports it (an Import edge, like `(export [prims [*]])`).
    tf.set_current_module(ModuleFullPath::from("prelude"));
    tf.symbol_table_mut()
        .expose_candidate(
            Symbol::from("add-i64"),
            FQSymbol {
                module: ModuleFullPath::from("prims"),
                symbol: Symbol::from("add-i64"),
            },
            Visibility::Public,
        )
        .unwrap();
    let m = ModuleFullPath::from("app_prim");
    tf.set_current_module(m.clone());
    set_fallback_on(&tf, "app_prim");

    // Value path: the scheme is extracted by chain-following prelude's
    // Import edge to the canonical `prims/add-i64` Def.
    let state = CheckState::new(m.clone());
    let (scheme, _gap) = tf.env().lookup(&state, "add-i64").expect("lookup");
    assert!(
        scheme.is_some(),
        "bare `add-i64` must resolve through the prelude re-export chain via the fallback"
    );

    // Entry path: chain-follows to the terminal canonical Def in `prims`.
    let entry = tf
        .env()
        .resolve_entry_scoped(&state, "add-i64")
        .expect("add-i64 resolves to its terminal entry");
    assert!(
        entry.callable().is_some(),
        "fallback + chain-follow must land on the canonical primitive Def, not the Import edge"
    );
}

// spec: 08-modules §8.6.6 — an explicit `mod/sym`-qualified reference names
// its module directly and MUST NOT fall back to prelude. Even with the bit
// ON, `prelude/absent` for a name prelude does not define stays unresolved
// (no fallback re-entry), and a qualified name to a module that lacks the
// symbol does not get rescued by prelude.
#[test]
fn prelude_fallback_qualified_never_falls_back() {
    let mut tf = tf();
    // prelude defines `helper`; module `other` does NOT.
    seed_value(&mut tf, "prelude", "helper");
    seed_module(
        &mut tf,
        "other",
        vec![("something_else", Visibility::Public)],
    );
    let m = ModuleFullPath::from("app_qual");
    tf.set_current_module(m.clone());
    set_fallback_on(&tf, "app_qual");

    // Qualified `other/helper` must NOT be rescued by the prelude fallback —
    // it names `other` directly, and `other` has no `helper`.
    let result = tf
        .resolve_qualified(&ModuleFullPath::from("other"), "helper")
        .unwrap();
    assert!(
        result.is_none(),
        "qualified `other/helper` must not fall back to prelude (qualified names never fall back)"
    );
}

// spec: 08-modules §8.6.4 — the prelude module itself does not fall back
// onto itself (no self-referential fallback). A bare miss in `prelude`
// with the bit (hypothetically) ON does not loop.
#[test]
fn prelude_module_does_not_fall_back_onto_itself() {
    let mut tf = tf();
    tf.set_current_module(ModuleFullPath::from("prelude"));
    // Even with the bit ON for prelude (which int never sets), a bare miss
    // must not recurse onto prelude again.
    tf.prelude_fallback
        .insert(ModuleFullPath::from("prelude"), true);

    let state = CheckState::new(ModuleFullPath::from("prelude"));
    let (scheme, _gap) = tf
        .env()
        .lookup(&state, "definitely_absent")
        .expect("lookup");
    assert!(scheme.is_none(), "prelude must not fall back onto itself");
}

// spec: 08-modules §8.6.4 — the `resolve`-family chokepoint (resolve_type)
// also falls back: a bare TYPE name absent from M resolves against prelude
// when the bit is ON, and does not when OFF.
#[test]
fn prelude_fallback_resolves_bare_type_via_resolve_family() {
    use cranelisp_types::TypeName;
    let mut tf = tf();
    // prelude defines a nullary ADT `Maybe`.
    tf.set_current_module(ModuleFullPath::from("prelude"));
    tf.register_type_def_self(
        &TypeName::from("Maybe"),
        &None,
        &[],
        &[cranelisp_types::ConstructorDef {
            name: Symbol::from("Nothing"),
            docstring: None,
            fields: vec![],
            span: Span::SYNTHETIC,
        }],
        Visibility::Public,
        Span::SYNTHETIC,
    )
    .unwrap();

    let m = ModuleFullPath::from("app_type");
    tf.set_current_module(m.clone());

    // Bit OFF: bare `Maybe` does not resolve from M.
    let state = CheckState::new(m.clone());
    assert!(
        tf.env()
            .resolve_type(&state, &TypeName::from("Maybe"), Span::SYNTHETIC)
            .is_err(),
        "bare type `Maybe` must NOT resolve via resolve_type when the bit is OFF"
    );

    // Bit ON: bare `Maybe` resolves to prelude's TypeDef.
    set_fallback_on(&tf, "app_type");
    let resolved = tf
        .env()
        .resolve_type(&state, &TypeName::from("Maybe"), Span::SYNTHETIC)
        .expect("bare type `Maybe` resolves via the prelude fallback when the bit is ON");
    assert_eq!(
        resolved.module.as_ref(),
        "prelude",
        "Maybe's home is prelude"
    );
}

// --- S78 §2 / `/review` I-1: prelude private-symbol visibility ---
//
// The implicit-prelude fallback exposes only PUBLIC prelude bindings as
// bare names in a user module. A Private top-level def in prelude's own
// table must NOT be bare-reachable through the fallback (a future private
// prelude helper would otherwise silently leak into every user module's
// bare-name scope). PUBLIC prelude re-exports stay reachable (regression
// guard). Covered across BOTH the value/`resolve`-family path and the
// trait/chain-follow path.

/// Seed a value `name` with explicit `vis` into module `path`.
fn seed_value_vis(tf: &mut TestFixture, path: &str, name: &str, vis: Visibility) {
    tf.set_current_module(ModuleFullPath::from(path));
    tf.symbol_table_mut()
        .declare(
            Symbol::from(name),
            crate::scheme::mono(Type::Int),
            vec![],
            None,
            0,
            CallableOrigin::Plain,
            vis,
        )
        .unwrap();
}

// spec: 08-modules §8.7.3 — a PRIVATE prelude def is NOT reachable as a
// bare name from a user module, even with the fallback bit ON. Value path
// (`lookup`) AND entry path (`resolve_entry_scoped`) both miss.
#[test]
fn prelude_private_def_not_bare_reachable_value_path() {
    let mut tf = tf();
    // prelude has a PRIVATE helper `secret` (top-level defns default Private).
    seed_value_vis(&mut tf, "prelude", "secret", Visibility::Private);
    let m = ModuleFullPath::from("app_priv");
    tf.set_current_module(m.clone());
    set_fallback_on(&tf, "app_priv");

    let state = CheckState::new(m.clone());
    let (scheme, _gap) = tf.env().lookup(&state, "secret").expect("lookup");
    assert!(
        scheme.is_none(),
        "a PRIVATE prelude def must NOT resolve as a bare name (I-1 visibility leak)"
    );
    assert!(
        tf.env().resolve_entry_scoped(&state, "secret").is_none(),
        "a PRIVATE prelude def must NOT resolve via the entry chokepoint either"
    );
}

// spec: 08-modules §8.7.3 — a PRIVATE prelude def must not SHADOW a user
// module's own binding of the same name. With both a private prelude
// `helper` and the user's own public `helper`, the bare name resolves to
// the USER's binding (inner scope), never the private prelude one.
#[test]
fn prelude_private_def_does_not_shadow_user_binding() {
    let mut tf = tf();
    seed_value_vis(&mut tf, "prelude", "helper", Visibility::Private);
    let m = ModuleFullPath::from("app_own");
    seed_value(&mut tf, "app_own", "helper"); // user's own PUBLIC helper
    tf.set_current_module(m.clone());
    set_fallback_on(&tf, "app_own");

    let state = CheckState::new(m.clone());
    let entry = tf
        .env()
        .resolve_entry_scoped(&state, "helper")
        .expect("user's own `helper` resolves (inner scope)");
    // The user's own canonical Def wins; the private prelude binding is
    // neither returned nor consulted (inner hit before the fallback).
    let (_, home) = tf
        .env()
        .resolve_terminal_entry_scoped(&state, "helper")
        .expect("terminal resolves to the user's binding");
    assert_eq!(
        home, m,
        "bare `helper` resolves to the user module, not prelude"
    );
    assert!(entry.callable().is_some());
}

// spec: 08-modules §8.7.3 (regression guard for the I-1 fix) — a PUBLIC
// prelude re-export stays reachable through the fallback; the public-only
// filter must NOT regress the legitimate case. prelude PUBLICLY re-exports
// `prims/add-i64`; bare `add-i64` in a user module resolves through the
// fallback + chain-follow to the canonical primitive Def.
#[test]
fn prelude_public_reexport_still_reachable_after_visibility_fix() {
    let mut tf = tf();
    seed_value(&mut tf, "prims", "add-i64"); // canonical, public
    tf.set_current_module(ModuleFullPath::from("prelude"));
    tf.symbol_table_mut()
        .expose_candidate(
            Symbol::from("add-i64"),
            FQSymbol {
                module: ModuleFullPath::from("prims"),
                symbol: Symbol::from("add-i64"),
            },
            Visibility::Public,
        )
        .unwrap();
    let m = ModuleFullPath::from("app_pub");
    tf.set_current_module(m.clone());
    set_fallback_on(&tf, "app_pub");

    let state = CheckState::new(m.clone());
    assert!(
        tf.env()
            .lookup(&state, "add-i64")
            .expect("lookup")
            .0
            .is_some(),
        "a PUBLIC prelude re-export must stay reachable (no I-1 over-filter)"
    );
    let entry = tf
        .env()
        .resolve_entry_scoped(&state, "add-i64")
        .expect("public re-export resolves to its terminal Def");
    assert!(entry.callable().is_some());
}

// spec: 08-modules §8.7.3 — a PRIVATE prelude TYPE is NOT bare-reachable via
// the `resolve`-family chokepoint (resolve_type), even with the bit ON; a
// PUBLIC prelude type IS. Guards the post-filter on the `cranelisp_types::
// resolve` retry path.
#[test]
fn prelude_private_type_not_reachable_via_resolve_family() {
    use cranelisp_types::TypeName;
    let mut tf = tf();
    // prelude defines a PRIVATE nullary ADT `Hidden`.
    tf.set_current_module(ModuleFullPath::from("prelude"));
    tf.register_type_def_self(
        &TypeName::from("Hidden"),
        &None,
        &[],
        &[cranelisp_types::ConstructorDef {
            name: Symbol::from("HiddenCtor"),
            docstring: None,
            fields: vec![],
            span: Span::SYNTHETIC,
        }],
        Visibility::Private,
        Span::SYNTHETIC,
    )
    .unwrap();

    let m = ModuleFullPath::from("app_hidden");
    tf.set_current_module(m.clone());
    set_fallback_on(&tf, "app_hidden");

    let state = CheckState::new(m.clone());
    assert!(
        tf.env()
            .resolve_type(&state, &TypeName::from("Hidden"), Span::SYNTHETIC)
            .is_err(),
        "a PRIVATE prelude type must NOT resolve via resolve_type through the fallback (I-1)"
    );
}

// spec: 08-modules §8.7.3 — a PRIVATE prelude `deftrait`'s method is NOT
// discoverable as a bare operator through the trait/chain-follow fallback
// (`resolve_terminal_entry_scoped` → `method_to_trait`). A PUBLIC
// prelude trait's method IS (regression guard).
#[test]
fn prelude_private_trait_method_not_reachable() {
    let mut tf = tf();

    // PUBLIC prelude trait `PubT` with method `pub-op` — reachable.
    tf.set_current_module(ModuleFullPath::from("prelude"));
    tf.register_trait_decl_self(&make_unary_trait_decl("PubT", "pub-op"))
        .unwrap();
    // PRIVATE prelude trait `PrivT` with method `priv-op` — NOT reachable.
    let mut priv_decl = make_unary_trait_decl("PrivT", "priv-op");
    priv_decl.visibility = Visibility::Private;
    tf.register_trait_decl_self(&priv_decl).unwrap();

    let m = ModuleFullPath::from("app_trait");
    tf.set_current_module(m.clone());
    set_fallback_on(&tf, "app_trait");

    let state = CheckState::new(m.clone());
    let env = tf.env();
    assert_eq!(
        env.method_to_trait_with_state(&state, &Symbol::from("pub-op"))
            .map(|(tn, _)| tn),
        Some(TraitName::from("PubT")),
        "a PUBLIC prelude trait's method must resolve via the trait fallback"
    );
    // D2 (§7.0.1): the method reference carries its trait's HOME module — the
    // `trait_origin` module, NOT discarded. `PubT` was registered in `prelude`,
    // so `pub-op`'s home is `prelude`. This is the datum `try_resolve_trait_method`
    // roots the impl lookup at (instead of re-resolving the bare trait name,
    // which fails under a method-only import).
    assert_eq!(
        env.method_to_trait_with_state(&state, &Symbol::from("pub-op"))
            .map(|(_, home)| home),
        Some(ModuleFullPath::from("prelude")),
        "D2 — the method must carry its trait's HOME module (trait_origin), \
             not just the bare trait name"
    );
    assert!(
        env.method_to_trait_with_state(&state, &Symbol::from("priv-op"))
            .is_none(),
        "a PRIVATE prelude trait's method must NOT leak as a bare operator (I-1)"
    );
}

// --- S78 §2 / FIXME 0317: constructor-resolution chokepoints fall back to
// the implicit-prelude fallback ---
//
// The pattern-ctor `exists` gate (`lookup_constructor_type_with_state`) was
// rooted at `current_module` with no prelude-fallback retry. With the prelude
// no longer flattened, a primitives ADT ctor re-exported through prelude is
// not an Import entry in the user table, so that path missed it.

// spec: 08-modules §8.6.4 — (a) a PUBLIC prelude ctor resolves in PATTERN
// position via the prelude fallback. A bare ctor name absent from the
// user module resolves its parent type through the prelude fallback when the
// bit is ON — exactly as it does in value position.
#[test]
fn prelude_fallback_resolves_pattern_ctor_when_bit_on() {
    use cranelisp_types::TypeName;
    let mut tf = tf();
    // prelude defines a PUBLIC sum ADT `Maybe2` with ctors `Nada`/`Just2`.
    tf.set_current_module(ModuleFullPath::from("prelude"));
    tf.register_type_def_self(
        &TypeName::from("Maybe2"),
        &None,
        &[],
        &[
            cranelisp_types::ConstructorDef {
                name: Symbol::from("Nada"),
                docstring: None,
                fields: vec![],
                span: Span::SYNTHETIC,
            },
            cranelisp_types::ConstructorDef {
                name: Symbol::from("Just2"),
                docstring: None,
                fields: vec![],
                span: Span::SYNTHETIC,
            },
        ],
        Visibility::Public,
        Span::SYNTHETIC,
    )
    .unwrap();

    let m = ModuleFullPath::from("app_pat");
    tf.set_current_module(m.clone());
    let state = CheckState::new(m.clone());

    // Bit OFF: the bare ctor's parent type does not resolve from M.
    assert!(
        tf.env()
            .lookup_constructor_type_with_state(&state, "Just2")
            .is_none(),
        "bit OFF: bare pattern ctor `Just2` must NOT resolve without the fallback"
    );

    // Bit ON: the pattern-ctor `exists` gate falls back to prelude and finds
    // the parent type `Maybe2`.
    set_fallback_on(&tf, "app_pat");
    assert_eq!(
        tf.env().lookup_constructor_type_with_state(&state, "Just2"),
        Some(TypeName::from("Maybe2")),
        "bit ON: bare pattern ctor `Just2` resolves its parent type via the prelude fallback"
    );
}

// spec: 09-macros §9.3 + 08-modules §8.6.6 — FIXME 0321 Root A. A
// module-QUALIFIED SUM ctor (`macros/SCons`) resolves in pattern position
// from a user module that has NOT imported `macros`. This is the
// macro-clause-body context: quasiquote macros lower their templates into
// qualified `macros/SCons`/`macros/SNil` ctor patterns, and an FQ reference
// bypasses import scope (spec §8.6.6) to root directly in the named module.
//
// The S79 Option-3a cascade deleted the `lookup_constructor_scheme`
// product-fallback leg, which was the only path that split the qualified
// name on `/`. Without that split, the pattern-ctor resolver looked up the
// literal key `"macros/SCons"` in the current module + prelude, missed, and
// raised "unknown constructor in pattern: macros/SCons" — taking out ~89
// macro-dependent tests. `resolve_constructor_entry` restores the split: a
// qualified ctor roots in its named module via `resolve_entry_in_module`,
// resolving through its `Def { Constructor }` entry. SCons is a SUM ctor
// (`type_def: None` + a separate `TypeDef`); this must NOT depend on the
// product type facet.
#[test]
fn fq_sum_ctor_resolves_in_pattern_from_unimporting_module() {
    use cranelisp_types::TypeName;
    let mut tf = tf_macros();
    // A user module that has NOT imported `macros` — the clause-fn body's
    // resolution context. No prelude fallback bit is set, so the qualified
    // reference cannot leak in via the prelude fallback; it must resolve
    // purely through the FQ `module/name` split.
    let m = ModuleFullPath::from("user");
    tf.set_current_module(m.clone());
    let state = CheckState::new(m.clone());
    let env = tf.env();

    // Bare `SCons` does NOT resolve from this module (no import, no
    // fallback) — proving the qualified arm, not an ambient import, is what
    // makes the resolution succeed.
    assert!(
        env.resolve_constructor_entry(&state, "SCons", Span::SYNTHETIC)
            .unwrap()
            .0
            .is_none(),
        "bare `SCons` must NOT resolve from a module that has not imported macros"
    );

    // Qualified `macros/SList.SCons` probes the SUM ctor's canonical key.
    let entry = env
        .resolve_constructor_entry(&state, "macros/SList.SCons", Span::SYNTHETIC)
        .unwrap()
        .0
        .expect("qualified canonical constructor must resolve via the FQ module split");
    match entry.callable().map(|callable| &callable.origin) {
        Some(CallableOrigin::Ctor {
            type_name,
            type_def,
            ..
        }) => {
            assert_eq!(
                type_name.name,
                TypeName::from("SList"),
                "macros/SList.SCons is the SList SUM ctor"
            );
            assert!(
                type_def.is_none(),
                "a SUM ctor carries `type_def: None` (the separate TypeDef \
                         holds the type) — it must NOT be confused with a product facet"
            );
        }
        other => panic!("expected constructor callable, got {other:?}"),
    }
}

// spec: 08-modules §8.6.4 — (c) bit OFF ⇒ no fallback for the pattern-ctor
// gate. With the bit absent/OFF, it does not consult prelude.
#[test]
fn prelude_fallback_ctor_chokepoints_off_when_bit_off() {
    use cranelisp_types::TypeName;
    let mut tf = tf();
    // prelude defines a public ctor `Solo`.
    tf.set_current_module(ModuleFullPath::from("prelude"));
    tf.register_type_def_self(
        &TypeName::from("SoloT"),
        &None,
        &[],
        &[cranelisp_types::ConstructorDef {
            name: Symbol::from("Solo"),
            docstring: None,
            fields: vec![],
            span: Span::SYNTHETIC,
        }],
        Visibility::Public,
        Span::SYNTHETIC,
    )
    .unwrap();

    let m = ModuleFullPath::from("app_off_ctor");
    tf.set_current_module(m.clone());
    let state = CheckState::new(m.clone());
    // No `set_fallback_on` — bit is absent (== OFF).

    assert!(
        tf.env()
            .lookup_constructor_type_with_state(&state, "Solo")
            .is_none(),
        "bit OFF: pattern-ctor gate must NOT fall back to prelude"
    );
}

// spec: 08-modules §8.7.3 (I-1) — (d) a PRIVATE prelude ctor is NOT reachable
// through the fallback. A private sum-ADT ctor in prelude's own table must
// not resolve as a bare pattern ctor in a user module, even with the bit ON.
#[test]
fn prelude_private_ctor_not_reachable_via_fallback() {
    use cranelisp_types::TypeName;
    let mut tf = tf();
    // prelude defines a PRIVATE sum ADT `HiddenT` with ctor `HiddenC`.
    tf.set_current_module(ModuleFullPath::from("prelude"));
    tf.register_type_def_self(
        &TypeName::from("HiddenT"),
        &None,
        &[],
        &[cranelisp_types::ConstructorDef {
            name: Symbol::from("HiddenC"),
            docstring: None,
            fields: vec![],
            span: Span::SYNTHETIC,
        }],
        Visibility::Private,
        Span::SYNTHETIC,
    )
    .unwrap();

    let m = ModuleFullPath::from("app_priv_ctor");
    tf.set_current_module(m.clone());
    set_fallback_on(&tf, "app_priv_ctor");

    let state = CheckState::new(m.clone());
    assert!(
        tf.env()
            .lookup_constructor_type_with_state(&state, "HiddenC")
            .is_none(),
        "a PRIVATE prelude ctor must NOT resolve as a bare pattern ctor (I-1)"
    );
}

// spec: spec/08-modules.md §8.5 — self-qualified type reference resolves to
// the LOCAL type. Cross-crate-isolation unit for FIXME 0351(b) (per
// `tests/AGENTS.md §"Isolating Cross-Crate Failures"`). The e2e
// `self_qualified_type_reference_resolves_to_local_type` fails with
// `unknown type `t/Box` (from module ``)`. This unit drives the typecheck
// leaf `resolve_type_expr_in_module` directly against a fixture where module
// `t` owns a product type `Box`, with a self-qualified
// `TypeRef { module: Some("t"), name: "Box" }`, resolved while the current
// module IS `t`. It assigns ownership: if this PASSES, the typecheck leaf is
// correct and the bug is upstream (frontend TypeRef construction); if it
// FAILS, the bug is in typecheck key-composition / the shared
// `cranelisp-types::resolve` self-home handling.
#[test]
fn self_qualified_type_resolves_to_local_product_type() {
    use cranelisp_types::{ConstructorDef, FieldDef, TypeExpr, TypeName, TypeRef};

    let mut tf = tf();
    let t = ModuleFullPath::from("t");
    // Register product type `(deftype (Box a) [:a v])` in module `t`. A
    // type-var field avoids needing `Int` reachable in `t` (minimal
    // fixture). It is a product: single ctor, ctor-name == type-name.
    tf.register_type_def_in_module(
        &t,
        &TypeName::from("Box"),
        &[Symbol::from("a")],
        &[ConstructorDef {
            name: Symbol::from("Box"),
            docstring: None,
            fields: vec![FieldDef {
                name: Symbol::from("v"),
                type_expr: TypeExpr::TypeVar(Symbol::from("a")),
                span: Span::SYNTHETIC,
            }],
            span: Span::SYNTHETIC,
        }],
    )
    .expect("Box registers in module t");

    // Self-qualified reference `:t/Box` resolved against module `t` (the
    // applied form `(t/Box X)` mirrors `:t/Box` with arity 1).
    let self_qual_applied = TypeExpr::Applied(
        TypeRef::new(
            Some(ModuleFullPath::from("t")),
            TypeName::from("Box"),
            ReferenceScope::Enclosing,
        ),
        vec![TypeExpr::Named(TypeRef::new(
            None,
            TypeName::from("Box"),
            ReferenceScope::Enclosing,
        ))],
    );
    // The bare reference `Box` against module `t` must resolve (sanity).
    let bare = TypeExpr::Named(TypeRef::new(
        None,
        TypeName::from("Box"),
        ReferenceScope::Enclosing,
    ));
    assert!(
        tf.resolve_type_expr_in_module_for_test(&bare, &t).is_ok(),
        "bare `Box` must resolve in its own module t"
    );

    // The self-qualified `t/Box` (nullary applied form aside) must resolve.
    let self_qual_named = TypeExpr::Named(TypeRef::new(
        Some(ModuleFullPath::from("t")),
        TypeName::from("Box"),
        ReferenceScope::Enclosing,
    ));
    let r = tf.resolve_type_expr_in_module_for_test(&self_qual_named, &t);
    assert!(
        r.is_ok(),
        "self-qualified `t/Box` MUST resolve to the local type when current \
             module is t; got {r:?}"
    );
    // And the applied self-qualified form resolves too (arity 1).
    let ra = tf.resolve_type_expr_in_module_for_test(&self_qual_applied, &t);
    assert!(
        ra.is_ok(),
        "self-qualified applied `(t/Box X)` MUST resolve; got {ra:?}"
    );

    // OWNERSHIP-ASSIGNING DIAGNOSTIC (FIXME 0351(b)): the e2e fails with
    // `unknown type `t/Box` (from module ``)` — name="t/Box", from_module="".
    // That signature is reproduced ONLY when the `TypeRef` arrives
    // UN-SPLIT: `module: None, name: "t/Box"` (the whole qualified string as
    // one bare name). The leaf then composes name `"t/Box"` against
    // `module_path` t and `cranelisp_types::resolve` DOES split it and
    // resolve correctly — so even the un-split form RESOLVES here. This
    // proves the typecheck leaf + shared resolve are BOTH correct; the e2e
    // defect is upstream (the source `:t/Box` annotation never reaches the
    // typecheck leaf, OR reaches it after the type table for `t` was torn
    // down). The empty `from_module` is the un-split tell, NOT a leaf bug.
    let unsplit = TypeExpr::Named(TypeRef::new(
        None,
        TypeName::from("t/Box"),
        ReferenceScope::Enclosing,
    ));
    let ru = tf.resolve_type_expr_in_module_for_test(&unsplit, &t);
    assert!(
        ru.is_ok(),
        "even an UN-SPLIT bare `t/Box` resolves at the leaf (the shared \
             `resolve` splits on `/`), confirming the leaf is not the defect \
             site; got {ru:?}"
    );
}

// spec: spec/08-modules.md §8.5 — a module MUST resolve a self-qualified
// reference to its OWN type while that type is still being built in the
// current cluster (not yet committed). CLUSTER-ATOMIC unit for FIXME 0362
// (the residual after the frontend split landed). The committed-view leaf
// `self_qualified_type_resolves_to_local_product_type` already passes
// because it registers `Box` into the committed `self.modules["t"]`. This
// unit drives the path that leaf does NOT: `Box` lives ONLY in the
// in-progress STAGING table for `t` (committed `t` is empty), and a
// self-qualified `:t/Box` is resolved against `t` through a staging-aware
// env. `cranelisp_types::resolve_qualified` reads only COMMITTED tables, so
// before the fix the self-qualified path missed the staged `Box`
// (`unknown type `Box` (from module `t`)`), while the bare `:Box` path —
// which consults the staging-first first-hop view — resolved. The fix
// collapses `module == current_module` to the bare path in
// `resolve_type_expr_in_module`'s `resolve_terminal`.
#[test]
fn self_qualified_type_resolves_against_in_cluster_staging() {
    use cranelisp_types::{TypeExpr, TypeName, TypeRef};

    let mut tf = tf();

    // Sanity: bare `:Box` resolves against staging (the path that already
    // worked — proves the staging fixture wires `Box` in correctly).
    let bare = TypeExpr::Named(TypeRef::new(
        None,
        TypeName::from("Box"),
        ReferenceScope::Enclosing,
    ));
    assert!(
        tf.resolve_type_expr_against_staged_box(&bare).is_ok(),
        "bare `Box` must resolve against the in-cluster staging table"
    );

    // The fix's subject: self-qualified `:t/Box` resolved against module `t`
    // while `Box` is in STAGING only (committed `t` is empty). Before the
    // fix this missed (`resolve_qualified` reads committed tables only).
    let self_qual = TypeExpr::Named(TypeRef::new(
        Some(ModuleFullPath::from("t")),
        TypeName::from("Box"),
        ReferenceScope::Enclosing,
    ));
    let r = tf.resolve_type_expr_against_staged_box(&self_qual);
    assert!(
        r.is_ok(),
        "self-qualified `:t/Box` MUST resolve to the in-cluster staged local \
             type when current module is `t` (FIXME 0362); got {r:?}"
    );
}

// spec: spec/08-modules.md §8.5.4 edges 1 and 4 — the type-position projection
// (design/typecheck/typecheck.md §7.3.1): an absent module, and a member
// another present module lacks, record the `Type` gap; nothing else does, and
// every failure keeps the located error `From` produces.
#[test]
fn type_position_failure_projection_records_gap_for_an_absent_module_or_member() {
    use cranelisp_types::{FQSymbol, TypeName};

    let module = ModuleFullPath::from("user");
    let span = Span::new(3, 9);
    let absent = ResolveError::QualifiedModuleUnknown {
        module: ModuleFullPath::from("some.mod"),
        name: Symbol::from("T"),
        span,
    };
    let mut state = CheckState::new(module.clone());
    let error = TypePositionFailure(absent.clone().into()).into_form_error(&mut state);
    assert_eq!(
        format!("{error:?}"),
        format!("{:?}", CranelispError::from(absent)),
        "the gap-recording projection returns the same located error"
    );
    match state.pending_gap {
        Some(ResolutionGap::Type(fqt)) => {
            assert_eq!(fqt.module.as_ref(), "some.mod");
            assert_eq!(fqt.name.as_ref(), "T");
        }
        other => panic!("expected a pending Type(some.mod/T) gap, got {other:?}"),
    }

    let lacking = ResolveError::TypeNotFound {
        name: TypeName::from("T"),
        from_module: ModuleFullPath::from("some.mod"),
        span,
    };
    let mut state = CheckState::new(module.clone());
    let error = TypePositionFailure(crate::resolve::TypeExprError::MemberAbsent(Box::new(
        crate::resolve::MemberAbsent {
            gap: cranelisp_types::FQTypeName::new(
                ModuleFullPath::from("some.mod"),
                TypeName::from("T"),
            ),
            error: lacking.clone(),
        },
    )))
    .into_form_error(&mut state);
    assert_eq!(
        format!("{error:?}"),
        format!("{:?}", CranelispError::from(lacking)),
        "a member-absent failure keeps its located error"
    );
    assert!(
        matches!(&state.pending_gap, Some(ResolutionGap::Type(fqt))
            if fqt.module.as_ref() == "some.mod" && fqt.name.as_ref() == "T"),
        "{:?}",
        state.pending_gap
    );

    let gapless = [
        ResolveError::TypeNotFound {
            name: TypeName::from("T"),
            from_module: module.clone(),
            span,
        },
        ResolveError::PrivateInaccessible {
            name: Symbol::from("T"),
            defining_module: ModuleFullPath::from("other"),
            from_module: module.clone(),
            visibility_found: Visibility::Private,
            span,
        },
        ResolveError::Ambiguous {
            name: Symbol::from("T"),
            from_module: module.clone(),
            candidates: vec![
                FQSymbol {
                    module: ModuleFullPath::from("a"),
                    symbol: Symbol::from("T"),
                },
                FQSymbol {
                    module: ModuleFullPath::from("b"),
                    symbol: Symbol::from("T"),
                },
            ],
            span,
        },
    ];
    for failure in gapless {
        let mut state = CheckState::new(module.clone());
        let error = TypePositionFailure(failure.clone().into()).into_form_error(&mut state);
        assert_eq!(
            format!("{error:?}"),
            format!("{:?}", CranelispError::from(failure.clone())),
            "the projection keeps today's located error for {failure:?}"
        );
        assert!(
            state.pending_gap.is_none(),
            "{failure:?} must record no gap, got {:?}",
            state.pending_gap
        );
    }
}

// --- Dotted trait-method members ---

/// Declare `(deftrait DotTrait (dot-op [lhs rhs] self))` in `home`, returning
/// the method's canonical identity `home/DotTrait.dot-op`.
fn declare_dot_trait(tf: &mut TestFixture, home: &ModuleFullPath) -> FQSymbol {
    tf.set_current_module(home.clone());
    seed_glob_import(tf, &ModuleFullPath::from("primitives"));
    tf.register_trait_decl_self(&make_unary_trait_decl("DotTrait", "dot-op"))
        .unwrap();
    FQSymbol {
        module: home.clone(),
        symbol: Symbol::from("DotTrait.dot-op"),
    }
}

/// The dotted core's Member-or-Miss answer for `name`, which must parse as a
/// [`DottedMember`] and whose parent must not be rejected.
fn dotted_member_fq(tf: &TestFixture, name: &str) -> Option<FQSymbol> {
    let dotted = DottedMember::parse(name).expect("a dotted spelling");
    tf.env()
        .dotted_member_identity(
            &tf.state,
            &ReferenceScope::Enclosing,
            dotted,
            Span::SYNTHETIC,
        )
        .expect("the parent spelling is not rejected")
        .map(|(fq, _)| fq)
}

// spec: spec/08-modules.md §8.5.2 — `DottedMember` is exactly one `.` with
// both sides non-empty and no `/`; qualified and punctuation spellings are not
// dotted members.
#[test]
fn dotted_member_parses_only_bare_parent_member_spellings() {
    assert!(DottedMember::parse("T.m").is_some());
    assert!(DottedMember::parse("Num.+").is_some());
    for not_dotted in [".", "..", ".m", "T.", "a.b.c", "m/T.m", "T.m/x", "plain"] {
        assert_eq!(DottedMember::parse(not_dotted), None, "{not_dotted}");
    }
}

// spec: spec/08-modules.md §8.5.2 — importing a trait into bare scope gives
// dotted access to its methods, rooted at the trait's home (ACT-1000).
#[test]
fn dotted_trait_method_resolves_through_imported_trait_head() {
    let mut tf = tf_prims();
    let home = ModuleFullPath::from("dot_home");
    let member = declare_dot_trait(&mut tf, &home);
    tf.set_current_module(ModuleFullPath::from("dot_user"));
    seed_specific_import(&mut tf, &home, &["DotTrait"]);

    assert_eq!(
        dotted_member_fq(&tf, "DotTrait.dot-op"),
        Some(member),
        "`DotTrait.dot-op` must resolve at the imported trait's home"
    );
    assert!(
        tf.env()
            .lookup(&tf.state, "DotTrait.dot-op")
            .expect("lookup")
            .0
            .is_some(),
        "value-position lookup must type the dotted trait method"
    );
    assert_eq!(
        dotted_member_fq(&tf, "DotTrait.absent"),
        None,
        "a name the trait does not declare is not a member"
    );
}

// spec: spec/08-modules.md §8.3.11 — dotted access derives from the PARENT
// being in bare scope; importing only the method does not bring its trait in.
#[test]
fn dotted_trait_method_needs_its_trait_in_bare_scope() {
    let mut tf = tf_prims();
    let home = ModuleFullPath::from("dot_home");
    declare_dot_trait(&mut tf, &home);
    tf.set_current_module(ModuleFullPath::from("dot_user"));
    seed_specific_import(&mut tf, &home, &["dot-op"]);

    assert!(
        tf.env()
            .lookup(&tf.state, "dot-op")
            .expect("lookup")
            .0
            .is_some(),
        "control: the bare method is imported"
    );
    assert_eq!(
        dotted_member_fq(&tf, "DotTrait.dot-op"),
        None,
        "`DotTrait` is not in bare scope, so `DotTrait.dot-op` must not resolve"
    );
    assert!(
        tf.env()
            .lookup(&tf.state, "DotTrait.dot-op")
            .expect("lookup")
            .0
            .is_none()
    );
}

// spec: spec/07-traits.md §7.4.2a — in the trait's own module and through the
// prelude fallback, the dotted route names the same declaration the literal
// `Trait.method` scope key does.
#[test]
fn dotted_trait_method_identity_agrees_with_scope_at_home_and_via_prelude() {
    let mut tf = tf_prims();
    let prelude = ModuleFullPath::from(PRELUDE_MODULE);
    let member = declare_dot_trait(&mut tf, &prelude);
    let user = ModuleFullPath::from("dot_user");
    tf.env().ensure_module_exists(&user);
    tf.prelude_fallback.insert(user.clone(), true);

    for module in [prelude, user] {
        tf.set_current_module(module.clone());
        let scoped = tf
            .env()
            .scope_resolve(&tf.state, "DotTrait.dot-op", Span::SYNTHETIC)
            .unwrap_or_else(|error| panic!("{module}: literal key must resolve: {error:?}"))
            .canonical;
        assert_eq!(scoped, member, "{module}: literal-key route");
        assert_eq!(
            dotted_member_fq(&tf, "DotTrait.dot-op"),
            Some(member.clone()),
            "{module}: the dotted route must name the literal key's declaration"
        );
    }
}

/// `dot_user` sees two distinct `DotTrait`s: the prelude's through the
/// fallback and `dot_home`'s through `(import [dot_home [DotTrait]])`. Only
/// the prelude's literal `DotTrait.dot-op` key is visible in bare scope.
fn ambiguous_dot_trait_parent() -> TestFixture {
    let mut tf = tf_prims();
    declare_dot_trait(&mut tf, &ModuleFullPath::from(PRELUDE_MODULE));
    let home = ModuleFullPath::from("dot_home");
    declare_dot_trait(&mut tf, &home);
    let user = ModuleFullPath::from("dot_user");
    tf.set_current_module(user.clone());
    tf.prelude_fallback.insert(user, true);
    seed_specific_import(&mut tf, &home, &["DotTrait"]);
    tf
}

// spec: spec/08-modules.md §8.5.2 — an ambiguous parent spelling needs its
// canonical module qualification before a dotted member resolves; §8.6.5
// ambiguity diagnostics list the surviving canonical alternatives (ACT-1001).
#[test]
fn dotted_member_under_ambiguous_trait_parent_is_rejected_listing_parents() {
    let mut tf = ambiguous_dot_trait_parent();
    match tf
        .env()
        .scope_resolve(&tf.state, "DotTrait", Span::SYNTHETIC)
    {
        Err(ResolveError::Ambiguous { candidates, .. }) => assert_eq!(
            candidates.len(),
            2,
            "control: the parent spelling has two canonical homes"
        ),
        other => panic!("control: bare `DotTrait` must be ambiguous, got {other:?}"),
    }

    let dotted = DottedMember::parse("DotTrait.dot-op").unwrap();
    match tf.env().dotted_member_identity(
        &tf.state,
        &ReferenceScope::Enclosing,
        dotted,
        Span::SYNTHETIC,
    ) {
        Err(ResolveError::Ambiguous { candidates, .. }) => {
            let homes: Vec<String> = candidates.iter().map(ToString::to_string).collect();
            assert!(
                homes.contains(&"prelude/DotTrait".to_string())
                    && homes.contains(&"dot_home/DotTrait".to_string()),
                "the core rejects with both canonical parents, got {homes:?}"
            );
        }
        other => panic!(
            "the dotted core must reject the ambiguous parent, got {:?}",
            other.map(|member| member.map(|(fq, _)| fq))
        ),
    }

    assert!(
        tf.env()
            .lookup(&tf.state, "DotTrait.dot-op")
            .expect("lookup")
            .0
            .is_none(),
        "`lookup` answered `DotTrait.dot-op` under an ambiguous parent (the \
         literal key resolves to {:?})",
        tf.env()
            .scope_resolve(&tf.state, "DotTrait.dot-op", Span::SYNTHETIC)
            .map(|resolved| resolved.canonical)
    );
    let mut reference = Expr::var(Symbol::from("DotTrait.dot-op"), Span::new(3, 17));
    let error = tf
        .infer_expr_for_test(&mut reference)
        .expect_err("value-position `DotTrait.dot-op` must be rejected");
    let message = format!("{error}");
    assert!(
        message.contains("prelude/DotTrait") && message.contains("dot_home/DotTrait"),
        "the rejection must list both canonical parents, got: {message}"
    );
}

/// Register the nullary sum `(deftype DotBox DotC DotD)` in `home`.
fn declare_dot_box(tf: &mut TestFixture, home: &ModuleFullPath) {
    tf.set_current_module(home.clone());
    let ctor = |name: &str| cranelisp_types::ConstructorDef {
        name: Symbol::from(name),
        docstring: None,
        fields: vec![],
        span: Span::SYNTHETIC,
    };
    tf.register_type_def_self(
        &cranelisp_types::TypeName::from("DotBox"),
        &None,
        &[],
        &[ctor("DotC"), ctor("DotD")],
        Visibility::Public,
        Span::SYNTHETIC,
    )
    .unwrap();
}

/// The type-parent twin of [`ambiguous_dot_trait_parent`]: `dot_user` sees
/// the prelude's `DotBox` through the fallback and `dot_home`'s through
/// `(import [dot_home [DotBox]])`.
fn ambiguous_dot_box_parent() -> TestFixture {
    let mut tf = tf();
    declare_dot_box(&mut tf, &ModuleFullPath::from(PRELUDE_MODULE));
    let home = ModuleFullPath::from("dot_home");
    declare_dot_box(&mut tf, &home);
    let user = ModuleFullPath::from("dot_user");
    tf.set_current_module(user.clone());
    tf.prelude_fallback.insert(user, true);
    seed_specific_import(&mut tf, &home, &["DotBox"]);
    tf
}

// spec: spec/08-modules.md §8.5.2 — the type-parent twin: `Type.Ctor` under an
// ambiguous type spelling needs the parent's module qualification; §8.6.5
// lists the surviving canonical alternatives (ACT-1001 U2).
#[test]
fn dotted_member_under_ambiguous_type_parent_is_rejected_listing_parents() {
    let mut tf = ambiguous_dot_box_parent();
    assert!(
        matches!(
            tf.env().scope_resolve(&tf.state, "DotBox", Span::SYNTHETIC),
            Err(ResolveError::Ambiguous { .. })
        ),
        "control: bare `DotBox` must be ambiguous"
    );

    assert!(
        tf.env()
            .lookup(&tf.state, "DotBox.DotC")
            .expect("lookup")
            .0
            .is_none(),
        "`lookup` answered `DotBox.DotC` under an ambiguous parent (the literal \
         key resolves to {:?})",
        tf.env()
            .scope_resolve(&tf.state, "DotBox.DotC", Span::SYNTHETIC)
            .map(|resolved| resolved.canonical)
    );
    let mut reference = Expr::var(Symbol::from("DotBox.DotC"), Span::new(3, 14));
    let error = tf
        .infer_expr_for_test(&mut reference)
        .expect_err("value-position `DotBox.DotC` must be rejected");
    let message = format!("{error}");
    assert!(
        message.contains("prelude/DotBox") && message.contains("dot_home/DotBox"),
        "the rejection must list both canonical parents, got: {message}"
    );
}

// spec: spec/08-modules.md §8.5.2 — over-reject guard: a parent that resolves
// to one declaration reaches its member even though the prelude defines a
// same-named type the parent does not refer to.
#[test]
fn dotted_member_under_unique_type_parent_resolves_at_that_parent() {
    let mut tf = tf();
    declare_dot_box(&mut tf, &ModuleFullPath::from(PRELUDE_MODULE));
    let user = ModuleFullPath::from("dot_user");
    tf.set_current_module(user.clone());
    tf.prelude_fallback.insert(user, true);

    let mut reference = Expr::var(Symbol::from("DotBox.DotC"), Span::new(3, 14));
    tf.infer_expr_for_test(&mut reference)
        .expect("the prelude's `DotBox` is the only parent, so `DotBox.DotC` resolves");
    assert!(
        tf.env()
            .lookup(&tf.state, "DotBox.DotD")
            .expect("lookup")
            .0
            .is_some(),
        "`lookup` resolves a sibling member of the unique parent"
    );
}

/// Check `src` as an ordinary program in module `m`, with `primitives`
/// imported.
fn tf_program_in_m(src: &str) -> TestFixture {
    let mut tf = tf_prims();
    tf.set_current_module(ModuleFullPath::from("m"));
    seed_glob_import(&mut tf, &ModuleFullPath::from("primitives"));
    crate::program::test_support::check_src(&mut tf, src);
    tf
}

/// The sorted canonical candidates of the bare spelling `name`.
fn bare_candidates(tf: &TestFixture, name: &str) -> Vec<String> {
    let mut canonicals: Vec<String> = tf
        .env()
        .scope_resolve_candidates(&tf.state, name, Span::SYNTHETIC)
        .unwrap_or_else(|error| panic!("`{name}` must have candidates: {error:?}"))
        .into_iter()
        .map(|candidate| candidate.canonical.to_string())
        .collect();
    canonicals.sort();
    canonicals
}

// spec: spec/08-modules.md §8.5.2, §8.6.5 rule 2 — the dotted parent position
// keeps only type and trait candidates before counting, so a product type
// whose spelling a sum constructor shares is still the one parent (§8.6.4).
#[test]
fn dotted_member_under_type_parent_contested_by_constructor_resolves() {
    let mut tf = tf_program_in_m("(deftype Qnum [:Int value]) (deftype Qtok (Qnum [:Int n]) Qend)");
    assert_eq!(
        bare_candidates(&tf, "Qnum"),
        ["m/Qnum", "m/Qtok.Qnum"],
        "control: the type and the sum constructor share the bare spelling"
    );

    assert_eq!(
        dotted_member_fq(&tf, "Qnum.value"),
        Some(FQSymbol {
            module: ModuleFullPath::from("m"),
            symbol: Symbol::from("Qnum.value"),
        })
    );
    let mut reference = Expr::var(Symbol::from("Qnum.value"), Span::new(3, 13));
    let ty = tf
        .infer_expr_for_test(&mut reference)
        .expect("`Qnum.value` names the type's accessor");
    let qnum = Type::ADT(
        cranelisp_types::FQTypeName::new(
            ModuleFullPath::from("m"),
            cranelisp_types::TypeName::from("Qnum"),
        ),
        vec![],
    );
    assert_eq!(ty, Type::Fn(vec![qnum], Box::new(Type::Int)));
}

// spec: spec/08-modules.md §8.5.2, §8.6.5 rule 2 — the trait arm of the
// parent filter: a trait whose spelling a sum constructor shares is still the
// one parent of its methods.
#[test]
fn dotted_member_under_trait_parent_contested_by_constructor_resolves() {
    let tf = tf_program_in_m("(deftrait Qshow (qshow [self] Int)) (deftype Qw (Qshow [:Int n]))");
    assert_eq!(
        bare_candidates(&tf, "Qshow"),
        ["m/Qshow", "m/Qw.Qshow"],
        "control: the trait and the sum constructor share the bare spelling"
    );

    assert_eq!(
        dotted_member_fq(&tf, "Qshow.qshow"),
        Some(FQSymbol {
            module: ModuleFullPath::from("m"),
            symbol: Symbol::from("Qshow.qshow"),
        })
    );
}

// spec: spec/08-modules.md §8.6.5 — an ambiguous parent's diagnostic lists
// exactly the surviving type and trait alternatives, never a same-spelled
// constructor the parent position discarded.
#[test]
fn dotted_member_ambiguity_lists_only_parent_candidates() {
    let mut tf = ambiguous_dot_box_parent();
    crate::program::test_support::check_src(&mut tf, "(deftype DotW DotBox DotZ)");
    assert_eq!(
        bare_candidates(&tf, "DotBox"),
        ["dot_home/DotBox", "dot_user/DotW.DotBox", "prelude/DotBox"],
        "control: two type parents and one sum constructor share the spelling"
    );

    let dotted = DottedMember::parse("DotBox.DotC").unwrap();
    match tf.env().dotted_member_identity(
        &tf.state,
        &ReferenceScope::Enclosing,
        dotted,
        Span::SYNTHETIC,
    ) {
        Err(ResolveError::Ambiguous { candidates, .. }) => {
            let mut parents: Vec<String> = candidates.iter().map(ToString::to_string).collect();
            parents.sort();
            assert_eq!(parents, ["dot_home/DotBox", "prelude/DotBox"]);
        }
        other => panic!(
            "two type parents must be ambiguous, got {:?}",
            other.map(|member| member.map(|(fq, _)| fq))
        ),
    }
}

// spec: design/typecheck/typecheck.md §3.5 — every value attempt writes the
// pending gap, so a stale gap never turns a dotted Rejected or Miss into a
// `CheckError::Gap`.
#[test]
fn dotted_value_outcome_clears_a_stale_pending_gap() {
    let mut tf = ambiguous_dot_trait_parent();
    for (spelling, outcome) in [("DotTrait.dot-op", "Rejected"), ("Absent.m", "Miss")] {
        tf.state.pending_gap = Some(ResolutionGap::SymbolTypechecked(FQSymbol {
            module: ModuleFullPath::from("stale"),
            symbol: Symbol::from("x"),
        }));
        let mut reference = Expr::var(Symbol::from(spelling), Span::new(3, 17));
        tf.infer_expr_for_test(&mut reference)
            .expect_err("the dotted spelling does not resolve");
        assert!(
            tf.state.pending_gap.is_none(),
            "{outcome} `{spelling}` left {:?}",
            tf.state.pending_gap
        );
    }
}

// spec: spec/08-modules.md §8.6.4 — a type's identity names its own binding
// while another type's constructor shares its bare spelling, for a sum type and
// for a product type whose constructor carries the type facet.
#[test]
fn type_def_by_identity_reads_the_key_under_a_contested_spelling() {
    let tf = tf_program_in_m(
        "(deftype Qtok (Qa [:Int n]) Qb) (deftype Qwrap (Qtok [:Int x])) \
         (deftype Qnum [:Int value]) (deftype Qalt (Qnum [:Int n]) Qend)",
    );
    let identity = |name: &str| {
        cranelisp_types::FQTypeName::new(
            ModuleFullPath::from("m"),
            cranelisp_types::TypeName::from(name),
        )
    };
    for (name, contester, constructors) in [
        ("Qtok", "m/Qwrap.Qtok", vec!["Qa", "Qb"]),
        ("Qnum", "m/Qalt.Qnum", vec!["Qnum"]),
    ] {
        let mut expected = [format!("m/{name}"), contester.to_string()];
        expected.sort();
        assert_eq!(
            bare_candidates(&tf, name),
            expected,
            "control: `{name}` is contested"
        );
        let info = tf
            .env()
            .type_def_by_identity(&identity(name))
            .unwrap_or_else(|| panic!("`m/{name}` reads as its type"));
        assert_eq!(info.name, identity(name));
        let read: Vec<&str> = info.constructors.iter().map(|c| c.as_ref()).collect();
        assert_eq!(read, constructors);
    }
    assert!(
        tf.env()
            .type_def_by_identity(&identity("Qwrap.Qtok"))
            .is_none(),
        "a key holding a sum constructor is not a type"
    );
}

// spec: spec/08-modules.md §8.6.1; design/typecheck/typecheck.md §3.7 "The
// binder check" — a module-qualified reference whose recorded verdict is a
// lexical binder is a located error. A bare spelling with a `Local` verdict
// and a qualified spelling with a `Global` verdict both pass.
#[test]
fn qualified_reference_with_local_verdict_is_refused() {
    let mut tf = tf();
    tf.set_current_module(ModuleFullPath::from("test"));
    let local_site = Span::new(10, 16);
    let global_site = Span::new(20, 26);
    tf.state.method_resolutions.var_refs.insert(
        local_site,
        VarRef::Local {
            binder: Symbol::from("f"),
            binding_span: Span::new(0, 30),
        },
    );
    tf.state.method_resolutions.var_refs.insert(
        global_site,
        VarRef::Global(FQSymbol {
            module: ModuleFullPath::from("test"),
            symbol: Symbol::from("f"),
        }),
    );
    let env = tf.env();
    let err = env
        .refuse_qualified_local_verdict(&tf.state, "test/f", &ReferenceScope::Enclosing, local_site)
        .expect_err("a qualified spelling recorded as a binder must be refused");
    assert!(
        err.message().contains("'test/f'") && err.message().contains("local binder 'f'"),
        "got {err}"
    );
    assert!(matches!(
        err,
        CranelispError::TypeError { location, .. } if location.span == local_site
    ));
    env.refuse_qualified_local_verdict(&tf.state, "f", &ReferenceScope::Enclosing, local_site)
        .expect("a bare spelling may name a binder");
    env.refuse_qualified_local_verdict(
        &tf.state,
        "test/f",
        &ReferenceScope::Enclosing,
        global_site,
    )
    .expect("a qualified spelling naming the declaration passes");
    // design typecheck §3.10 row S12: a reference read at a named module whose
    // verdict is a binder is the located error, even bare.
    let scoped = ReferenceScope::Module(ModuleFullPath::from("m"));
    let err = env
        .refuse_qualified_local_verdict(&tf.state, "f", &scoped, local_site)
        .expect_err("S12: no binder binds a scoped reference");
    assert!(matches!(
        err,
        CranelispError::TypeError { location, .. } if location.span == local_site
    ));
    env.refuse_qualified_local_verdict(&tf.state, "f", &scoped, global_site)
        .expect("S12: a scoped reference recorded as global passes");
}

// ---- A parent reference with no parent (typecheck §3.9, row MP-1d) ----

// spec: 08-modules §8.3.8, §8.6.6 step 3; design typecheck §3.9 row P2 —
// `super` in a top-level module is the walk's refusal, never a gap and never
// a plain miss. Inside `a.b` with `a` absent, the gap names `a`, never
// `super`.
#[test]
fn p2_resolve_qualified_super_in_a_top_level_module_is_refused() {
    let mut tf = tf();
    tf.set_current_module(ModuleFullPath::from("t"));
    let env = tf.env();
    let refused = env.resolve_qualified(
        &tf.state,
        &ReferenceScope::Enclosing,
        &ModuleFullPath::from("super"),
        "f",
    );
    assert!(
        matches!(
            refused,
            Err(cranelisp_types::ResolveError::NoParentModule { .. })
        ),
        "{refused:?}"
    );

    tf.set_current_module(ModuleFullPath::from("a.b"));
    let env = tf.env();
    let (resolved, gap) = env
        .resolve_qualified(
            &tf.state,
            &ReferenceScope::Enclosing,
            &ModuleFullPath::from("super"),
            "f",
        )
        .expect("a.b has a parent");
    assert!(resolved.is_none());
    assert_eq!(
        gap,
        Some(cranelisp_types::ResolutionGap::SymbolTypechecked(
            FQSymbol {
                module: ModuleFullPath::from("a"),
                symbol: Symbol::from("f"),
            }
        ))
    );
}

// spec: 08-modules §8.3.8; design typecheck §3.9 row P7 — the not-found
// projection passes the refusal through unchanged; a plain miss is
// relabelled.
#[test]
fn p7_project_not_found_passes_no_parent_module_through() {
    let refusal = cranelisp_types::ResolveError::NoParentModule {
        from_module: ModuleFullPath::from("t"),
        name: Symbol::from("T"),
        span: Span::new(3, 9),
    };
    let relabelled = || cranelisp_types::ResolveError::TypeNotFound {
        name: cranelisp_types::TypeName::from("T"),
        from_module: ModuleFullPath::from("t"),
        span: Span::new(3, 9),
    };
    assert!(matches!(
        super::project_not_found(refusal, relabelled),
        cranelisp_types::ResolveError::NoParentModule { name, .. } if name.as_ref() == "T"
    ));
    let miss = cranelisp_types::ResolveError::ConstructorNotFound {
        name: Symbol::from("T"),
        from_module: ModuleFullPath::from("t"),
        span: Span::new(3, 9),
    };
    assert!(matches!(
        super::project_not_found(miss, relabelled),
        cranelisp_types::ResolveError::TypeNotFound { .. }
    ));
}

// spec: 09-macros §9.8, 08-modules §8.6.6; design typecheck §3.10 row S6 — a
// scoped qualified reference walks from its module: `q/h`, where `m`
// aliases `q` to the unloaded `n`, gaps on `n`, and `r/h`, where `m` aliases
// `r` to the loaded `p`, gaps on `p`; `super/h` read at `a.b` reaches `a`. The Enclosing controls walk from the current module `c`.
#[test]
fn s6_scoped_qualified_reference_gaps_on_the_module_its_reading_reaches() {
    let mut tf = tf();
    tf.set_current_module(ModuleFullPath::from("m"));
    tf.set_current_module(ModuleFullPath::from("a.b"));
    tf.set_current_module(ModuleFullPath::from("p"));
    tf.set_current_module(ModuleFullPath::from("c"));
    tf.module_aliases.insert(
        cranelisp_types::module_alias_key(&ModuleFullPath::from("m"), "r"),
        cranelisp_types::ModuleAliasEntry::new(
            ModuleFullPath::from("p"),
            Visibility::Public,
            Span::SYNTHETIC,
        ),
    );
    tf.module_aliases.insert(
        cranelisp_types::module_alias_key(&ModuleFullPath::from("m"), "q"),
        cranelisp_types::ModuleAliasEntry::new(
            ModuleFullPath::from("n"),
            Visibility::Public,
            Span::SYNTHETIC,
        ),
    );
    let env = tf.env();
    let gap_of = |scope: ReferenceScope, module: &str| {
        env.resolve_qualified(&tf.state, &scope, &ModuleFullPath::from(module), "h")
            .map(|(resolved, gap)| {
                assert!(resolved.is_none());
                gap
            })
    };
    let gap_on = |module: &str| {
        Some(cranelisp_types::ResolutionGap::SymbolTypechecked(
            FQSymbol {
                module: ModuleFullPath::from(module),
                symbol: Symbol::from("h"),
            },
        ))
    };
    let at_m = ReferenceScope::Module(ModuleFullPath::from("m"));
    let at_ab = ReferenceScope::Module(ModuleFullPath::from("a.b"));
    assert_eq!(
        gap_of(at_m.clone(), "q").expect("q walks to n"),
        gap_on("n")
    );
    assert_eq!(
        gap_of(at_m, "r").expect("r walks to the loaded p, which has no h"),
        gap_on("p")
    );
    assert_eq!(
        gap_of(at_ab, "super").expect("a.b has a parent"),
        gap_on("a")
    );

    assert_eq!(
        gap_of(ReferenceScope::Enclosing, "q").expect("c has no alias q"),
        gap_on("q")
    );
    assert!(matches!(
        gap_of(ReferenceScope::Enclosing, "super"),
        Err(cranelisp_types::ResolveError::NoParentModule { .. })
    ));
}

// spec: 08-modules §8.6.6 step 1, §8.6.1; design typecheck §5.5 row O5 — the
// own-member reading: a spelling with no qualifier, a Principle-16 literal
// included, is its own member when read at the current module; a qualifier
// whose walk answers the current module (its name or an alias of it) names
// the member after the `/`; any other qualifier, and a bare spelling read at
// another module, names none.
#[test]
fn o5_own_member_reads_the_walk_not_the_written_qualifier() {
    let mut tf = tf();
    let m = ModuleFullPath::from("m");
    let n = ModuleFullPath::from("n");
    tf.set_current_module(n.clone());
    tf.set_current_module(m.clone());
    for (name, target) in [("t", "m"), ("u", "n")] {
        tf.module_aliases.insert(
            cranelisp_types::module_alias_key(&m, name),
            cranelisp_types::ModuleAliasEntry::new(
                ModuleFullPath::from(target),
                Visibility::Public,
                Span::SYNTHETIC,
            ),
        );
    }
    let env = tf.env();
    for (spelling, member) in [
        ("k", Some("k")),
        ("/", Some("/")),
        ("m/k", Some("k")),
        ("t/k", Some("k")),
        ("u/k", None),
        ("n/k", None),
    ] {
        assert_eq!(env.own_member(&m, &m, spelling), member, "{spelling}");
    }
    assert_eq!(env.own_member(&m, &n, "k"), None, "a bare name read at n");
}
