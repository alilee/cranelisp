use super::*;
use crate::checker::test_support::{publish_held_impl_shells, publish_live_impl_shells};
use cranelisp_types::{
    Binding, CallableArmId, CallableOrigin, ConstructorDef, Decl, Defn, DefnVariant, Expr,
    FieldDef, Life, ModuleFullPath, Span, Symbol, TraitImpl, TypeExpr, TypeName, TypeRecord,
    Visibility,
};
use dashmap::DashMap;
use std::sync::Arc;

fn module_path() -> ModuleFullPath {
    ModuleFullPath::from("test_form_mod")
}

fn no_aliases() -> ModuleAliases {
    ModuleAliases::new()
}

/// Empty prelude-fallback map ⇒ every module's fallback bit is OFF, matching
/// the no-prelude unit-test envs. S78 §2.7.3: "Test call sites pass
/// `&PreludeFallback::default()` (empty ⇒ all-OFF)."
fn no_fallback() -> PreludeFallback {
    PreludeFallback::default()
}

/// The session's module tables, as the form tests build them.
type TestModules = Arc<DashMap<ModuleFullPath, SymbolTable<(), ()>>>;

fn modules() -> TestModules {
    let m: DashMap<ModuleFullPath, SymbolTable<(), ()>> = DashMap::new();
    m.insert(
        module_path(),
        SymbolTable::<(), ()>::new_with_params(module_path()),
    );
    Arc::new(m)
}

fn unit_body() -> Expr {
    Expr::IntLit {
        value: 0,
        span: Span::SYNTHETIC,
        inferred_type: None,
    }
}

fn one_variant_defn(name: &str) -> ParsedEntry {
    ParsedEntry::Def {
        name: Symbol::from(name),
        variants: vec![DefnVariant {
            params: vec![],
            body: unit_body(),
            span: Span::SYNTHETIC,
        }],
        visibility: Visibility::Private,
        docstring: None,
        span: Span::SYNTHETIC,
    }
}

fn polymorphic_identity(name: &str) -> ParsedEntry {
    ParsedEntry::Def {
        name: Symbol::from(name),
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("x"), None)],
            body: Expr::var(Symbol::from("x"), Span::new(20, 21)),
            span: Span::new(10, 22),
        }],
        visibility: Visibility::Private,
        docstring: None,
        span: Span::new(1, 23),
    }
}

fn empty_typedef(name: &str) -> ParsedEntry {
    ParsedEntry::TypeDef {
        name: TypeName::from(name),
        type_params: vec![],
        constructors: vec![ConstructorDef {
            name: Symbol::from(format!("{name}Ctor").as_str()),
            docstring: None,
            fields: vec![],
            span: Span::SYNTHETIC,
        }],
        visibility: Visibility::Private,
        docstring: None,
        span: Span::SYNTHETIC,
    }
}

fn minimal_traitdecl(name: &str) -> ParsedEntry {
    ParsedEntry::TraitDecl {
        decl: crate::traits::test_helpers::parse_trait_decl(&format!(
            "(deftrait {name} (identity [x] self))"
        )),
    }
}

fn minimal_traitimpl(trait_name: &str, type_name: &str) -> ParsedEntry {
    ParsedEntry::TraitImpl {
        impl_: TraitImpl {
            head_con_var: None,
            trait_name: cranelisp_types::TraitRef::new(
                None,
                cranelisp_types::TraitName::from(trait_name),
            ),
            target: cranelisp_types::TypeExpr::Named(cranelisp_types::TypeRef::new(
                None,
                TypeName::from(type_name),
            )),
            type_constraints: vec![],
            methods: vec![Defn {
                name: Symbol::from("identity"),
                docstring: None,
                variants: vec![DefnVariant {
                    params: vec![(Symbol::from("x"), None)],
                    body: Expr::var(Symbol::from("x"), Span::new(120, 121)),
                    span: Span::new(110, 122),
                }],
                visibility: Visibility::Private,
                span: Span::new(100, 123),
            }],
            span: Span::new(90, 124),
        },
    }
}

fn macro_entry(name: &str) -> ParsedEntry {
    ParsedEntry::Macro {
        info: cranelisp_types::DefmacroInfo::new(
            Symbol::from(name),
            false,
            None,
            vec![],
            Span::SYNTHETIC,
        ),
    }
}

fn constructor_entry() -> ParsedEntry {
    ParsedEntry::Constructor {
        name: Symbol::from("Some"),
        of_type: TypeName::from("Option"),
        fields: vec![FieldDef {
            name: Symbol::from("val"),
            type_expr: TypeExpr::Named(cranelisp_types::TypeRef::new(None, TypeName::from("a"))),
            span: Span::SYNTHETIC,
        }],
        span: Span::SYNTHETIC,
    }
}

/// Single-defn round trip: Pass 1 registers, Pass 2 body-checks, the
/// staging Def has Pass-2 annotations on `ast`.
#[test]
fn check_forms_single_defn_round_trip() {
    let modules = modules();
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    let parsed = vec![one_variant_defn("solo")];
    check_forms::<(), ()>(parsed, &mut ctx, &modules, &no_aliases(), &no_fallback())
        .expect("clean check_forms");

    let guard = modules.get(&module_path()).expect("module exists");
    let entry = guard.get("solo").expect("solo registered");
    let callable = entry.callable().expect("solo is callable");
    assert!(matches!(
        callable.arm.life,
        Life::Concrete { ast: Some(_), .. }
    ));
}

/// `check_type_expr` (0231): a standalone type expression resolves its
/// leaf names against the supplied symbol-table view and yields the
/// concrete `Type`. A schema-declared ADT name reachable from the module
/// resolves; an unreachable name is a `CheckError` (the +Neg facet — the
/// host surfaces this as a DLL-load error).
#[test]
fn check_type_expr_resolves_known_adt_and_rejects_unknown() {
    use cranelisp_types::{FQTypeName, Type, TypeDefInfo, TypeRef};

    let modules = modules();
    // Seed a nullary ADT `Color` into the module's live table.
    {
        let mut guard = modules.get_mut(&module_path()).expect("module exists");
        guard
            .install_binding(
                Symbol::from("Color"),
                Binding::new(
                    Decl::Type(TypeRecord::Defined {
                        info: TypeDefInfo {
                            name: FQTypeName::new(module_path(), TypeName::from("Color")),
                            type_params: vec![],
                            constructors: vec![],
                        },
                        docstring: None,
                    }),
                    Visibility::Public,
                ),
            )
            .unwrap();
    }

    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());

    // Positive: a reachable ADT name resolves to its ADT type.
    let color = TypeExpr::Named(TypeRef::new(None, TypeName::from("Color")));
    let ty = check_type_expr::<(), ()>(
        &color,
        &mut ctx,
        &modules,
        &no_aliases(),
        &no_fallback(),
        &module_path(),
        Span::SYNTHETIC,
    )
    .expect("Color resolves");
    assert_eq!(
        ty,
        Type::ADT(
            FQTypeName::new(module_path(), TypeName::from("Color")),
            vec![]
        )
    );

    // A function sig over the ADT resolves, and free type vars (`:a`) get
    // fresh ids rather than failing as unknown names.
    let fn_sig = TypeExpr::FnType(
        vec![TypeExpr::TypeVar(Symbol::from("a")), color.clone()],
        Box::new(TypeExpr::TypeVar(Symbol::from("a"))),
    );
    let fn_ty = check_type_expr::<(), ()>(
        &fn_sig,
        &mut ctx,
        &modules,
        &no_aliases(),
        &no_fallback(),
        &module_path(),
        Span::SYNTHETIC,
    )
    .expect("fn sig over Color + type var resolves");
    match fn_ty {
        Type::Fn(params, ret) => {
            assert_eq!(params.len(), 2);
            // Both `:a` occurrences map to the same fresh var.
            assert!(matches!(params[0], Type::Var(_)));
            assert_eq!(params[0], *ret, "both :a occurrences share one id");
        }
        other => panic!("expected Fn type, got {other:?}"),
    }

    // +Neg: an unreachable name is a CheckError, not a silent success.
    let nope = TypeExpr::Named(TypeRef::new(None, TypeName::from("Nope")));
    let err = check_type_expr::<(), ()>(
        &nope,
        &mut ctx,
        &modules,
        &no_aliases(),
        &no_fallback(),
        &module_path(),
        Span::SYNTHETIC,
    )
    .expect_err("unknown type name must be a CheckError");
    assert!(matches!(err, CheckError::TypeError { .. }));
}

/// TX-10 (FIXME 0590 Step A): the platform-sig `check_type_expr` mints each
/// free type-var name on first sight (replacing the deleted
/// `collect_type_var_ids` pre-walk). The mint-on-miss must reproduce the
/// pre-walk's shared ids: two occurrences of `a` in one sig co-refer to ONE
/// id, while `a` and `b` stay DISTINCT.
// spec: spec/03-types.md §3.3 — free type-var co-reference within one sig
#[test]
fn check_type_expr_free_var_coreference_and_distinctness() {
    use cranelisp_types::Type;

    let modules = modules();
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());

    // (Fn [a b a] b): the two `a` share one id; `a` and `b` are distinct.
    let sig = TypeExpr::FnType(
        vec![
            TypeExpr::TypeVar(Symbol::from("a")),
            TypeExpr::TypeVar(Symbol::from("b")),
            TypeExpr::TypeVar(Symbol::from("a")),
        ],
        Box::new(TypeExpr::TypeVar(Symbol::from("b"))),
    );
    let ty = check_type_expr::<(), ()>(
        &sig,
        &mut ctx,
        &modules,
        &no_aliases(),
        &no_fallback(),
        &module_path(),
        Span::SYNTHETIC,
    )
    .expect("free-var sig resolves");
    match ty {
        Type::Fn(params, ret) => {
            assert_eq!(params.len(), 3);
            assert!(matches!(params[0], Type::Var(_)));
            assert_eq!(params[0], params[2], "both `a` occurrences share one id");
            assert_eq!(params[1], *ret, "both `b` occurrences share one id");
            assert_ne!(params[0], params[1], "`a` and `b` must be distinct ids");
        }
        other => panic!("expected Fn type, got {other:?}"),
    }

    // A `/`-qualified name is a module-qualified reference, never a var, so
    // it does NOT mint — it falls to a resolution error (F2/0589).
    let qual = TypeExpr::TypeVar(Symbol::from("user/int"));
    let err = check_type_expr::<(), ()>(
        &qual,
        &mut ctx,
        &modules,
        &no_aliases(),
        &no_fallback(),
        &module_path(),
        Span::SYNTHETIC,
    )
    .expect_err("a `/`-qualified TypeVar must not mint");
    assert!(matches!(err, CheckError::TypeError { .. }));
}

/// Multi-form forward-reference: two defns where the second body
/// references the first. Both signatures must register in Pass 1 before
/// any body checks in Pass 2 — this is the Pass-1-to-Pass-2 state
/// threading that pre-S66's two-function split broke.
#[test]
fn check_forms_forward_reference_works() {
    let modules = modules();
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());

    // first: () -> Int = 0
    // second: () -> Int = first  (calls first)
    let first = one_variant_defn("first");
    let second = ParsedEntry::Def {
        name: Symbol::from("second"),
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::Apply {
                callee: Box::new(Expr::var(Symbol::from("first"), Span::SYNTHETIC)),
                args: vec![],
                span: Span::SYNTHETIC,
                inferred_type: None,
                resolved_call: None,
            },
            span: Span::SYNTHETIC,
        }],
        visibility: Visibility::Private,
        docstring: None,
        span: Span::SYNTHETIC,
    };

    let parsed = vec![first, second];
    check_forms::<(), ()>(parsed, &mut ctx, &modules, &no_aliases(), &no_fallback())
        .expect("clean check_forms");

    let guard = modules.get(&module_path()).expect("module exists");
    assert!(guard.get("first").is_some(), "first registered");
    assert!(guard.get("second").is_some(), "second registered");
}

/// Pass 1 → Pass 2 state threading regression test. Pre-S66 the
/// two-function shape created a fresh `ModuleCheckAccumulator` per call,
/// so Pass 1's registered signature facts did not flow to Pass 2. The
/// single-function
/// `check_forms` shape closes this hole by construction: the accumulator
/// lives in `check_forms`'s frame and persists across both internal
/// passes.
#[test]
fn check_forms_pass_state_threading_is_intact() {
    let modules = modules();
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    let parsed = vec![one_variant_defn("twopass")];
    // Pre-S66: this would fail with "missing type vars" because Pass 1
    // and Pass 2 ran in separate calls with separate accumulators.
    // Post-S66: the accumulator persists; this succeeds.
    check_forms::<(), ()>(parsed, &mut ctx, &modules, &no_aliases(), &no_fallback())
        .expect("state threading should keep type vars alive across passes");
}

/// Mixed cluster: Defn → TypeDef → TraitDecl → TraitImpl → Macro all in
/// one call. Macro entries are filtered out (handled at the orchestrator
/// boundary); the rest land on the staging table.
#[test]
fn check_forms_handles_mixed_form_cluster() {
    let modules = modules();
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    let parsed = vec![
        empty_typedef("MyT"),
        minimal_traitdecl("MyTr"),
        minimal_traitimpl("MyTr", "MyT"),
        one_variant_defn("noargs"),
        macro_entry("m"),
        constructor_entry(),
    ];
    let r = check_forms::<(), ()>(parsed, &mut ctx, &modules, &no_aliases(), &no_fallback());
    // The TypeDef + TraitDecl + TraitImpl + Defn registrations should succeed.
    // Macros and constructors are no-ops at this surface. Trait and impl both
    // carry a method because spec/07-traits.md §7.1 requires `method_sig+`.
    assert!(r.is_ok(), "mixed cluster should typecheck: {r:?}");
    publish_live_impl_shells(&modules);

    let guard = modules.get(&module_path()).expect("module exists");
    // Defn registered
    assert!(guard.get("noargs").is_some(), "Defn registered");
    // TypeDef registered (stored under Symbol::from(TypeName) per
    // `register_type_def` in adt.rs).
    assert!(
        guard.get("MyT").and_then(Binding::type_def_info).is_some(),
        "TypeDef registered with its type facet"
    );
}

/// Cluster mode: smoke test that the function is reachable in `Cluster`
/// mode and returns a structured `Result`. Atomicity properties (live
/// untouched, staging populated) are verified by
/// `check_forms_cluster_mode_writes_go_to_staging` below.
#[test]
fn check_forms_cluster_mode_reachable() {
    let modules = modules();
    let mut staging = SymbolTable::<(), ()>::new_with_params(module_path());
    let mut ctx: SymbolTableAccess<'_, (), ()> =
        SymbolTableAccess::cluster(&modules, &mut staging, module_path());
    let parsed = vec![one_variant_defn("clustered")];
    let r = check_forms::<(), ()>(parsed, &mut ctx, &modules, &no_aliases(), &no_fallback());
    assert!(
        r.is_ok(),
        "cluster-mode check_forms returns structured Result: {r:?}"
    );
}

/// Wave 3b-2c.1 acceptance test: in `SymbolTableAccess::Cluster` mode,
/// `check_forms` writes go to the orchestrator-handed staging table,
/// NOT to the per-module live table. This is the structural pre-S66
/// guarantee that makes whole-cluster atomic commit-or-discard
/// possible.
///
/// Pre-Wave-3b-2c.1 the `let _ = ctx;` bypass in `check_forms` meant
/// writes leaked to live regardless of mode. This test pins the
/// post-bypass behaviour: live is byte-identical to its pre-call state,
/// and staging carries the Defn registration.
///
/// spec: Decision 44 (amended FIXME 0167) — orchestrator-owned staging;
/// invariant 2: `check_forms` is pure with respect to live state.
#[test]
fn check_forms_cluster_mode_writes_go_to_staging() {
    let modules = modules();
    // Pre-call: live is empty (just whatever `modules()` seeded — which
    // is the empty SymbolTable for `module_path`). Snapshot its key set.
    let live_keys_before: std::collections::HashSet<Symbol> = {
        let guard = modules.get(&module_path()).expect("live module exists");
        guard.all_symbols().map(|(name, _)| name.clone()).collect()
    };

    let mut staging = SymbolTable::<(), ()>::new_with_params(module_path());
    {
        let mut ctx: SymbolTableAccess<'_, (), ()> =
            SymbolTableAccess::cluster(&modules, &mut staging, module_path());
        let parsed = vec![one_variant_defn("staged_defn")];
        check_forms::<(), ()>(parsed, &mut ctx, &modules, &no_aliases(), &no_fallback())
            .expect("cluster mode check_forms succeeds");
    }

    // Live is byte-identical (key set unchanged) — the write redirect to
    // staging worked. Pre-fix this assertion would fail because writes
    // leaked to live.
    let live_keys_after: std::collections::HashSet<Symbol> = {
        let guard = modules.get(&module_path()).expect("live module exists");
        guard.all_symbols().map(|(name, _)| name.clone()).collect()
    };
    assert_eq!(
        live_keys_before, live_keys_after,
        "live module must be untouched by cluster-mode check_forms"
    );
    let guard = modules.get(&module_path()).expect("live module exists");
    assert!(
        guard.get("staged_defn").is_none(),
        "staged_defn must NOT appear in live (it should be on staging)"
    );

    // Staging carries the registration.
    assert!(
        staging.get("staged_defn").is_some(),
        "staged_defn must be registered on the staging table"
    );
    assert!(staging.get("staged_defn").unwrap().callable().is_some());
}

/// Wave 3b-2c.3 acceptance test (FIXME 0179): in `SymbolTableAccess::Cluster`
/// mode, a write then a read-back from the SAME `check_forms` call finds
/// the written entry — not via the live table (which is untouched per
/// invariant 2), but through the staging-first read union plumbed via
/// `TypeCheckEnv::current_symbol_table → View::union(staging, live)`.
///
/// Concretely: register `first` and `second` as a two-form cluster where
/// `second`'s body calls `first`. Pass 2's body check of `second` looks up
/// `first` via `infer_var → lookup → lookup_in_current_module →
/// probe_module_entry_owned` — that probe must consult staging first to
/// see the just-registered `first` (which is in staging, not live).
///
/// Pre-3b-2c.3: the live-only `current_symbol_table` accessor + direct
/// `self.modules.get(&state.current_module)` calls in `lookup_in_current_module`
/// would miss the staged `first`, and Pass 2 of `second` would fail with
/// "undefined variable: first".
///
/// spec: Decision 44 (third amendment) — cluster-mode reads dispatch
/// `View::union(staging, live)` per FIXME 0179.
#[test]
fn check_forms_cluster_mode_intra_cluster_forward_ref_via_staging() {
    let modules = modules();
    let mut staging = SymbolTable::<(), ()>::new_with_params(module_path());
    {
        let mut ctx: SymbolTableAccess<'_, (), ()> =
            SymbolTableAccess::cluster(&modules, &mut staging, module_path());
        // first: () -> Int = 0
        // second: () -> Int = first  (calls first)
        let first = one_variant_defn("first");
        let second = ParsedEntry::Def {
            name: Symbol::from("second"),
            variants: vec![DefnVariant {
                params: vec![],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("first"), Span::SYNTHETIC)),
                    args: vec![],
                    span: Span::SYNTHETIC,
                    inferred_type: None,
                    resolved_call: None,
                },
                span: Span::SYNTHETIC,
            }],
            visibility: Visibility::Private,
            docstring: None,
            span: Span::SYNTHETIC,
        };
        let parsed = vec![first, second];
        check_forms::<(), ()>(parsed, &mut ctx, &modules, &no_aliases(), &no_fallback())
            .expect("cluster-mode forward reference must resolve via staging read union");
    }

    // Live is byte-identical (invariant 2 — cluster mode never writes to
    // live during the call). Both entries live on staging.
    let live_guard = modules.get(&module_path()).expect("live module exists");
    assert!(
        live_guard.get("first").is_none(),
        "first must NOT appear in live during cluster mode"
    );
    assert!(
        live_guard.get("second").is_none(),
        "second must NOT appear in live during cluster mode"
    );

    // Staging carries both registrations.
    assert!(staging.get("first").is_some(), "first staged");
    assert!(staging.get("second").is_some(), "second staged");
}

/// Live mode: writes target the live per-module table directly. The
/// staged Def is observable on the modules map after the call.
#[test]
fn check_forms_live_mode_writes_visible_on_modules() {
    let modules = modules();
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    let parsed = vec![one_variant_defn("livewrite")];
    check_forms::<(), ()>(parsed, &mut ctx, &modules, &no_aliases(), &no_fallback())
        .expect("live mode");
    let guard = modules.get(&module_path()).expect("module exists");
    assert!(guard.get("livewrite").is_some());
}

/// Pass 2 failure: the first error short-circuits the loop. Earlier
/// forms' Pass 1 registrations may have landed (atomicity is the
/// orchestrator's responsibility — the caller discards staging on Err).
#[test]
fn check_forms_macro_only_is_noop() {
    let modules = modules();
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    let parsed = vec![macro_entry("m"), constructor_entry()];
    let r = check_forms::<(), ()>(parsed, &mut ctx, &modules, &no_aliases(), &no_fallback());
    assert!(
        r.is_ok(),
        "macro-only / constructor-only cluster is a no-op: {r:?}"
    );
}

/// Repro: REPL `(defn id [x] x)` then `(id 7)` overflows the main-thread
/// stack. This isolates the bug to the typecheck surface — no int
/// orchestration, no frontend, no worker threads, no JIT involved. If
/// this test overflows or hangs, the bug is owned by typecheck.
///
/// Call 1 registers `id` as constrained-poly in live. Call 2 typechecks
/// a caller that invokes `id` with an Int — `finalize_check_result`'s
/// Additive strategy should pick `id` up from live, run Pass 4 mono,
/// register `id$Int` once, and return.
#[test]
fn check_forms_cross_call_constrained_poly_mono_terminates() {
    let modules = modules();

    // Call 1: (defn id [x] x) — body `x` is the param, fully poly.
    // Spans must be unique across nested nodes — production source spans
    // are always unique by their byte ranges. `Span::SYNTHETIC` (0..0) is
    // not safe to share because `record_expr_type` is keyed on span and
    // shared spans cause inferred-type collisions (the outer defn's
    // Fn type overwrites the inner IntLit's Int).
    let id_defn = ParsedEntry::Def {
        name: Symbol::from("id"),
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("x"), None)],
            body: Expr::var(Symbol::from("x"), Span::new(11, 12)),
            span: Span::new(10, 13),
        }],
        visibility: Visibility::Private,
        docstring: None,
        span: Span::new(0, 14),
    };
    {
        let mut ctx: SymbolTableAccess<'_, (), ()> =
            SymbolTableAccess::live(&modules, module_path());
        check_forms::<(), ()>(
            vec![id_defn],
            &mut ctx,
            &modules,
            &no_aliases(),
            &no_fallback(),
        )
        .expect("call 1: register id as constrained-poly");
    }

    // Sanity: `id` registered. Note: pure parametric poly `(defn id [x] x)`
    // has no trait constraints, so `constrained_fn` will be `None`. That's
    // fine — what matters for this repro is that call 2's mono path
    // doesn't overflow.
    {
        let guard = modules.get(&module_path()).expect("module exists");
        assert!(guard.get("id").is_some(), "id registered after call 1");
    }

    // Call 2: (defn caller [] (id 7)) — wraps a bare expr `(id 7)` the
    // way int's `wrap_exprs_as_synthetic_defns` would for REPL input.
    let caller_defn = ParsedEntry::Def {
        name: Symbol::from("caller"),
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::Apply {
                callee: Box::new(Expr::var(Symbol::from("id"), Span::new(101, 103))),
                args: vec![Expr::IntLit {
                    value: 7,
                    span: Span::new(104, 105),
                    inferred_type: None,
                }],
                span: Span::new(100, 106),
                inferred_type: None,
                resolved_call: None,
            },
            span: Span::new(90, 107),
        }],
        visibility: Visibility::Private,
        docstring: None,
        span: Span::new(80, 110),
    };
    let mut ctx2: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    check_forms::<(), ()>(
        vec![caller_defn],
        &mut ctx2,
        &modules,
        &no_aliases(),
        &no_fallback(),
    )
    .expect("call 2: monomorphise (id 7) — must not overflow");

    // Assert: the full-signature `id` mono entry is registered in live.
    let id_int = "(test_form_mod/id [primitives/Int] primitives/Int)";
    let guard = modules.get(&module_path()).expect("module exists");
    assert!(
        guard.get(id_int).is_some(),
        "{id_int} should be registered after call 2 mono"
    );
}

/// A defn whose body references the qualified name `module/name`, where
/// `module` is the absolute module path component of the reference.
fn defn_referencing(name: &str, qualified_ref: &str) -> ParsedEntry {
    ParsedEntry::Def {
        name: Symbol::from(name),
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::var(
                Symbol::from(qualified_ref),
                Span::new(11, 11 + qualified_ref.len() as u32),
            ),
            span: Span::new(10, 40),
        }],
        visibility: Visibility::Private,
        docstring: None,
        span: Span::new(0, 41),
    }
}

/// Gap on a missing module (plain, no alias): an FQ value reference
/// `some.mod/name` whose `some.mod` module is ABSENT from the session
/// symbol tables surfaces `CheckError::Gap(SymbolTypechecked(fq))` with
/// `fq.module == "some.mod"` — the named target module, not the local
/// module.
///
/// spec: facade `typecheck.md` invariant 8 (Gap) §"Enactment";
/// `bounded-contexts.md` §7 (cross-module resolution); ResolutionGap.
// spec: design/typecheck/checked-body-publication.md §6;
//   tests/plan/s121-test-plan.md §3.8 LC-2.
#[test]
fn gap_on_missing_module_plain() {
    let modules = modules();
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    // Body references `some.mod/thing`; `some.mod` is not in `modules`.
    let parsed = vec![defn_referencing("uses_missing", "some.mod/thing")];
    let r = check_forms::<(), ()>(parsed, &mut ctx, &modules, &no_aliases(), &no_fallback());
    match r {
        Err(CheckError::Gap(cranelisp_types::ResolutionGap::SymbolTypechecked(fq))) => {
            assert_eq!(
                fq.module.as_ref(),
                "some.mod",
                "gap module must be the named (absent) target module"
            );
            assert_eq!(fq.symbol.as_ref(), "thing", "gap symbol is the local name");
        }
        other => panic!("expected Gap(SymbolTypechecked) for missing module, got {other:?}"),
    }

    // Cluster-mode retry reconstructs every attempt-local carrier, including
    // the body ledger. The first staging table is discarded with the Gap; the
    // same source is then checked from the top against a fresh staging table
    // after the dependency becomes available.
    let cluster_modules = crate::form::tests::modules();
    let retry_forms = vec![defn_referencing("uses_missing", "some.mod/thing")];
    let mut failed_staging = SymbolTable::<(), ()>::new_with_params(module_path());
    {
        let mut failed_ctx =
            SymbolTableAccess::cluster(&cluster_modules, &mut failed_staging, module_path());
        assert!(matches!(
            check_forms::<(), ()>(
                retry_forms.clone(),
                &mut failed_ctx,
                &cluster_modules,
                &no_aliases(),
                &no_fallback(),
            ),
            Err(CheckError::Gap(
                cranelisp_types::ResolutionGap::SymbolTypechecked(_)
            ))
        ));
    }
    assert!(
        cluster_modules
            .get(&module_path())
            .unwrap()
            .get("uses_missing")
            .is_none(),
        "the failed cluster attempt must not publish its registered body"
    );
    drop(failed_staging);

    seed_module(&cluster_modules, "some.mod", "thing");
    let mut retry_staging = SymbolTable::<(), ()>::new_with_params(module_path());
    {
        let mut retry_ctx =
            SymbolTableAccess::cluster(&cluster_modules, &mut retry_staging, module_path());
        check_forms::<(), ()>(
            retry_forms,
            &mut retry_ctx,
            &cluster_modules,
            &no_aliases(),
            &no_fallback(),
        )
        .expect("fresh attempt rebuilds and publishes the retried body once");
    }
    let callable = retry_staging
        .get("uses_missing")
        .and_then(Binding::callable)
        .expect("retry publishes exactly one callable");
    assert!(matches!(
        callable.arm.life,
        Life::Concrete { ast: Some(_), .. }
    ));
}

fn qualified_type(module: &str, name: &str) -> TypeExpr {
    TypeExpr::Named(cranelisp_types::TypeRef::new(
        Some(ModuleFullPath::from(module)),
        TypeName::from(name),
    ))
}

fn defn_with_param_annotation(name: &str, annotation: TypeExpr) -> ParsedEntry {
    ParsedEntry::Def {
        name: Symbol::from(name),
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("t"), Some(annotation))],
            body: unit_body(),
            span: Span::new(10, 40),
        }],
        visibility: Visibility::Private,
        docstring: None,
        span: Span::new(0, 41),
    }
}

fn assert_type_gap(result: Result<CheckResult, CheckError>, module: &str, name: &str) {
    match result {
        Err(CheckError::Gap(cranelisp_types::ResolutionGap::Type(fqt))) => {
            assert_eq!(fqt.module.as_ref(), module, "gap names the absent module");
            assert_eq!(fqt.name.as_ref(), name, "gap names the referenced type");
        }
        other => panic!("expected Gap(Type({module}/{name})), got {other:?}"),
    }
}

// spec: spec/08-modules.md §8.5.4 edge 1 — an unresolved FQ type in an
// annotation is a resolution-layer `Type` gap (design/typecheck/typecheck.md §7.3.1).
#[test]
fn type_gap_on_missing_module_param_annotation() {
    let modules = modules();
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    let parsed = vec![defn_with_param_annotation(
        "takes_missing",
        qualified_type("some.mod", "T"),
    )];
    let r = check_forms::<(), ()>(parsed, &mut ctx, &modules, &no_aliases(), &no_fallback());
    assert_type_gap(r, "some.mod", "T");
}

// spec: spec/08-modules.md §8.5.4 edge 1 — the `deftype` field route
// (design/typecheck/typecheck.md §7.3.1).
#[test]
fn type_gap_on_missing_module_deftype_field() {
    let modules = modules();
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    let parsed = vec![ParsedEntry::TypeDef {
        name: TypeName::from("Holder"),
        type_params: vec![],
        constructors: vec![ConstructorDef {
            name: Symbol::from("Holder"),
            docstring: None,
            fields: vec![FieldDef {
                name: Symbol::from("held"),
                type_expr: qualified_type("some.mod", "T"),
                span: Span::new(5, 20),
            }],
            span: Span::new(1, 25),
        }],
        visibility: Visibility::Private,
        docstring: None,
        span: Span::new(0, 26),
    }];
    let r = check_forms::<(), ()>(parsed, &mut ctx, &modules, &no_aliases(), &no_fallback());
    assert_type_gap(r, "some.mod", "T");
}

// spec: spec/08-modules.md §8.5.4 edges 1–2 — the type gap carries the
// alias-substituted module (§8.6.6), never the spelled alias.
#[test]
fn type_gap_on_missing_module_via_alias() {
    let modules = modules();
    let aliases = ModuleAliases::new();
    aliases.insert(
        cranelisp_types::module_alias_key(&module_path(), "r"),
        cranelisp_types::ModuleAliasEntry::new(
            ModuleFullPath::from("real.target"),
            Visibility::Public,
            Span::SYNTHETIC,
        ),
    );
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    let parsed = vec![defn_with_param_annotation(
        "takes_aliased",
        qualified_type("r", "T"),
    )];
    let r = check_forms::<(), ()>(parsed, &mut ctx, &modules, &aliases, &no_fallback());
    assert_type_gap(r, "real.target", "T");
}

// spec: spec/08-modules.md §8.5.4 edges 1 and 4 — only an ABSENT module is a
// gap; a present module without the member stays a located type error.
#[test]
fn no_type_gap_when_module_present_but_type_absent_neg() {
    let modules = modules();
    seed_module(&modules, "some.mod", "thing");
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    let parsed = vec![defn_with_param_annotation(
        "takes_unknown",
        qualified_type("some.mod", "T"),
    )];
    let r = check_forms::<(), ()>(parsed, &mut ctx, &modules, &no_aliases(), &no_fallback());
    match r {
        Err(CheckError::TypeError { message, .. }) => assert!(
            message.contains('T'),
            "the type error names the missing type: {message}"
        ),
        other => panic!("expected a located TypeError, got {other:?}"),
    }
}

// spec: spec/08-modules.md §8.5.4 edge 1 — an impl target naming an absent
// module (design/typecheck/typecheck.md §7.3.1: the impl-target route through
// the one projection).
#[test]
fn type_gap_on_missing_module_impl_target() {
    let modules = modules();
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    let ParsedEntry::TraitImpl { mut impl_ } = minimal_traitimpl("MyTr", "T") else {
        unreachable!("minimal_traitimpl builds a TraitImpl");
    };
    impl_.target = qualified_type("some.mod", "T");
    let parsed = vec![minimal_traitdecl("MyTr"), ParsedEntry::TraitImpl { impl_ }];
    let r = check_forms::<(), ()>(parsed, &mut ctx, &modules, &no_aliases(), &no_fallback());
    assert_type_gap(r, "some.mod", "T");
}

// ---- Type-or-trait annotations (design/typecheck/typecheck.md §7.3.2, U1–U6) ----

fn source_entries(source: &str) -> Vec<ParsedEntry> {
    cranelisp_frontend::parse(source)
        .expect("source parses")
        .iter()
        .flat_map(|sexp| cranelisp_frontend::build_form(sexp).expect("source builds"))
        .collect()
}

fn check_source_in(
    modules: &DashMap<ModuleFullPath, SymbolTable<(), ()>>,
    module: ModuleFullPath,
    aliases: &ModuleAliases,
    source: &str,
) -> Result<CheckResult, CheckError> {
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(modules, module);
    let result = check_forms::<(), ()>(
        source_entries(source),
        &mut ctx,
        modules,
        aliases,
        &no_fallback(),
    );
    publish_live_impl_shells(modules);
    result
}

/// Module `b` declares `Tr`; with `int_impl`, it imports the scalar `Int` from
/// `primitives`, where bootstrap installs it (spec §8.9.1), and implements
/// `Tr` for it.
fn seed_trait_module_b(modules: &DashMap<ModuleFullPath, SymbolTable<(), ()>>, int_impl: bool) {
    let b = ModuleFullPath::from("b");
    let mut table = SymbolTable::<(), ()>::new_with_params(b.clone());
    if int_impl {
        let primitives = ModuleFullPath::from("primitives");
        let mut primitives_table = SymbolTable::<(), ()>::new_with_params(primitives.clone());
        primitives_table
            .install_binding(
                Symbol::from("Int"),
                Binding::new(
                    Decl::Type(TypeRecord::Intrinsic {
                        ty: cranelisp_types::Type::Int,
                        docstring: None,
                    }),
                    Visibility::Public,
                ),
            )
            .unwrap();
        modules.insert(primitives.clone(), primitives_table);
        table
            .expose_candidate(
                Symbol::from("Int"),
                cranelisp_types::FQSymbol {
                    module: primitives,
                    symbol: Symbol::from("Int"),
                },
                Visibility::Private,
            )
            .unwrap();
    }
    modules.insert(b.clone(), table);
    let source = if int_impl {
        "(deftrait Tr (tr [x] self)) (impl Tr Int (defn tr [x] x))"
    } else {
        "(deftrait Tr (tr [x] self))"
    };
    check_source_in(modules, b, &no_aliases(), source).expect("module b checks");
}

fn alias_bb_to_b() -> ModuleAliases {
    let aliases = ModuleAliases::new();
    aliases.insert(
        cranelisp_types::module_alias_key(&module_path(), "bb"),
        cranelisp_types::ModuleAliasEntry::new(
            ModuleFullPath::from("b"),
            Visibility::Public,
            Span::SYNTHETIC,
        ),
    );
    aliases
}

fn param_constraints_of(
    modules: &DashMap<ModuleFullPath, SymbolTable<(), ()>>,
    name: &str,
) -> Vec<String> {
    let guard = modules.get(&module_path()).expect("module exists");
    let callable = guard
        .get(name)
        .and_then(Binding::callable)
        .expect("defn is registered");
    callable
        .arm
        .scheme
        .constraints
        .values()
        .flatten()
        .map(ToString::to_string)
        .collect()
}

// spec: spec/08-modules.md §8.5.4 edge 1; spec/03-types.md §3.9.3 — U1: a
// value annotation naming an absent module is the type gap, not a trait.
#[test]
fn type_or_trait_value_annotation_absent_module_is_type_gap() {
    let modules = modules();
    let r = check_source_in(
        &modules,
        module_path(),
        &no_aliases(),
        "(defn h [t] :some.mod/T t)",
    );
    assert_type_gap(r, "some.mod", "T");
}

// spec: spec/08-modules.md §8.6.1; spec/03-types.md §3.9.3 — U2: a local
// trait of the same bare spelling does not capture a qualified parameter
// annotation.
#[test]
fn type_or_trait_param_annotation_absent_module_not_captured_by_local_trait() {
    let modules = modules();
    let r = check_source_in(
        &modules,
        module_path(),
        &no_aliases(),
        "(deftrait Tr (tr [x] self)) (defn h [:some.mod/Tr x] 7)",
    );
    assert_type_gap(r, "some.mod", "Tr");
}

// spec: spec/08-modules.md §8.6.1; spec/03-types.md §3.9.3 — U3: a qualified
// trait resolves in its named module without an import.
#[test]
fn type_or_trait_param_annotation_resolves_trait_in_named_module() {
    let modules = modules();
    seed_trait_module_b(&modules, false);
    check_source_in(
        &modules,
        module_path(),
        &no_aliases(),
        "(defn h [:b/Tr x] 7)",
    )
    .expect("`:b/Tr` names the trait in `b`");
    assert_eq!(
        param_constraints_of(&modules, "h"),
        vec!["b/Tr".to_string()]
    );
}

// spec: spec/08-modules.md §8.6.6; spec/03-types.md §3.3.3 — U4: the
// satisfaction check looks up the impl in the alias target, not the alias.
#[test]
fn type_or_trait_value_annotation_through_alias_checks_impl_in_target() {
    let modules = modules();
    seed_trait_module_b(&modules, true);
    check_source_in(
        &modules,
        module_path(),
        &alias_bb_to_b(),
        "(defn h [] :bb/Tr 5)",
    )
    .expect("`b` implements `Tr` for `Int`");
}

// spec: spec/08-modules.md §8.6.6; spec/03-types.md §3.9.3 — U5: the
// parameter constraint records the alias target as the trait's home.
#[test]
fn type_or_trait_param_annotation_through_alias_constrains_target_home() {
    let modules = modules();
    seed_trait_module_b(&modules, false);
    check_source_in(
        &modules,
        module_path(),
        &alias_bb_to_b(),
        "(defn h [:bb/Tr x] 7)",
    )
    .expect("`:bb/Tr` names the trait in `b`");
    assert_eq!(
        param_constraints_of(&modules, "h"),
        vec!["b/Tr".to_string()]
    );
}

// spec: spec/08-modules.md §8.5.4 edge 4 — U6: a present module with neither
// a type nor a trait of that name is a located type error, not a gap.
#[test]
fn type_or_trait_value_annotation_present_module_without_member_is_type_error_neg() {
    let modules = modules();
    seed_module(&modules, "b", "thing");
    let r = check_source_in(
        &modules,
        module_path(),
        &no_aliases(),
        "(defn h [t] :b/X t)",
    );
    assert_located_type_error_naming(r, "X");
}

/// A `TypeError` located at a source span (not synthetic) whose message names
/// `member`, with no gap.
fn assert_located_type_error_naming(result: Result<CheckResult, CheckError>, member: &str) {
    match result {
        Err(CheckError::TypeError { message, location }) => {
            assert_ne!(
                location.span,
                Span::SYNTHETIC,
                "the error is located at the reference: {message}"
            );
            assert!(
                message.contains(member),
                "the type error names `{member}`: {message}"
            );
        }
        other => panic!("expected a located TypeError naming `{member}`, got {other:?}"),
    }
}

// ---- Qualified stacked bounds and constructor patterns (typecheck.md §3.5) ----

/// A module whose table carries the intrinsic `Int`, then `source`.
fn seed_module_with_int(
    modules: &DashMap<ModuleFullPath, SymbolTable<(), ()>>,
    module: &str,
    source: &str,
) {
    let path = ModuleFullPath::from(module);
    let mut table = SymbolTable::<(), ()>::new_with_params(path.clone());
    table
        .install_binding(
            Symbol::from("Int"),
            Binding::new(
                Decl::Type(TypeRecord::Intrinsic {
                    ty: cranelisp_types::Type::Int,
                    docstring: None,
                }),
                Visibility::Public,
            ),
        )
        .unwrap();
    modules.insert(path.clone(), table);
    check_source_in(modules, path, &no_aliases(), source).expect("seeded module checks");
}

/// Module `b` declares the public type `T` with constructor `C` (or, with
/// `private`, the private type `T` whose constructor `C` is private).
fn seed_ctor_module(
    modules: &DashMap<ModuleFullPath, SymbolTable<(), ()>>,
    module: &str,
    private: bool,
) {
    let deftype = if private { "deftype-" } else { "deftype" };
    seed_module_with_int(
        modules,
        module,
        &format!("({deftype} T (C [:Int v])) (defn mk [] (C 1))"),
    );
}

/// The module that defines the ADT of `name`'s first parameter.
fn first_param_adt_module(
    modules: &DashMap<ModuleFullPath, SymbolTable<(), ()>>,
    name: &str,
) -> String {
    let guard = modules.get(&module_path()).expect("module exists");
    let callable = guard
        .get(name)
        .and_then(Binding::callable)
        .expect("defn is registered");
    match &callable.arm.scheme.ty {
        cranelisp_types::Type::Fn(params, _) => match params.first() {
            Some(cranelisp_types::Type::ADT(fqtn, _)) => fqtn.module.to_string(),
            other => panic!("expected an ADT parameter, got {other:?}"),
        },
        other => panic!("expected a function scheme, got {other:?}"),
    }
}

const PATTERN_ON_PARAM: &str = "(defn f [x] (match x [(PAT v) v]))";

fn pattern_source(constructor: &str) -> String {
    PATTERN_ON_PARAM.replace("PAT", constructor)
}

// spec: spec/08-modules.md §8.6.6 step 1; spec/03-types.md §3.9.2 — B1: each
// member of a stacked bound resolves as written, so an alias qualifier names
// the aliased module.
#[test]
fn stacked_bound_through_alias_constrains_target_home() {
    let modules = modules();
    seed_trait_module_b(&modules, false);
    check_source_in(
        &modules,
        module_path(),
        &alias_bb_to_b(),
        "(deftrait T1 (t1 [x] self)) (defn f [:T1 :bb/Tr x] 7)",
    )
    .expect("`:bb/Tr` names the trait in `b`");
    let constraints = param_constraints_of(&modules, "f");
    assert!(
        constraints.contains(&"b/Tr".to_string()),
        "the stacked member's home is the alias target: {constraints:?}"
    );
    assert!(
        !constraints.iter().any(|c| c.starts_with("bb/")),
        "no constraint names the alias: {constraints:?}"
    );
}

// spec: spec/08-modules.md §8.5.4 edge 1; spec/03-types.md §3.9.2 — B2: a
// stacked member naming an absent module is the form's `Type` gap.
#[test]
fn stacked_bound_absent_module_is_type_gap() {
    let modules = modules();
    let r = check_source_in(
        &modules,
        module_path(),
        &no_aliases(),
        "(deftrait T1 (t1 [x] self)) (defn f [:T1 :nosuch/Tr x] 7)",
    );
    assert_type_gap(r, "nosuch", "Tr");
}

// spec: spec/08-modules.md §8.5.4 edge 4; spec/03-types.md §3.9.2 — B3: a
// present module without the trait is a located error, not a gap.
#[test]
fn stacked_bound_present_module_without_trait_is_type_error_neg() {
    let modules = modules();
    seed_module(&modules, "b", "thing");
    let r = check_source_in(
        &modules,
        module_path(),
        &no_aliases(),
        "(deftrait T1 (t1 [x] self)) (defn f [:T1 :b/Tr x] 7)",
    );
    assert_located_type_error_naming(r, "Tr");
}

// spec: spec/03-types.md §3.9.2 — B4 (control): bare stacked members keep
// their current-module homes.
#[test]
fn stacked_bound_bare_members_unchanged() {
    let modules = modules();
    check_source_in(
        &modules,
        module_path(),
        &no_aliases(),
        "(deftrait T1 (t1 [x] self)) (deftrait T2 (t2 [x] self)) (defn f [:T1 :T2 x] 7)",
    )
    .expect("bare stacked bound");
    let mut constraints = param_constraints_of(&modules, "f");
    constraints.sort();
    assert_eq!(
        constraints,
        vec![
            "test_form_mod/T1".to_string(),
            "test_form_mod/T2".to_string()
        ]
    );
}

// ---- Renamed trait references (typecheck.md §7.3.2, the declaration's identity) ----

/// Module `b` declares `Tr` and `Tu`, each implemented for `Int`; the test
/// module binds `b/Tr` under the renamed local `Sz`, as
/// `(import [b [(Tr Sz)]])` would (spec §8.3.5).
fn seed_renamed_trait_import(modules: &DashMap<ModuleFullPath, SymbolTable<(), ()>>) {
    seed_trait_module_b(modules, true);
    check_source_in(
        modules,
        ModuleFullPath::from("b"),
        &no_aliases(),
        "(deftrait Tu (tu [x] self)) (impl Tu Int (defn tu [x] x))",
    )
    .expect("module b checks");
    modules
        .get_mut(&module_path())
        .unwrap()
        .expose_candidate(
            Symbol::from("Sz"),
            cranelisp_types::FQSymbol {
                module: ModuleFullPath::from("b"),
                symbol: Symbol::from("Tr"),
            },
            Visibility::Private,
        )
        .unwrap();
}

// spec: spec/08-modules.md §8.3.5; spec/03-types.md §3.9.3 — a parameter
// constraint written through a renamed trait names the declaration `b/Tr`,
// so a call at `Int` finds `b`'s impl.
#[test]
fn renamed_trait_param_constraint_is_the_declarations_and_finds_its_impl() {
    let modules = modules();
    seed_renamed_trait_import(&modules);
    check_source_in(&modules, module_path(), &no_aliases(), "(defn h [:Sz x] 7)")
        .expect("`Sz` names the trait `b/Tr`");
    assert_eq!(
        param_constraints_of(&modules, "h"),
        vec!["b/Tr".to_string()]
    );
    check_source_in(&modules, module_path(), &no_aliases(), "(defn g [] (h 5))")
        .expect("`b/Tr` is implemented for `Int`");
}

// spec: spec/08-modules.md §8.3.5; spec/03-types.md §3.3.3 — a value
// annotation through a renamed trait checks the declaration's impl.
#[test]
fn renamed_trait_value_annotation_checks_the_declarations_impl() {
    let modules = modules();
    seed_renamed_trait_import(&modules);
    check_source_in(&modules, module_path(), &no_aliases(), "(defn h [] :Sz 5)")
        .expect("`b/Tr` is implemented for `Int`");
}

// spec: spec/08-modules.md §8.3.5; spec/03-types.md §3.9.2 — a stacked
// member written through a renamed trait names the declaration, never the
// spelling, and a call at `Int` finds both impls.
#[test]
fn renamed_trait_stacked_member_is_the_declarations_and_finds_its_impl() {
    let modules = modules();
    seed_renamed_trait_import(&modules);
    check_source_in(
        &modules,
        module_path(),
        &no_aliases(),
        "(defn f [:b/Tu :Sz x] 7)",
    )
    .expect("both stacked members name traits in `b`");
    let mut constraints = param_constraints_of(&modules, "f");
    constraints.sort();
    assert_eq!(constraints, vec!["b/Tr".to_string(), "b/Tu".to_string()]);
    check_source_in(&modules, module_path(), &no_aliases(), "(defn g [] (f 5))")
        .expect("both stacked members are implemented for `Int`");
}

// spec: spec/08-modules.md §8.6.5, §8.6.6 step 1; spec/06-pattern-matching.md
// §6.2.1 — P1: an alias-qualified constructor pattern resolves in the aliased
// module, as its value twin does.
#[test]
fn qualified_ctor_pattern_through_alias_resolves_in_target() {
    let modules = modules();
    seed_ctor_module(&modules, "b", false);
    check_source_in(
        &modules,
        module_path(),
        &alias_bb_to_b(),
        &pattern_source("bb/C"),
    )
    .expect("`(bb/C v)` names `b`'s constructor");
    assert_eq!(first_param_adt_module(&modules, "f"), "b");
}

// spec: spec/08-modules.md §8.6.5, §8.7.3 — P2: a private constructor is not
// reachable by a qualified pattern; the outcome is the value twin's.
#[test]
fn qualified_ctor_pattern_private_constructor_matches_value_twin_neg() {
    let modules = modules();
    seed_ctor_module(&modules, "b", true);
    let value = check_source_in(
        &modules,
        module_path(),
        &no_aliases(),
        "(defn g [] (b/C 1))",
    );
    let pattern = check_source_in(
        &modules,
        module_path(),
        &no_aliases(),
        &pattern_source("b/C"),
    );
    match (&value, &pattern) {
        (Err(CheckError::Gap(value_gap)), Err(CheckError::Gap(pattern_gap))) => {
            assert_eq!(
                pattern_gap, value_gap,
                "the pattern requests the value twin's gap"
            )
        }
        (Err(CheckError::TypeError { .. }), Err(CheckError::TypeError { .. })) => {}
        _ => panic!("pattern {pattern:?} must be rejected as the value twin {value:?} is"),
    }
}

// spec: spec/08-modules.md §8.5.4 edge 1 (pattern position) — P3: a qualified
// pattern naming an absent module returns the value twin's gap.
#[test]
fn qualified_ctor_pattern_absent_module_is_value_twin_gap() {
    let modules = modules();
    let value = check_source_in(
        &modules,
        module_path(),
        &no_aliases(),
        "(defn g [] (b/C 1))",
    );
    let pattern = check_source_in(
        &modules,
        module_path(),
        &no_aliases(),
        &pattern_source("b/C"),
    );
    let Err(CheckError::Gap(value_gap)) = value else {
        panic!("value twin gaps: {value:?}");
    };
    match pattern {
        Err(CheckError::Gap(pattern_gap)) => assert_eq!(pattern_gap, value_gap),
        other => panic!("expected the value twin's gap {value_gap:?}, got {other:?}"),
    }
}

// spec: spec/08-modules.md §8.11.2 item 1, §8.11.2.1, §8.6.5 — P4: a
// registered child `test_form_mod.q` that the module never declared with
// `(mod q)` is not a reading of `q`; the pattern names absolute `q`.
#[test]
fn qualified_ctor_pattern_ignores_undeclared_child_module() {
    let modules = modules();
    seed_ctor_module(&modules, "test_form_mod.q", false);
    seed_ctor_module(&modules, "q", false);
    check_source_in(
        &modules,
        module_path(),
        &no_aliases(),
        &pattern_source("q/C"),
    )
    .expect("`(q/C v)` resolves");
    assert_eq!(first_param_adt_module(&modules, "f"), "q");
}

// spec: spec/06-pattern-matching.md §6.2.1 — P5 (control): a qualified
// non-constructor is a located pattern error with no gap.
#[test]
fn qualified_non_constructor_pattern_is_located_error_neg() {
    let modules = modules();
    seed_module(&modules, "b", "f");
    let r = check_source_in(
        &modules,
        module_path(),
        &no_aliases(),
        &pattern_source("b/f"),
    );
    assert_located_type_error_naming(r, "unknown constructor in pattern: b/f");
}

// spec: spec/09-macros.md §9.3 — P6 (control): the quasiquote lowering's
// qualified `macros/SCons` pattern resolves from a module without an import.
#[test]
fn qualified_macros_scons_pattern_resolves() {
    let modules = modules();
    seed_module_with_int(
        &modules,
        "macros",
        "(deftype SList SNil (SCons [:Int h :SList t]))",
    );
    check_source_in(
        &modules,
        module_path(),
        &no_aliases(),
        "(defn f [x] (match x [(macros/SCons h t) h macros/SNil 0]))",
    )
    .expect("`macros/SCons` resolves in pattern position");
    assert_eq!(first_param_adt_module(&modules, "f"), "macros");
}

// ---- Lookup-dependency producer census (typecheck.md §3.4; LD-C) ----

/// A world with `b` (trait `Tr` with an `Int` impl, type `T` with
/// constructor `C`, function `f`), absolute `q` and the registered but
/// undeclared child `test_form_mod.q` (each with function `g`, type `T` with
/// constructor `C`).
fn census_world() -> Arc<DashMap<ModuleFullPath, SymbolTable<(), ()>>> {
    let modules = modules();
    seed_module_with_int(
        &modules,
        "b",
        "(deftrait Tr (tr [x] self)) (impl Tr Int (defn tr [x] x)) \
         (deftype T (C [:Int v])) (defn f [] 1)",
    );
    for module in ["q", "test_form_mod.q"] {
        seed_module_with_int(&modules, module, "(deftype T (C [:Int v])) (defn g [] 2)");
    }
    modules
}

/// Check `source` as one cluster and return the lookup dependencies its
/// staging table received, or the rendered check error.
fn staged_lookup_dependencies(
    modules: &DashMap<ModuleFullPath, SymbolTable<(), ()>>,
    aliases: &ModuleAliases,
    source: &str,
) -> Result<Vec<String>, String> {
    let mut staging = SymbolTable::<(), ()>::new_with_params(module_path());
    {
        let mut ctx = SymbolTableAccess::cluster(modules, &mut staging, module_path());
        check_forms::<(), ()>(
            source_entries(source),
            &mut ctx,
            modules,
            aliases,
            &no_fallback(),
        )
        .map_err(|error| format!("{error:?}"))?;
    }
    publish_held_impl_shells(&mut staging);
    Ok(staging
        .lookup_dependencies()
        .map(ToString::to_string)
        .collect())
}

// spec: design/typecheck/typecheck.md §3.4 route census; spec/08-modules.md
// §8.6.6 — every census route records the module whose table answered, after
// alias substitution, for a successful cluster.
#[test]
fn lookup_dependency_census_records_answering_module() {
    let rows: &[(&str, &str, &str)] = &[
        ("value", "(defn h [] (b/f))", "b"),
        ("value, alias", "(defn h [] (bb/f))", "b"),
        ("value, undeclared child", "(defn h [] (q/g))", "q"),
        ("value-position constructor", "(defn h [] (b/C 1))", "b"),
        ("qualified dotted member", "(defn h [] (b/T.C 1))", "b"),
        ("type annotation", "(defn h [:b/T x] x)", "b"),
        ("type annotation, alias", "(defn h [:bb/T x] x)", "b"),
        (
            "deftype field",
            "(deftype W (W0 [:b/T w])) (defn h [] 0)",
            "b",
        ),
        (
            "impl target",
            "(deftrait L (l [x] self)) (impl L b/T (defn l [x] x))",
            "b",
        ),
        ("trait, step R", "(defn h [:b/Tr x] 7)", "b"),
        ("trait, step R, alias", "(defn h [:bb/Tr x] 7)", "b"),
        (
            "stacked bound",
            "(deftrait T1 (t1 [x] self)) (defn h [:T1 :b/Tr x] 7)",
            "b",
        ),
        (
            "stacked bound, alias",
            "(deftrait T1 (t1 [x] self)) (defn h [:T1 :bb/Tr x] 7)",
            "b",
        ),
        ("pattern", "(defn h [x] (match x [(b/C v) v]))", "b"),
        ("pattern, alias", "(defn h [x] (match x [(bb/C v) v]))", "b"),
        (
            "pattern, undeclared child",
            "(defn h [x] (match x [(q/C v) v]))",
            "q",
        ),
    ];
    let aliases = alias_bb_to_b();
    let mut failures = Vec::new();
    for (route, source, expected) in rows {
        let modules = census_world();
        match staged_lookup_dependencies(&modules, &aliases, source) {
            Ok(recorded) if recorded == vec![expected.to_string()] => {}
            other => failures.push(format!("{route}: `{source}` recorded {other:?}")),
        }
    }
    assert!(
        failures.is_empty(),
        "census rows failed:\n{}",
        failures.join("\n")
    );
}

/// The module that defines the ADT `name` returns.
fn return_adt_module(modules: &DashMap<ModuleFullPath, SymbolTable<(), ()>>, name: &str) -> String {
    let guard = modules.get(&module_path()).expect("module exists");
    let callable = guard
        .get(name)
        .and_then(Binding::callable)
        .expect("defn is registered");
    match &callable.arm.scheme.ty {
        cranelisp_types::Type::Fn(_, ret) => match ret.as_ref() {
            cranelisp_types::Type::ADT(fqtn, _) => fqtn.module.to_string(),
            other => panic!("expected an ADT return, got {other:?}"),
        },
        other => panic!("expected a function scheme, got {other:?}"),
    }
}

/// The modules of `name`'s recorded callees.
fn callee_modules(
    modules: &DashMap<ModuleFullPath, SymbolTable<(), ()>>,
    name: &str,
) -> Vec<String> {
    let guard = modules.get(&module_path()).expect("module exists");
    guard
        .get(name)
        .expect("defn is registered")
        .callees()
        .iter()
        .map(|callee| callee.module.to_string())
        .collect()
}

// spec: spec/08-modules.md §8.11.2 item 1, §8.11.2.1, §8.6.5 —
// design/typecheck/typecheck.md §3.6: a qualified spelling names one module in
// every position. With an undeclared registered child and absolute `q` both
// exporting `mk` and `C`, the value's scheme, its recorded callee and the
// pattern all name `q`; with `(mod q)`'s alias installed, all name the child.
#[test]
fn qualified_value_and_pattern_name_one_module() {
    const SOURCE: &str = "(defn h [] (q/mk)) (defn f [x] (match x [(q/C v) v]))";
    let declared_child = ModuleAliases::new();
    declared_child.insert(
        cranelisp_types::module_alias_key(&module_path(), "q"),
        cranelisp_types::ModuleAliasEntry::new(
            ModuleFullPath::from("test_form_mod.q"),
            Visibility::Private,
            Span::SYNTHETIC,
        ),
    );
    for (leg, aliases, expected) in [
        ("undeclared child", no_aliases(), "q"),
        ("declared child", declared_child, "test_form_mod.q"),
    ] {
        let modules = modules();
        seed_ctor_module(&modules, "test_form_mod.q", false);
        seed_ctor_module(&modules, "q", false);
        check_source_in(&modules, module_path(), &aliases, SOURCE)
            .unwrap_or_else(|error| panic!("{leg}: {error:?}"));
        assert_eq!(
            return_adt_module(&modules, "h"),
            expected,
            "{leg}: value scheme"
        );
        assert_eq!(
            callee_modules(&modules, "h"),
            vec![expected.to_string()],
            "{leg}: recorded target"
        );
        assert_eq!(
            first_param_adt_module(&modules, "f"),
            expected,
            "{leg}: pattern"
        );
    }
}

// spec: spec/08-modules.md §8.11.2 item 1, §8.5.4 edge 4 — a member only the
// undeclared child exports is absent from `q`: the reference is `q`'s gap and
// nothing is resolved in, or recorded for, the child.
#[test]
fn qualified_name_does_not_fall_back_to_undeclared_child_neg() {
    let modules = census_world();
    seed_module_with_int(
        &modules,
        "test_form_mod.q",
        "(deftype K (OnlyChild [:Int n])) (defn only-child [] 3)",
    );
    for (source, member) in [
        ("(defn h [] (q/only-child))", "only-child"),
        ("(defn h [x] (match x [(q/OnlyChild n) n]))", "OnlyChild"),
    ] {
        let mut staging = SymbolTable::<(), ()>::new_with_params(module_path());
        let result = {
            let mut ctx = SymbolTableAccess::cluster(&modules, &mut staging, module_path());
            check_forms::<(), ()>(
                source_entries(source),
                &mut ctx,
                &modules,
                &no_aliases(),
                &no_fallback(),
            )
        };
        match result {
            Err(CheckError::Gap(cranelisp_types::ResolutionGap::SymbolTypechecked(fq))) => {
                assert_eq!(fq.module.as_ref(), "q", "`{source}`: the gap names `q`");
                assert_eq!(fq.symbol.as_ref(), member);
            }
            other => panic!("`{source}`: expected `q`'s member gap, got {other:?}"),
        }
        assert_eq!(staging.lookup_dependencies().count(), 0, "`{source}`");
    }
}

// spec: design/typecheck/typecheck.md §3.4 "Outcomes" — bare and
// self-qualified references carry no lookup module.
#[test]
fn lookup_dependency_census_bare_and_self_qualified_record_nothing() {
    let modules = census_world();
    let recorded = staged_lookup_dependencies(
        &modules,
        &no_aliases(),
        "(defn h [] 1) (defn k [] (h)) (defn m [] (test_form_mod/h))",
    )
    .expect("bare and self-qualified references check");
    assert!(recorded.is_empty(), "recorded {recorded:?}");
}

// spec: design/typecheck/typecheck.md §3.4 "Sink and rollback" — a cluster
// rejected by a later form writes nothing, though an earlier form's
// reference was answered.
#[test]
fn lookup_dependency_rejected_cluster_writes_nothing_neg() {
    let modules = census_world();
    let mut staging = SymbolTable::<(), ()>::new_with_params(module_path());
    let result = {
        let mut ctx = SymbolTableAccess::cluster(&modules, &mut staging, module_path());
        check_forms::<(), ()>(
            source_entries(
                "(defn h [x] (match x [(b/C v) v])) (defn k [x] (match x [(b/Nope v) v]))",
            ),
            &mut ctx,
            &modules,
            &no_aliases(),
            &no_fallback(),
        )
    };
    assert!(
        result.is_err(),
        "the unknown constructor rejects the cluster"
    );
    assert_eq!(staging.lookup_dependencies().count(), 0);
}

// spec: design/typecheck/typecheck.md §3.4 "Sink and rollback" — live mode
// has no sink, so the live table's set is untouched.
#[test]
fn lookup_dependency_live_mode_records_nothing() {
    let modules = census_world();
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    check_forms::<(), ()>(
        source_entries("(defn h [] (b/f))"),
        &mut ctx,
        &modules,
        &no_aliases(),
        &no_fallback(),
    )
    .expect("live-mode check");
    let guard = modules.get(&module_path()).expect("module exists");
    assert_eq!(guard.lookup_dependencies().count(), 0);
}

/// Gap on a missing module reached VIA an alias: an alias `m/real`
/// (owner-prefixed key `<owner>.real`) targeting `real.target`, where
/// `real.target` is ABSENT. A reference through the alias must FOLLOW the
/// alias before deciding the gap — the gap's `fq.module` is the resolved
/// target `real.target`, NOT the bare alias prefix. This proves §8.6.6
/// alias substitution runs ahead of gap detection.
///
/// spec: facade `typecheck.md` invariant 8 (Gap) §"Enactment";
/// `bounded-contexts.md` §7 (§8.6.6 longest-prefix alias substitution).
#[test]
fn gap_on_missing_module_via_alias() {
    let modules = modules();
    // Alias table: key `r` -> target `real.target`. `lookup` probes the
    // child-of-current path (`<current_module>.r`) first, then the
    // ABSOLUTE module component `r`. The §8.6.6 longest-prefix-match
    // substitutes the alias on the absolute probe (`r` is a prefix of the
    // queried `r`), rewriting it to `real.target`. With `real.target`
    // absent the resolver records the gap carrying the resolved target.
    let aliases = ModuleAliases::new();
    aliases.insert(
        cranelisp_types::module_alias_key(&module_path(), "r"),
        cranelisp_types::ModuleAliasEntry::new(
            ModuleFullPath::from("real.target"),
            Visibility::Public,
            Span::SYNTHETIC,
        ),
    );

    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    // Body references `r/thing`; `r` is an alias to `real.target` which is
    // absent. The gap must carry the RESOLVED target.
    let parsed = vec![defn_referencing("uses_alias", "r/thing")];
    let r = check_forms::<(), ()>(parsed, &mut ctx, &modules, &aliases, &no_fallback());
    match r {
        Err(CheckError::Gap(cranelisp_types::ResolutionGap::SymbolTypechecked(fq))) => {
            assert_eq!(
                fq.module.as_ref(),
                "real.target",
                "gap module must be the ALIAS-RESOLVED target, not the bare alias"
            );
            assert_eq!(fq.symbol.as_ref(), "thing", "gap symbol is the local name");
        }
        other => {
            panic!("expected Gap(SymbolTypechecked) with alias-resolved target, got {other:?}")
        }
    }
}

/// Cross-cluster multi-sig overload dispatch (Sprint 76 Wave 4c, FIXME
/// handed off by /dev int). Each REPL form is a separate `check_forms`
/// cluster, so a multi-clause `(defn f ([x] x) ([x y] x))` registered in
/// one cluster must still dispatch correctly from a *later* cluster's body
/// `(f 5)`. Pre-fix the second cluster built a fresh `CheckState` with
/// empty `overloads` maps, so `infer_apply`'s pending-overload gate missed
/// → no `SigDispatch`, codegen hit the bodyless `Overloaded` base
/// ("undefined function: f"). The fix rehydrates `overloads` /
/// `resolved_overloads` from the live `DefKind::Overloaded` base entry at
/// the top of `check_forms` (mirroring `advance_next_id_past_table`).
///
/// spec: §5.13 multi-signature dispatch; REPL cross-input persistence.
#[test]
fn check_forms_cross_call_multi_sig_dispatch_resolves_to_variant() {
    use cranelisp_types::{CallableTarget, ResolvedCall};

    let modules = modules();

    // Cluster 1: register the multi-clause `f`.
    //   (defn f ([x] x) ([x y] x))
    let var_x = |sp: Span| Expr::var(Symbol::from("x"), sp);
    let multi_f = ParsedEntry::Def {
        name: Symbol::from("f"),
        variants: vec![
            DefnVariant {
                params: vec![(Symbol::from("x"), None)],
                body: var_x(Span::SYNTHETIC),
                span: Span::SYNTHETIC,
            },
            DefnVariant {
                params: vec![(Symbol::from("x"), None), (Symbol::from("y"), None)],
                body: var_x(Span::SYNTHETIC),
                span: Span::SYNTHETIC,
            },
        ],
        visibility: Visibility::Private,
        docstring: None,
        span: Span::SYNTHETIC,
    };
    {
        let mut ctx: SymbolTableAccess<'_, (), ()> =
            SymbolTableAccess::live(&modules, module_path());
        check_forms::<(), ()>(
            vec![multi_f],
            &mut ctx,
            &modules,
            &no_aliases(),
            &no_fallback(),
        )
        .expect("cluster 1 (multi-sig defn) checks clean");
    }
    // Sanity: the live base entry is `Overloaded` with both variants.
    {
        let guard = modules.get(&module_path()).expect("module exists");
        match &guard.get("f").expect("f base registered").declaration {
            Decl::Overloaded(declaration) => {
                assert_eq!(declaration.arms.len(), 2, "both clauses recorded on base");
            }
            other => panic!("expected overloaded declaration, got {other:?}"),
        }
    }

    // Cluster 2 (a FRESH `CheckState`): a caller body `(f 5)`. The
    // arity-1 variant is a genuinely-polymorphic clause `([x] x)` — a
    // slot-less template owned by arm 0 (§11.4). `5` selects it
    // (arity 1), and the drain routes the template clause through
    // monomorphisation (§11.4 step 4), minting the concrete instance
    // `f__arm0$Int` and dispatching to it — NOT to the slot-less template.
    //
    // Distinct (non-synthetic) spans: `monomorphise_call` pins the CALL
    // span's return type, which under all-`SYNTHETIC` spans collides with the
    // caller's own recorded `(Fn ..)` type (a harness artefact, not a real
    // program shape).
    let call_span = Span::new(100, 110);
    let caller = ParsedEntry::Def {
        name: Symbol::from("caller"),
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::Apply {
                callee: Box::new(Expr::var(Symbol::from("f"), Span::new(101, 102))),
                args: vec![Expr::IntLit {
                    value: 5,
                    span: Span::new(103, 104),
                    inferred_type: None,
                }],
                span: call_span,
                resolved_call: None,
                inferred_type: None,
            },
            span: Span::new(90, 120),
        }],
        visibility: Visibility::Private,
        docstring: None,
        span: Span::new(85, 121),
    };
    {
        let mut ctx: SymbolTableAccess<'_, (), ()> =
            SymbolTableAccess::live(&modules, module_path());
        check_forms::<(), ()>(
            vec![caller],
            &mut ctx,
            &modules,
            &no_aliases(),
            &no_fallback(),
        )
        .expect("cluster 2 (caller body) checks clean across clusters");
    }

    // The caller's annotated AST must carry a `SigDispatch` to the MONO
    // INSTANCE of the arity-1 poly clause (`…/f__arm0$Int`) on the `(f 5)`
    // Apply — pre-S112 this resolved to the bodyless base; pre-§11.4 to the
    // slot-less private checking label.
    let guard = modules.get(&module_path()).expect("module exists");
    let caller_entry = guard.get("caller").expect("caller registered");
    let ast = match &caller_entry.callable().expect("caller callable").arm.life {
        Life::Concrete { ast: Some(ast), .. } => ast,
        other => panic!("expected caller with annotated ast, got {other:?}"),
    };
    let resolved = match &ast.body {
        Expr::Apply {
            resolved_call: Some(rc),
            ..
        } => rc.as_ref(),
        other => panic!("expected annotated Apply body, got {other:?}"),
    };
    match resolved {
        ResolvedCall::SigDispatch {
            target: CallableTarget::Binding(owner),
        } => {
            let arm_target = CallableTarget::OverloadArm {
                owner: FQSymbol {
                    module: module_path(),
                    symbol: Symbol::from("f"),
                },
                arm: CallableArmId::from_ordinal(0).expect("arm 0 is representable"),
            };
            let expected = cranelisp_types::concrete_callable_key(
                &FQSymbol {
                    module: module_path(),
                    symbol: Symbol::from("f"),
                },
                &cranelisp_types::ConcreteType::Fn(
                    vec![cranelisp_types::ConcreteType::Int],
                    Box::new(cranelisp_types::ConcreteType::Int),
                ),
            )
            .unwrap();
            assert_eq!(
                expected.as_ref(),
                "(test_form_mod/f [primitives/Int] primitives/Int)"
            );
            assert_eq!(owner.module, module_path());
            assert_eq!(owner.symbol, expected);
            let instance = guard
                .get(owner.symbol.as_ref())
                .expect("typed overload-arm instance is installed");
            assert!(matches!(
                &instance.callable().expect("instance callable").arm.life,
                Life::Concrete {
                    minted_from: Some(link),
                    ..
                } if link.template == arm_target
            ));
        }
        other => panic!("expected SigDispatch across clusters, got {other:?}"),
    }
}

/// A field accessor whose bare spelling is already a user binding coexists
/// with it: the cluster checks clean with no warning, the user `v` keeps its
/// binding, and the canonical `Box.v` is exposed under the same bare spelling
/// as a further candidate (`design/typecheck/fixme-0365-field-accessor-dotted.md`
/// §1.6.2).
///
/// Fixture: pre-register `v` as a user `defn`, then submit the **product**
/// type `(deftype Box [:Int v])` (single ctor, ctor-name == type-name) in
/// the same cluster.
///
/// spec: spec/05-definitions.md §5.2.6, spec/08-modules.md §8.6.5 — a shared
/// bare spelling is a candidate set resolved at each use.
#[test]
fn check_forms_preserves_binding_and_accessor_candidate() {
    use cranelisp_types::Type;

    let modules = modules();
    // Seed `Int` as an intrinsic type so the `:Int` field resolves in the
    // bare test module (the fixture seeds no scalar type names).
    {
        let mut guard = modules.get_mut(&module_path()).expect("module exists");
        guard
            .install_binding(
                Symbol::from("Int"),
                Binding::new(
                    Decl::Type(TypeRecord::Intrinsic {
                        ty: Type::Int,
                        docstring: None,
                    }),
                    Visibility::Public,
                ),
            )
            .unwrap();
    }

    // Pre-register a user binding named `v` — the accessor `v` synthesised
    // for `Box`'s field will collide with it (NON-accessor collision).
    let v_defn = one_variant_defn("v");
    // Product type `Box` with a single typed field `v` (ctor name == type
    // name ⇒ product ⇒ accessors are synthesised).
    let box_typedef = ParsedEntry::TypeDef {
        name: TypeName::from("Box"),
        type_params: vec![],
        constructors: vec![ConstructorDef {
            name: Symbol::from("Box"),
            docstring: None,
            fields: vec![FieldDef {
                name: Symbol::from("v"),
                type_expr: TypeExpr::Named(cranelisp_types::TypeRef::new(
                    None,
                    TypeName::from("Int"),
                )),
                span: Span::SYNTHETIC,
            }],
            span: Span::SYNTHETIC,
        }],
        visibility: Visibility::Private,
        docstring: None,
        span: Span::SYNTHETIC,
    };

    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    let warnings = check_forms::<(), ()>(
        vec![v_defn, box_typedef],
        &mut ctx,
        &modules,
        &no_aliases(),
        &no_fallback(),
    )
    .expect("cluster with an accessor collision still checks clean")
    .warnings;

    assert!(
        warnings.is_empty(),
        "coexisting candidates are not a collision"
    );

    // The local definition remains canonical while `Box.v` is exposed under
    // the same spelling for type-directed selection.
    let guard = modules.get(&module_path()).expect("module exists");
    let v = guard
        .get("v")
        .and_then(Binding::callable)
        .expect("v binding survives");
    assert!(matches!(v.origin, CallableOrigin::Plain));
    let candidates = guard.name_candidates(&Symbol::from("v"));
    assert_eq!(candidates.len(), 2);
    assert!(
        candidates
            .iter()
            .any(|candidate| candidate.source.symbol == "Box.v")
    );
}

// =====================================================================
// §8.6.4 module-scope candidate registration at the shared `check_forms`
// seam. A local definition over an imported, exported or prelude-provided
// spelling is accepted and joins that spelling's candidates; these pin the
// mode-uniform acceptance at the seam both REPL/Additive and batch/Replace
// call.
// =====================================================================

fn seed_module(modules: &DashMap<ModuleFullPath, SymbolTable<(), ()>>, module: &str, name: &str) {
    let m = ModuleFullPath::from(module);
    modules
        .entry(m.clone())
        .or_insert_with(|| SymbolTable::<(), ()>::new_with_params(m.clone()));
    modules
        .get_mut(&m)
        .unwrap()
        .install_host_promised(
            Symbol::from(name),
            cranelisp_types::Scheme {
                type_vars: vec![],
                constraints: std::collections::HashMap::new(),
                ty: cranelisp_types::Type::Int,
            },
            vec![],
            None,
            0,
            Visibility::Public,
        )
        .unwrap();
}

fn expose_import(
    table: &mut SymbolTable<(), ()>,
    local_name: &str,
    src_module: &str,
    name: &str,
    vis: Visibility,
) {
    table
        .expose_candidate(
            Symbol::from(local_name),
            cranelisp_types::FQSymbol {
                module: ModuleFullPath::from(src_module),
                symbol: Symbol::from(name),
            },
            vis,
        )
        .unwrap();
}

/// A `defn` over a name in scope via an explicit `(import …)` is accepted;
/// the spelling then has two candidates (spec §8.6.4).
#[test]
fn def_over_import_candidate_is_allowed() {
    let modules = modules();
    seed_module(&modules, "util", "measure");
    expose_import(
        &mut modules.get_mut(&module_path()).unwrap(),
        "measure",
        "util",
        "measure",
        Visibility::Private,
    );

    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    check_forms::<(), ()>(
        vec![one_variant_defn("measure")],
        &mut ctx,
        &modules,
        &no_aliases(),
        &no_fallback(),
    )
    .expect("a local definition may coexist with an imported candidate");
    let guard = modules.get(&module_path()).unwrap();
    assert!(guard.get("measure").is_some());
    assert_eq!(guard.name_candidates(&Symbol::from("measure")).len(), 2);
}

/// A `defn` over a name in scope via an explicit `(export …)` is accepted on
/// the same terms as an import (spec §8.6.4).
#[test]
fn def_over_export_candidate_is_allowed() {
    let modules = modules();
    seed_module(&modules, "util", "measure");
    expose_import(
        &mut modules.get_mut(&module_path()).unwrap(),
        "measure",
        "util",
        "measure",
        Visibility::Public,
    );

    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    check_forms::<(), ()>(
        vec![one_variant_defn("measure")],
        &mut ctx,
        &modules,
        &no_aliases(),
        &no_fallback(),
    )
    .expect("a local definition may coexist with an exported candidate");
}

/// A `defn` over a PRELUDE-provided public name is accepted exactly as over
/// an explicit import — the prelude is an implicit import (spec §8.6.4).
#[test]
fn def_over_prelude_fallback_is_allowed() {
    let modules = modules();
    seed_module(&modules, "prelude", "gulp");
    let fallback = PreludeFallback::default();
    fallback.insert(module_path(), true); // implicit prelude ON

    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    check_forms::<(), ()>(
        vec![one_variant_defn("gulp")],
        &mut ctx,
        &modules,
        &no_aliases(),
        &fallback,
    )
    .expect("a local definition shadows the implicit prelude fallback");
}

/// A module redefining its OWN prior `Def` (home == current module) is an
/// ordinary redefinition — the seam must let it through.
#[test]
fn own_redefinition_allowed_at_seam() {
    let modules = modules();
    // First define `solo` (fresh — clean).
    {
        let mut ctx: SymbolTableAccess<'_, (), ()> =
            SymbolTableAccess::live(&modules, module_path());
        check_forms::<(), ()>(
            vec![one_variant_defn("solo")],
            &mut ctx,
            &modules,
            &no_aliases(),
            &no_fallback(),
        )
        .expect("first defn clean");
    }
    // Redefine it — own prior Def, must NOT be rejected as a collision.
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    check_forms::<(), ()>(
        vec![one_variant_defn("solo")],
        &mut ctx,
        &modules,
        &no_aliases(),
        &no_fallback(),
    )
    .expect("redefining the module's OWN def must NOT be rejected");
}

/// A fresh name that the prelude does NOT provide compiles cleanly even with
/// the prelude-fallback bit ON (the §8.8.3 not-loading / fresh-name case).
#[test]
fn def_of_fresh_name_with_prelude_on_allowed() {
    let modules = modules();
    seed_module(&modules, "prelude", "gulp");
    let fallback = PreludeFallback::default();
    fallback.insert(module_path(), true);

    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    check_forms::<(), ()>(
        vec![one_variant_defn("unrelated")],
        &mut ctx,
        &modules,
        &no_aliases(),
        &fallback,
    )
    .expect("a fresh name the prelude does not provide is free to define");
}

/// MODE PARITY: `check_forms` has no mode parameter — REPL/Additive and
/// batch/Replace call the IDENTICAL function, so candidate registration is
/// structurally mode-uniform. This pins that both `ctx` variants both
/// sessions use — `Live` (Replace-analog) AND `Cluster`/staging
/// (Additive-analog) — accept the same def-over-import binding.
#[test]
fn def_over_import_candidate_acceptance_is_mode_uniform() {
    // Live (Replace-analog).
    {
        let modules = modules();
        seed_module(&modules, "util", "measure");
        expose_import(
            &mut modules.get_mut(&module_path()).unwrap(),
            "measure",
            "util",
            "measure",
            Visibility::Private,
        );
        let mut ctx: SymbolTableAccess<'_, (), ()> =
            SymbolTableAccess::live(&modules, module_path());
        check_forms::<(), ()>(
            vec![one_variant_defn("measure")],
            &mut ctx,
            &modules,
            &no_aliases(),
            &no_fallback(),
        )
        .expect("Live-mode def-over-import candidate must coexist");
    }
    // Cluster/staging (Additive-analog) — the import lives in live, the def
    // stages; the union view sees the import; the seam accepts identically.
    {
        let modules = modules();
        seed_module(&modules, "util", "measure");
        expose_import(
            &mut modules.get_mut(&module_path()).unwrap(),
            "measure",
            "util",
            "measure",
            Visibility::Private,
        );
        let mut staging = SymbolTable::<(), ()>::new_with_params(module_path());
        let mut ctx: SymbolTableAccess<'_, (), ()> =
            SymbolTableAccess::cluster(&modules, &mut staging, module_path());
        check_forms::<(), ()>(
            vec![one_variant_defn("measure")],
            &mut ctx,
            &modules,
            &no_aliases(),
            &no_fallback(),
        )
        .expect("Cluster-mode def-over-import candidate must coexist identically");
    }
}

// spec: 12-runtime §12.2 — GOT exhaustion is a diagnosed compile error at the
// `check_forms` boundary. GE-3 (CS-2) stopped at the `result::got_exhausted_error`
// helper; the testing MISS was the `map_cranelisp_error` boundary where the hole
// hid (I-1): the pre-fix catch-all Debug-dumped the `CodegenError` variant, so the
// exhaustion surfaced as `typecheck error: CodegenError {…}` rather than its clean
// located message. This pins the boundary surface: a genuine GOT-exhaustion
// `CodegenError` lifts to a `CheckError::TypeError` preserving message + location.
#[test]
fn got_exhaustion_renders_clean_diagnosed_message_at_check_forms_boundary() {
    use cranelisp_types::{GOT_TABLE_SIZE, LifecycleError, Scheme, SlotMintError, Type};
    use std::collections::HashMap;

    // Exhaust a real module GOT to obtain a genuine `GotExhausted`, then route it
    // through the SAME helper every fallible `allocate_got_slot` caller uses.
    let mut st: SymbolTable<(), ()> = SymbolTable::new(ModuleFullPath::from("proj.widget"));
    let scheme = Scheme {
        type_vars: vec![],
        constraints: HashMap::new(),
        ty: Type::Int,
    };
    for index in 0..GOT_TABLE_SIZE {
        st.install_extern(
            Symbol::from(format!("f{index}")),
            scheme.clone(),
            vec![],
            None,
            0,
            None,
            Visibility::Private,
        )
        .expect("within-bounds allocation");
    }
    let LifecycleError::SlotMint(SlotMintError::Exhausted(exhausted)) = st
        .install_extern(
            Symbol::from("overflow"),
            scheme,
            vec![],
            None,
            0,
            None,
            Visibility::Private,
        )
        .expect_err("GOT must be exhausted")
    else {
        panic!("expected exhausted slot mint")
    };
    let codegen_err = crate::result::got_exhausted_error(exhausted);

    // The `check_forms` boundary mapper must preserve the diagnosed text, not
    // Debug-dump the variant.
    match map_cranelisp_error(codegen_err) {
        CheckError::TypeError { message, .. } => {
            assert!(
                message.contains("proj.widget") && message.contains("GOT slot table exhausted"),
                "boundary surface renders the clean diagnosed message: {message}"
            );
            assert!(
                !message.contains("CodegenError"),
                "must NOT Debug-dump the variant: {message}"
            );
        }
        other => panic!("expected a located TypeError at the boundary, got {other:?}"),
    }
}

// A GOT-exhaustion `CodegenError` that COINCIDES with a still-pending cross-module
// resolution gap must surface as its diagnosed self, NOT be masked into
// `CheckError::Gap` (CS-2 widened the class flowing through `lift_error`; the gap
// carrier is the retry signal — a GOT exhaustion is terminal).
#[test]
fn lift_error_does_not_mask_codegen_error_as_gap_when_a_gap_is_pending() {
    use cranelisp_types::{CranelispError, FQSymbol, ResolutionGap};

    let mut state = CheckState::new(module_path());
    state.pending_gap = Some(ResolutionGap::SymbolTypechecked(FQSymbol {
        module: ModuleFullPath::from("some.mod"),
        symbol: Symbol::from("later"),
    }));

    let codegen_err = CranelispError::CodegenError {
        message: "GOT slot table exhausted for module 'proj.widget'".to_string(),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    };
    match lift_error(codegen_err, &state) {
        CheckError::TypeError { message, .. } => {
            assert!(
                message.contains("GOT slot table exhausted"),
                "terminal error preserved: {message}"
            );
        }
        CheckError::Gap(_) => panic!("a terminal CodegenError must NOT be masked into Gap"),
    }

    // A genuine not-found `TypeError` DOES still lift to Gap (the retry path is
    // unchanged for the resolution class).
    let type_err = CranelispError::TypeError {
        message: "undefined variable: later".to_string(),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    };
    assert!(
        matches!(lift_error(type_err, &state), CheckError::Gap(_)),
        "a not-found TypeError with a pending gap still lifts to Gap"
    );
}

// spec: design/typecheck/monomorphisation.md §3.8 M-1/M-2 — replayed demands seed
// the existing mono engine, mint the ordinary concrete instance, and dedup a
// repeated seed without moving its slot.
#[test]
fn instantiate_demands_mints_and_deduplicates_existing_instance() {
    let modules = modules();
    let aliases = no_aliases();
    let fallback = no_fallback();
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    check_forms::<(), ()>(
        vec![polymorphic_identity("reload-id")],
        &mut ctx,
        &modules,
        &aliases,
        &fallback,
    )
    .expect("template registration succeeds");

    let demand = MonoDemand::from_type_args(
        cranelisp_types::CallableTarget::Binding(cranelisp_types::FQSymbol {
            module: module_path(),
            symbol: Symbol::from("reload-id"),
        }),
        vec![cranelisp_types::ConcreteType::Int],
        Span::new(800, 810),
    );
    let template_scheme = modules
        .get(&module_path())
        .and_then(|table| {
            table
                .get("reload-id")
                .and_then(Binding::callable)
                .map(|callable| callable.arm.scheme.clone())
        })
        .unwrap();
    let instance_key = demand.instance_key(&template_scheme).unwrap();
    assert_eq!(
        instance_key.as_ref(),
        "(test_form_mod/reload-id [primitives/Int] primitives/Int)"
    );
    let result = instantiate_demands(
        vec![demand.clone()],
        &mut ctx,
        &modules,
        &aliases,
        &fallback,
    )
    .expect("concrete reload demand succeeds");
    assert!(result.warnings.is_empty());

    let first_slot = modules
        .get(&module_path())
        .and_then(|table| {
            table
                .get(instance_key.as_ref())
                .and_then(Binding::callable_got_slot)
        })
        .expect("the ordinary mono engine installs a concrete instance");
    {
        let table = modules.get(&module_path()).expect("module exists");
        let instance = table
            .get(instance_key.as_ref())
            .expect("the concrete instance remains installed");
        let entry_summary = instance
            .mode_summary()
            .expect("a freshly demanded instance receives an ownership summary");
        let view_summary = instance
            .codegen_view()
            .and_then(|view| view.mode_summary.as_ref())
            .expect("the codegen view receives the same ownership summary");
        assert_eq!(entry_summary, view_summary);
    }
    let again = instantiate_demands(
        vec![demand.clone()],
        &mut ctx,
        &modules,
        &aliases,
        &fallback,
    )
    .expect("an already-realized demand deduplicates");
    assert!(again.warnings.is_empty());
    let second_slot = modules
        .get(&module_path())
        .and_then(|table| {
            table
                .get(instance_key.as_ref())
                .and_then(Binding::callable_got_slot)
        })
        .expect("the deduplicated instance remains installed");
    assert_eq!(first_slot, second_slot);
}

// spec: design/typecheck/monomorphisation.md §3.8.6 — demand-triggered ownership
// publication obeys the same cluster staging boundary as the minted instance.
#[test]
fn instantiate_demands_infers_ownership_in_cluster_staging_only() {
    let modules = modules();
    let aliases = no_aliases();
    let fallback = no_fallback();
    let mut live_ctx: SymbolTableAccess<'_, (), ()> =
        SymbolTableAccess::live(&modules, module_path());
    check_forms::<(), ()>(
        vec![polymorphic_identity("reload-id")],
        &mut live_ctx,
        &modules,
        &aliases,
        &fallback,
    )
    .expect("template registration succeeds");

    let demand = MonoDemand::from_type_args(
        cranelisp_types::CallableTarget::Binding(cranelisp_types::FQSymbol {
            module: module_path(),
            symbol: Symbol::from("reload-id"),
        }),
        vec![cranelisp_types::ConcreteType::Int],
        Span::new(820, 830),
    );
    let template_scheme = modules
        .get(&module_path())
        .and_then(|table| {
            table
                .get("reload-id")
                .and_then(Binding::callable)
                .map(|callable| callable.arm.scheme.clone())
        })
        .unwrap();
    let instance_key = demand.instance_key(&template_scheme).unwrap();
    let (live_keys_before, live_template_before) = {
        let table = modules.get(&module_path()).expect("live module exists");
        (
            table
                .all_symbols()
                .map(|(name, _)| name.clone())
                .collect::<std::collections::HashSet<_>>(),
            format!("{:?}", table.get("reload-id")),
        )
    };

    let mut staging = SymbolTable::<(), ()>::new_with_params(module_path());
    {
        let mut ctx = SymbolTableAccess::cluster(&modules, &mut staging, module_path());
        instantiate_demands(
            vec![demand.clone()],
            &mut ctx,
            &modules,
            &aliases,
            &fallback,
        )
        .expect("cluster demand succeeds");
    }

    let table = modules.get(&module_path()).expect("live module exists");
    let live_keys_after = table
        .all_symbols()
        .map(|(name, _)| name.clone())
        .collect::<std::collections::HashSet<_>>();
    assert_eq!(live_keys_before, live_keys_after);
    assert_eq!(
        live_template_before,
        format!("{:?}", table.get("reload-id"))
    );
    assert!(
        table.get(instance_key.as_ref()).is_none(),
        "the demanded instance must not leak into live"
    );
    drop(table);

    let instance = staging
        .get(instance_key.as_ref())
        .expect("the demanded instance is published to staging");
    let entry_summary = instance
        .mode_summary()
        .expect("the staged instance receives an ownership summary");
    let view_summary = instance
        .codegen_view()
        .and_then(|view| view.mode_summary.as_ref())
        .expect("the staged codegen view receives the same ownership summary");
    assert_eq!(entry_summary, view_summary);
}

// spec: 03-types §3.6.3 — a map-free demand reconstructs result-only substitutions.
#[test]
fn instantiate_demands_result_context_and_malformed_length() {
    use cranelisp_types::{ConcreteType, Type};
    let modules = modules();
    let aliases = no_aliases();
    let fallback = no_fallback();
    let mut ctx = SymbolTableAccess::live(&modules, module_path());
    let mut definition = polymorphic_identity("g");
    if let ParsedEntry::Def { variants, .. } = &mut definition {
        variants[0].params.clear();
        variants[0].body = Expr::Lambda {
            params: vec![(Symbol::from("y"), None)],
            body: Box::new(unit_body()),
            span: Span::new(20, 40),
            inferred_type: None,
        };
    }
    check_forms(vec![definition], &mut ctx, &modules, &aliases, &fallback).unwrap();
    let template_scheme = modules
        .get(&module_path())
        .and_then(|table| {
            table
                .get("g")
                .and_then(Binding::callable)
                .map(|callable| callable.arm.scheme.clone())
        })
        .unwrap();
    let target = cranelisp_types::CallableTarget::Binding(cranelisp_types::FQSymbol {
        module: module_path(),
        symbol: Symbol::from("g"),
    });
    let malformed = MonoDemand::from_type_args(target.clone(), vec![], Span::SYNTHETIC);
    let result = instantiate_demands(
        vec![malformed.clone()],
        &mut ctx,
        &modules,
        &aliases,
        &fallback,
    )
    .unwrap();
    assert_eq!(result.warnings.len(), 1);
    assert!(malformed.instance_key(&template_scheme).is_err());
    assert!(
        !modules
            .get(&module_path())
            .unwrap()
            .all_symbols()
            .any(|(_, binding)| matches!(
                binding.callable().map(|callable| &callable.arm.life),
                Some(Life::Concrete { minted_from: Some(link), .. })
                    if link == &malformed.instance_link()
            ))
    );
    let mut slots = Vec::new();
    for ty in [ConcreteType::Int, ConcreteType::String] {
        let demand =
            MonoDemand::from_type_args(target.clone(), vec![ty.clone()], Span::new(100, 110));
        for _ in 0..2 {
            let result = instantiate_demands(
                vec![demand.clone()],
                &mut ctx,
                &modules,
                &aliases,
                &fallback,
            )
            .unwrap();
            assert!(result.warnings.is_empty(), "{:?}", result.warnings);
            let table = modules.get(&module_path()).unwrap();
            let instance_key = demand.instance_key(&template_scheme).unwrap();
            let binding = table.get(instance_key.as_ref()).unwrap();
            assert_eq!(
                binding.callable().unwrap().arm.scheme.ty,
                Type::Fn(
                    vec![],
                    Box::new(Type::Fn(vec![ty.to_type()], Box::new(Type::Int)))
                )
            );
            slots.push(binding.callable_got_slot().unwrap());
        }
    }
    assert_eq!(slots[0], slots[1]);
    assert_eq!(slots[2], slots[3]);
    assert_ne!(slots[0], slots[2]);
}

// design/typecheck/monomorphisation.md §3.8 M-3/M-4 — a stale root is a
// synthetic warning and does not truncate later valid roots.
#[test]
fn instantiate_demands_declines_stale_root_and_drains_remaining_roots() {
    let modules = modules();
    let aliases = no_aliases();
    let fallback = no_fallback();
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    check_forms::<(), ()>(
        vec![polymorphic_identity("reload-id")],
        &mut ctx,
        &modules,
        &aliases,
        &fallback,
    )
    .expect("template registration succeeds");

    let stale = MonoDemand::from_type_args(
        cranelisp_types::CallableTarget::Binding(cranelisp_types::FQSymbol {
            module: module_path(),
            symbol: Symbol::from("removed"),
        }),
        vec![cranelisp_types::ConcreteType::Int],
        Span::new(700, 710),
    );
    let valid = MonoDemand::from_type_args(
        cranelisp_types::CallableTarget::Binding(cranelisp_types::FQSymbol {
            module: module_path(),
            symbol: Symbol::from("reload-id"),
        }),
        vec![cranelisp_types::ConcreteType::Bool],
        Span::new(720, 730),
    );
    let result = instantiate_demands(
        vec![stale, valid.clone()],
        &mut ctx,
        &modules,
        &aliases,
        &fallback,
    )
    .expect("a stale root is declined rather than failing the batch");
    assert_eq!(result.warnings.len(), 1);
    assert_eq!(result.warnings[0].span, Span::SYNTHETIC);
    assert!(result.warnings[0].message.contains("removed"));
    let template_scheme = modules
        .get(&module_path())
        .and_then(|table| {
            table
                .get("reload-id")
                .and_then(Binding::callable)
                .map(|callable| callable.arm.scheme.clone())
        })
        .unwrap();
    let valid_key = valid.instance_key(&template_scheme).unwrap();
    assert!(
        modules
            .get(&module_path())
            .is_some_and(|table| table.get(valid_key.as_ref()).is_some()),
        "the valid root after a decline must still be realized"
    );
}

// design/typecheck/monomorphisation.md §3.8 M-3 — an absent template home
// is the orchestrator's ordinary load-and-retry gap, not a stale warning.
#[test]
fn instantiate_demands_absent_home_is_gap() {
    let modules = modules();
    let aliases = no_aliases();
    let fallback = no_fallback();
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());
    let missing = MonoDemand::from_type_args(
        cranelisp_types::CallableTarget::Binding(cranelisp_types::FQSymbol {
            module: ModuleFullPath::from("not_loaded"),
            symbol: Symbol::from("reload-id"),
        }),
        vec![cranelisp_types::ConcreteType::Int],
        Span::new(900, 910),
    );

    assert!(matches!(
        instantiate_demands(vec![missing], &mut ctx, &modules, &aliases, &fallback),
        Err(CheckError::Gap(ResolutionGap::SymbolTypechecked(fq)))
            if fq.to_string() == "not_loaded/reload-id"
    ));
}

// design/typecheck/monomorphisation.md §3.8 M-3 — an engine/body invariant
// failure is not reclassified as a stale-root warning merely because replayed
// demands use a synthetic call site.
#[test]
fn instantiate_demands_propagates_template_body_invariant_failure() {
    use cranelisp_types::{Scheme, TemplateBody, TemplateKind, Type};

    let modules = modules();
    let aliases = no_aliases();
    let fallback = no_fallback();
    let template_name = Symbol::from("invalid-template");
    modules
        .get_mut(&module_path())
        .expect("module exists")
        .install_template(
            template_name.clone(),
            Scheme {
                type_vars: vec![0],
                constraints: Default::default(),
                ty: Type::Fn(vec![Type::Var(0)], Box::new(Type::Var(0))),
            },
            vec![Symbol::from("x")],
            None,
            0,
            CallableOrigin::Plain,
            TemplateBody::Ast(DefnVariant {
                params: vec![(Symbol::from("x"), None)],
                // Deliberately contradicts the stored a -> a scheme. A replayed
                // demand for Int must surface this engine invariant failure.
                body: Expr::BoolLit {
                    value: true,
                    span: Span::new(1020, 1024),
                    inferred_type: None,
                },
                span: Span::new(1000, 1025),
            }),
            TemplateKind::Parametric,
            vec![],
            Visibility::Private,
        )
        .expect("the lifecycle accepts a structurally valid template carrier");
    let demand = MonoDemand::from_type_args(
        cranelisp_types::CallableTarget::Binding(cranelisp_types::FQSymbol {
            module: module_path(),
            symbol: template_name,
        }),
        vec![cranelisp_types::ConcreteType::Int],
        Span::new(1100, 1110),
    );
    let mut ctx: SymbolTableAccess<'_, (), ()> = SymbolTableAccess::live(&modules, module_path());

    match instantiate_demands(vec![demand], &mut ctx, &modules, &aliases, &fallback) {
        Err(CheckError::TypeError { message, location }) => {
            assert!(message.contains("type mismatch"), "{message}");
            assert_eq!(location.span, Span::new(1000, 1025));
        }
        other => panic!("template-body invariant failure must propagate: {other:?}"),
    }
}

// ---- Row SH-1: an impl shell is published with its cluster (defect 1073) ----

/// Check `source` as a cluster of `module_path()` in cluster mode, beside a
/// module `b` that declares `Tr` and implements nothing.
fn check_impl_cluster(
    source: &str,
) -> (
    TestModules,
    SymbolTable<(), ()>,
    Result<CheckResult, CheckError>,
) {
    let modules = modules();
    seed_trait_module_b(&modules, false);
    let mut staging = SymbolTable::<(), ()>::new_with_params(module_path());
    let result = {
        let mut ctx: SymbolTableAccess<'_, (), ()> =
            SymbolTableAccess::cluster(&modules, &mut staging, module_path());
        check_forms::<(), ()>(
            source_entries(source),
            &mut ctx,
            &modules,
            &no_aliases(),
            &no_fallback(),
        )
    };
    (modules, staging, result)
}

/// The key of `b/Tr`'s implementation for the cluster's `T`.
fn tr_for_t_key() -> Symbol {
    cranelisp_types::trait_impl_key(
        &cranelisp_types::FQTypeName::new(module_path(), TypeName::from("T")),
        &cranelisp_types::FQTraitName::new(
            ModuleFullPath::from("b"),
            cranelisp_types::TraitName::from("Tr"),
        ),
    )
}

fn b_holds_tr_for_t(modules: &DashMap<ModuleFullPath, SymbolTable<(), ()>>) -> bool {
    modules
        .get(&ModuleFullPath::from("b"))
        .expect("module b")
        .get(tr_for_t_key().as_ref())
        .is_some_and(|binding| matches!(binding.declaration, Decl::ImplShell(_)))
}

const IMPL_CLUSTER: &str = "(deftype T C) (impl b/Tr T (defn tr [x] x))";

// spec: design/arch/interfaces.md row SH-1; design/typecheck/traits.md §3 step 8
// — on `Ok`, the shell is live in the trait's home and uncommitted: its token
// is held by the staging table checked into, in staging order, and rolling
// it back there removes the shell.
#[test]
fn check_forms_ok_holds_impl_shell_uncommitted_in_staging() {
    let (modules, mut staging, result) = check_impl_cluster(IMPL_CLUSTER);
    result.expect("the cluster checks");
    assert!(b_holds_tr_for_t(&modules), "the shell is live in b");
    let held = staging.take_staged_impl_shells();
    assert_eq!(held.len(), 1, "one token is held by staging");
    assert_eq!(held[0].trait_home(), &ModuleFullPath::from("b"));
    for shell in held.into_iter().rev() {
        let home = shell.trait_home().clone();
        modules
            .get_mut(&home)
            .expect("trait home")
            .rollback_trait_impl_shell(shell)
            .expect("an uncommitted shell rolls back");
    }
    assert!(
        !b_holds_tr_for_t(&modules),
        "the rollback removed the shell"
    );
}

// spec: design/arch/interfaces.md row SH-1; design/typecheck/traits.md §3 step 8
// — on `Err` after the impl's bodies checked, a type error or a gap return,
// the frame rolls the shell back itself and staging holds no token: the
// live table is unchanged.
#[test]
fn check_forms_err_rolls_back_impl_shell_and_holds_none() {
    for (tail, gap) in [
        ("(defn bad [] (no-such-name))", false),
        ("(defn bad [] (absent.module/f))", true),
    ] {
        let (modules, mut staging, result) = check_impl_cluster(&format!("{IMPL_CLUSTER} {tail}"));
        assert!(
            match &result {
                Err(CheckError::Gap(_)) => gap,
                Err(CheckError::TypeError { .. }) => !gap,
                Ok(_) => false,
            },
            "{tail}: {result:?}"
        );
        assert!(
            !b_holds_tr_for_t(&modules),
            "{tail}: the shell is rolled back"
        );
        assert!(
            staging.take_staged_impl_shells().is_empty(),
            "{tail}: staging holds no token"
        );
    }
}

// spec: spec/07-traits.md §7.3 "Impl coherence and declaring module";
// design/typecheck/traits.md (typecheck adds only the location) — a
// `ModuleError` reaching the `check_forms` boundary, such as the coherence
// refusal located at its `impl` form, keeps its message and location; it is
// never Debug-dumped.
#[test]
fn module_error_crosses_the_boundary_with_its_message_and_location() {
    let message = "conflicting implementations of `t/Size` for `t/A` in modules `a` and `b`";
    let error = cranelisp_types::CranelispError::ModuleError {
        message: message.to_string(),
        location: ErrorLocation::from_span(Span::new(31, 63)),
    };
    match map_cranelisp_error(error) {
        CheckError::TypeError {
            message: mapped,
            location,
        } => {
            assert_eq!(mapped, message, "the message verbatim");
            assert_eq!(location.span, Span::new(31, 63), "the location kept");
        }
        other => panic!("expected a located TypeError, got {other:?}"),
    }
}

/// `check_forms` over the type `T` and the trait, implementation and
/// definition forms of `source`, through the production entry.
fn check_forms_over(source: &str) -> Result<CheckResult, CheckError> {
    let forms = cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
        .expect("build");
    let mut parsed = vec![empty_typedef("T")];
    for form in forms {
        parsed.push(match form {
            TopLevel::TraitDecl(decl) => ParsedEntry::TraitDecl { decl },
            TopLevel::TraitImpl(impl_) => ParsedEntry::TraitImpl { impl_ },
            TopLevel::Defn(defn) => ParsedEntry::Def {
                name: defn.name,
                variants: defn.variants,
                visibility: defn.visibility,
                docstring: defn.docstring,
                span: defn.span,
            },
            other => panic!("unexpected form {other:?}"),
        });
    }
    let modules = modules();
    let mut ctx = SymbolTableAccess::live(&modules, module_path());
    check_forms(parsed, &mut ctx, &modules, &no_aliases(), &no_fallback())
}

/// A trait whose default `bad` calls `eq2` with one argument too many.
const BAD_DEFAULT: &str = "(deftrait E (eq2 [a b] self) (bad [a b] (eq2 a b a)))";

// spec: spec/07-traits.md §7.1.5; design typecheck/traits.md §4.2 — at
// `check_forms`' exit, a type error inside an inherited default's copy is
// located where the default is written, not at the copy's synthetic span.
#[test]
fn check_forms_locates_an_error_in_an_inherited_copy_at_the_template() {
    let source = format!("{BAD_DEFAULT}\n(impl E T (defn eq2 [a b] a))");
    let Err(CheckError::TypeError { message, location }) = check_forms_over(&source) else {
        panic!("the inherited copy does not conform")
    };
    let default_start = BAD_DEFAULT.find("(eq2 a b a)").expect("default body") as u32;
    assert!(
        location.span.start >= default_start && location.span.end <= BAD_DEFAULT.len() as u32,
        "located in the written default ({default_start}..{}): {:?} {message}",
        BAD_DEFAULT.len(),
        location.span
    );
}

// spec: spec/07-traits.md §7.1.5; traits.md §4.2 (negative leg) — an ordinary
// error outside every copy keeps its own span, though the cluster holds a
// copy.
#[test]
fn check_forms_leaves_an_ordinary_error_where_it_is() {
    let good = "(deftrait E (eq2 [a b] self) (same [a b] (eq2 a b)))";
    let source = format!("{good}\n(impl E T (defn eq2 [a b] a))\n(defn f [x] (undefined-name x))");
    let Err(CheckError::TypeError { message, location }) = check_forms_over(&source) else {
        panic!("`f` is refused")
    };
    let at = source.find("undefined-name").expect("call") as u32;
    assert!(
        location.span.start == at,
        "the error stays at `f`'s own span ({at}): {:?} {message}",
        location.span
    );
}

// spec: traits.md §4.2 — the exit relocates a warning at a copy span to its
// template span, and leaves any other warning's span alone. No pass today
// raises a warning inside a body, so the exit's warning leg is driven here
// directly with a recorded copy span.
#[test]
fn the_check_exit_relocates_warnings_at_copy_spans_only() {
    let mut state = crate::checker::CheckState::new(module_path());
    let copy = Span::new(5_000_000, 5_000_000);
    let template = Span::new(40, 52);
    let ordinary = Span::new(7, 9);
    state.default_copy_spans.insert(copy, template);
    let warning = |span| cranelisp_types::Warning {
        kind: cranelisp_types::WarningKind::Other,
        message: String::from("w"),
        span,
    };
    let result = CheckResult {
        warnings: vec![warning(copy), warning(ordinary)],
        display: None,
        unresolved_dispatch: vec![],
    };
    let relocated = crate::traits::relocate_check_outcome(&state, Ok(result)).expect("ok");
    let spans: Vec<Span> = relocated.warnings.iter().map(|w| w.span).collect();
    assert_eq!(spans, vec![template, ordinary]);
}
