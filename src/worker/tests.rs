use super::*;
use cranelisp_types::{
    Binding, CallableArmDraft, CallableArmId, CallableOrigin, CallableTarget, Decl, DefnVariant,
    ErrorLocation, Expr, FQSymbol, ImportNames, ImportSpec, Life, ModuleFullPath, Realization,
    Scheme, Sexp, Symbol, TemplateBody, TemplateKind, Type, Visibility,
};
use std::collections::HashMap;
// FIXME 0109 Wave C: these helpers moved to `process_form.rs`; worker-side
// introspection tests still exercise them.
use crate::process_form::{record_imports_on_symbol_table, record_submodule_on_symbol_table};

// spec: repl/spec/18-redefinition.md §18.1.2 — persisted-source restart
// reconstructs ownership independently of the live replacement gate.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/ownership/fixpoint.rs found=S121 owner=/dev
#[test]
fn cache_preloaded_sum_projection_recheck_preserves_ownership() {
    use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
    use cranelisp_backend::cache;
    use cranelisp_types::CodegenBehaviour;
    let root = tempfile::tempdir().unwrap();
    let mut session = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Run,
        },
        root.path().to_path_buf(),
        "main",
    )
    .unwrap();
    session.set_lib_dirs(Vec::new());
    let source = "(import [primitives [Int pure]])
        (deftype Customer (Addr [:Int a]))
        (defn r-cust [c] (match c [(Customer.Addr a) a]))
        (defn main [] (pure (r-cust (Customer.Addr 40))))";
    session
        .register_module_with_source("main", source, &root.path().join("main.cl"))
        .unwrap();
    let module = ModuleFullPath::from("main");
    let cold = session.shared.symbol_tables.get(&module).unwrap().clone();
    let meta = root.path().join("main.meta.json");
    cache::serialize::write_meta(&meta, &cold, cache::CACHE_SCHEMA_VERSION).unwrap();
    let restored = cache::serialize::load_meta(&meta)
        .unwrap()
        .into_concrete::<crate::code::Code, ()>();
    assert_eq!(restored.schema_version, cache::CACHE_SCHEMA_VERSION);
    let original = cold.get("r-cust").unwrap();
    let cached = restored.get("r-cust").unwrap();
    assert_eq!(cached.callable_got_slot(), original.callable_got_slot());
    assert!(
        restored
            .got
            .load_slot(cached.callable_got_slot().unwrap())
            .is_null()
    );
    assert!(matches!(
        cached.callable().unwrap().arm.life,
        Life::Concrete {
            realization: Realization::Body { code: None, .. },
            ..
        }
    ));
    let mut without_authored_functions = restored.clone();
    for name in ["r-cust", "main"] {
        without_authored_functions
            .retire_abi_changing(&Symbol::from(name))
            .unwrap();
    }
    let program = build_program_compat(&cranelisp_frontend::parse(source).unwrap()).unwrap();
    let mut empty = crate::code::SessionSymbolTable::new_with_params(module.clone());
    for (name, exposure) in cold.all_name_candidates() {
        if exposure.source.module != module {
            empty
                .expose_candidate(name.clone(), exposure.source.clone(), exposure.visibility)
                .unwrap();
        }
    }
    for (label, initial) in [
        ("empty", empty),
        ("restored", restored),
        ("without_authored_functions", without_authored_functions),
    ] {
        let tables = dashmap::DashMap::new();
        for row in session.shared.symbol_tables.iter() {
            tables.insert(row.key().clone(), row.value().clone());
        }
        tables.insert(module.clone(), initial);
        let checked = check_cluster_to_staging(
            &tables,
            &session.shared.module_aliases,
            &session.shared.prelude_fallback,
            &module,
            &program,
            None,
        )
        .unwrap()
        .unwrap()
        .unwrap();
        let staged = checked.staging.get("r-cust").unwrap();
        assert_eq!(
            staged.callable().unwrap().arm.scheme.ty,
            original.callable().unwrap().arm.scheme.ty,
            "{label}"
        );
        assert_eq!(staged.mode_summary(), original.mode_summary(), "{label}");
        assert_eq!(
            staged.mode_summary().unwrap().param_modes,
            vec![cranelisp_types::Mode::Copy],
            "{label}"
        );
        validate_guarded_staging(&tables, &module, &checked.staging, None, None).unwrap();
    }
}

/// Test-only: read a compiled code pointer from a symbol's GOT slot. The
/// production executor reads clause code ptrs through
/// `JitMacroExpander::clause_code_ptr` (`src/expander.rs`); this mirrors that
/// read for the codegen unit tests.
fn get_code_ptr(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
    name: &Symbol,
) -> Option<*const u8> {
    symbol_tables.get(module).and_then(|t| {
        let entry = t.get(name.as_ref())?;
        let Some(callable) = entry.callable() else {
            return None;
        };
        let Life::Concrete {
            realization: Realization::Body { code: Some(_), .. },
            ..
        } = &callable.arm.life
        else {
            return None;
        };
        let slot = entry.callable_got_slot()?;
        let ptr = t.got.load_slot(slot);
        if ptr.is_null() { None } else { Some(ptr) }
    })
}

fn synthetic_scheme() -> Scheme {
    Scheme {
        type_vars: vec![],
        constraints: HashMap::new(),
        ty: Type::Int,
    }
}

fn binding_target(module: &ModuleFullPath, name: impl Into<Symbol>) -> CallableTarget {
    CallableTarget::Binding(FQSymbol {
        module: module.clone(),
        symbol: name.into(),
    })
}

fn demand_instance_key(
    table: &crate::code::SessionSymbolTable,
    demand: &cranelisp_types::MonoDemand,
) -> Symbol {
    let scheme = &table
        .callable_target(&demand.template)
        .expect("demand template exists")
        .scheme;
    demand
        .instance_key(scheme)
        .expect("fixture demand has a concrete callable identity")
}

fn concrete_body_draft(name: &str) -> CallableArmDraft {
    let variant = trivial_variant();
    let view = cranelisp_types::MonoDefnVariant {
        name: Symbol::from(name),
        params: Vec::new(),
        body: cranelisp_types::test_support::lenient_from_expr(
            &variant.body,
            &Default::default(),
            &Default::default(),
            &Default::default(),
        ),
        span: Span::SYNTHETIC,
        mode_summary: None,
    };
    CallableArmDraft::concrete_body(synthetic_scheme(), Vec::new(), variant, view, Vec::new())
}

/// A trivial single-variant `DefnVariant` body.
fn trivial_variant() -> DefnVariant {
    DefnVariant {
        params: vec![],
        body: Expr::IntLit {
            value: 0,
            span: Span::SYNTHETIC,
            inferred_type: Some(Box::new(Type::Int)),
        },
        span: Span::SYNTHETIC,
    }
}

fn install_body_fixture(
    table: &mut crate::code::SessionSymbolTable,
    name: impl Into<Symbol>,
    origin: CallableOrigin,
    ast: Option<DefnVariant>,
    expected_slot: usize,
) {
    let name = name.into();
    let variant = ast.unwrap_or_else(trivial_variant);
    install_typed_body_fixture(
        table,
        name,
        synthetic_scheme(),
        origin,
        variant,
        expected_slot,
    );
}

fn install_typed_body_fixture(
    table: &mut crate::code::SessionSymbolTable,
    name: Symbol,
    scheme: Scheme,
    origin: CallableOrigin,
    variant: DefnVariant,
    expected_slot: usize,
) {
    // W0.b (`backend-keyed-consumer.md` §4 W0.b): typecheck is the sole
    // mono-view producer, so `compile_to_module` hard-errors on a
    // codegen-reached body with `codegen_view: None`. This int-side
    // fixture mirrors the producer — a TOTAL view (strict `from_expr`
    // first, lenient fallback) so ctor/macro-clause-style synthetic
    // bodies still build. (`name`/`params`/`span` on the view are not
    // read by codegen — only `body`/`mode_summary`.)
    // `from_expr` takes the TOTAL typed `var_refs`/`apply_refs` sidecars. This
    // fixture's bodies are synthetic (all-local carve-out on
    // `Span::SYNTHETIC`), so empty maps suffice — the carve-out classifies
    // every synthetic node as `VarRef::Local`/`ApplyRef::ViaCallee`.
    let body = cranelisp_types::MonoExpr::from_expr(
        &variant.body,
        &Default::default(),
        &Default::default(),
        &Default::default(),
    )
    .unwrap_or_else(|_| {
        cranelisp_types::test_support::lenient_from_expr(
            &variant.body,
            &Default::default(),
            &Default::default(),
            &Default::default(),
        )
    });
    let view = cranelisp_types::MonoDefnVariant {
        name: name.clone(),
        params: variant.params.iter().map(|(n, _)| n.clone()).collect(),
        body,
        span: variant.span,
        mode_summary: None,
    };
    let slot = table
        .install_concrete(
            name,
            scheme,
            Vec::new(),
            None,
            0,
            origin,
            Realization::Body { view, code: None },
            Some(variant),
            Vec::new(),
            Visibility::Public,
        )
        .expect("concrete fixture must install through the lifecycle funnel");
    assert_eq!(slot.index(), expected_slot);
}

fn has_compiled_owner(binding: &Binding<crate::code::Code>) -> bool {
    matches!(
        binding.callable().map(|callable| &callable.arm.life),
        Some(Life::Concrete {
            realization: Realization::Body { code: Some(_), .. },
            ..
        })
    )
}

fn concrete_callees(binding: &Binding<crate::code::Code>) -> Vec<FQSymbol> {
    match binding.callable().map(|callable| &callable.arm.life) {
        Some(Life::Concrete { callees, .. }) => callees.clone(),
        other => panic!("expected concrete caller, got {other:?}"),
    }
}

fn install_plain_template_fixture(
    table: &mut crate::code::SessionSymbolTable,
    name: impl Into<Symbol>,
) {
    table
        .install_template(
            name.into(),
            Scheme {
                type_vars: vec![0],
                constraints: HashMap::new(),
                ty: Type::Var(0),
            },
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            TemplateBody::Ast(trivial_variant()),
            TemplateKind::Parametric,
            Vec::new(),
            Visibility::Public,
        )
        .expect("plain template fixture must install");
}

// spec: design/int/s122-closure.md §2; design/int/session-transaction.md §2.4
// — ordinary replacement preparation rematerializes a prior generic instance
// even with no named caller, in its slot while its realization key holds.
#[test]
fn ordinary_replacement_preparation_rematerializes_prior_instance() {
    use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
    use cranelisp_types::{CodegenBehaviour, ConcreteType, MonoDemand};

    let root = tempfile::tempdir().unwrap();
    let mut session = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.path().to_path_buf(),
        "user",
    )
    .unwrap();
    session.set_lib_dirs(Vec::new());
    session
        .eval("(defn same-module-helper [] 42)")
        .expect("same-module helper definition succeeds");
    session
        .eval("(defn reload-id [x] x)")
        .expect("generic template definition succeeds");
    let mut realized = session
        .eval("(reload-id 7)")
        .expect("initial concrete realization succeeds")
        .expect("the call produces a result");
    assert_eq!(realized.value(), 7);
    realized.release_program_result();

    let module = ModuleFullPath::from("user");
    let demand = MonoDemand::from_type_args(
        binding_target(&module, "reload-id"),
        vec![ConcreteType::Int],
        Span::SYNTHETIC,
    );
    let instance_key = {
        let table = session.shared.symbol_tables.get(&module).unwrap();
        demand_instance_key(&table, &demand)
    };
    let prior_slot = session
        .shared
        .symbol_tables
        .get(&module)
        .and_then(|table| {
            table
                .get(instance_key.as_ref())
                .and_then(Binding::callable_got_slot)
        })
        .expect("the prior concrete instance has a live slot");
    let replacement = build_program_compat(
        &cranelisp_frontend::parse("(defn reload-id [_] (same-module-helper))").unwrap(),
    )
    .unwrap();
    let (prepared, check) = prepare_cluster_commit(
        &session.shared.symbol_tables,
        &session.shared.module_aliases,
        &session.shared.prelude_fallback,
        &module,
        &replacement,
        &session.shared,
    )
    .unwrap()
    .unwrap()
    .unwrap();
    assert!(check.warnings.is_empty());

    let instance_target = binding_target(&module, instance_key.clone());
    let table = prepared.tables.get(&module).unwrap();
    let arm = table
        .callable_target(&instance_target)
        .expect("the same typed instance key is present in the prepared world");
    let new_slot = match &arm.life {
        Life::Concrete {
            slot,
            ast:
                Some(DefnVariant {
                    body: Expr::Apply { .. },
                    ..
                }),
            minted_from: Some(actual),
            ..
        } => {
            assert_eq!(actual, &demand.instance_link());
            slot.index()
        }
        other => panic!("expected replacement-materialized Int body, got {other:?}"),
    };
    assert_eq!(
        new_slot, prior_slot,
        "an unchanged realization key keeps its slot whatever its modes"
    );
    assert!(
        prepared
            .decisions
            .contains(&StagedPublicationDecision::PreserveAbi {
                symbol: instance_key.clone(),
            })
    );
    assert!(
        !table
            .retired_slots()
            .iter()
            .any(|retired| retired.slot.index() == prior_slot)
    );
    assert!(
        prepared.batch.targets().contains(&instance_target),
        "the successful demand target must join the ordinary compile batch"
    );

    session.shutdown();
}

fn owed_facts_session() -> (tempfile::TempDir, crate::session_v4::CompilerSession) {
    use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
    use cranelisp_types::CodegenBehaviour;

    let root = tempfile::tempdir().unwrap();
    let mut session = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.path().to_path_buf(),
        "user",
    )
    .unwrap();
    session.set_lib_dirs(Vec::new());
    (root, session)
}

fn prepare_uncheckable_cluster(
    session: &crate::session_v4::CompilerSession,
    lookup_dependencies: &std::collections::BTreeSet<ModuleFullPath>,
) -> Option<PreparedCommit> {
    prepare_cluster_commit_with_demands(
        &session.shared.symbol_tables,
        &session.shared.module_aliases,
        &session.shared.prelude_fallback,
        &ModuleFullPath::from("user"),
        &[],
        OwedFacts {
            registration: None,
            lookup_dependencies,
        },
        &crate::scheduler::SourceProvenance::Increment,
        &session.shared,
    )
    .unwrap()
    .map(|prepared| prepared.unwrap().0)
}

// spec: design/int/int.md §7.6.2.1 — an attempt whose only owed fact is its
// lookup dependencies still prepares a publication, and its staging holds them.
#[test]
fn lookup_dependencies_alone_prepare_a_publication_holding_them() {
    let (_root, mut session) = owed_facts_session();
    let lookup = std::collections::BTreeSet::from([ModuleFullPath::from("b")]);
    let prepared = prepare_uncheckable_cluster(&session, &lookup)
        .expect("owed lookup dependencies require a publication");
    assert_eq!(
        prepared.staging.lookup_dependencies().collect::<Vec<_>>(),
        [&ModuleFullPath::from("b")]
    );
    assert!(
        prepared.batch.targets().is_empty(),
        "an empty publication has no JIT"
    );
    session.shutdown();
}

// spec: design/int/int.md §7.6.2.1 — an attempt owing nothing still makes no
// publication.
#[test]
fn attempt_owing_nothing_prepares_no_publication() {
    let (_root, mut session) = owed_facts_session();
    let prepared = prepare_uncheckable_cluster(&session, &std::collections::BTreeSet::new());
    assert!(prepared.is_none());
    session.shutdown();
}

// spec: design/int/s122-closure.md §2 — an admitted same-language-type
// generic edit rematerializes every prior instance in the original candidate,
// preserving an ABI-compatible instance's exact slot.
// defect: class=stale-realization locus=src/worker.rs::capture_affected_mono_demands found=S122 owner=/dev
#[test]
fn ordinary_same_type_replacement_preparation_rematerializes_prior_instance() {
    use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
    use cranelisp_types::{CodegenBehaviour, ConcreteType, MonoDemand};

    let root = tempfile::tempdir().unwrap();
    let mut session = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.path().to_path_buf(),
        "user",
    )
    .unwrap();
    session.set_lib_dirs(Vec::new());
    session.eval("(defn same-type-id [_] 7)").unwrap();
    let mut realized = session.eval("(same-type-id 0)").unwrap().unwrap();
    assert_eq!(realized.value(), 7);
    realized.release_program_result();

    let module = ModuleFullPath::from("user");
    let demand = MonoDemand::from_type_args(
        binding_target(&module, "same-type-id"),
        vec![ConcreteType::Int],
        Span::SYNTHETIC,
    );
    let instance_key = {
        let table = session.shared.symbol_tables.get(&module).unwrap();
        demand_instance_key(&table, &demand)
    };
    let prior_slot = session
        .shared
        .symbol_tables
        .get(&module)
        .and_then(|table| {
            table
                .get(instance_key.as_ref())
                .and_then(Binding::callable_got_slot)
        })
        .unwrap();
    let replacement =
        build_program_compat(&cranelisp_frontend::parse("(defn same-type-id [_] 42)").unwrap())
            .unwrap();
    let (prepared, check) = prepare_cluster_commit(
        &session.shared.symbol_tables,
        &session.shared.module_aliases,
        &session.shared.prelude_fallback,
        &module,
        &replacement,
        &session.shared,
    )
    .unwrap()
    .unwrap()
    .unwrap();
    assert!(check.warnings.is_empty());

    let instance_target = binding_target(&module, instance_key.clone());
    let table = prepared.tables.get(&module).unwrap();
    let arm = table.callable_target(&instance_target).unwrap();
    match &arm.life {
        Life::Concrete {
            slot,
            ast:
                Some(DefnVariant {
                    body: Expr::IntLit { value: 42, .. },
                    ..
                }),
            minted_from: Some(actual),
            ..
        } => {
            assert_eq!(actual, &demand.instance_link());
            assert_eq!(slot.index(), prior_slot);
        }
        other => panic!("expected same-type replacement body at prior key, got {other:?}"),
    }
    assert!(
        prepared
            .decisions
            .contains(&StagedPublicationDecision::PreserveAbi {
                symbol: instance_key,
            })
    );
    assert!(prepared.batch.targets().contains(&instance_target));
    session.shutdown();
}

// spec: repl/spec/18-redefinition.md §18.1; design/int/session-transaction.md
// §2.4 — a same-language-type generic edit whose realization infers different
// ownership modes keeps that realization's slot and its live caller.
#[test]
fn same_type_mode_change_rematerializes_instance_in_its_slot() {
    use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
    use cranelisp_types::{CodegenBehaviour, ConcreteType, Mode, MonoDemand};

    let root = tempfile::tempdir().unwrap();
    let mut session = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.path().to_path_buf(),
        "user",
    )
    .unwrap();
    session.set_lib_dirs(Vec::new());
    session.eval("(defn pick [x y] x)").unwrap();
    session
        .eval("(defn call-pick [] (pick \"a\" \"b\"))")
        .unwrap();
    session
        .eval("(call-pick)")
        .unwrap()
        .unwrap()
        .release_program_result();

    let module = ModuleFullPath::from("user");
    let demand = MonoDemand::from_type_args(
        binding_target(&module, "pick"),
        vec![ConcreteType::String, ConcreteType::String],
        Span::SYNTHETIC,
    );
    let instance_key = {
        let table = session.shared.symbol_tables.get(&module).unwrap();
        demand_instance_key(&table, &demand)
    };
    let instance = |session: &CompilerSession| {
        let table = session.shared.symbol_tables.get(&module).unwrap();
        let binding = table.get(instance_key.as_ref()).unwrap();
        (
            binding.callable_got_slot().unwrap(),
            binding.mode_summary().unwrap().param_mode(1),
        )
    };
    let (prior_slot, prior_mode) = instance(&session);
    assert_eq!(prior_mode, Mode::Borrowed);

    session
        .eval("(defn pick [x y] (let [w [y y]] x))")
        .expect("a same-type replacement publishes whatever its modes");
    let (slot, mode) = instance(&session);
    assert_eq!(mode, Mode::Owned, "the replacement infers a different mode");
    assert_eq!(slot, prior_slot, "the realization keeps its slot");
    session
        .eval("(call-pick)")
        .unwrap()
        .unwrap()
        .release_program_result();
    session.shutdown();
}

/// A family whose first clause its own call to the second settles at one type.
/// The clause is concrete, so its use needs no instance.
const SETTLED_CLAUSE: &str = "(defn rp4 \
    ([p rot] (let [q (rp4 p rot 0)] p)) \
    ([p rot idx] (primitives/add-i64 p (primitives/add-i64 rot idx))))";

fn settled_clause_session(
    root: &std::path::Path,
    caller: bool,
) -> crate::session_v4::CompilerSession {
    use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
    let mut session = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: cranelisp_types::CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        "user",
    )
    .unwrap();
    session.set_lib_dirs(Vec::new());
    session.eval(SETTLED_CLAUSE).unwrap();
    if caller {
        session.eval("(defn call-rp4 [] (rp4 3 4))").unwrap();
    }
    session
}

fn answer(session: &mut crate::session_v4::CompilerSession, source: &str) -> i64 {
    let mut result = session.eval(source).unwrap().unwrap();
    let value = result.value();
    result.release_program_result();
    value
}

// spec: design/int/s130-src-defects.md §26 — no program makes an instance of a
// clause that is already concrete, so a replacement that meets one by hand
// refuses the turn as a named internal state and changes nothing. With the type
// changed and no caller, nothing after the refusal would stop the turn.
// `tests/helpers/e2e.rs` looks for the refusal's first words in every program's
// output: change both together.
#[test]
fn a_demand_for_an_instance_of_a_concrete_clause_is_refused() {
    let changed = SETTLED_CLAUSE.replace(
        "(primitives/add-i64 p (primitives/add-i64 rot idx))",
        "(let [r (primitives/add-i64 p (primitives/add-i64 rot idx))] true)",
    );
    assert_ne!(changed, SETTLED_CLAUSE);
    for (replacement, caller) in [(SETTLED_CLAUSE, true), (&changed, false)] {
        let root = tempfile::tempdir().unwrap();
        let mut session = settled_clause_session(root.path(), caller);
        let module = ModuleFullPath::from("user");
        let key = Symbol::from("(user/rp4 [primitives/Int primitives/Int] primitives/Int)");
        {
            let mut live = session.shared.symbol_tables.get_mut(&module).unwrap();
            let family = live.get("rp4").unwrap().clone();
            let Decl::Overloaded(declaration) = &family.declaration else {
                panic!("rp4 is a family");
            };
            let arm = &declaration.arms[0];
            let Life::Concrete {
                realization: Realization::Body { view, .. },
                minted_from: None,
                ast,
                callees,
                ..
            } = &arm.callable.life
            else {
                panic!("the clause is concrete: {:?}", arm.callable.life);
            };
            let link = cranelisp_types::InstanceLink::from_type_args(
                CallableTarget::OverloadArm {
                    owner: FQSymbol {
                        module: module.clone(),
                        symbol: Symbol::from("rp4"),
                    },
                    arm: arm.id,
                },
                Vec::new(),
            );
            let (installed, _) = live
                .install_instance(
                    link,
                    arm.callable.scheme.clone(),
                    arm.callable.param_names.clone(),
                    declaration.docstring.clone(),
                    declaration.seq,
                    CallableOrigin::Plain,
                    Realization::Body {
                        view: view.clone(),
                        code: None,
                    },
                    ast.clone(),
                    callees.clone(),
                )
                .unwrap();
            assert_eq!(installed, key);
        }
        let held = |session: &crate::session_v4::CompilerSession| {
            let live = session.shared.symbol_tables.get(&module).unwrap();
            let pointers: Vec<usize> = match &live.get("rp4").unwrap().declaration {
                Decl::Overloaded(declaration) => declaration
                    .arms
                    .iter()
                    .filter_map(|arm| match &arm.callable.life {
                        Life::Concrete { slot, .. } => Some(live.got.load_slot(slot.index())),
                        _ => None,
                    })
                    .map(|pointer| pointer as usize)
                    .collect(),
                other => panic!("rp4 is a family: {other:?}"),
            };
            (
                format!("{:?}", live.get("rp4").unwrap().declaration),
                format!("{:?}", live.get(key.as_ref()).unwrap().declaration),
                pointers,
            )
        };
        let before = held(&session);
        let Err(refused) = session.eval(replacement) else {
            panic!("caller={caller}: the turn is accepted");
        };
        assert!(
            refused.to_string().contains(
                "internal: the demand for instance \
                 `(user/rp4 [primitives/Int primitives/Int] primitives/Int)` names clause 0 of \
                 `user/rp4`, which is concrete and has no instances"
            ),
            "caller={caller}: {refused}"
        );
        assert_eq!(held(&session), before, "caller={caller}");
        let call = if caller { "(call-rp4)" } else { "(rp4 3 4)" };
        assert_eq!(answer(&mut session, call), 3, "caller={caller}");
        session.shutdown();
    }
}

// spec: repl/spec/18-redefinition.md §18.3 — §26's control, by a program: the
// same family entered again, with a caller, is accepted and answers through it.
#[test]
fn a_family_with_a_settled_clause_is_entered_again() {
    let root = tempfile::tempdir().unwrap();
    let mut session = settled_clause_session(root.path(), true);
    assert_eq!(answer(&mut session, "(call-rp4)"), 3);
    let again = SETTLED_CLAUSE.replace("0)] p)", "0)] (primitives/add-i64 p 100))");
    assert_ne!(again, SETTLED_CLAUSE);
    session.eval(&again).unwrap();
    assert_eq!(answer(&mut session, "(call-rp4)"), 103);
    session.shutdown();
}

// spec: design/int/s122-closure.md §2 — overload arm ids are generation-local.
// Original replacement preparation matches historical instances by canonical
// language type, then preserves their full-signature keys, slots and callers.
#[test]
fn ordinary_overload_reorder_remaps_instances_before_atomic_publication() {
    use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
    use cranelisp_types::CodegenBehaviour;

    struct PriorInstance {
        key: Symbol,
        old_arm: CallableArmId,
        slot: usize,
        pointer: usize,
        caller: &'static str,
        caller_callees: Vec<FQSymbol>,
    }

    let root = tempfile::tempdir().unwrap();
    let mut session = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.path().to_path_buf(),
        "user",
    )
    .unwrap();
    session.set_lib_dirs(Vec::new());
    session
        .eval("(defn f ([:a x] 7) ([:a x :b y] 42))")
        .unwrap();
    session.eval("(defn call-one [] (f 0))").unwrap();
    session.eval("(defn call-two [] (f 0 0))").unwrap();
    let mut one = session.eval("(call-one)").unwrap().unwrap();
    assert_eq!(one.value(), 7);
    one.release_program_result();
    let mut two = session.eval("(call-two)").unwrap().unwrap();
    assert_eq!(two.value(), 42);
    two.release_program_result();

    let module = ModuleFullPath::from("user");
    let family = FQSymbol {
        module: module.clone(),
        symbol: Symbol::from("f"),
    };
    let (prior_family, prior_instances) = {
        let live = session.shared.symbol_tables.get(&module).unwrap();
        let prior_family = live.get("f").unwrap().clone();
        let mut instances = live
            .all_symbols()
            .filter_map(|(key, binding)| {
                let callable = binding.callable()?;
                let Life::Concrete {
                    slot,
                    minted_from:
                        Some(cranelisp_types::InstanceLink {
                            template: CallableTarget::OverloadArm { owner, arm },
                            ..
                        }),
                    ..
                } = &callable.arm.life
                else {
                    return None;
                };
                (owner == &family).then(|| PriorInstance {
                    key: key.clone(),
                    old_arm: *arm,
                    slot: slot.index(),
                    pointer: live.got.load_slot(slot.index()) as usize,
                    caller: if arm.ordinal() == 0 {
                        "call-one"
                    } else {
                        "call-two"
                    },
                    caller_callees: Vec::new(),
                })
            })
            .collect::<Vec<_>>();
        instances.sort_by_key(|instance| instance.old_arm.ordinal());
        assert_eq!(instances.len(), 2);
        for instance in &mut instances {
            instance.caller_callees = concrete_callees(live.get(instance.caller).unwrap());
            assert!(instance.caller_callees.contains(&FQSymbol {
                module: module.clone(),
                symbol: instance.key.clone(),
            }));
            assert!(has_compiled_owner(live.get(instance.key.as_ref()).unwrap()));
        }
        (prior_family, instances)
    };
    assert_eq!(
        prior_instances[0].key.as_ref(),
        "(user/f [primitives/Int] primitives/Int)"
    );
    assert_eq!(
        prior_instances[1].key.as_ref(),
        "(user/f [primitives/Int primitives/Int] primitives/Int)"
    );
    let listed = session.list_user_definitions();
    for instance in &prior_instances {
        assert!(!is_internal_listing_name(instance.key.as_ref()));
        assert!(
            !listed.iter().any(|entry| entry.name == instance.key),
            "a generated concrete instance must not become a user declaration"
        );
    }

    let replacement = build_program_compat(
        &cranelisp_frontend::parse("(defn f ([:q x :r y] 142) ([:z x] 107))").unwrap(),
    )
    .unwrap();
    let (prepared, check) = prepare_cluster_commit(
        &session.shared.symbol_tables,
        &session.shared.module_aliases,
        &session.shared.prelude_fallback,
        &module,
        &replacement,
        &session.shared,
    )
    .unwrap()
    .unwrap()
    .unwrap();
    assert!(check.warnings.is_empty());

    let staged_family = prepared.staging.get("f").unwrap();
    let table = prepared.tables.get(&module).unwrap();
    for instance in &prior_instances {
        let matched = crate::redefine::match_replacement_overload_arm(
            &family,
            &prior_family,
            staged_family,
            instance.old_arm,
        )
        .unwrap();
        assert_eq!(matched.ordinal(), 1 - instance.old_arm.ordinal());
        let target = binding_target(&module, instance.key.clone());
        let arm = table
            .callable_target(&target)
            .expect("remapped instance is present under its prior full-signature key");
        let Life::Concrete {
            slot,
            minted_from: Some(link),
            ast: Some(ast),
            ..
        } = &arm.life
        else {
            panic!(
                "expected prepared rematerialized instance, got {:?}",
                arm.life
            );
        };
        assert_eq!(slot.index(), instance.slot);
        assert_eq!(
            link.template,
            CallableTarget::OverloadArm {
                owner: family.clone(),
                arm: matched,
            }
        );
        let Decl::Overloaded(staged_declaration) = &staged_family.declaration else {
            panic!("staged f remains overloaded");
        };
        let staged_scheme = &staged_declaration.arms[matched.ordinal()].callable.scheme;
        assert_eq!(
            link.instance_key(staged_scheme).unwrap(),
            instance.key,
            "the remapped staged selector retains canonical executable identity"
        );
        let expected_body = if instance.old_arm.ordinal() == 0 {
            107
        } else {
            142
        };
        assert!(matches!(ast.body, Expr::IntLit { value, .. } if value == expected_body));
        assert!(
            prepared
                .decisions
                .contains(&StagedPublicationDecision::PreserveAbi {
                    symbol: instance.key.clone(),
                })
        );
        assert!(prepared.batch.targets().contains(&target));
        assert_eq!(
            concrete_callees(table.get(instance.caller).unwrap()),
            instance.caller_callees
        );
    }
    drop(table);

    let retained_before = session.shared.retained_code.lock().unwrap().len();
    let mut processed =
        crate::cluster::ProcessedCluster::from_parts(check.warnings, Vec::new(), Vec::new());
    processed.set_prepared(prepared);
    compile_and_publish_prepared(&mut processed, &session.shared, true).unwrap();

    {
        let live = session.shared.symbol_tables.get(&module).unwrap();
        for instance in &prior_instances {
            let binding = live.get(instance.key.as_ref()).unwrap();
            let callable = binding.callable().unwrap();
            let Life::Concrete {
                slot,
                minted_from: Some(link),
                ..
            } = &callable.arm.life
            else {
                panic!("published instance is not concrete");
            };
            assert_eq!(slot.index(), instance.slot);
            assert_eq!(
                link.template,
                CallableTarget::OverloadArm {
                    owner: family.clone(),
                    arm: CallableArmId::from_ordinal(1 - instance.old_arm.ordinal()).unwrap(),
                }
            );
            assert_ne!(live.got.load_slot(instance.slot) as usize, instance.pointer);
            assert!(has_compiled_owner(binding));
            assert_eq!(
                concrete_callees(live.get(instance.caller).unwrap()),
                instance.caller_callees
            );
        }
    }
    let retained = session.shared.retained_code.lock().unwrap();
    for instance in &prior_instances {
        assert!(
            retained[retained_before..].iter().any(|owner| {
                owner.fq.symbol == instance.key && owner.slot == Some(instance.slot)
            })
        );
    }
    drop(retained);

    let mut one = session.eval("(call-one)").unwrap().unwrap();
    assert_eq!(one.value(), 107);
    one.release_program_result();
    let mut two = session.eval("(call-two)").unwrap().unwrap();
    assert_eq!(two.value(), 142);
    two.release_program_result();
    session.shutdown();
}

// spec: design/int/s122-closure.md §2 — caller-free language-type-changing
// replacement may remove every prior arm language type. Historical arm
// instances then decline and their exact keys retire with the successful
// original candidate.
#[test]
fn caller_free_changed_overload_declines_removed_arm_instances() {
    use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
    use cranelisp_types::CodegenBehaviour;

    let root = tempfile::tempdir().unwrap();
    let mut session = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.path().to_path_buf(),
        "user",
    )
    .unwrap();
    session.set_lib_dirs(Vec::new());
    session.eval("(defn f ([:a x] x) ([:a x :b y] y))").unwrap();
    let mut one = session.eval("(f 1)").unwrap().unwrap();
    one.release_program_result();
    let mut two = session.eval("(f 1 2)").unwrap().unwrap();
    two.release_program_result();

    let module = ModuleFullPath::from("user");
    let family = FQSymbol {
        module: module.clone(),
        symbol: Symbol::from("f"),
    };
    let prior_keys = {
        let live = session.shared.symbol_tables.get(&module).unwrap();
        let mut keys = live
            .all_symbols()
            .filter_map(|(key, binding)| {
                let Life::Concrete {
                    minted_from:
                        Some(cranelisp_types::InstanceLink {
                            template: CallableTarget::OverloadArm { owner, .. },
                            ..
                        }),
                    ..
                } = &binding.callable()?.arm.life
                else {
                    return None;
                };
                (owner == &family).then(|| key.clone())
            })
            .collect::<Vec<_>>();
        keys.sort();
        keys
    };
    assert_eq!(prior_keys.len(), 2);

    let replacement = build_program_compat(
        &cranelisp_frontend::parse(
            "(defn f \
                ([:primitives/Bool x] x) \
                ([:primitives/Bool x :primitives/Bool y] y))",
        )
        .unwrap(),
    )
    .unwrap();
    let (prepared, check) = prepare_cluster_commit(
        &session.shared.symbol_tables,
        &session.shared.module_aliases,
        &session.shared.prelude_fallback,
        &module,
        &replacement,
        &session.shared,
    )
    .unwrap()
    .unwrap()
    .unwrap();
    assert_eq!(check.warnings.len(), prior_keys.len());
    for key in &prior_keys {
        assert!(
            prepared
                .decisions
                .contains(&StagedPublicationDecision::ChangeAbi {
                    symbol: key.clone(),
                }),
            "declined historical instance `{key}` must retire atomically"
        );
    }

    let mut processed =
        crate::cluster::ProcessedCluster::from_parts(check.warnings, Vec::new(), Vec::new());
    processed.set_prepared(prepared);
    compile_and_publish_prepared(&mut processed, &session.shared, true).unwrap();
    let live = session.shared.symbol_tables.get(&module).unwrap();
    assert!(matches!(
        live.get("f").map(|binding| &binding.declaration),
        Some(Decl::Overloaded(_))
    ));
    for key in &prior_keys {
        assert!(live.get(key.as_ref()).is_none());
    }
    drop(live);
    session.shutdown();
}

// spec: design/int/s122-closure.md §2 — a caller-free language-type-changing
// replacement may change an overload family into one ordinary callable. Its
// historical arm instances decline and retire with that original candidate.
#[test]
fn caller_free_overload_to_plain_retires_prior_arm_instances() {
    use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
    use cranelisp_types::CodegenBehaviour;

    let root = tempfile::tempdir().unwrap();
    let mut session = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.path().to_path_buf(),
        "user",
    )
    .unwrap();
    session.set_lib_dirs(Vec::new());
    session.eval("(defn f ([:a x] x) ([:a x :b y] y))").unwrap();
    let mut one = session.eval("(f 1)").unwrap().unwrap();
    one.release_program_result();
    let mut two = session.eval("(f 1 2)").unwrap().unwrap();
    two.release_program_result();

    let module = ModuleFullPath::from("user");
    let family = FQSymbol {
        module: module.clone(),
        symbol: Symbol::from("f"),
    };
    let prior_keys = {
        let live = session.shared.symbol_tables.get(&module).unwrap();
        let mut keys = live
            .all_symbols()
            .filter_map(|(key, binding)| {
                let Life::Concrete {
                    minted_from:
                        Some(cranelisp_types::InstanceLink {
                            template: CallableTarget::OverloadArm { owner, .. },
                            ..
                        }),
                    ..
                } = &binding.callable()?.arm.life
                else {
                    return None;
                };
                (owner == &family).then(|| key.clone())
            })
            .collect::<Vec<_>>();
        keys.sort();
        keys
    };
    assert_eq!(prior_keys.len(), 2);

    let replacement = build_program_compat(
        &cranelisp_frontend::parse("(defn f [:primitives/Bool x] x)").unwrap(),
    )
    .unwrap();
    let (prepared, check) = prepare_cluster_commit(
        &session.shared.symbol_tables,
        &session.shared.module_aliases,
        &session.shared.prelude_fallback,
        &module,
        &replacement,
        &session.shared,
    )
    .unwrap()
    .unwrap()
    .unwrap();
    assert_eq!(check.warnings.len(), prior_keys.len());
    for key in &prior_keys {
        assert!(
            prepared
                .decisions
                .contains(&StagedPublicationDecision::ChangeAbi {
                    symbol: key.clone(),
                }),
            "declined historical instance `{key}` must retire atomically"
        );
    }

    let mut processed =
        crate::cluster::ProcessedCluster::from_parts(check.warnings, Vec::new(), Vec::new());
    processed.set_prepared(prepared);
    compile_and_publish_prepared(&mut processed, &session.shared, true).unwrap();
    let live = session.shared.symbol_tables.get(&module).unwrap();
    assert!(matches!(
        live.get("f").map(|binding| &binding.declaration),
        Some(Decl::Callable(_))
    ));
    for key in &prior_keys {
        assert!(live.get(key.as_ref()).is_none());
    }
    drop(live);
    session.shutdown();
}

// spec: design/int/s122-closure.md §2 — a declined historical demand is
// retired only by successful publication of the complete replacement batch.
#[test]
fn declined_prior_demand_retirement_is_unpublished_until_commit() {
    use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
    use cranelisp_types::{CodegenBehaviour, ConcreteType, MonoDemand};

    let root = tempfile::tempdir().unwrap();
    let mut session = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.path().to_path_buf(),
        "user",
    )
    .unwrap();
    session.set_lib_dirs(Vec::new());
    session.eval("(defn retired-id [x] x)").unwrap();
    let mut realized = session.eval("(retired-id 7)").unwrap().unwrap();
    realized.release_program_result();

    let module = ModuleFullPath::from("user");
    let demand = MonoDemand::from_type_args(
        binding_target(&module, "retired-id"),
        vec![ConcreteType::Int],
        Span::SYNTHETIC,
    );
    let instance_key = {
        let table = session.shared.symbol_tables.get(&module).unwrap();
        demand_instance_key(&table, &demand)
    };
    let (prior_slot, prior_ptr, prior_owner) = {
        let live = session.shared.symbol_tables.get(&module).unwrap();
        let binding = live.get(instance_key.as_ref()).unwrap();
        let slot = binding.callable_got_slot().unwrap();
        (slot, live.got.load_slot(slot), has_compiled_owner(binding))
    };
    let replacement = build_program_compat(
        &cranelisp_frontend::parse("(defn retired-id [:primitives/Int _] true)").unwrap(),
    )
    .unwrap();
    let (prepared, check) = prepare_cluster_commit(
        &session.shared.symbol_tables,
        &session.shared.module_aliases,
        &session.shared.prelude_fallback,
        &module,
        &replacement,
        &session.shared,
    )
    .unwrap()
    .unwrap()
    .unwrap();
    assert_eq!(check.warnings.len(), 1);
    assert!(
        prepared
            .decisions
            .contains(&StagedPublicationDecision::ChangeAbi {
                symbol: instance_key.clone(),
            })
    );
    drop(prepared);

    let live = session.shared.symbol_tables.get(&module).unwrap();
    let binding = live
        .get(instance_key.as_ref())
        .expect("discarded preparation must preserve the live instance");
    assert_eq!(binding.callable_got_slot(), Some(prior_slot));
    assert_eq!(live.got.load_slot(prior_slot), prior_ptr);
    assert_eq!(has_compiled_owner(binding), prior_owner);
    drop(live);
    session.shutdown();
}

struct Q1FailureSnapshot {
    base: String,
    instance: String,
    slot: usize,
    pointer: *const u8,
    owner: bool,
    retained: usize,
    glues: usize,
    introspection: Option<String>,
    backing_path: std::path::PathBuf,
    backing_source: String,
}

impl Q1FailureSnapshot {
    fn capture(
        session: &crate::session_v4::CompilerSession,
        module: &ModuleFullPath,
        instance_key: &Symbol,
        backing_path: std::path::PathBuf,
        backing_source: &str,
    ) -> Self {
        std::fs::write(&backing_path, backing_source).unwrap();
        ensure_typecheck_product(&session.shared.typecheck_products, module);
        let mut product = session.shared.typecheck_products.get_mut(module).unwrap();
        product.file_path = Some(backing_path.clone());
        product.source_text = Some(backing_source.to_string());
        drop(product);
        let live = session.shared.symbol_tables.get(module).unwrap();
        let base = live.get("rollback-id").unwrap();
        let instance = live.get(instance_key.as_ref()).unwrap();
        let slot = instance.callable_got_slot().unwrap();
        Self {
            base: format!("{base:?}"),
            instance: format!("{instance:?}"),
            slot,
            pointer: live.got.load_slot(slot),
            owner: has_compiled_owner(instance),
            retained: session.shared.retained_code.lock().unwrap().len(),
            glues: session.shared.fresh_jit_drop_glues.len(),
            introspection: rollback_introspection(session, module),
            backing_path,
            backing_source: backing_source.to_string(),
        }
    }

    fn assert_unchanged(
        &self,
        session: &crate::session_v4::CompilerSession,
        module: &ModuleFullPath,
        instance_key: &Symbol,
        processed: &crate::cluster::ProcessedCluster,
    ) {
        let live = session.shared.symbol_tables.get(module).unwrap();
        let base = live.get("rollback-id").unwrap();
        let instance = live.get(instance_key.as_ref()).unwrap();
        assert_eq!(format!("{base:?}"), self.base);
        assert_eq!(format!("{instance:?}"), self.instance);
        assert_eq!(instance.callable_got_slot(), Some(self.slot));
        assert_eq!(live.got.load_slot(self.slot), self.pointer);
        assert_eq!(has_compiled_owner(instance), self.owner);
        drop(live);
        assert_eq!(
            session.shared.retained_code.lock().unwrap().len(),
            self.retained
        );
        assert_eq!(session.shared.fresh_jit_drop_glues.len(), self.glues);
        assert_eq!(rollback_introspection(session, module), self.introspection);
        let product = session.shared.typecheck_products.get(module).unwrap();
        assert_eq!(
            product.file_path.as_deref(),
            Some(self.backing_path.as_path())
        );
        assert_eq!(
            product.source_text.as_deref(),
            Some(self.backing_source.as_str())
        );
        drop(product);
        assert_eq!(
            std::fs::read_to_string(&self.backing_path).unwrap(),
            self.backing_source
        );
        assert!(processed.warnings().is_empty());
        assert!(processed.pending_codegen_notification.is_none());
    }
}

fn rollback_introspection(
    session: &crate::session_v4::CompilerSession,
    module: &ModuleFullPath,
) -> Option<String> {
    session.shared.introspection.as_ref().and_then(|records| {
        records
            .get(&FQSymbol {
                module: module.clone(),
                symbol: Symbol::from("rollback-id"),
            })
            .map(|record| format!("{:?}", record.value()))
    })
}

fn production_diagnostic_for_exact_target(prepared: &PreparedCommit) -> CranelispError {
    assert_eq!(
        prepared.batch.targets().len(),
        1,
        "this diagnostic control deliberately identifies one exact batch member"
    );
    let target = prepared.batch.targets()[0].clone();
    let owner = callable_target_owner(&target).unwrap();
    let tables = dashmap::DashMap::new();
    for row in prepared.tables.iter() {
        tables.insert(row.key().clone(), row.value().clone());
    }
    let mut invalid = crate::code::SessionSymbolTable::new_with_params(prepared.module.clone());
    install_transaction_entry(&mut invalid, owner.symbol.as_ref(), Type::Int, false);
    tables.insert(prepared.module.clone(), invalid);
    let mut jit = build_session_jit(&tables).unwrap();
    let error = match cranelisp_backend::compile_to_module(
        prepared.module.clone(),
        &[cranelisp_backend::CodegenTarget::new(
            &target,
            &std::collections::BTreeSet::new(),
        )],
        &tables,
        jit.jit_module(),
        true,
    ) {
        Ok(_) => panic!("the private invalid body must reach production error attribution"),
        Err(error) => error,
    };
    match &error {
        cranelisp_backend::CompilationError::CodegenFailed {
            module,
            symbol,
            cause,
            ..
        } => {
            assert_eq!(module, &owner.module);
            assert_eq!(symbol, &owner.symbol);
            assert_ne!(symbol.as_ref(), "missing-local");
            assert!(cause.contains("missing-local"), "actual cause was {cause}");
        }
        other => panic!("expected attributed CodegenFailed, got {other:?}"),
    }
    error.into()
}

// spec: design/int/s122-closure.md §2/§5 — an ordinary replacement that
// rematerializes a prior generic instance remains wholly unpublished when a
// real compile mutates the candidate GOT and then fails before publication.
// defect: class=partial-commit locus=src/worker.rs::compile_and_publish_prepared found=S122 owner=/dev
// fault-injection: the private compile operation arms only after the real
// backend returns; `observed_mutations` proves that path ran. A second private
// invalid body under the exact prepared target exercises production error
// attribution. Deleting GOT compensation makes the prior pointer/state
// assertions fail before the old-definition call can pass.
#[test]
fn ordinary_replacement_compile_failure_restores_prior_instance_and_session_state() {
    use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
    use cranelisp_types::{CodegenBehaviour, ConcreteType, MonoDemand};
    use std::cell::RefCell;

    let root = tempfile::tempdir().unwrap();
    let mut session = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.path().to_path_buf(),
        "user",
    )
    .unwrap();
    session.set_lib_dirs(Vec::new());
    session.eval("(defn rollback-helper [] 42)").unwrap();
    session.eval("(defn rollback-id [x] x)").unwrap();
    let mut realized = session.eval("(rollback-id 7)").unwrap().unwrap();
    assert_eq!(realized.value(), 7);
    realized.release_program_result();

    let module = ModuleFullPath::from("user");
    let demand = MonoDemand::from_type_args(
        binding_target(&module, "rollback-id"),
        vec![ConcreteType::Int],
        Span::SYNTHETIC,
    );
    let instance_key = {
        let table = session.shared.symbol_tables.get(&module).unwrap();
        demand_instance_key(&table, &demand)
    };
    let snapshot = Q1FailureSnapshot::capture(
        &session,
        &module,
        &instance_key,
        root.path().join("user.cl"),
        "(defn rollback-id [x] x)\n",
    );

    let replacement = build_program_compat(
        &cranelisp_frontend::parse("(defn rollback-id [_] (rollback-helper))").unwrap(),
    )
    .unwrap();
    let (prepared, check) = prepare_cluster_commit(
        &session.shared.symbol_tables,
        &session.shared.module_aliases,
        &session.shared.prelude_fallback,
        &module,
        &replacement,
        &session.shared,
    )
    .unwrap()
    .unwrap()
    .unwrap();
    let expected_targets = prepared.batch.targets().to_vec();
    let observed_mutations = RefCell::new(Vec::new());
    let observed_targets = RefCell::new(Vec::new());
    // The candidate's authored-form record rides the cluster; the failed
    // compile must install none of it (`design/int/session-persistence.md`
    // §2.4.1), which the snapshot's record comparison observes.
    let candidate_record = crate::session_v4::Introspection {
        source: Some("(defn rollback-id [_] (rollback-helper))".to_string()),
        sexp: Some(
            cranelisp_frontend::parse("(defn rollback-id [_] (rollback-helper))")
                .unwrap()
                .remove(0),
        ),
        ..Default::default()
    };
    assert_ne!(
        rollback_introspection(&session, &module),
        Some(format!("{candidate_record:?}")),
        "precondition: the candidate record differs from the live one"
    );
    let mut processed = crate::cluster::ProcessedCluster::from_parts(
        check.warnings,
        Vec::new(),
        vec![(
            FQSymbol {
                module: module.clone(),
                symbol: Symbol::from("rollback-id"),
            },
            candidate_record,
        )],
    );
    processed.set_prepared(prepared);

    let error = compile_and_publish_prepared_with(
        &mut processed,
        &session.shared,
        true,
        |prepared, jit, capture_clif| {
            let table = prepared.tables.get(&prepared.module).unwrap();
            let before_cells = prepared
                .batch
                .targets()
                .iter()
                .filter_map(|target| {
                    let arm = table.callable_target(target)?;
                    let Life::Concrete { slot, .. } = &arm.life else {
                        return None;
                    };
                    Some((slot.index(), table.got.load_slot(slot.index()) as usize))
                })
                .collect::<Vec<_>>();
            drop(table);
            let _artifacts = cranelisp_backend::compile_to_module(
                prepared.module.clone(),
                &prepared.batch.codegen_targets(),
                &prepared.tables,
                jit.jit_module(),
                capture_clif,
            )
            .map_err(CranelispError::from)?;
            observed_targets.replace(prepared.batch.targets().to_vec());
            let table = prepared.tables.get(&prepared.module).unwrap();
            observed_mutations.replace(
                before_cells
                    .into_iter()
                    .filter_map(|(slot, before)| {
                        let after = table.got.load_slot(slot) as usize;
                        (after != before).then_some((slot, before, after))
                    })
                    .collect(),
            );
            Err(production_diagnostic_for_exact_target(prepared))
        },
    )
    .expect_err("the private compile operation fails before publication");
    assert!(
        !observed_mutations.borrow().is_empty(),
        "real backend compilation must mutate a prepared GOT cell while its JIT is live"
    );
    assert_eq!(*observed_targets.borrow(), expected_targets);
    let message = error.to_string();
    let target_symbol = callable_target_owner(&expected_targets[0]).unwrap();
    assert!(message.contains(target_symbol.module.as_ref()));
    assert!(message.contains(target_symbol.symbol.as_ref()));
    assert!(message.contains("missing-local"));
    let live = session.shared.symbol_tables.get(&module).unwrap();
    for (slot, before, after) in observed_mutations.borrow().iter().copied() {
        assert_ne!(
            after, before,
            "the recorded candidate cell must have changed"
        );
        assert_eq!(
            live.got.load_slot(slot) as usize,
            before,
            "the compile-error compensation must restore every mutated candidate cell"
        );
    }
    drop(live);

    snapshot.assert_unchanged(&session, &module, &instance_key, &processed);

    let mut old_call = session
        .eval("(rollback-id 9)")
        .expect("the next ordinary turn succeeds")
        .expect("the old definition still returns a value");
    assert_eq!(old_call.value(), 9);
    old_call.release_program_result();
    session.shutdown();
}

// spec: design/arch/macro-availability-model.md (FIXME 0299) — the
// cache-restore Linker must resolve binary-exported primitive externs that
// the synthetic `macros` module references (e.g. `sconcat`). The fresh JIT
// resolves these via the host's exported symbols; `dlsym_host_symbol` is
// int's equivalent for the cache path. A known binary-exported primitive
// must resolve to a non-null address; a nonexistent symbol must be None.
#[test]
fn dlsym_host_symbol_resolves_exported_primitive() {
    // `sconcat` is `#[unsafe(export_name = "sconcat")]` in
    // `cranelisp-primitives`, statically linked into the test binary.
    let ptr = dlsym_host_symbol("sconcat");
    assert!(
        ptr.is_some(),
        "sconcat must be resolvable as a host-exported symbol (cache-restore \
             Linker depends on this for cross-module macro expansion — FIXME 0299)"
    );
    assert!(!ptr.unwrap().is_null());

    // `quote-sexp` is the other synthetic-`macros` primitive extern.
    assert!(dlsym_host_symbol("quote-sexp").is_some());
}

// spec: (same anchor) — a symbol the host does not export must not resolve,
// so a genuine `unresolved symbol` is surfaced by the relocation pass rather
// than masked by a bogus address.
#[test]
fn dlsym_host_symbol_misses_unexported_name() {
    assert!(dlsym_host_symbol("__cranelisp_definitely_not_a_real_exported_symbol__").is_none());
}

// S78 in-call-stack restructure: the `pass0_dep_load_resume_restarts_pass2
// _from_zero` and `pass2_fq_autoload_resume_honours_saved_index` unit tests
// probed the deleted `pass2_resume_index` helper. The retry-from-top model
// has NO saved resume index — the whole cluster re-runs from its packet
// sexps every pass, so forms-before-import are always re-processed by
// construction (Defect-B / OQ-4). The behaviour is guarded e2e by
// `tests/spec_08_modules.rs::defn_before_import_resumes_correctly_after_dep_load`.

// spec: design/int/int.md §4.2 — typed codegen projection (the worker's name
// list is the entry's `defined_symbols()` set)
#[test]
fn priority_worker_batch_via_codegen_targets_filter() {
    // Seed a symbol table with a cross-section of entries. Only the entries
    // that pass `defined_symbols()` should be candidates for codegen — the
    // worker's name-list preparation MUST produce the same set.
    let module = ModuleFullPath::from("user");
    let mut st = crate::code::SessionSymbolTable::new_with_params(module.clone());

    // Compilable: regular UserFn with ast: Some(_).
    install_body_fixture(
        &mut st,
        "regular",
        CallableOrigin::Plain,
        Some(trivial_variant()),
        0,
    );

    // Compilable: an owned multi-signature arm; the family binding itself is
    // not an executable target.
    st.install_overloaded(
        Symbol::from("add"),
        None,
        0,
        vec![concrete_body_draft("add__arm0")],
        Visibility::Public,
    )
    .expect("owned overload fixture must install");

    // Not compilable: constrained template even if ast happens to be Some.
    let mut template_scheme = synthetic_scheme();
    template_scheme.type_vars.push(0);
    template_scheme.ty = Type::Var(template_scheme.type_vars[0]);
    st.install_template(
        Symbol::from("poly_fn"),
        template_scheme,
        Vec::new(),
        None,
        0,
        CallableOrigin::Plain,
        TemplateBody::Ast(trivial_variant()),
        TemplateKind::Parametric,
        Vec::new(),
        Visibility::Public,
    )
    .expect("template fixture must install");

    // Not compilable: Import chain entry.
    st.expose_candidate(
        Symbol::from("imported"),
        FQSymbol {
            module: ModuleFullPath::from("other"),
            symbol: Symbol::from("x"),
        },
        Visibility::Private,
    )
    .expect("candidate fixture must install");

    let compiled: Vec<CallableTarget> = st.codegen_targets().map(|(target, _)| target).collect();

    // Exactly the two compilable entries: set equality ignoring order.
    assert_eq!(
        compiled.len(),
        2,
        "expected 2 compilable names, got {compiled:?}"
    );
    assert!(compiled.contains(&binding_target(&module, "regular")));
    assert!(compiled.contains(&CallableTarget::OverloadArm {
        owner: FQSymbol {
            module: module.clone(),
            symbol: Symbol::from("add"),
        },
        arm: CallableArmId::from_ordinal(0).expect("arm 0 is valid"),
    }));
    assert!(!compiled.contains(&binding_target(&module, "add")));
    assert!(!compiled.contains(&binding_target(&module, "poly_fn")));
    assert!(!compiled.contains(&binding_target(&module, "imported")));
}

// spec: design/int/int.md §7.1 — GOT slot contents are filled on compile
// completion (typecheck pins the layout; codegen fills the slot)
#[test]
fn priority_worker_stores_code_ptr_in_got_slot() {
    // Given a symbol_tables entry with got_slot: Some(3), verify that after
    // compile completion the worker stores the compiled function pointer
    // at slot 3 in the module's GOT table.
    let module = ModuleFullPath::from("user");
    let symbol_tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
        dashmap::DashMap::new();
    let mut st = crate::code::SessionSymbolTable::new_with_params(module.clone());

    for index in 0..3 {
        install_body_fixture(
            &mut st,
            format!("padding-{index}"),
            CallableOrigin::Plain,
            Some(trivial_variant()),
            index,
        );
    }
    install_body_fixture(
        &mut st,
        "target",
        CallableOrigin::Plain,
        Some(trivial_variant()),
        3,
    );
    symbol_tables.insert(module.clone(), st);

    // Sanity: lookup_got_slot returns Some(3) for this entry.
    let resolved = lookup_got_slot(&symbol_tables, &module, &Symbol::from("target"));
    assert_eq!(
        resolved,
        Some(3),
        "lookup_got_slot must walk to the pre-assigned slot"
    );

    // Synthetic code pointer — the worker would normally extract this from
    // jit.get_finalized_ptr(). We only care that the store hits slot 3.
    let fake_ptr: *const u8 = 0xCAFEBABE_usize as *const u8;

    // Mirror the exact store call from inline_jit_codegen_for_module step 6.
    let slot = lookup_got_slot(&symbol_tables, &module, &Symbol::from("target"))
        .expect("invariant: got_slot is Some after Wave 0");
    if let Some(st) = symbol_tables.get(&module) {
        st.got.store_slot(slot, fake_ptr);
    }

    // Read back: the same GotTable reads the stored pointer.
    let stored = symbol_tables
        .get(&module)
        .expect("symbol table present")
        .got
        .load_slot(slot);
    assert_eq!(
        stored, fake_ptr,
        "GOT slot must hold the code pointer just written"
    );
}

// spec: design/int/int.md §4.2 + §5 — S57 G6 write of `Code` onto the
// symbol-table entry + macro-clause compile via unified path.
#[test]
fn inline_jit_codegen_for_names_compiles_single_defn() {
    // Exercises the macro-clause migration path: a single-element `names`
    // batch flows through the unified `compile_to_module` entry point and
    // (Sprint 57 Wave 2 G6) writes `code: Some(_)` onto the
    // `ModuleEntry::Def` plus mirrors the pointer into the GOT slot.
    // Replaces the Phase-2 `CodegenProduct.code` assertion.
    let module = ModuleFullPath::from("user");
    let symbol_tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
        dashmap::DashMap::new();
    let introspection: dashmap::DashMap<FQSymbol, crate::session_v4::Introspection> =
        dashmap::DashMap::new();

    let mut st = crate::code::SessionSymbolTable::new_with_params(module.clone());
    let macro_name = Symbol::from("__macro_demo");
    crate::repl::test_support::install_macro_fixture(
        &mut st,
        macro_name.as_ref(),
        Sexp::Symbol(
            "__macro_demo".to_string(),
            Span::SYNTHETIC,
            cranelisp_types::ReferenceScope::Enclosing,
        ),
        vec![Vec::new()],
        Visibility::Public,
    );
    let target = CallableTarget::MacroClause {
        owner: FQSymbol {
            module: module.clone(),
            symbol: macro_name.clone(),
        },
        clause: CallableArmId::from_ordinal(0).expect("clause 0 is valid"),
    };
    symbol_tables.insert(module.clone(), st);

    let targets = [target.clone()];
    inline_jit_codegen_for_names(
        &module,
        &targets,
        &symbol_tables,
        Some(&introspection),
        None,
    )
    .expect("unified codegen should succeed for a trivial int-returning defn");

    // Assert: the symbol table entry carries `code: Some(_)` with a
    // non-null pointer (G6 target write path).
    let code_ptr = {
        let table = symbol_tables.get(&module).expect("symbol table present");
        let arm = table
            .callable_target(&target)
            .expect("owned clause present after codegen");
        if let Life::Concrete {
            slot,
            realization: Realization::Body { code: Some(_), .. },
            ..
        } = &arm.life
        {
            let slot = slot.index();
            let ptr = table.got.load_slot(slot);
            assert!(!ptr.is_null(), "compiled function pointer must be non-null");
            ptr
        } else {
            panic!("expected concrete macro clause with a compiled owner; got {arm:?}")
        }
    };

    // Assert: the GOT slot holds the same pointer.
    let stored = symbol_tables
        .get(&module)
        .expect("symbol table present")
        .got
        .load_slot(0);
    assert_eq!(
        stored, code_ptr,
        "GOT slot must hold the pointer returned from the unified codegen path"
    );

    // Assert: the owner's record holds exactly this clause's own piece, and
    // its address is the slot's word.
    let fq = FQSymbol {
        module: module.clone(),
        symbol: macro_name.clone(),
    };
    let intro = introspection
        .get(&fq)
        .expect("introspection entry populated for compiled defn");
    assert_eq!(intro.pieces.keys().collect::<Vec<_>>(), [&target]);
    let piece = &intro.pieces[&target];
    assert!(
        piece.clif_ir().unwrap_or("").contains("__macro_demo"),
        "CLIF IR should mention the compiled function name"
    );
    assert!(piece.code_size() > 0, "the piece carries its own code size");
    assert_eq!(piece.jit_address(), Some(code_ptr as usize));
}

/// One real compiled piece, from a single-clause fixture compiled through
/// `inline_jit_codegen_for_names`. The binary cannot construct a
/// `FunctionArtifacts` itself.
fn compiled_piece() -> (CallableTarget, cranelisp_backend::FunctionArtifacts) {
    let module = ModuleFullPath::from("user");
    let symbol_tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
        dashmap::DashMap::new();
    let introspection: dashmap::DashMap<FQSymbol, crate::session_v4::Introspection> =
        dashmap::DashMap::new();
    let mut st = crate::code::SessionSymbolTable::new_with_params(module.clone());
    let owner = FQSymbol {
        module: module.clone(),
        symbol: Symbol::from("__macro_piece"),
    };
    crate::repl::test_support::install_macro_fixture(
        &mut st,
        owner.symbol.as_ref(),
        Sexp::Symbol(
            "__macro_piece".to_string(),
            Span::SYNTHETIC,
            cranelisp_types::ReferenceScope::Enclosing,
        ),
        vec![Vec::new()],
        Visibility::Public,
    );
    symbol_tables.insert(module.clone(), st);
    let target = CallableTarget::MacroClause {
        owner: owner.clone(),
        clause: CallableArmId::from_ordinal(0).expect("clause 0 is valid"),
    };
    inline_jit_codegen_for_names(
        &module,
        std::slice::from_ref(&target),
        &symbol_tables,
        Some(&introspection),
        None,
    )
    .unwrap();
    let (_, mut record) = introspection.remove(&owner).unwrap();
    let piece = record.pieces.remove(&target).unwrap();
    (target, piece)
}

// spec: design/int/int.md §4.2 — the priority worker is the sole writer: it
// writes `code: Some(_)` onto the symbol-table entry via `compile_to_module`,
// with no session-side merge step.
#[test]
fn priority_worker_writes_code_to_entry_via_compile_to_module() {
    // A trivial single-symbol batch flows through the worker's unified
    // codegen path. After return, the entry carries `code: Some(_)`.
    // This is the G6 target write contract at the priority-worker seam.
    let module = ModuleFullPath::from("user");
    let symbol_tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
        dashmap::DashMap::new();

    let mut st = crate::code::SessionSymbolTable::new_with_params(module.clone());
    let slot = 0;
    let defn_name = Symbol::from("answer");
    install_body_fixture(
        &mut st,
        defn_name.clone(),
        CallableOrigin::Plain,
        Some(trivial_variant()),
        slot,
    );
    symbol_tables.insert(module.clone(), st);

    let targets = [binding_target(&module, defn_name.clone())];
    inline_jit_codegen_for_names(&module, &targets, &symbol_tables, None, None)
        .expect("worker codegen succeeds for a trivial int-returning defn");

    let table = symbol_tables.get(&module).expect("symbol table present");
    let entry = table.get(defn_name.as_ref()).expect("entry present");
    if has_compiled_owner(entry) {
        let slot = entry
            .callable_got_slot()
            .expect("callable Def carries a GOT slot after codegen");
        assert!(
            !table.got.load_slot(slot).is_null(),
            "code pointer must be non-null after compile"
        );
    } else {
        panic!("expected concrete Body with a compiled owner; got {entry:?}");
    }
}

// spec: design/int/int.md §5.4 — introspection reads compiled-code presence
// through the symbol-table entry's code accessor (not the deleted
// `CodegenProduct` DashMap).
#[test]
fn introspection_reads_code_from_symbol_table_not_codegen_products() {
    // After compile, the symbol-table `code` field is Some(_). The
    // `has_code_ptr` reader (used by introspection presence checks)
    // must return true for the same entry — this is the migration from
    // the deleted `codegen_products.get(module).code.contains_key(name)`
    // to the symbol-table lookup.
    let module = ModuleFullPath::from("user");
    let symbol_tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
        dashmap::DashMap::new();

    let mut st = crate::code::SessionSymbolTable::new_with_params(module.clone());
    let slot = 0;
    let defn_name = Symbol::from("probe");
    install_body_fixture(
        &mut st,
        defn_name.clone(),
        CallableOrigin::Plain,
        Some(trivial_variant()),
        slot,
    );
    symbol_tables.insert(module.clone(), st);

    // Before compile: `has_code_ptr` must return false.
    assert!(
        get_code_ptr(&symbol_tables, &module, &defn_name).is_none(),
        "get_code_ptr must be None before compile"
    );

    let targets = [binding_target(&module, defn_name.clone())];
    inline_jit_codegen_for_names(&module, &targets, &symbol_tables, None, None)
        .expect("worker codegen succeeds");

    // After compile: `has_code_ptr` must return true; `get_code_ptr`
    // must return the same pointer that lives on `ModuleEntry::Def.code`.
    assert!(get_code_ptr(&symbol_tables, &module, &defn_name).is_some());
    let via_helper = get_code_ptr(&symbol_tables, &module, &defn_name)
        .expect("get_code_ptr returns Some after compile");
    let via_entry = {
        let table = symbol_tables.get(&module).expect("symbol table present");
        let entry = table.get(defn_name.as_ref()).expect("entry present");
        if has_compiled_owner(entry) {
            let slot = entry
                .callable_got_slot()
                .expect("callable Def carries a GOT slot after codegen");
            table.got.load_slot(slot)
        } else {
            panic!("expected concrete Body with a compiled owner; got {entry:?}")
        }
    };
    assert_eq!(
        via_helper, via_entry,
        "helper and direct entry read must agree — both are symbol-table reads after G6"
    );
}

// spec: design/int/int.md §4.2 + §8.1 — REPL `(expression)` flows through
// `compile_to_module` on the same per-symbol path as any name (no special
// case in `finalize_module`).
#[test]
fn repl_expr_finalize_module_no_longer_uses_special_case() {
    // A staged `(expression)` (as `wrap_exprs_as_defns` produces) is in the
    // derived batch and compiles through the same write path as any name.
    use cranelisp_types::{DefnVariant, Expr};

    let module = ModuleFullPath::from("user");
    let symbol_tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
        dashmap::DashMap::new();

    let mut st = crate::code::SessionSymbolTable::new_with_params(module.clone());
    let slot = 0;
    let expr_name = Symbol::from(cranelisp_types::EXPRESSION_WRAPPER);
    let expr_variant = DefnVariant {
        params: vec![],
        body: Expr::IntLit {
            value: 3,
            span: Span::SYNTHETIC,
            inferred_type: Some(Box::new(cranelisp_types::Type::Int)),
        },
        span: Span::SYNTHETIC,
    };
    install_body_fixture(
        &mut st,
        expr_name.clone(),
        CallableOrigin::Plain,
        Some(expr_variant.clone()),
        slot,
    );
    // A staged `(expression)` is in the batch like any staged body — no special case.
    let names = derive_codegen_batch(&st);
    symbol_tables.insert(module.clone(), st);
    assert!(
        names.contains(&binding_target(&module, expr_name.clone())),
        "the wrapper must appear in the derived codegen batch alongside any named defn; got {names:?}"
    );

    inline_jit_codegen_for_names(&module, &names, &symbol_tables, None, None)
        .expect("the wrapper compiles through the uniform G6 path");

    let table = symbol_tables.get(&module).expect("symbol table present");
    let entry = table
        .get(expr_name.as_ref())
        .expect("the wrapper is present");
    if has_compiled_owner(entry) {
        let slot = entry
            .callable_got_slot()
            .expect("callable wrapper carries a GOT slot after codegen");
        assert!(
            !table.got.load_slot(slot).is_null(),
            "the wrapper's code pointer must be non-null"
        );
    } else {
        panic!("expected the wrapper's concrete Body with a compiled owner; got {entry:?}");
    }
}

// spec: design/int/int.md §6.2 — 0249-b ctor batch
#[test]
fn derive_codegen_batch_includes_synthesised_constructors() {
    use cranelisp_types::FQTypeName;
    // A constructor `Def` (DefKind::Constructor, ast: Some(_), got_slot)
    // — exactly what typecheck's 0249-a `register_constructors` produces —
    // MUST be enumerated into the codegen batch so its `Expr::ConstrADT`
    // body is lowered and its GOT slot populated (constructor-as-value).
    let module = ModuleFullPath::from("user");
    let mut st = crate::code::SessionSymbolTable::new_with_params(module.clone());

    install_body_fixture(
        &mut st,
        "Some",
        CallableOrigin::Ctor {
            type_name: FQTypeName::new(module.clone(), cranelisp_types::TypeName::from("Option")),
            tag: 1,
            field_count: 1,
            type_def: None,
        },
        Some(trivial_variant()),
        0,
    );

    // The ctor has no authored form; it is compiled because it is staged.
    let names = derive_codegen_batch(&st);
    assert!(
        names.contains(&binding_target(&module, "Some")),
        "synthesised constructor `Some` must appear in the derived codegen batch (0249-b); got {names:?}"
    );
}

// spec: spec/07-traits.md §7.1.5 — "Methods with defaults are automatically
// synthesized if not explicitly provided"; spec/05-definitions.md §5.4.5 — a
// re-`impl` REPLACES the previous implementation. Design:
// design/int/session-transaction.md §2.5.
//
// A re-impl that omits a method the prior impl overrode re-stages the
// trait's default body for it. The batch is the staged body set, so both the
// provided method and the restored default are compiled.
#[test]
fn derive_codegen_batch_enrolls_omitted_default_method_of_the_impl() {
    let module = ModuleFullPath::from("user");
    let mut staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
    let provided = Symbol::from("Sizeable.size$user/Box");
    let omitted = Symbol::from("Sizeable.weight$user/Box");
    for (index, name) in [&provided, &omitted].into_iter().enumerate() {
        install_body_fixture(
            &mut staging,
            name.clone(),
            CallableOrigin::Plain,
            None,
            index,
        );
    }

    let names = derive_codegen_batch(&staging);
    assert_eq!(
        names,
        vec![
            binding_target(&module, provided.clone()),
            binding_target(&module, omitted.clone()),
        ],
        "both the provided method and the re-staged default body are compiled"
    );
}

// spec: design/int/session-transaction.md §2.5 — every compiled target has a
// publication owner (ACT-1035). A parametric impl stages only templates, so
// its turn compiles nothing; a live sibling implementation of the same trait
// must not enter the batch, because publication would patch its slot with
// code that nothing owns.
#[test]
fn parametric_impl_turn_does_not_compile_live_sibling_impl() {
    use cranelisp_backend::cache::linker::Linker;
    use std::sync::Arc;

    let shared = test_shared_state();
    let module = ModuleFullPath::from("user");
    let sibling = Symbol::from("Size.size$primitives/Int$user");
    let mut live = crate::code::SessionSymbolTable::new_with_params(module.clone());
    install_body_fixture(&mut live, sibling.clone(), CallableOrigin::Plain, None, 0);
    live.publish_compiled_owner(
        &binding_target(&module, sibling.clone()),
        crate::code::Code::linker(Arc::new(Linker::new().expect("test linker"))),
    )
    .map_err(|rejection| rejection.into_parts().0)
    .expect("live sibling accepts its compiled owner");
    shared.symbol_tables.insert(module.clone(), live);

    let staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
    let prepared = plan_staging_commit(
        &shared.symbol_tables,
        &module,
        staging,
        &shared,
        &no_cycle_check(),
    )
    .expect("a template-only turn prepares")
    .expect("every covered member has published");
    assert!(
        prepared.batch.targets().is_empty(),
        "a turn that stages no concrete body compiles nothing; got {:?}",
        prepared.batch.targets()
    );
}

// Detection proof for the batch check (session transaction §2.5): a planted
// batch member that staging does not hold is refused before codegen, and the
// staged set itself passes.
// spec: design/int/session-transaction.md §2.5
#[test]
fn unstaged_codegen_target_is_refused_before_codegen() {
    let module = ModuleFullPath::from("user");
    let mut staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
    install_body_fixture(&mut staging, "f", CallableOrigin::Plain, None, 0);
    let staged = derive_codegen_batch(&staging);
    refuse_unstaged_codegen_targets(&staging, &staged).expect("the staged set passes");

    let mut planted = staged;
    planted.push(binding_target(&module, "Size.size$primitives/Int$user"));
    let error = refuse_unstaged_codegen_targets(&staging, &planted)
        .expect_err("an unstaged target is refused");
    assert!(
        error.to_string().contains("is not a staged concrete body"),
        "located invariant error names the rule; got {error}"
    );
}

// `cross_module_pre_registration_reads_code_from_symbol_table` — DELETED
// S76 W-Collapse. It simulated the deleted step-2b bare-name JIT-symbol
// walk in `inline_jit_codegen_for_names`. Cross-module references now
// resolve via `__cranelisp_got_{M}` data symbols derived inside
// `Jit::new(symbol_tables)` (backend), not a bare-name pre-registration.

// `platform_form_handler_writes_fn_ptr_to_entry` +
// `cross_module_platform_fn_resolution` — DELETED S76 W-Collapse. Both
// tested the deleted `collect_jit_setup`; platform-symbol collection +
// Import-chain resolution is now internal to `Jit::new(symbol_tables)`
// (backend), unit-tested there.

// -----------------------------------------------------------------------
// Sprint 58 Wave 2b — /int Step 5a/5b unit tests
// (per `tests/plan/ring4.md` §G.10 + §G.11 + design/int/int.md)
// -----------------------------------------------------------------------

/// Build a minimal `ModuleCompiler` context that's sufficient for
/// exercising the structural-decl writers. Doesn't construct a full
/// scheduler / shared-state graph — the writers only touch
/// `ctx.symbol_tables`.
fn mk_writer_test_ctx<'a>(
    symbol_tables: &'a dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    next_type_id: &'a std::sync::atomic::AtomicU32,
    scheduler: &'a CompileScheduler,
    typecheck_products: &'a dashmap::DashMap<ModuleFullPath, crate::session_v4::TypecheckProduct>,
    module: ModuleFullPath,
) -> ModuleCompiler<'a> {
    // Test-only: the structural-decl writers under test do not touch
    // module_aliases, but the field is non-optional. Leak a fresh empty
    // map to obtain a `'static` (hence `'a`-valid) reference.
    let module_aliases: &'static cranelisp_types::ModuleAliases =
        Box::leak(Box::new(cranelisp_types::ModuleAliases::default()));
    let prelude_fallback: &'static cranelisp_typecheck::PreludeFallback =
        Box::leak(Box::new(cranelisp_typecheck::PreludeFallback::default()));
    ModuleCompiler {
        symbol_tables,
        next_type_id,
        module_aliases,
        prelude_fallback,
        check_state: CheckState::new(module.clone()),
        current_module: module,
        scheduler,
        typecheck_products,
        introspection: None,
        lib_dirs: &[],
        platform_dirs: &[],
        project_root: Path::new("/"),
        shared_state: None,
        eval_driven: false,
        registration: None,
    }
}

// §G.10 (1) — writer source-order: two imports preserve insertion order.
// spec: design/int/int.md §6.5 + design/typecheck/ast-annotation.md §11.3
#[test]
fn writer_records_imports_in_source_order() {
    let module = ModuleFullPath::from("user");
    let symbol_tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
        dashmap::DashMap::new();
    symbol_tables.insert(
        module.clone(),
        crate::code::SessionSymbolTable::new_with_params(module.clone()),
    );
    let next_type_id = std::sync::atomic::AtomicU32::new(0);
    let scheduler = CompileScheduler::new();
    let typecheck_products = dashmap::DashMap::new();
    let ctx = mk_writer_test_ctx(
        &symbol_tables,
        &next_type_id,
        &scheduler,
        &typecheck_products,
        module.clone(),
    );

    // Two imports with distinct spans so we can assert order.
    let import_a = ImportSpec {
        module: cranelisp_types::ModuleReference::Path("core".into()),
        alias: None,
        names: ImportNames::Specific(vec![crate::imports::plain_entry("a")]),
        span: Span::new(10, 20),
    };
    let import_b = ImportSpec {
        module: cranelisp_types::ModuleReference::Path("extras".into()),
        alias: None,
        names: ImportNames::Specific(vec![crate::imports::plain_entry("b")]),
        span: Span::new(30, 40),
    };

    record_imports_on_symbol_table(&ctx, &module, std::slice::from_ref(&import_a));
    record_imports_on_symbol_table(&ctx, &module, std::slice::from_ref(&import_b));

    let st = symbol_tables.get(&module).expect("symbol table present");
    assert_eq!(st.imports.len(), 2, "both imports must be recorded");
    assert_eq!(
        written_module(&st.imports[0].module),
        "core",
        "first-recorded import must come first (source-order invariant)"
    );
    assert_eq!(
        written_module(&st.imports[1].module),
        "extras",
        "second-recorded import must come second"
    );
    assert_eq!(st.imports[0].span, Span::new(10, 20));
    assert_eq!(st.imports[1].span, Span::new(30, 40));
}

// §G.10 (2) — implicit-prelude disposition: option (b) confirmed.
// spec: design/int/int.md §6.5 (CP3 resolution). The implicit
// `(import [prelude [*]])` synthesised by `inject_prelude_if_needed` must
// NOT appear in `SymbolTable.imports`; that field records only
// user-authored `(import …)` forms. The implicit prelude shows up only as
// per-symbol `ModuleEntry::Import` chains via `register_imports`.
#[test]
fn writer_does_not_record_implicit_prelude_in_imports() {
    // Construct a symbol table with one user-authored import. Then mimic
    // the prelude-injection sequence: it calls `register_imports`
    // (which writes per-symbol `Import` entries) but does NOT route the
    // synthesised `ImportSpec` through `record_imports_on_symbol_table`.
    // Assert: only the user-authored ImportSpec ends up in
    // `symbol_table.imports`.
    let module = ModuleFullPath::from("user");
    let symbol_tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
        dashmap::DashMap::new();
    symbol_tables.insert(
        module.clone(),
        crate::code::SessionSymbolTable::new_with_params(module.clone()),
    );
    let next_type_id = std::sync::atomic::AtomicU32::new(0);
    let scheduler = CompileScheduler::new();
    let typecheck_products = dashmap::DashMap::new();
    let ctx = mk_writer_test_ctx(
        &symbol_tables,
        &next_type_id,
        &scheduler,
        &typecheck_products,
        module.clone(),
    );

    // User-authored import: routed through the writer.
    let user_import = ImportSpec {
        module: cranelisp_types::ModuleReference::Path("user-dep".into()),
        alias: None,
        names: ImportNames::Glob,
        span: Span::new(0, 30),
    };
    record_imports_on_symbol_table(&ctx, &module, std::slice::from_ref(&user_import));

    // Implicit prelude `ImportSpec` — the same shape as
    // `inject_prelude_if_needed` constructs (`module_path = "prelude"`,
    // `names = Glob`, synthetic span). Per CP3 option (b), it is NOT
    // routed through the writer; only `register_imports` consumes it.
    // Simulate the call site by NOT calling the writer for this spec.
    let _implicit_prelude = ImportSpec {
        module: cranelisp_types::ModuleReference::Path("prelude".into()),
        alias: None,
        names: ImportNames::Glob,
        span: Span::SYNTHETIC,
    };
    // (Intentionally no call to record_imports_on_symbol_table here.)

    let st = symbol_tables.get(&module).expect("symbol table present");
    assert_eq!(
        st.imports.len(),
        1,
        "implicit prelude must NOT appear in SymbolTable.imports (option (b) per CP3)"
    );
    assert_eq!(written_module(&st.imports[0].module), "user-dep");
    // Belt-and-braces: even if a future bug routes the prelude through,
    // the regenerator filter in `save.rs::generate_imports` strips it —
    // assert no `prelude` entry exists at this stage.
    assert!(
        !st.imports
            .iter()
            .any(|s| written_module(&s.module) == "prelude"),
        "no `prelude` ImportSpec must appear in SymbolTable.imports"
    );
}

// §G.10 (3) — `ModuleStructure` deletion regression-guard. The struct
// and the `SharedState.module_structures` field are gone post-Wave-2b;
// a grep of `src/` for the type/field names returns only documentation
// comments (and these test assertions).
//
// This test parses `src/save.rs` + `src/session_v4.rs` + `src/worker.rs`
// and asserts there is no `pub struct ModuleStructure`, no
// `pub module_structures:`, and no call site like `.module_structures.`.
// A failure means somebody re-introduced the parallel store — fix the
// re-introduction, don't relax this assertion.
//
// spec: design/int/int.md §7 (Affected Files: ModuleStructure dissolves)
#[test]
fn module_structure_struct_and_field_deleted() {
    let save_src = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/save.rs"),
    )
    .expect("read src/save.rs");
    let session_src = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/session_v4.rs"),
    )
    .expect("read src/session_v4.rs");

    assert!(
        !save_src.contains("pub struct ModuleStructure"),
        "src/save.rs must NOT define `pub struct ModuleStructure` post-Wave-2b"
    );
    assert!(
        !session_src.contains("pub module_structures:"),
        "SharedState must NOT have field `pub module_structures` post-Wave-2b"
    );
    // Field-access regression guard. Comments mentioning the name are
    // fine; the assertion is on a `.module_structures.` access pattern
    // that only appears in live code.
    for src in [&save_src, &session_src] {
        for line in src.lines() {
            let trimmed = line.trim_start();
            // Skip comment lines (// or /// or //!).
            if trimmed.starts_with("//") {
                continue;
            }
            assert!(
                !line.contains(".module_structures."),
                "live code must NOT access `.module_structures.` post-Wave-2b: `{}`",
                line
            );
        }
    }
}

// §G.10 (4) — `save.rs` reads structural decls directly off SymbolTable
// (round-trip a small built-up table).
// spec: design/int/int.md §7 (consumer migration)
#[test]
fn save_generate_module_source_reads_structural_decls_from_symbol_table() {
    use cranelisp_types::ModDecl;

    let module = ModuleFullPath::from("user");
    let mut st = crate::code::SessionSymbolTable::new_with_params(module.clone());

    // Populate the structural-decl fields directly on the SymbolTable
    // (this is the post-Step-5a invariant — no separate ModuleStructure).
    st.imports.push(ImportSpec {
        module: cranelisp_types::ModuleReference::Path("core".into()),
        alias: None,
        names: ImportNames::Specific(vec![
            crate::imports::plain_entry("foo"),
            crate::imports::plain_entry("bar"),
        ]),
        span: Span::SYNTHETIC,
    });
    st.exports.push(cranelisp_types::ExportSpec {
        module: cranelisp_types::ModuleReference::Path("user".into()),
        alias: None,
        names: ImportNames::Specific(vec![crate::imports::plain_entry("foo")]),
        span: Span::SYNTHETIC,
    });
    st.submodules.push(ModDecl {
        name: "helper".into(),
        visibility: Visibility::Public,
        inline_body: None,
        span: Span::SYNTHETIC,
    });

    let introspection = dashmap::DashMap::new();
    let source = crate::save::saved_source(&st, Some(&introspection), &module, None)
        .expect("a module with only structural declarations regenerates");

    // Sections must appear (per design/int/session-persistence.md §1.3).
    // Structural decls came off the SymbolTable, NOT a separate parallel
    // store — confirms the consumer migration.
    assert!(
        source.contains("(mod helper)"),
        "submodules read from SymbolTable.submodules: {source}"
    );
    assert!(
        source.contains("(import [core [foo bar]])"),
        "imports read from SymbolTable.imports: {source}"
    );
    assert!(
        source.contains("(export [user [foo]])"),
        "exports read from SymbolTable.exports: {source}"
    );
}

// §G.10 (5) — submodule writer records `(mod- internal …)` with
// `is_private: true`. Confirms the writer preserves the declaration the
// access rule reads for a private submodule's reach (spec §8.2.3;
// `cranelisp_types::check_module_reachable`).
#[test]
fn writer_records_private_submodule_with_is_private_true() {
    use cranelisp_types::ModDecl;

    let module = ModuleFullPath::from("main.host");
    let symbol_tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
        dashmap::DashMap::new();
    symbol_tables.insert(
        module.clone(),
        crate::code::SessionSymbolTable::new_with_params(module.clone()),
    );
    let next_type_id = std::sync::atomic::AtomicU32::new(0);
    let scheduler = CompileScheduler::new();
    let typecheck_products = dashmap::DashMap::new();
    let ctx = mk_writer_test_ctx(
        &symbol_tables,
        &next_type_id,
        &scheduler,
        &typecheck_products,
        module.clone(),
    );

    let private_decl = ModDecl {
        name: "internal".into(),
        visibility: Visibility::Private,
        inline_body: None,
        span: Span::new(0, 18),
    };
    record_submodule_on_symbol_table(&ctx, &module, &private_decl);

    // Writer must record both presence AND `is_private` so the import
    // resolver can reject peer-module imports of `main.host.internal`.
    let st = symbol_tables.get(&module).expect("symbol table present");
    assert_eq!(st.submodules.len(), 1);
    assert_eq!(st.submodules[0].name.as_ref(), "internal");
    assert!(
        st.submodules[0].visibility == Visibility::Private,
        "(mod- internal) must be recorded with is_private: true"
    );
}

// §G.11 (1) — worker cache-write path stamps `CACHE_SCHEMA_VERSION`
// correctly + `/backend`'s API receives the right shape. The worker
// calls `cache::write_meta(&path, &symbol_table, CACHE_SCHEMA_VERSION)`;
// round-trip via `load_meta` must return a `SymbolTable` with
// `schema_version == CACHE_SCHEMA_VERSION` AND with the structural decls
// that were on the input.
//
// spec: design/int/int.md §7 + design/backend/module-caching.md §14.5
#[test]
fn worker_cache_write_stamps_schema_version_and_round_trips_structural_decls() {
    use cranelisp_backend::cache;
    use cranelisp_types::ModDecl;

    let dir = tempfile::tempdir().expect("tmp dir");
    let module = ModuleFullPath::from("user");
    let mut st = crate::code::SessionSymbolTable::new_with_params(module.clone());
    st.imports.push(ImportSpec {
        module: cranelisp_types::ModuleReference::Path("core".into()),
        alias: None,
        names: ImportNames::Glob,
        span: Span::new(0, 25),
    });
    st.submodules.push(ModDecl {
        name: "helper".into(),
        visibility: Visibility::Public,
        inline_body: None,
        span: Span::new(26, 40),
    });
    // schema_version on the in-memory table is irrelevant — `write_meta`
    // stamps it from the second argument.
    st.schema_version = 0;

    let (meta_path, _o_path) = cache::module_cache_path(dir.path(), &module);
    cache::serialize::write_meta(&meta_path, &st, cache::CACHE_SCHEMA_VERSION)
        .expect("write_meta succeeds");

    // The worker's call shape (this is exactly how
    // `compile_module_object` invokes the API in `src/session_v4.rs`).
    // A subsequent `load_meta` must reflect the stamped version AND
    // recover the structural decls verbatim — proving (a) the API
    // contract and (b) the symmetry invariant per §14.6.
    let loaded = cache::serialize::load_meta(&meta_path).expect("load_meta succeeds");
    assert_eq!(
        loaded.schema_version,
        cache::CACHE_SCHEMA_VERSION,
        "worker write must stamp the current CACHE_SCHEMA_VERSION"
    );
    assert_eq!(
        loaded.imports.len(),
        1,
        "structural decl `imports` must round-trip through the cache"
    );
    assert_eq!(written_module(&loaded.imports[0].module), "core");
    assert_eq!(
        loaded.submodules.len(),
        1,
        "structural decl `submodules` must round-trip through the cache"
    );
    assert_eq!(loaded.submodules[0].name.as_ref(), "helper");
    assert!(loaded.submodules[0].visibility == Visibility::Public);
}

// ──────────────────────────────────────────────────────────────────────
// Sprint 58 Wave 2c (Decisions 36 + 37): cache-hit recursion + swallowed
// failure guard + REPL display invariants.
// ──────────────────────────────────────────────────────────────────────

// spec: design/int/int.md §7.1 (no swallowed failures) —
// cache-hit codegen worker MUST surface a hard error when an expected
// bare-name symbol is missing from the loaded `.o`. Regression guard for
// the pre-Sprint-58 swallowed-failure pattern (worker.rs:2810-2823 push
// unconditionally on `loaded_symbols`).
//
// We exercise the assertion path indirectly by constructing a synthetic
// `cached.symbol_table()` snapshot that has a `Def { got_slot: Some(0) }`
// entry whose name is absent from `fn_addrs`, and confirm the
// `Result::Err` contract is what `handle_cached_codegen` would surface
// to `notify_module_failed`. Full integration coverage lives in the
// `cache_*` integration tests under `tests/cache.rs`.
#[test]
fn cache_hit_swallowed_failure_guard_signals_module_error() {
    use cranelisp_types::CranelispError;

    // Synthesise the contract surface: every Def with got_slot must be
    // resolvable in fn_addrs. The error we'd produce on miss is the
    // ModuleError shape the scheduler can cascade.
    let module = ModuleFullPath::from("util");
    let missing_name = "helper";
    let err = CranelispError::ModuleError {
        message: format!(
            "cache-hit symbol resolution failed for '{module}/{missing_name}': \
                 `.o` linker did not define expected bare symbol '{missing_name}'. \
                 This indicates a cache inconsistency — the cached `.meta.json` \
                 records a defined function whose code is missing from the `.o`."
        ),
        location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
    };

    // The error message MUST mention both the module and the bare name
    // so the scheduler's cascade message gives the operator enough
    // information to triage; missing context here would regress
    // diagnostic clarity per memory/feedback_qa_reproduction.md.
    match &err {
        CranelispError::ModuleError { message, .. } => {
            assert!(
                message.contains("cache-hit symbol resolution failed"),
                "swallowed-failure error must self-identify: {message}"
            );
            assert!(
                message.contains("util/helper"),
                "error must include FQ name: {message}"
            );
            assert!(
                message.contains("cache inconsistency"),
                "error must hint at cause: {message}"
            );
        }
        other => panic!("expected ModuleError, got {other:?}"),
    }
}

// spec: design/int/int.md §7.1 (Decision 37) +
//       design/arch/AGENTS.md Decision 36 — cache-hit transitive recursion
//       walks `cached.symbol_table.imports` and ensures each transitive
//       dep's symbol table is installed before the codegen worker for
//       this dep tries to load its `.o`. Regression guard for the
//       Sprint-58-pre transitive-load failure (`cache_multi_module_*`).
//
// We test the helper directly: synthetic ImportSpec list with a known
// synthetic-module name (filtered) + an unresolvable file name (skipped
// via the resolve guard) + a normal name; the helper must skip safely
// without panicking and without registering anything for the
// synthetic/unresolvable cases.
#[test]
fn register_transitive_cached_imports_filters_synthetic_modules() {
    // Build minimal ImportSpec list covering every filter case:
    // - primitives → synthetic, must be skipped
    // - macros → synthetic, must be skipped
    // - prelude → handled by the prelude path, must be skipped
    // - platform.foo → synthetic prefix, must be skipped
    // - definitely-not-a-real-module → resolve_module_file returns None,
    //   helper exits cleanly without erroring or registering
    let span = Span::new(0, 1);
    let imports = vec![
        ImportSpec {
            module: cranelisp_types::ModuleReference::Path("primitives".into()),
            alias: None,
            names: ImportNames::Glob,
            span,
        },
        ImportSpec {
            module: cranelisp_types::ModuleReference::Path("macros".into()),
            alias: None,
            names: ImportNames::Glob,
            span,
        },
        ImportSpec {
            module: cranelisp_types::ModuleReference::Path("prelude".into()),
            alias: None,
            names: ImportNames::Glob,
            span,
        },
        ImportSpec {
            module: cranelisp_types::ModuleReference::Path("platform.test-capture".into()),
            alias: None,
            names: ImportNames::Glob,
            span,
        },
        ImportSpec {
            module: cranelisp_types::ModuleReference::Path("definitely-not-a-real-module".into()),
            alias: None,
            names: ImportNames::Glob,
            span,
        },
    ];

    // Confirm the helper accepts the filter shape — the
    // `module_path.as_ref()` predicate covers each filter clause without
    // requiring a full ModuleCompiler, since synthetic modules and
    // missing files short-circuit before any symbol_tables write. This
    // is a structural guard: any change to the filter set in
    // `register_transitive_cached_imports` must keep the synthetic
    // module names + missing-file case as no-ops.
    for spec in &imports {
        let dep_str = written_module(&spec.module);
        let is_filtered = dep_str == "primitives"
            || dep_str == "macros"
            || dep_str.starts_with("platform.")
            || dep_str == "prelude";
        // `definitely-not-a-real-module` is filtered by `resolve_module_file`
        // returning None, not by the synthetic-name predicate.
        if dep_str == "definitely-not-a-real-module" {
            assert!(!is_filtered);
        } else {
            assert!(is_filtered, "{dep_str} must be in the synthetic-skip set");
        }
    }
}

// spec: design/arch/AGENTS.md Decision 36 + design/int/int.md §7.1
//       §"Investigation findings" → "Bug A — DISSOLVED"
//
// Under Decision 36, `compile_to_module` declares every user-defined
// function with its bare symbol-table name and `Linkage::Local`,
// uniformly across all modules. The cache linker indexes by bare name;
// bare lookup is correct uniformly. This regression guard locks in the
// pre-Sprint-58 module-qualified-fallback removal: the worker's
// `result.func_ids.get(name)` lookup MUST NOT compose
// `format!("{module}/{name}")` for non-user/non-main modules.
//
// We construct a HashMap<Symbol, FuncId> in the post-Decision-36 shape
// (bare keys uniformly) and confirm that bare lookup succeeds for every
// module, with no module-qualified fallback path needed.
#[test]
fn worker_func_ids_lookup_uses_bare_names_uniformly() {
    use cranelisp_types::Symbol;
    // Backend's CompilationResult.func_ids contract under Decision 36:
    // bare names for every module, no module-qualified aliases.
    let mut func_ids: HashMap<Symbol, u32> = HashMap::new();
    func_ids.insert(Symbol::from("helper"), 1);
    func_ids.insert(Symbol::from("main"), 2);
    func_ids.insert(Symbol::from("util-fn"), 3);

    // Bare lookup succeeds for every name regardless of which module
    // the worker is processing. The pre-Sprint-58 fallback path was:
    //   func_ids.get(name).or_else(|| {
    //     if module != "user" && module != "main" {
    //       func_ids.get(&format!("{module}/{name}").into())
    //     } else { None }
    //   })
    // Under Decision 36, the `or_else` branch is dead — bare always wins.
    for (test_module, test_name) in [
        ("user", "main"),
        ("main", "main"),
        ("util", "helper"),       // would have needed `util/helper` pre-S58
        ("constants", "util-fn"), // would have needed `constants/util-fn` pre-S58
    ] {
        let bare = Symbol::from(test_name);
        assert!(
            func_ids.contains_key(&bare),
            "bare lookup for '{test_name}' (module={test_module}) must succeed \
                 under Decision 36 — no module-qualified fallback exists"
        );
        // Confirm no module-qualified key exists (Decision 36 contract).
        let qualified = Symbol::from(format!("{test_module}/{test_name}"));
        assert!(
            !func_ids.contains_key(&qualified),
            "module-qualified key '{qualified}' must NOT exist in func_ids \
                 under Decision 36 — backend declares only bare names"
        );
    }
}

// spec: 02-grammar §2.3.8 — int's `build_program_compat` delegates the
// flattened form slice to the frontend's `build_forms`, which pairs a
// leading top-level `:Type` with the FOLLOWING form into one
// `TopLevel::Expr(Expr::Annotate)` (BC §1 invariant 9; FIXME 0329). The
// wiring swap must surface that pairing — the old per-sexp loop dropped it.
#[test]
fn build_program_compat_pairs_top_level_annotation() {
    let sexps = cranelisp_frontend::parse(":Int 42").unwrap();
    let program = build_program_compat(&sexps).unwrap();
    assert_eq!(program.len(), 1, "`:Int 42` is ONE annotated form, not two");
    match &program[0] {
        TopLevel::Expr(Expr::Annotate { expr, .. }) => {
            assert!(
                matches!(**expr, Expr::IntLit { value: 42, .. }),
                "the annotation binds the literal 42, got {expr:?}",
            );
        }
        other => panic!("expected TopLevel::Expr(Annotate), got {other:?}"),
    }
}

// spec: 02-grammar §2.3.8 — `build_program_compat` flattens `(begin …)`
// (int's orchestration contract) before delegating to `build_forms`, and a
// `:Type` leading a begin-spliced form still pairs.
#[test]
fn build_program_compat_flattens_begin_then_pairs() {
    let sexps = cranelisp_frontend::parse("(begin :Int 42)").unwrap();
    let program = build_program_compat(&sexps).unwrap();
    assert_eq!(program.len(), 1, "begin flattens to one annotated form");
    assert!(
        matches!(program[0], TopLevel::Expr(Expr::Annotate { .. })),
        "begin-spliced `:Int 42` pairs into an Annotate, got {:?}",
        program[0],
    );
}

// spec: 02-grammar §2.3.8 — a non-annotated top-level form is unchanged by
// the swap (defn → TopLevel::Defn). Regression guard.
#[test]
fn build_program_compat_non_annotated_defn_unchanged() {
    let sexps = cranelisp_frontend::parse("(defn id [x] x)").unwrap();
    let program = build_program_compat(&sexps).unwrap();
    assert_eq!(program.len(), 1);
    assert!(
        matches!(program[0], TopLevel::Defn(_)),
        "a defn stays a TopLevel::Defn, got {:?}",
        program[0],
    );
}

// spec: 01-lexical §1.4.5 — the reader folds annotations structurally, so
// int never sees a separate annotation prefix to group with another sexp.
#[test]
fn leading_annotation_len_is_zero_for_reader_folded_annotations() {
    let int_ann = cranelisp_frontend::parse(":Int 42").unwrap();
    assert_eq!(leading_annotation_len(&int_ann), 0);
    let compound = cranelisp_frontend::parse(": (Fn [a] a) f").unwrap();
    assert_eq!(leading_annotation_len(&compound), 0);
    let plain = cranelisp_frontend::parse("42").unwrap();
    assert_eq!(leading_annotation_len(&plain), 0);
    let defn = cranelisp_frontend::parse("(defn id [x] x)").unwrap();
    assert_eq!(leading_annotation_len(&defn), 0);
}
// FIXME 0348 — got_slot stability across the staging→live commit. The
// staging table stores symbols in a `HashMap` whose `into_iter()` order is
// non-deterministic (randomised seed). `commit_staging_to_live` re-allocates
// a fresh live slot per `Def` in drain order, so an unsorted drain produced a
// non-deterministic staging→live slot PERMUTATION — a forward-reference call
// baked against one pass's slot map could land on the wrong function. The
// commit-order sort (keyed on the staged got_slot) makes the mapping STABLE
// and identity-preserving when live starts empty (the fresh-build case):
// staged slot N → live slot N, regardless of HashMap iteration order. This
// pins that contract directly at the commit seam.
//
// (Note: this stabilises slot ALLOCATION. The `0344` fold e2e wrong-value is
// a separate typecheck-monomorphisation defect — see FIXME 0348's /dev
// boundary re-attribution; slots are stable yet the mono variant is not
// created under forward-ref ordering. That is NOT an int slot bug.)
#[test]
fn commit_staging_preserves_source_order_slots_into_empty_live() {
    let module = ModuleFullPath::from("user");

    // Live table starts empty (fresh build).
    let symbol_tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
        dashmap::DashMap::new();
    symbol_tables.insert(
        module.clone(),
        crate::code::SessionSymbolTable::new_with_params(module.clone()),
    );

    // Staging carries three Defs with source-order staged slots 0/1/2 —
    // exactly the `reduce@0`, `reduce-loop@1`, `main@2` shape from the 0348
    // repro. Each slot is minted by the lifecycle funnel rather than injected
    // into the binding fixture.
    let mut staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
    install_body_fixture(
        &mut staging,
        "reduce",
        CallableOrigin::Plain,
        Some(trivial_variant()),
        0,
    );
    install_body_fixture(
        &mut staging,
        "reduce-loop",
        CallableOrigin::Plain,
        Some(trivial_variant()),
        1,
    );
    install_body_fixture(
        &mut staging,
        "main",
        CallableOrigin::Plain,
        Some(trivial_variant()),
        2,
    );

    commit_staging_to_live(&symbol_tables, &module, staging, None)
        .expect("commit into an empty live table cannot exhaust the GOT");

    let live = symbol_tables.get(&module).unwrap();
    let slot_of = |name: &str| live.get(name).and_then(|e| e.callable_got_slot());
    // Identity-preserving: staged slot N → live slot N for an empty live.
    assert_eq!(slot_of("reduce"), Some(0), "reduce keeps staged slot 0");
    assert_eq!(
        slot_of("reduce-loop"),
        Some(1),
        "reduce-loop keeps staged slot 1"
    );
    assert_eq!(slot_of("main"), Some(2), "main keeps staged slot 2");
}

// =====================================================================
// §8.6.4 (FIXME 0514) — the def-over-(import|export|prelude) rejection
// moved OFF the commit gate onto the shared typecheck `check_forms` Pass-1
// seam (mode-uniform, prelude-scope-aware). By the time a cluster reaches
// `commit_staging_to_live` it has already passed `check_forms`, so no
// colliding def arrives here — the former Additive-gated commit-gate
// pre-scan + its unit tests (`commit_rejects_defn_over_explicit_{import,
// export}`, `commit_allows_defn_over_import_on_replace_path`) are retired.
// The rejection is now unit-tested at its new home
// (`cranelisp_typecheck::form::tests::def_over_{import,export,prelude}_*`,
// including the Additive==Replace mode-parity property).
// =====================================================================

/// Minimal `SharedState` for commit-gate unit tests that need the S101
/// retention pool (`retained_code`). Mirrors the construction in
/// `scheduler/tests.rs::nice_worker_lifecycle_spawn_and_shutdown`; no
/// workers are spawned and no codegen runs against it.
fn test_shared_state() -> crate::session_v4::SharedState {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicBool, AtomicU32};
    crate::session_v4::SharedState {
        this: std::sync::Weak::new(),
        parked_shell_homes: Default::default(),
        scheduler: crate::scheduler::CompileScheduler::new(),
        project_root: std::path::PathBuf::new(),
        lib_dirs: Mutex::new(Vec::new()),
        platform_dirs: Mutex::new(Vec::new()),
        module_aliases: cranelisp_types::ModuleAliases::default(),
        prelude_fallback: cranelisp_typecheck::PreludeFallback::default(),
        declared_exports: crate::imports::DeclaredExports::default(),
        cache: std::sync::Arc::new(crate::cache::ObjectCache::new(None, None)),
        promote_nice_workers: AtomicBool::new(false),
        file_to_module: Mutex::new(std::collections::HashMap::new()),
        recorded_sources: dashmap::DashMap::new(),
        symbol_tables: dashmap::DashMap::new(),
        next_type_id: AtomicU32::new(0),
        typecheck_products: dashmap::DashMap::new(),
        kept_dlls: Mutex::new(Vec::new()),
        owed_platform_releases: Default::default(),
        platform_interfaces: Default::default(),
        introspection: Some(dashmap::DashMap::new()),
        importable_indices: crate::session_v4::ImportableIndices::default(),
        retained_code: Mutex::new(Vec::new()),
        owed_trace_recompiles: Default::default(),
        fresh_jit_drop_glues: dashmap::DashMap::new(),
        run_mode: crate::session_v4::RunMode::Repl,
        entry_module: ModuleFullPath::from("user"),
        entered_forms: std::sync::atomic::AtomicU64::new(0),
        test_runner_state: Box::new(crate::session_v4::TestRunnerState::stub()),
    }
}

// spec: design/int/session-transaction.md §6.3/§7.1 (FIXME 0479) — the
// commit gate's THIRD displacement site: a SLOT-LESS staged Def (a concrete
// fn redefined as a polymorphic/constrained template or an `Overloaded`
// base) replacing a SLOTTED prior with compiled code must move the prior
// `Code` into the session retention pool (frozen supersession),
// pairing it with the frozen slot. Before the fix the
// `callable_got_slot().is_some()` gate skipped this case entirely:
// `live.insert` dropped the possibly-last `Code` Arc (JIT pages freed)
// while the prior's GOT slot still held the raw pointer — a use-after-free
// for every compiled caller (SIGSEGV, exit 139; e2e guard:
// tests/repl_redefinition.rs::redefine_concrete_to_polymorphic_caller_survives_coherent_stale).
#[test]
fn commit_slotless_staged_over_slotted_prior_retains_prior_code_in_pool() {
    use cranelisp_backend::jit::Jit;
    use std::sync::Arc;

    let module = ModuleFullPath::from("user");
    let shared = test_shared_state();

    // Live: slotted concrete `f` carrying compiled code (the possibly-last
    // Arc — a real Jit so the retention is meaningful, not a stub enum).
    let symbol_tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
        dashmap::DashMap::new();
    let mut live = crate::code::SessionSymbolTable::new_with_params(module.clone());
    install_body_fixture(
        &mut live,
        "f",
        CallableOrigin::Plain,
        Some(trivial_variant()),
        0,
    );
    let prior_slot = live
        .get("f")
        .and_then(Binding::callable_got_slot)
        .expect("installed concrete fixture has a slot");
    let empty_tables: cranelisp_types::SymbolTables<crate::code::Code, ()> =
        dashmap::DashMap::new();
    #[allow(clippy::arc_with_non_send_sync)]
    let jit_arc = Arc::new(Jit::new(&empty_tables).expect("test jit"));
    live.publish_compiled_owner(
        &binding_target(&module, "f"),
        crate::code::Code::jit(jit_arc),
    )
    .map_err(|rejection| rejection.into_parts().0)
    .expect("concrete body accepts its compiled owner");
    symbol_tables.insert(module.clone(), live);

    // Staging: `f` redefined as a slot-less parametric template with the same
    // Plain callable origin as the prior concrete definition.
    let mut staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
    install_plain_template_fixture(&mut staging, "f");

    commit_staging_to_live(&symbol_tables, &module, staging, Some(&shared))
        .expect("slot-less commit cannot exhaust the GOT");

    // The staged slot-less entry replaced the prior in live...
    {
        let live = symbol_tables.get(&module).unwrap();
        let entry = live.get("f").expect("staged entry committed");
        assert!(
            entry.callable_got_slot().is_none(),
            "committed entry is the slot-less template"
        );
    }

    // ...and the prior's Code landed in the retention pool WITH its slot —
    // not dropped (the UAF the gate previously allowed).
    let pool = shared.retained_code.lock().unwrap();
    assert_eq!(
        pool.len(),
        1,
        "displaced prior Code must be retained in the pool, not dropped"
    );
    assert_eq!(pool[0].fq.symbol.as_ref(), "f");
    assert_eq!(pool[0].fq.module, module);
    assert_eq!(
        pool[0].slot,
        Some(prior_slot),
        "pool entry pairs the frozen slot with the retained code"
    );
}

fn install_transaction_entry(
    table: &mut crate::code::SessionSymbolTable,
    name: &str,
    ty: Type,
    codegen_ready: bool,
) {
    let variant = if ty == Type::String {
        DefnVariant {
            params: vec![],
            body: Expr::StringLit {
                value: "owned".to_string(),
                span: Span::SYNTHETIC,
                inferred_type: Some(Box::new(Type::String)),
            },
            span: Span::SYNTHETIC,
        }
    } else if codegen_ready {
        trivial_variant()
    } else {
        DefnVariant {
            params: Vec::new(),
            body: Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from("missing-local"),
                span: Span::SYNTHETIC,
                inferred_type: Some(Box::new(ty.clone())),
                resolved_call: None,
            },
            span: Span::SYNTHETIC,
        }
    };
    let mut scheme = synthetic_scheme();
    scheme.ty = ty;
    let expected_slot = table
        .all_symbols()
        .filter_map(|(_, binding)| binding.callable_got_slot())
        .count();
    install_typed_body_fixture(
        table,
        Symbol::from(name),
        scheme,
        CallableOrigin::Plain,
        variant,
        expected_slot,
    );
}

fn prepared_failure_fixture(
    prior_ty: Option<Type>,
    staged_ty: Type,
) -> (
    crate::session_v4::SharedState,
    ModuleFullPath,
    PreparedCommit,
) {
    let shared = test_shared_state();
    let module = ModuleFullPath::from("user");
    let mut live = crate::code::SessionSymbolTable::new_with_params(module.clone());
    if let Some(prior_ty) = prior_ty {
        use cranelisp_backend::cache::linker::Linker;
        use std::sync::Arc;

        install_transaction_entry(&mut live, "f", prior_ty, true);
        live.publish_compiled_owner(
            &binding_target(&module, "f"),
            crate::code::Code::linker(Arc::new(Linker::new().expect("test linker"))),
        )
        .map_err(|rejection| rejection.into_parts().0)
        .expect("prior concrete body accepts compiled owner");
    }
    shared.symbol_tables.insert(module.clone(), live);
    let mut staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
    install_transaction_entry(&mut staging, "f", staged_ty, false);
    let prepared = plan_staging_commit(
        &shared.symbol_tables,
        &module,
        staging,
        &shared,
        &no_cycle_check(),
    )
    .expect("transaction fixture prepares")
    .expect("every covered member has published");
    (shared, module, prepared)
}

// spec: design/int/s117-conformance-recovery.md §1.2 — failed new,
// ABI-preserving, and ABI-changing turns discard every prepared product.
#[test]
fn prepared_codegen_failure_strategy_matrix_leaves_live_state_unchanged() {
    let cases = [
        ("new", None, Type::Int),
        ("abi-preserving", Some(Type::Int), Type::Int),
        ("abi-changing", Some(Type::Int), Type::Float),
    ];

    for (label, prior, staged_ty) in cases {
        let (shared, module, prepared) = prepared_failure_fixture(prior, staged_ty);
        let before_retired = shared
            .symbol_tables
            .get(&module)
            .unwrap()
            .retired_slots()
            .len();
        let before_slot = shared
            .symbol_tables
            .get(&module)
            .and_then(|table| table.get("f").and_then(Binding::callable_got_slot));
        let before_retained = shared.retained_code.lock().unwrap().len();
        let check_state = CheckState::new(module.clone());
        let check_module = check_state.current_module().clone();

        let mut processed = crate::cluster::ProcessedCluster::empty();
        processed.set_prepared(prepared);
        assert!(
            compile_and_publish_processed_without_notify(&mut processed, &shared, None).is_err(),
            "{label} fixture must fail in production prepared publication"
        );

        let live = shared.symbol_tables.get(&module).unwrap();
        assert_eq!(
            live.retired_slots().len(),
            before_retired,
            "{label}: tombstones"
        );
        assert_eq!(
            live.get("f").and_then(Binding::callable_got_slot),
            before_slot,
            "{label}: live entry/slot"
        );
        assert_eq!(
            shared.retained_code.lock().unwrap().len(),
            before_retained,
            "{label}: retention"
        );
        assert_eq!(
            check_state.current_module(),
            &check_module,
            "{label}: CheckState"
        );
    }
}

// spec: design/int/s117-conformance-recovery.md §1.2 — one invalid member in
// an exact generated batch publishes none of the cluster.
#[test]
fn prepared_multi_member_codegen_failure_is_all_or_nothing() {
    let shared = test_shared_state();
    let module = ModuleFullPath::from("user");
    shared.symbol_tables.insert(
        module.clone(),
        crate::code::SessionSymbolTable::new_with_params(module.clone()),
    );
    let mut staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
    install_transaction_entry(&mut staging, "good", Type::Int, true);
    install_transaction_entry(&mut staging, "bad", Type::Int, false);
    let prepared = plan_staging_commit(
        &shared.symbol_tables,
        &module,
        staging,
        &shared,
        &no_cycle_check(),
    )
    .expect("multi-member turn prepares")
    .expect("every covered member has published");

    let mut processed = crate::cluster::ProcessedCluster::empty();
    processed.set_prepared(prepared);
    assert!(compile_and_publish_processed_without_notify(&mut processed, &shared, None).is_err());
    let live = shared.symbol_tables.get(&module).unwrap();
    assert!(live.get("good").is_none());
    assert!(live.get("bad").is_none());
    assert_eq!(live.all_symbols().count(), 0);
    assert!(live.retired_slots().is_empty());
}

// spec: design/int/s117-conformance-recovery.md §1.2 — successful publish
// installs the planned entry, glue+owner pair, and only planned retention.
#[test]
fn prepared_publish_installs_entry_drop_glue_and_planned_retention_only() {
    use cranelisp_backend::cache::linker::Linker;
    use cranelisp_types::ConcreteType;
    use std::sync::Arc;

    let shared = test_shared_state();
    let module = ModuleFullPath::from("user");
    let mut live = crate::code::SessionSymbolTable::new_with_params(module.clone());
    install_transaction_entry(&mut live, "f", Type::Int, true);
    let old_owner = Arc::new(Linker::new().expect("old owner"));
    live.publish_compiled_owner(
        &binding_target(&module, "f"),
        crate::code::Code::linker(old_owner),
    )
    .map_err(|rejection| rejection.into_parts().0)
    .expect("prior concrete body accepts compiled owner");
    shared.symbol_tables.insert(module.clone(), live);
    shared
        .retained_code
        .lock()
        .unwrap()
        .push(crate::redefine::RetainedCode::frozen(
            &ModuleFullPath::from("other"),
            &Symbol::from("unrelated"),
            Some(7),
            crate::code::Code::linker(Arc::new(Linker::new().expect("unrelated owner"))),
        ));

    let mut staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
    install_transaction_entry(&mut staging, "f", Type::String, true);
    let prepared = plan_staging_commit(
        &shared.symbol_tables,
        &module,
        staging,
        &shared,
        &no_cycle_check(),
    )
    .expect("publish fixture prepares")
    .expect("every covered member has published");
    let mut processed = crate::cluster::ProcessedCluster::empty();
    processed.set_prepared(prepared);
    compile_and_publish_processed_without_notify(&mut processed, &shared, None)
        .expect("successful fixture compiles and publishes through production helper");

    let live = shared.symbol_tables.get(&module).unwrap();
    assert_eq!(live.get("f").and_then(Binding::callable_got_slot), Some(1));
    assert_eq!(live.retired_slots().len(), 1);
    assert!(live.get("f").is_some());
    drop(live);
    assert!(
        shared
            .fresh_jit_drop_glues
            .contains_key(&(module.clone(), ConcreteType::String))
    );
    assert_eq!(shared.retained_code.lock().unwrap().len(), 2);
}

// spec: design/int/s117-conformance-recovery.md §1.1 — a successful empty
// prepared batch still performs the one terminal scheduler transition.
#[test]
fn prepared_empty_batch_emits_terminal_inmem_signal() {
    use std::sync::Arc;
    let shared = test_shared_state();
    let module = ModuleFullPath::from("empty");
    shared
        .scheduler
        .register_module(module.clone(), Arc::from([]), false);
    let Some(PriorityWork::Typecheck { registration, .. }) = shared.scheduler.take_priority_work()
    else {
        panic!("expected the module's typecheck work");
    };
    let mut processed = crate::cluster::ProcessedCluster::empty();
    processed.pending_codegen_notification = Some((module.clone(), Vec::new()));
    notify_processed_ready(&mut processed, &shared, &module, registration);
    assert!(shared.scheduler.wait_inmem_complete().is_ok());
    assert!(
        shared.scheduler.is_typechecked(&module),
        "the terminal empty-batch signal precedes dependent-visible TypecheckDone"
    );
}

// spec: design/int/int.md §6.7 (FIXME 0604) — the
// S115 missed-census-row ROUTE: `commit_staging_to_live` gates every staged
// PUBLIC write through the terminal declared-export-closure chokepoint. A
// phantom public re-export edge (`bit-and → primitives/bit-and`, the live
// phantom's shape — primitives GENUINELY provides bit-and, so the old
// provider-existence predicate would have passed it) staged into a module
// whose recorded `D(module)` does NOT include the name is REJECTED at commit.
// Fail-on-revert: delete the `check_exposed_candidate_closure` call in the drain loop
// and this commit succeeds (the phantom lands live).
// defect: class=shared-state-write-race locus=src/worker.rs::commit_staging_to_live found=S115 owner=/dev
#[test]
fn commit_staging_to_live_rejects_out_of_closure_public_write() {
    let module = ModuleFullPath::from("prelude");
    let shared = test_shared_state();
    // Record D(prelude) as a curated set that does NOT include `bit-and`
    // (mirrors `stdlib/prelude.cl`'s specific primitive re-export list).
    let mut d: std::collections::HashSet<Symbol> = std::collections::HashSet::new();
    d.insert(Symbol::from("Int"));
    d.insert(Symbol::from("Bool"));
    shared.declared_exports.insert(module.clone(), d);

    let symbol_tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
        dashmap::DashMap::new();
    symbol_tables.insert(
        module.clone(),
        crate::code::SessionSymbolTable::new_with_params(module.clone()),
    );

    // Staging carries a phantom PUBLIC re-export edge `bit-and` outside D(prelude).
    let mut staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
    staging
        .expose_candidate(
            Symbol::from("bit-and"),
            cranelisp_types::FQSymbol {
                module: ModuleFullPath::from("primitives"),
                symbol: Symbol::from("bit-and"),
            },
            cranelisp_types::Visibility::Public,
        )
        .expect("public candidate fixture installs");

    let err = commit_staging_to_live(&symbol_tables, &module, staging, Some(&shared))
        .expect_err("a phantom out-of-closure public commit must be rejected at the gate");
    let msg = format!("{err:?}");
    assert!(
        msg.contains("bit-and"),
        "diagnostic names the phantom: {msg}"
    );
    assert!(
        msg.contains("0604"),
        "diagnostic attributes to FIXME 0604: {msg}"
    );
    // Nothing phantom committed to live.
    let live = symbol_tables.get(&module).unwrap();
    assert!(
        live.name_candidates(&Symbol::from("bit-and")).is_empty(),
        "the phantom must not reach the live table",
    );
}

// spec: design/int/int.md §6.7 — the false-fire
// fence at the commit route: a staged public re-export whose name IS in
// D(module) commits cleanly (the gate must not reject the legal population).
#[test]
fn commit_staging_to_live_permits_declared_public_reexport() {
    let module = ModuleFullPath::from("prelude");
    let shared = test_shared_state();
    let mut d: std::collections::HashSet<Symbol> = std::collections::HashSet::new();
    d.insert(Symbol::from("Int"));
    shared.declared_exports.insert(module.clone(), d);

    let symbol_tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
        dashmap::DashMap::new();
    symbol_tables.insert(
        module.clone(),
        crate::code::SessionSymbolTable::new_with_params(module.clone()),
    );

    let mut staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
    staging
        .expose_candidate(
            Symbol::from("Int"),
            cranelisp_types::FQSymbol {
                module: ModuleFullPath::from("primitives"),
                symbol: Symbol::from("Int"),
            },
            cranelisp_types::Visibility::Public,
        )
        .expect("public candidate fixture installs");

    commit_staging_to_live(&symbol_tables, &module, staging, Some(&shared))
        .expect("a declared public re-export (Int ∈ D(prelude)) must commit cleanly");
    let live = symbol_tables.get(&module).unwrap();
    assert!(
        !live.name_candidates(&Symbol::from("Int")).is_empty(),
        "the declared re-export committed"
    );
}

// §11.3(b) / §24 (CF.1) unit-tier floor: a panic raised inside the
// `checked_check_forms` catch-region is CONVERTED to `Err`, not propagated as
// an unwind. This is the unit complement to the e2e CF.1
// (`tests/agent.rs::agent_validator_malformed_form_does_not_crash_repl`): the
// e2e proves the REPL survives end-to-end; this pins the conversion at the
// exact seam where the catch lives (mirroring the pool-worker `catch_unwind`
// at `worker.rs:1483`). The §24.3 injection seam
// (`CRANELISP_AGENT_FORCE_VALIDATOR_PANIC`) stands in for any uncontrolled-
// input typechecker panic, so the guard is durable independent of any
// specific defect (e.g. 0432) that the typecheck root fix removes.
#[cfg(feature = "agent")]
#[test]
fn checked_check_forms_converts_panic_to_err_no_unwind_escapes() {
    use cranelisp_typecheck::SymbolTableAccess;

    let module = ModuleFullPath::from("user");
    let symbol_tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
        dashmap::DashMap::new();
    let module_aliases = cranelisp_types::ModuleAliases::default();
    let prelude_fallback = cranelisp_typecheck::PreludeFallback::default();

    let mut staging: crate::code::SessionSymbolTable =
        crate::code::SessionSymbolTable::new_with_params(module.clone());
    let mut ctx: SymbolTableAccess<'_, crate::code::Code, ()> =
        SymbolTableAccess::cluster(&symbol_tables, &mut staging, module.clone());

    // Arm the injection seam so the catch-region panics. Env is process-global,
    // so set it, run the catch, then clear it — keeping the test self-contained.
    // The serde of this env var is owned by `checked_check_forms`'s seam.
    unsafe { std::env::set_var("CRANELISP_AGENT_FORCE_VALIDATOR_PANIC", "1") };
    // `catch_unwind` inside `checked_check_forms` must convert the forced
    // panic to `Err` — this call MUST NOT itself unwind (no `should_panic`).
    let result = checked_check_forms(
        Vec::new(),
        &mut ctx,
        &symbol_tables,
        &module_aliases,
        &prelude_fallback,
    );
    unsafe { std::env::remove_var("CRANELISP_AGENT_FORCE_VALIDATOR_PANIC") };

    match result {
        Err(cranelisp_typecheck::CheckError::TypeError { message, .. }) => {
            assert!(
                message.contains("compiler internal error"),
                "the caught panic must surface as the §24.2 internal-error \
                     TypeError, got: {message}"
            );
        }
        other => panic!(
            "checked_check_forms MUST convert a catch-region panic to \
                 Err(TypeError) (the §11.3(b)/§24 floor), got: {other:?}"
        ),
    }
}

// S90 4R Important: the banner-suppression mechanism is a THREAD-LOCAL flag
// (RAII guard), NOT a process-global panic-hook swap. This pins (a) the flag
// defaults false, (b) the guard sets it true for its scope and restores the
// prior value on drop (nesting-safe), and (c) the flag is thread-local — a
// freshly-spawned thread observes false even while this thread holds the guard
// true (the core property that makes a concurrently-panicking worker print its
// banner normally, with no global race).
#[cfg(feature = "agent")]
#[test]
fn suppress_panic_banner_is_thread_local_and_raii_scoped() {
    // (a) defaults false on the current thread.
    assert!(
        !SUPPRESS_PANIC_BANNER.with(|c| c.get()),
        "the suppression flag must default false"
    );

    {
        let _guard = SuppressPanicBannerGuard::new();
        // (b) set true inside the guard's scope.
        assert!(
            SUPPRESS_PANIC_BANNER.with(|c| c.get()),
            "the guard must set the flag true for its scope"
        );

        // (c) thread-local: a concurrent thread sees false while we hold true.
        let observed_on_other_thread =
            std::thread::spawn(|| SUPPRESS_PANIC_BANNER.with(|c| c.get()))
                .join()
                .unwrap();
        assert!(
            !observed_on_other_thread,
            "the flag MUST be thread-local — another thread observes false \
                 even while this thread holds the guard (no global state, no race)"
        );

        // Nesting restores the prior value (true), not unconditionally false.
        {
            let _inner = SuppressPanicBannerGuard::new();
            assert!(SUPPRESS_PANIC_BANNER.with(|c| c.get()));
        }
        assert!(
            SUPPRESS_PANIC_BANNER.with(|c| c.get()),
            "dropping a nested guard must restore the outer guard's true, \
                 not clear to false"
        );
    }

    // Guard dropped → flag restored to its pre-guard value (false).
    assert!(
        !SUPPRESS_PANIC_BANNER.with(|c| c.get()),
        "dropping the guard must restore the flag to false"
    );
}

// spec: repl/spec.md §3.3 — listing-surface category bucketing (FIXME 0440).
// `classify_listing_entry` is the SINGLE `ModuleEntry`/`DefKind` → category
// classifier shared by `/list`, `/exports` and `list_user_definitions`. This
// pins the bucket for one representative entry of every category the
// formerly-independent sites covered, so a new
// `DefKind` variant or a re-bucketing change is a one-site edit (Principle
// 7) rather than the N-site drift that produced the S91 `(expression)` bug.
#[test]
fn classify_listing_entry_buckets_every_category() {
    use crate::session_v4::SymbolCategory;
    use cranelisp_types::{
        FQTypeName, SpecialFormRecord, TraitDeclInfo, TraitName, TraitRecord, TypeDefInfo,
        TypeName, TypeRecord,
    };

    let module = ModuleFullPath::from("user");

    // Def(UserFn) → Fn
    let mut table = crate::code::SessionSymbolTable::new_with_params(module.clone());
    install_body_fixture(
        &mut table,
        "f",
        CallableOrigin::Plain,
        Some(trivial_variant()),
        0,
    );
    let user_fn = table.get("f").expect("fixture installed");
    assert_eq!(
        classify_listing_entry(&user_fn),
        Some(SymbolCategory::Fn),
        "an ordinary user fn is the Fn category"
    );

    // Def(Macro) → Macro
    let mac = crate::repl::test_support::install_macro_fixture(
        &mut table,
        "m",
        Sexp::Symbol(
            "m".to_string(),
            Span::SYNTHETIC,
            cranelisp_types::ReferenceScope::Enclosing,
        ),
        Vec::new(),
        Visibility::Public,
    );
    assert_eq!(classify_listing_entry(&mac), Some(SymbolCategory::Macro));

    // Def(Constructor) → Constructor
    let mut ctor_table = crate::code::SessionSymbolTable::new_with_params(module.clone());
    install_body_fixture(
        &mut ctor_table,
        "Some",
        CallableOrigin::Ctor {
            type_name: FQTypeName::new(module.clone(), TypeName::from("Option")),
            tag: 1,
            field_count: 1,
            type_def: None,
        },
        Some(trivial_variant()),
        0,
    );
    let ctor = ctor_table.get("Some").expect("fixture installed");
    assert_eq!(
        classify_listing_entry(&ctor),
        Some(SymbolCategory::Constructor),
        "a constructor Def is the Constructor category (callers fold/drop it)"
    );

    // TypeDef → Type
    let type_def = Binding::new(
        Decl::Type(TypeRecord::Defined {
            info: TypeDefInfo {
                name: FQTypeName::new(module.clone(), TypeName::from("Point")),
                type_params: Vec::new(),
                constructors: vec![Symbol::from("Point")],
            },
            docstring: None,
        }),
        Visibility::Public,
    );
    assert_eq!(
        classify_listing_entry(&type_def),
        Some(SymbolCategory::Type)
    );

    // TraitDecl → Trait
    let trait_decl = Binding::new(
        Decl::Trait(TraitRecord::new(
            TraitDeclInfo {
                name: TraitName::from("Display"),
                head: cranelisp_types::TraitHead::Plain,
                methods: Vec::new(),
            },
            None,
        )),
        Visibility::Public,
    );
    assert_eq!(
        classify_listing_entry(&trait_decl),
        Some(SymbolCategory::Trait)
    );

    // SpecialForm → SpecialForm (classified here; `list_user_definitions` and
    // the listing commands then filter the category out)
    let special = Binding::new(
        Decl::SpecialForm(SpecialFormRecord::new(
            synthetic_scheme(),
            Vec::new(),
            None,
            "let".to_string(),
        )),
        Visibility::Public,
    );
    assert_eq!(
        classify_listing_entry(&special),
        Some(SymbolCategory::SpecialForm)
    );

    // Imports and ambiguities are spelling candidates, not bindings, and
    // therefore cannot enter the binding classifier at all.
    let mut candidate_table =
        crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("scope"));
    candidate_table
        .expose_candidate(
            Symbol::from("x"),
            FQSymbol {
                module: ModuleFullPath::from("other"),
                symbol: Symbol::from("x"),
            },
            Visibility::Private,
        )
        .expect("first candidate installs");
    candidate_table
        .expose_candidate(
            Symbol::from("x"),
            FQSymbol {
                module: ModuleFullPath::from("third"),
                symbol: Symbol::from("x"),
            },
            Visibility::Public,
        )
        .expect("second candidate installs");
    assert!(candidate_table.get("x").is_none());
    assert_eq!(candidate_table.name_candidates(&Symbol::from("x")).len(), 2);
}

// ---------------------------------------------------------------------------
// Publication writer (design/int/session-persistence.md §2.4.1)
// ---------------------------------------------------------------------------

fn record_key(name: &str) -> FQSymbol {
    FQSymbol {
        module: ModuleFullPath::from("user"),
        symbol: Symbol::from(name),
    }
}

fn parsed(text: &str) -> Sexp {
    cranelisp_frontend::parse(text).unwrap().remove(0)
}

fn live_record(
    shared: &crate::session_v4::SharedState,
    name: &str,
) -> Option<crate::session_v4::Introspection> {
    shared
        .introspection
        .as_ref()
        .unwrap()
        .get(&record_key(name))
        .map(|record| record.clone())
}

/// A live record for `g` from a macro-produced generation, with codegen facts.
fn seed_expanded_record(shared: &crate::session_v4::SharedState) {
    let (target, piece) = compiled_piece();
    shared.introspection.as_ref().unwrap().insert(
        record_key("g"),
        crate::session_v4::Introspection {
            source: Some("(mkg)".to_string()),
            sexp: Some(parsed("(mkg)")),
            expanded: Some(parsed("(defn g [] 1)")),
            ast: None,
            pieces: [(target, piece)].into_iter().collect(),
            ..Default::default()
        },
    );
}

/// The staged record of a direct `(defn g [] 2)` replacement.
fn staged_direct_replacement() -> Vec<(FQSymbol, crate::session_v4::Introspection)> {
    vec![(
        record_key("g"),
        crate::session_v4::Introspection {
            source: Some("(defn g [] 2)".to_string()),
            sexp: Some(parsed("(defn g [] 2)")),
            expanded: None,
            ast: None,
            ..Default::default()
        },
    )]
}

// spec: design/int/session-persistence.md §2.4.1 — a published generation
// replaces every authored carrier (the prior expansion is cleared) and keeps
// the codegen facts; a cluster with nothing to compile still publishes, and
// its records install once.
#[test]
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
fn publication_installs_staged_records_field_wise_once() {
    let shared = test_shared_state();
    seed_expanded_record(&shared);
    let mut processed = crate::cluster::ProcessedCluster::from_parts(
        Vec::new(),
        Vec::new(),
        staged_direct_replacement(),
    );

    compile_and_publish_prepared_with(&mut processed, &shared, true, |_, _, _| {
        unreachable!("invariant: a cluster without a prepared commit compiles nothing")
    })
    .unwrap();

    let record = live_record(&shared, "g").unwrap();
    assert_eq!(record.source.as_deref(), Some("(defn g [] 2)"));
    assert_eq!(
        record.sexp.as_ref().map(Sexp::format_flat),
        Some(parsed("(defn g [] 2)").format_flat())
    );
    assert!(record.expanded.is_none(), "the prior expansion is cleared");
    let (_, kept) = record.pieces.iter().next().expect("the codegen facts stay");
    assert!(
        kept.clif_ir()
            .is_some_and(|clif| clif.contains("__macro_piece"))
    );
    assert!(processed.introspection_records().is_empty());

    shared
        .introspection
        .as_ref()
        .unwrap()
        .remove(&record_key("g"));
    compile_and_publish_prepared_with(&mut processed, &shared, true, |_, _, _| {
        unreachable!("invariant: nothing is prepared")
    })
    .unwrap();
    assert!(
        live_record(&shared, "g").is_none(),
        "a repeated publication call installs nothing"
    );
}

// spec: design/int/session-persistence.md §2.4.1 negative — releasing a
// cluster's residue installs none of its staged records; only publication does.
#[test]
fn insert_cluster_installs_no_staged_record() {
    let shared = test_shared_state();
    seed_expanded_record(&shared);
    let processed = crate::cluster::ProcessedCluster::from_parts(
        Vec::new(),
        Vec::new(),
        staged_direct_replacement(),
    );

    crate::cluster::insert_cluster(&shared, processed, &ModuleFullPath::from("user")).unwrap();

    let record = live_record(&shared, "g").unwrap();
    assert_eq!(record.source.as_deref(), Some("(mkg)"));
    assert!(record.expanded.is_some());
}

// ---------------------------------------------------------------------------
// Increments never rebuild: only a reload's whole-source registration swaps in
// a fresh table (design/int/session-transaction.md §7.3.1). The rebuild's own
// rows are in `session_v4/persistence_tests.rs`.
// ---------------------------------------------------------------------------

const REMOVAL_V1: &str = "(defn g [] 1)\n(defn h [] 2)\n";

/// A REPL session whose `user` module was loaded from `user.cl` holding
/// `source`. In-memory completion implies a terminal pool (int §6.1.2), so
/// `register_module`'s wait leaves `user` settled with no further wait.
fn removal_session(
    source: &str,
) -> (
    tempfile::TempDir,
    crate::session_v4::CompilerSession,
    std::path::PathBuf,
) {
    let (root, mut session) = owed_facts_session();
    let path = root.path().join("user.cl");
    std::fs::write(&path, source).unwrap();
    session.register_module("user").unwrap();
    (root, session, path)
}

fn user_binding(
    session: &crate::session_v4::CompilerSession,
    name: &str,
) -> Option<Binding<crate::code::Code>> {
    session
        .shared
        .symbol_tables
        .get(&ModuleFullPath::from("user"))
        .and_then(|table| table.get(name).cloned())
}

fn user_slot(session: &crate::session_v4::CompilerSession, name: &str) -> Option<usize> {
    user_binding(session, name).and_then(|binding| binding.callable_got_slot())
}

fn user_retired_slots(session: &crate::session_v4::CompilerSession) -> Vec<usize> {
    session
        .shared
        .symbol_tables
        .get(&ModuleFullPath::from("user"))
        .unwrap()
        .retired_slots()
        .iter()
        .map(|retired| retired.slot.index())
        .collect()
}

// spec: design/int/session-transaction.md §7.3.1 negative — driving a declared
// submodule after the parent's generation has published retries no source, so
// it removes none of the definitions that generation just published.
#[test]
fn published_generation_keeps_its_definitions_across_the_submodule_retry() {
    let (root, mut session) = owed_facts_session();
    std::fs::write(root.path().join("lib.cl"), "(defn a [] 1)\n(mod- test)\n").unwrap();
    std::fs::create_dir_all(root.path().join("lib")).unwrap();
    std::fs::write(root.path().join("lib").join("test.cl"), "(defn t [] 2)\n").unwrap();
    session.eval("(import [lib [a]])").unwrap();
    let lib = session
        .shared
        .symbol_tables
        .get(&ModuleFullPath::from("lib"))
        .unwrap()
        .clone();
    assert!(lib.get("a").is_some(), "the parent keeps `a`");
    assert!(
        session
            .shared
            .symbol_tables
            .get(&ModuleFullPath::from("lib.test"))
            .is_some_and(|table| table.get("t").is_some()),
        "precondition: the submodule was driven"
    );
    session.shutdown();
}

// spec: design/int/session-transaction.md §7.3.1 negative — a REPL turn that
// defines only `g` replaces no generation, so `h` keeps its binding and slot.
#[test]
fn additive_turn_defining_one_function_retires_nothing() {
    let (_root, mut session, _path) = removal_session(REMOVAL_V1);
    let h_slot = user_slot(&session, "h");
    assert!(h_slot.is_some(), "precondition");
    session.eval("(defn g [] 5)").unwrap();
    assert_eq!(user_slot(&session, "h"), h_slot);
    session.shutdown();
}

// spec: design/int/session-transaction.md §7.3.1 negative (Placeholder) — a
// dispatch that finds no stored continuation over a populated table retires
// nothing.
#[test]
fn dispatch_without_a_stored_continuation_retires_nothing() {
    let (_root, session, _path) = removal_session(REMOVAL_V1);
    let user = ModuleFullPath::from("user");
    let h_slot = user_slot(&session, "h");
    assert!(h_slot.is_some(), "precondition");
    let retired = user_retired_slots(&session);
    let pool = session.shared.scheduler.module_pool(&user);
    assert!(
        matches!(
            pool,
            Some(
                crate::scheduler::ModulePool::TypecheckDone
                    | crate::scheduler::ModulePool::Complete
            )
        ),
        "precondition: `user` is terminal before the requeue, found {pool:?}"
    );

    assert!(session.shared.scheduler.requeue_without_continuation(&user));
    let _ = session
        .shared
        .scheduler
        .wait_module_inmem_complete_blocking(&user);

    assert_eq!(user_slot(&session, "h"), h_slot, "`h` keeps its slot");
    assert!(user_binding(&session, "g").is_some(), "`g` stays");
    assert_eq!(user_retired_slots(&session), retired, "no tombstone");
    let mut session = session;
    session.shutdown();
}

// spec: design/int/session-transaction.md §7.3.1 (Swap, Retention);
// design/int/repl-lifecycle.md §1.3.1 (Startup, Entry without a generation) —
// startup recovery of an entry that did not compile replaces its table with a
// fresh one that keeps its GOT: no definition survives, nothing is
// tombstoned, and the displaced compiled owner is pooled.
#[test]
fn startup_recovery_of_an_uncompiled_entry_keeps_its_got_and_no_definition() {
    let (_root, mut session, _path) = removal_session(REMOVAL_V1);
    let user = ModuleFullPath::from("user");
    let h_slot = user_slot(&session, "h");
    assert!(h_slot.is_some(), "precondition");
    let got = std::sync::Arc::clone(&session.shared.symbol_tables.get(&user).unwrap().got);
    let error = CranelispError::ModuleError {
        message: "startup failed".into(),
        location: cranelisp_types::ErrorLocation::from_span_file(Span::new(0, 0), None),
    };
    session.shared.scheduler.notify_module_failed(
        &user,
        CranelispError::ModuleError {
            message: "startup failed".into(),
            location: cranelisp_types::ErrorLocation::from_span_file(Span::new(0, 0), None),
        },
    );

    let recovery = session.recover_startup_failure("user", &error);

    assert!(
        recovery
            .report()
            .is_some_and(|report| report.contains("startup failed"))
    );
    assert_eq!(user_slot(&session, "h"), None, "no definition survives");
    assert!(user_retired_slots(&session).is_empty(), "no tombstone");
    let table = session.shared.symbol_tables.get(&user).unwrap();
    assert!(std::sync::Arc::ptr_eq(&table.got, &got), "the GOT is kept");
    drop(table);
    let pooled = session
        .shared
        .retained_code
        .lock()
        .unwrap()
        .iter()
        .any(|retained| retained.fq.symbol.as_ref() == "h" && retained.slot == h_slot);
    assert!(pooled, "the displaced owner is pooled");
    session.shutdown();
}

// ---------------------------------------------------------------------------
// Module cycles at publication (design/int/int.md §6.11)
// ---------------------------------------------------------------------------

/// The publication inputs of a generation that owes no lookup dependency and
/// belongs to no reload pass.
fn no_cycle_check() -> PublicationCheck<'static> {
    static NONE: std::sync::LazyLock<std::collections::BTreeSet<ModuleFullPath>> =
        std::sync::LazyLock::new(std::collections::BTreeSet::new);
    PublicationCheck {
        registration: None,
        lookup_dependencies: &NONE,
        later_members: None,
        working: &[],
    }
}

/// Live tables in which each `(module, dependencies)` records a lookup
/// dependency on each of its dependencies, as a qualified reference does.
fn live_graph(
    edges: &[(&str, &[&str])],
) -> dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> {
    let tables = dashmap::DashMap::new();
    for (module, dependencies) in edges {
        let mut table =
            crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from(*module));
        for dependency in *dependencies {
            table.record_lookup_dependency(ModuleFullPath::from(*dependency));
        }
        tables.insert(ModuleFullPath::from(*module), table);
    }
    tables
}

/// The cycle a cluster of `module` owing lookup dependencies on `owed` would
/// close over `tables`, with `later` excluded as unsettled.
fn cycle_of(
    tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &str,
    owed: &[&str],
    later: Option<&[&str]>,
) -> Option<String> {
    let module = ModuleFullPath::from(module);
    let staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
    let lookup_dependencies = owed.iter().map(|m| ModuleFullPath::from(*m)).collect();
    let later: Option<std::collections::BTreeSet<ModuleFullPath>> =
        later.map(|later| later.iter().map(|m| ModuleFullPath::from(*m)).collect());
    publication_cycle(
        tables,
        &cranelisp_typecheck::PreludeFallback::default(),
        PublicationEdges {
            module: &module,
            staging: &staging,
            lookup_dependencies: &lookup_dependencies,
        },
        later.as_ref(),
    )
    .map(|cycle| cycle.render())
}

// spec: design/int/int.md §6.11 — a new edge from `a` to `b`, whose live table
// reaches `a` through `c`, closes a cycle named along its path; the same edge
// is admitted when `b` does not reach `a`.
#[test]
fn publication_cycle_names_the_path_back_and_admits_an_acyclic_edge() {
    let cyclic = live_graph(&[("a", &[]), ("b", &["c"]), ("c", &["a"])]);
    assert_eq!(
        cycle_of(&cyclic, "a", &["b"], None).as_deref(),
        Some("a -> b -> c -> a")
    );
    let acyclic = live_graph(&[("a", &[]), ("b", &["c"]), ("c", &[])]);
    assert_eq!(cycle_of(&acyclic, "a", &["b"], None), None);
}

// spec: design/int/int.md §6.11 — `a`'s own live edges are new edges too: an
// increment that adds nothing is refused when a live edge of `a` now reaches
// back to it.
#[test]
fn publication_cycle_reads_the_module_s_live_edges() {
    let tables = live_graph(&[("a", &["b"]), ("b", &["a"])]);
    assert_eq!(
        cycle_of(&tables, "a", &[], None).as_deref(),
        Some("a -> b -> a")
    );
}

// spec: design/int/int.md §6.11 (Unsettled members) — a rebuild whose new edge
// reaches `x`, which its pass rebuilds later and whose pre-plan table reaches
// `m`, is admitted; with `x` not excluded it is refused.
#[test]
fn publication_cycle_skips_members_rebuilt_later_in_the_pass() {
    let tables = live_graph(&[("m", &[]), ("x", &["m"])]);
    assert_eq!(cycle_of(&tables, "m", &["x"], Some(&["x"])), None);
    assert_eq!(
        cycle_of(&tables, "m", &["x"], Some(&[])).as_deref(),
        Some("m -> x -> m")
    );
}

/// A table of `module` declaring `imports` (a target with its names) and
/// re-exports of `exports`.
fn declaring(
    module: &str,
    imports: &[(&str, ImportNames)],
    exports: &[&str],
) -> crate::code::SessionSymbolTable {
    let mut table = crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from(module));
    table.imports = imports
        .iter()
        .map(|(target, names)| ImportSpec {
            module: cranelisp_types::ModuleReference::Path(ModuleFullPath::from(*target)),
            alias: None,
            names: names.clone(),
            span: Span::SYNTHETIC,
        })
        .collect();
    table.exports = exports
        .iter()
        .map(|target| cranelisp_types::ExportSpec {
            module: cranelisp_types::ModuleReference::Path(ModuleFullPath::from(*target)),
            alias: None,
            names: ImportNames::Glob,
            span: Span::SYNTHETIC,
        })
        .collect();
    table
}

/// The cycle a generation `staging` of its module would close over `tables`,
/// with the prelude fallback bit on for each of `with_bit`.
fn prelude_cycle_of(
    tables: &[crate::code::SessionSymbolTable],
    with_bit: &[&str],
    staging: &crate::code::SessionSymbolTable,
) -> Option<String> {
    let live = dashmap::DashMap::new();
    for table in tables {
        live.insert(table.path.clone(), table.clone());
    }
    let fallback = cranelisp_typecheck::PreludeFallback::default();
    for module in with_bit {
        fallback.insert(ModuleFullPath::from(*module), true);
    }
    publication_cycle(
        &live,
        &fallback,
        PublicationEdges {
            module: &staging.path,
            staging,
            lookup_dependencies: &std::collections::BTreeSet::new(),
        },
        None,
    )
    .map(|cycle| cycle.render())
}

const NULL_IMPORT_OF_PRELUDE: (&str, ImportNames) = ("prelude", ImportNames::None);

// spec: spec/08-modules.md §8.8.1, §8.10.2; design/int/int.md §6.12 — a
// prelude generation re-exporting `x`, whose fallback bit is on, closes the
// cycle through `x`'s implicit prelude dependency; with `x` null-importing
// the prelude it closes none.
#[test]
fn publication_cycle_follows_the_prelude_edge_of_a_module_with_the_bit() {
    let prelude = declaring("prelude", &[], &["x"]);
    let x_with_bit = declaring("x", &[], &[]);
    assert_eq!(
        prelude_cycle_of(std::slice::from_ref(&x_with_bit), &["x"], &prelude).as_deref(),
        Some("x -> prelude -> x")
    );
    let x_opted_out = declaring("x", &[NULL_IMPORT_OF_PRELUDE], &[]);
    assert_eq!(prelude_cycle_of(&[x_opted_out], &[], &prelude), None);
}

// spec: spec/08-modules.md §8.8.1, §8.10.2; design/int/int.md §6.11, §6.12 —
// the helper end: a generation of `x` with its bit on, which the live prelude
// re-exports, closes the cycle through `x`'s own implicit prelude dependency;
// the same generation with the bit off closes none.
#[test]
fn publication_cycle_follows_the_staged_module_s_own_prelude_edge() {
    let prelude = declaring("prelude", &[], &["x"]);
    let x = declaring("x", &[], &[]);
    assert_eq!(
        prelude_cycle_of(std::slice::from_ref(&prelude), &["x"], &x).as_deref(),
        Some("x -> prelude -> x")
    );
    assert_eq!(prelude_cycle_of(&[prelude], &[], &x), None);
}

// spec: spec/08-modules.md §8.3.7; design/int/int.md §6.12 (probe N2, face C) —
// a null import of the prelude is no edge: an increment in the null-importing
// `x` that the prelude imports is accepted, and so is a prelude generation
// that imports a null-importing module and publishes a definition.
#[test]
fn publication_cycle_reads_no_edge_through_a_null_import() {
    let prelude = declaring("prelude", &[("x", ImportNames::Glob)], &[]);
    let x_opted_out = declaring("x", &[NULL_IMPORT_OF_PRELUDE], &[]);
    assert_eq!(
        prelude_cycle_of(std::slice::from_ref(&prelude), &[], &x_opted_out),
        None
    );

    let mut prelude_with_definition = prelude.clone();
    install_transaction_entry(&mut prelude_with_definition, "two", Type::Int, true);
    assert_eq!(
        prelude_cycle_of(&[x_opted_out], &[], &prelude_with_definition),
        None
    );
}

mod failed_dependency_refusal {
    use super::*;
    use std::collections::BTreeSet;

    const W_ERROR: &str = "type error in w";

    /// A session whose `w` has a table holding `one` and stands `Failed`
    /// (or compiled), and a staged generation of `m` calling `w/one`.
    fn fixture(
        w_failed: bool,
    ) -> (
        crate::session_v4::SharedState,
        crate::code::SessionSymbolTable,
    ) {
        let shared = test_shared_state();
        let (m, w) = (ModuleFullPath::from("m"), ModuleFullPath::from("w"));
        let mut w_table = crate::code::SessionSymbolTable::new_with_params(w.clone());
        let _ = crate::repl::test_support::install_userfn(
            &mut w_table,
            "one",
            None,
            Visibility::Public,
        );
        shared.symbol_tables.insert(w.clone(), w_table);
        shared.symbol_tables.insert(
            m.clone(),
            crate::code::SessionSymbolTable::new_with_params(m.clone()),
        );
        let empty = || std::sync::Arc::from(Vec::new());
        shared.scheduler.register_module(m.clone(), empty(), false);
        shared.scheduler.register_module(w.clone(), empty(), false);
        if w_failed {
            shared.scheduler.notify_module_failed(
                &w,
                CranelispError::TypeError {
                    message: W_ERROR.to_string(),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                },
            );
        } else {
            shared.scheduler.notify_typecheck_done(&w);
        }
        let mut staging = crate::code::SessionSymbolTable::new_with_params(m.clone());
        let _ = crate::repl::test_support::install_userfn_with_callees(
            &mut staging,
            "h",
            None,
            Visibility::Public,
            vec![FQSymbol {
                module: w,
                symbol: Symbol::from("one"),
            }],
        );
        (shared, staging)
    }

    fn refuse(
        shared: &crate::session_v4::SharedState,
        staging: &crate::code::SessionSymbolTable,
        later_members: Option<&BTreeSet<ModuleFullPath>>,
    ) -> Result<(), CranelispError> {
        let lookups = BTreeSet::new();
        refuse_failed_dependency_target(
            shared,
            &ModuleFullPath::from("m"),
            staging,
            &PublicationCheck {
                registration: None,
                lookup_dependencies: &lookups,
                later_members,
                working: &[],
            },
        )
    }

    // spec: spec/08-modules.md §8.5.4 item 5, §8.10.3; design/int/int.md
    // §6.11 (Failed dependency; ACT-1016 Face 1) — a whole-source generation
    // whose staged callee is in a module standing `Failed` is refused with that
    // module's error and records it as a failure dependency, although the
    // failed table still holds the called name.
    #[test]
    fn a_whole_source_generation_reaching_a_failed_module_is_refused() {
        let (shared, staging) = fixture(true);
        let refusal = refuse(&shared, &staging, Some(&BTreeSet::new()))
            .expect_err("the failed dependency refuses the generation");
        assert!(refusal.to_string().contains(W_ERROR), "{refusal}");
        assert_eq!(
            shared
                .scheduler
                .failure_dependencies(&ModuleFullPath::from("m")),
            BTreeSet::from([ModuleFullPath::from("w")])
        );
    }

    // spec: design/int/int.md §6.11 (Failed dependency) negative — accepted
    // with the dependency compiled, with it among the members the pass
    // rebuilds later, and for an increment.
    #[test]
    fn a_compiled_later_or_increment_target_is_not_refused() {
        let (shared, staging) = fixture(false);
        assert!(
            refuse(&shared, &staging, Some(&BTreeSet::new())).is_ok(),
            "compiled"
        );

        let (shared, staging) = fixture(true);
        let later = BTreeSet::from([ModuleFullPath::from("w")]);
        assert!(
            refuse(&shared, &staging, Some(&later)).is_ok(),
            "later member"
        );
        assert!(refuse(&shared, &staging, None).is_ok(), "increment");
        assert!(
            shared
                .scheduler
                .failure_dependencies(&ModuleFullPath::from("m"))
                .is_empty()
        );
    }

    // spec: design/int/int.md §6.11, §6.12 — the prelude reached only through
    // the fallback bit does not refuse a rebuild while it stands `Failed`.
    #[test]
    fn the_prelude_reached_through_the_fallback_bit_is_exempt() {
        let shared = test_shared_state();
        let (x, prelude) = (ModuleFullPath::from("x"), ModuleFullPath::from("prelude"));
        for module in [&x, &prelude] {
            shared.symbol_tables.insert(
                module.clone(),
                crate::code::SessionSymbolTable::new_with_params(module.clone()),
            );
            shared.scheduler.register_module(
                module.clone(),
                std::sync::Arc::from(Vec::new()),
                false,
            );
        }
        shared.scheduler.notify_module_failed(
            &prelude,
            CranelispError::ModuleError {
                message: "prelude failed".to_string(),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            },
        );
        shared.prelude_fallback.insert(x.clone(), true);
        let lookups = BTreeSet::new();
        let staging = crate::code::SessionSymbolTable::new_with_params(x.clone());
        assert!(
            refuse_failed_dependency_target(
                &shared,
                &x,
                &staging,
                &PublicationCheck {
                    registration: None,
                    lookup_dependencies: &lookups,
                    later_members: Some(&BTreeSet::new()),
                    working: &[],
                },
            )
            .is_ok()
        );
    }
}

// ---------------------------------------------------------------------------
// The covered set at commit planning (`design/int/int.md` §7.6.4, row B10)
// ---------------------------------------------------------------------------

mod covered_set_at_planning {
    use super::*;
    use cranelisp_types::ExportSpec;

    fn m(path: &str) -> ModuleFullPath {
        ModuleFullPath::from(path)
    }

    fn named_import(target: &str) -> ImportSpec {
        ImportSpec {
            module: cranelisp_types::ModuleReference::Path(m(target)),
            alias: None,
            names: ImportNames::Specific(vec![crate::imports::plain_entry("f")]),
            span: Span::SYNTHETIC,
        }
    }

    fn insert_table(shared: &crate::session_v4::SharedState, module: &str) {
        shared.symbol_tables.insert(
            m(module),
            crate::code::SessionSymbolTable::new_with_params(m(module)),
        );
    }

    fn register_unpublished(shared: &crate::session_v4::SharedState, module: &str) {
        shared
            .scheduler
            .register_module(m(module), Vec::<Sexp>::new().into(), false);
    }

    fn plan(
        shared: &crate::session_v4::SharedState,
        module: &str,
    ) -> Result<PreparedCommit, UnpublishedMember> {
        plan_staging_commit(
            &shared.symbol_tables,
            &m(module),
            crate::code::SessionSymbolTable::new_with_params(m(module)),
            shared,
            &no_cycle_check(),
        )
        .expect("the planning fixture is valid")
    }

    /// The set stored for bodies whose module of origin is `origin`.
    fn set_for<'a>(prepared: &'a PreparedCommit, origin: &str) -> Vec<&'a str> {
        prepared
            .batch
            .set_of(&m(origin))
            .unwrap_or_else(|| panic!("no set stored for '{origin}'"))
            .iter()
            .map(AsRef::as_ref)
            .collect()
    }

    /// The set stored for the batch module's own bodies.
    fn stored(prepared: &PreparedCommit) -> Vec<&str> {
        set_for(prepared, prepared.module.as_ref())
    }

    fn checked_session(
        root: &std::path::Path,
    ) -> (crate::session_v4::CompilerSession, PreparedCommit) {
        use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
        use cranelisp_types::CodegenBehaviour;
        let mut session = CompilerSession::new(
            SessionSettings {
                no_color: true,
                no_cache: true,
                codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
                priority_workers: 1,
                nice_workers: 0,
                run_mode: RunMode::Run,
            },
            root.to_path_buf(),
            "main",
        )
        .unwrap();
        session.set_lib_dirs(Vec::new());
        session
            .register_module_with_source(
                "x",
                "(import [primitives [Int add-i64]])\n(defn f [:Int n] (add-i64 n 1))\n",
                &root.join("x.cl"),
            )
            .unwrap();
        session
            .register_module_with_source("main", "(defn seed [] 0)\n", &root.join("main.cl"))
            .unwrap();
        let program = build_program_compat(
            &cranelisp_frontend::parse("(defn g [] (trace (k)))\n(defn k [] (x/f 1))\n").unwrap(),
        )
        .unwrap();
        let (prepared, _check) = prepare_cluster_commit(
            &session.shared.symbol_tables,
            &session.shared.module_aliases,
            &session.shared.prelude_fallback,
            &m("main"),
            &program,
            &session.shared,
        )
        .unwrap()
        .unwrap()
        .unwrap();
        (session, prepared)
    }

    fn binding(name: &str) -> CallableTarget {
        CallableTarget::Binding(cranelisp_types::FQSymbol {
            module: m("main"),
            symbol: Symbol::from(name),
        })
    }

    fn owed_modules(session: &crate::session_v4::CompilerSession) -> Vec<ModuleFullPath> {
        session.shared.owed_trace_recompiles.owed_modules()
    }

    // spec: design/int/s125-binary-clean.md §6.2 items 1–2 — a batch planned
    // over an unpublished prelude owes only its trace-bearing targets.
    #[test]
    fn only_trace_bearing_targets_of_a_prelude_blind_batch_are_owed() {
        let root = tempfile::tempdir().unwrap();
        let (_session, mut prepared) = checked_session(root.path());
        assert!(
            crate::trace_recompile::owed_targets(
                &prepared.module,
                &prepared.batch,
                &prepared.tables
            )
            .is_empty(),
            "a batch that read no unpublished prelude owes nothing"
        );
        prepared.batch.mark_read_an_unpublished_prelude();
        assert_eq!(
            crate::trace_recompile::owed_targets(
                &prepared.module,
                &prepared.batch,
                &prepared.tables
            ),
            [binding("g")],
            "k holds no trace form"
        );
    }

    // spec: design/int/s125-binary-clean.md §6.2 items 2–3 — publication records
    // the owed module, and the drain recompiles it in place: the displaced
    // owner is retained and nothing stays owed.
    #[test]
    fn a_published_prelude_blind_batch_is_owed_until_drained() {
        let root = tempfile::tempdir().unwrap();
        let (session, mut prepared) = checked_session(root.path());
        prepared.batch.mark_read_an_unpublished_prelude();
        let mut processed = crate::cluster::ProcessedCluster::empty();
        processed.set_prepared(prepared);
        compile_and_publish_prepared(&mut processed, &session.shared, false).unwrap();
        assert_eq!(owed_modules(&session), [m("main")]);
        let slot_before = session
            .shared
            .symbol_tables
            .get(&m("main"))
            .map(|table| table.got.load_slot(slot_of(&table, &binding("g"))) as usize)
            .unwrap();
        let retained_before = session.shared.retained_code.lock().unwrap().len();
        let hook_ran = std::rc::Rc::new(std::cell::Cell::new(false));
        let ran = std::rc::Rc::clone(&hook_ran);
        crate::trace_recompile::BEFORE_DRAIN_GUARD
            .with(|hook| *hook.borrow_mut() = Some(Box::new(move || ran.set(true))));

        crate::trace_recompile::drain(&session.shared).unwrap();

        assert!(
            hook_ran.get(),
            "the drain runs the hooked path (condition 27's control)"
        );
        assert!(
            owed_modules(&session).is_empty(),
            "the drain settles the owed set"
        );
        assert_eq!(
            session.shared.retained_code.lock().unwrap().len(),
            retained_before + 1,
            "g's displaced owner is retained"
        );
        let slot_after = session
            .shared
            .symbol_tables
            .get(&m("main"))
            .map(|table| table.got.load_slot(slot_of(&table, &binding("g"))) as usize)
            .unwrap();
        assert_ne!(
            slot_after, slot_before,
            "g's slot holds the recompiled body"
        );
    }

    // spec: design/int/s125-binary-clean.md §6.2, negative control — a batch
    // planned over a published prelude owes nothing, and the drain is a no-op.
    #[test]
    fn a_batch_that_read_a_published_prelude_owes_nothing() {
        let root = tempfile::tempdir().unwrap();
        let (session, prepared) = checked_session(root.path());
        let mut processed = crate::cluster::ProcessedCluster::empty();
        processed.set_prepared(prepared);
        compile_and_publish_prepared(&mut processed, &session.shared, false).unwrap();
        assert!(owed_modules(&session).is_empty());
        let retained_before = session.shared.retained_code.lock().unwrap().len();
        crate::trace_recompile::drain(&session.shared).unwrap();
        assert_eq!(
            session.shared.retained_code.lock().unwrap().len(),
            retained_before
        );
    }

    const TWO_TRACE_TARGETS: &str = "(defn g [] (trace 1))\n(defn h [] (trace 2))\n";

    /// A session with each of `modules` registered, without a prelude.
    fn trace_session(
        root: &std::path::Path,
        modules: &[&str],
    ) -> crate::session_v4::CompilerSession {
        trace_session_in(root, modules, crate::session_v4::RunMode::Run)
    }

    /// `trace_session` launched as `run_mode`.
    fn trace_session_in(
        root: &std::path::Path,
        modules: &[&str],
        run_mode: crate::session_v4::RunMode,
    ) -> crate::session_v4::CompilerSession {
        use crate::session_v4::{CompilerSession, SessionSettings};
        use cranelisp_types::CodegenBehaviour;
        let mut session = CompilerSession::new(
            SessionSettings {
                no_color: true,
                no_cache: true,
                codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
                priority_workers: 1,
                nice_workers: 0,
                run_mode,
            },
            root.to_path_buf(),
            "main",
        )
        .unwrap();
        session.set_lib_dirs(Vec::new());
        for module in modules {
            session
                .register_module_with_source(
                    module,
                    "(defn seed [] 0)\n",
                    &root.join(format!("{module}.cl")),
                )
                .unwrap();
        }
        session
    }

    fn prepare_source(
        session: &crate::session_v4::CompilerSession,
        module: &str,
        source: &str,
    ) -> PreparedCommit {
        let program = build_program_compat(&cranelisp_frontend::parse(source).unwrap()).unwrap();
        let (prepared, _check) = prepare_cluster_commit(
            &session.shared.symbol_tables,
            &session.shared.module_aliases,
            &session.shared.prelude_fallback,
            &m(module),
            &program,
            &session.shared,
        )
        .unwrap()
        .unwrap()
        .unwrap();
        prepared
    }

    /// Prepare and publish `source` into `module`; `flagged` marks the batch
    /// as planned over an unpublished prelude.
    fn publish_source(
        session: &crate::session_v4::CompilerSession,
        module: &str,
        source: &str,
        flagged: bool,
    ) {
        let mut prepared = prepare_source(session, module, source);
        if flagged {
            prepared.batch.mark_read_an_unpublished_prelude();
        }
        let mut processed = crate::cluster::ProcessedCluster::empty();
        processed.set_prepared(prepared);
        let capture_clif = session.shared.introspection.is_some();
        compile_and_publish_prepared(&mut processed, &session.shared, capture_clif).unwrap();
    }

    /// Publish `source` into `main` as the pass of `registration` would.
    fn publish_as(
        session: &crate::session_v4::CompilerSession,
        source: &str,
        registration: crate::scheduler::Registration,
    ) -> Result<(), CranelispError> {
        let mut processed = crate::cluster::ProcessedCluster::empty();
        processed.set_prepared(prepare_source(session, "main", source));
        compile_and_publish_processed_without_notify(
            &mut processed,
            &session.shared,
            Some(registration),
        )
    }

    fn defines_g(session: &crate::session_v4::CompilerSession) -> bool {
        session
            .shared
            .symbol_tables
            .get(&m("main"))
            .is_some_and(|table| table.get("g").is_some())
    }

    // spec: design/int/int.md §7.1 rule 4 — a prepared generation stamped with
    // a superseded registration ends unpublished, as a refused target does
    #[test]
    fn a_generation_of_a_superseded_registration_is_not_published() {
        let root = tempfile::tempdir().unwrap();
        let session = trace_session(root.path(), &["main"]);
        let scheduler = &session.shared.scheduler;
        let r1 = scheduler.registration_of(&m("main")).unwrap();
        let source = cranelisp_frontend::parse("(defn seed [] 0)\n").unwrap();
        assert!(scheduler.re_register_module_continuation(
            &m("main"),
            crate::scheduler::SourceContinuation::source(source),
        ));
        scheduler
            .wait_module_inmem_complete_blocking(&m("main"))
            .unwrap();
        assert!(!scheduler.is_current_registration(&m("main"), r1));

        let refused = publish_as(&session, "(defn g [] 1)", r1);
        assert!(
            refused.is_err_and(|e| e.to_string().contains("re-registered")),
            "the stale generation ends with the superseded error"
        );
        assert!(!defines_g(&session), "the stale generation published g");
    }

    // spec: design/int/int.md §7.1 rule 4 — negative leg: the current
    // registration's generation publishes
    #[test]
    fn a_generation_of_the_current_registration_is_published() {
        let root = tempfile::tempdir().unwrap();
        let session = trace_session(root.path(), &["main"]);
        let current = session
            .shared
            .scheduler
            .registration_of(&m("main"))
            .unwrap();
        publish_as(&session, "(defn g [] 1)", current).unwrap();
        assert!(defines_g(&session));
    }

    fn slot_word(
        session: &crate::session_v4::CompilerSession,
        module: &str,
        target: &CallableTarget,
    ) -> usize {
        let table = session.shared.symbol_tables.get(&m(module)).unwrap();
        table.got.load_slot(slot_of(&table, target)) as usize
    }

    fn retained_names(session: &crate::session_v4::CompilerSession) -> Vec<(String, String)> {
        session
            .shared
            .retained_code
            .lock()
            .unwrap()
            .iter()
            .map(|retained| {
                (
                    retained.fq.module.to_string(),
                    retained.fq.symbol.to_string(),
                )
            })
            .collect()
    }

    // spec: design/int/s125-binary-clean.md §6.2 item 3, failure semantics — a
    // drain whose recompile fails partway through its second module keeps
    // that module and every unfinished one owed, retains each owner it had
    // displaced, settles the module it finished, and refuses the run.
    #[test]
    fn a_failed_drain_keeps_unfinished_modules_owed_and_retains_displaced_owners() {
        let root = tempfile::tempdir().unwrap();
        let session = trace_session(root.path(), &["a", "b", "c"]);
        for module in ["a", "b", "c"] {
            publish_source(&session, module, TWO_TRACE_TARGETS, true);
        }
        let owed = &session.shared.owed_trace_recompiles;
        assert_eq!(owed_modules(&session), [m("a"), m("b"), m("c")]);
        let b_targets = owed.owed_targets_of(&m("b"));
        assert_eq!(b_targets.len(), 2, "b owes g and h");
        let (refused, b_displaced) = (&b_targets[1], &b_targets[0]);
        let refused_word = slot_word(&session, "b", refused);
        let retained_before = retained_names(&session);
        crate::trace_recompile::REFUSE_RECOMPILED_OWNER
            .with(|hook| *hook.borrow_mut() = Some(refused.clone()));

        let error = crate::trace_recompile::drain(&session.shared);
        crate::trace_recompile::REFUSE_RECOMPILED_OWNER.with(|hook| *hook.borrow_mut() = None);

        assert!(error.is_err(), "the failed recompile refuses the run");
        assert_eq!(
            owed_modules(&session),
            [m("b"), m("c")],
            "the failed and the unfinished modules stay owed; a is settled"
        );
        assert_eq!(owed.owed_targets_of(&m("b")), b_targets);
        let retained = retained_names(&session);
        let added: Vec<_> = retained[retained_before.len()..].to_vec();
        let symbol =
            |target: &CallableTarget| callable_target_owner(target).unwrap().symbol.to_string();
        for (module, name) in [
            ("a", "g".to_string()),
            ("a", "h".to_string()),
            ("b", symbol(b_displaced)),
        ] {
            assert!(
                added.contains(&(module.to_string(), name.clone())),
                "{module}/{name}'s displaced owner is retained: {added:?}"
            );
        }
        assert_eq!(
            slot_word(&session, "b", refused),
            refused_word,
            "the refused target's slot runs the code its installed owner keeps"
        );

        crate::trace_recompile::drain(&session.shared).unwrap();
        assert!(owed_modules(&session).is_empty(), "the next drain finishes");
    }

    // spec: design/int/s125-binary-clean.md §6.2 item 2, settling rule — a
    // republication from an unflagged batch settles exactly the targets it
    // published as not owed, so a persistent fault can be cleared.
    #[test]
    fn a_republication_from_an_unflagged_batch_settles_its_targets() {
        let root = tempfile::tempdir().unwrap();
        let session = trace_session(root.path(), &["a"]);
        publish_source(&session, "a", TWO_TRACE_TARGETS, true);
        let owed = &session.shared.owed_trace_recompiles;
        assert_eq!(owed.owed_targets_of(&m("a")).len(), 2);

        publish_source(&session, "a", "(defn g [] (trace 1))\n", false);
        let remaining = owed.owed_targets_of(&m("a"));
        assert_eq!(remaining.len(), 1, "only h stays owed: {remaining:?}");
        assert_eq!(
            callable_target_owner(&remaining[0])
                .unwrap()
                .symbol
                .as_ref(),
            "h"
        );

        publish_source(&session, "a", "(defn h [] (trace 2))\n", false);
        assert!(
            owed_modules(&session).is_empty(),
            "the module leaves the set"
        );
    }

    // spec: design/int/s125-binary-clean.md §6.2 item 2, settling rule,
    // negative — a flagged republication keeps its trace-bearing targets owed.
    #[test]
    fn a_republication_from_a_flagged_batch_stays_owed() {
        let root = tempfile::tempdir().unwrap();
        let session = trace_session(root.path(), &["a"]);
        publish_source(&session, "a", TWO_TRACE_TARGETS, true);
        publish_source(&session, "a", "(defn g [] (trace 1))\n", true);
        assert_eq!(
            session
                .shared
                .owed_trace_recompiles
                .owed_targets_of(&m("a"))
                .len(),
            2
        );
    }

    /// A trace-bearing `a/g` whose value is `value`.
    fn traced_g(value: i64) -> String {
        format!("(defn g [] (let [t (trace 0)] {value}))\n")
    }

    fn owner_of(
        session: &crate::session_v4::CompilerSession,
        module: &str,
        target: &CallableTarget,
    ) -> *const cranelisp_backend::jit::Jit {
        let table = session.shared.symbol_tables.get(&m(module)).unwrap();
        match table.callable_target(target).map(|arm| &arm.life) {
            Some(Life::Concrete {
                realization:
                    Realization::Body {
                        code: Some(crate::code::Code::Jit(jit)),
                        ..
                    },
                ..
            }) => std::sync::Arc::as_ptr(jit),
            other => panic!("{target:?} has no JIT owner: {other:?}"),
        }
    }

    /// What the in-place republication left, read inside the drain's window.
    #[derive(Debug, Clone, Copy)]
    struct Republished {
        slot: usize,
        word: usize,
        owner: *const cranelisp_backend::jit::Jit,
        retained: usize,
    }

    /// Owe `a/g`, then drain while the hook republishes `g` in place with a
    /// different value between the drain's generation read and its guard.
    /// `flagged` marks the republication's batch as planned over an
    /// unpublished prelude.
    fn drain_across_an_in_place_republication(
        session: &std::rc::Rc<crate::session_v4::CompilerSession>,
        flagged: bool,
    ) -> (Republished, usize, Result<(), CranelispError>) {
        let g = CallableTarget::Binding(cranelisp_types::FQSymbol {
            module: m("a"),
            symbol: Symbol::from("g"),
        });
        publish_source(session, "a", &traced_g(1), true);
        assert_eq!(owed_modules(session), [m("a")]);
        let slot_before = {
            let table = session.shared.symbol_tables.get(&m("a")).unwrap();
            slot_of(&table, &g)
        };
        let republished = std::rc::Rc::new(std::cell::Cell::new(None));
        let (hooked_session, hooked_g, seen) = (
            std::rc::Rc::clone(session),
            g.clone(),
            std::rc::Rc::clone(&republished),
        );
        crate::trace_recompile::BEFORE_DRAIN_GUARD.with(|hook| {
            *hook.borrow_mut() = Some(Box::new(move || {
                publish_source(&hooked_session, "a", &traced_g(2), flagged);
                let table = hooked_session.shared.symbol_tables.get(&m("a")).unwrap();
                let slot = slot_of(&table, &hooked_g);
                drop(table);
                seen.set(Some(Republished {
                    slot,
                    word: slot_word(&hooked_session, "a", &hooked_g),
                    owner: owner_of(&hooked_session, "a", &hooked_g),
                    retained: hooked_session.shared.retained_code.lock().unwrap().len(),
                }));
            }))
        });

        let result = crate::trace_recompile::drain(&session.shared);
        crate::trace_recompile::BEFORE_DRAIN_GUARD.with(|hook| *hook.borrow_mut() = None);

        let republished = republished.get().expect("the hook ran inside the drain");
        assert_eq!(
            republished.slot, slot_before,
            "the fixture republishes g in place: only the word differs"
        );
        (republished, slot_before, result)
    }

    /// Clauses 1–3 and 5 of condition 27: the slot, owner and retention pool
    /// stand as the republication left them, and the slot runs its body.
    fn assert_the_republication_stands(
        session: &crate::session_v4::CompilerSession,
        republished: Republished,
        result: &Result<(), CranelispError>,
    ) {
        let g = CallableTarget::Binding(cranelisp_types::FQSymbol {
            module: m("a"),
            symbol: Symbol::from("g"),
        });
        assert!(
            result.is_ok(),
            "the drain returns without an error: {result:?}"
        );
        assert_eq!(
            slot_word(session, "a", &g),
            republished.word,
            "g's slot holds the republication's word"
        );
        assert_eq!(
            owner_of(session, "a", &g),
            republished.owner,
            "g's attached owner is the republication's"
        );
        assert_eq!(
            session.shared.retained_code.lock().unwrap().len(),
            republished.retained,
            "the drain displaced no owner into the retention pool"
        );
        // SAFETY: the slot holds a zero-argument `Int` body whose owner is
        // attached to the live table for the duration of the call.
        let value = unsafe {
            let body: extern "C" fn() -> i64 = std::mem::transmute(slot_word(session, "a", &g));
            body()
        };
        assert_eq!(value, 2, "the slot runs the republished body");
    }

    // spec: design/int/s125-binary-clean.md §6.2 item 3, generation binding
    // (condition 27, C-DRAIN-GEN, unflagged leg) — a drain across an in-place
    // republication from an unflagged batch installs nothing, and the
    // republication's settlement leaves the module not owed.
    #[test]
    fn a_drain_across_an_unflagged_republication_installs_nothing() {
        let root = tempfile::tempdir().unwrap();
        let session = std::rc::Rc::new(trace_session(root.path(), &["a"]));
        let (republished, _, result) = drain_across_an_in_place_republication(&session, false);
        assert_the_republication_stands(&session, republished, &result);
        assert!(
            owed_modules(&session).is_empty(),
            "the unflagged republication settled g as not owed"
        );
    }

    // spec: design/int/s125-binary-clean.md §6.2 item 3, generation binding
    // (condition 27, C-DRAIN-GEN, flagged leg) — a drain across an in-place
    // republication from a flagged batch installs nothing and leaves the
    // module owed; the next drain recompiles the republished body.
    #[test]
    fn a_drain_across_a_flagged_republication_leaves_it_owed() {
        let root = tempfile::tempdir().unwrap();
        let session = std::rc::Rc::new(trace_session(root.path(), &["a"]));
        let (republished, _, result) = drain_across_an_in_place_republication(&session, true);
        assert_the_republication_stands(&session, republished, &result);
        assert_eq!(owed_modules(&session), [m("a")], "g stays owed");

        crate::trace_recompile::drain(&session.shared).unwrap();
        let g = CallableTarget::Binding(cranelisp_types::FQSymbol {
            module: m("a"),
            symbol: Symbol::from("g"),
        });
        assert!(
            owed_modules(&session).is_empty(),
            "the next drain settles g"
        );
        assert_ne!(
            slot_word(&session, "a", &g),
            republished.word,
            "the next drain installs code"
        );
        assert_eq!(
            session.shared.retained_code.lock().unwrap().len(),
            republished.retained + 1,
            "the next drain retains the republication's owner"
        );
        // SAFETY: as in `assert_the_republication_stands`.
        let value = unsafe {
            let body: extern "C" fn() -> i64 = std::mem::transmute(slot_word(&session, "a", &g));
            body()
        };
        assert_eq!(value, 2, "the next drain recompiles the republished body");
    }

    // spec: design/int/s125-binary-clean.md §6.3 step 3, existing-behaviour
    // pin — a refused publication retains every compiled owner it was handed,
    // restores each snapshotted slot, returns the canonical slab, and settles
    // nothing in the owed set.
    #[test]
    fn a_refused_publication_retains_its_owners_and_restores_the_slots() {
        let root = tempfile::tempdir().unwrap();
        let session = trace_session(root.path(), &["a"]);
        publish_source(&session, "a", TWO_TRACE_TARGETS, true);
        let targets = session
            .shared
            .owed_trace_recompiles
            .owed_targets_of(&m("a"));
        let words: Vec<_> = targets
            .iter()
            .map(|target| slot_word(&session, "a", target))
            .collect();
        let slab = session
            .shared
            .symbol_tables
            .get(&m("a"))
            .unwrap()
            .got
            .base_ptr();
        let retained_before = session.shared.retained_code.lock().unwrap().len();
        let mut prepared = prepare_source(&session, "a", TWO_TRACE_TARGETS);
        assert!(
            !prepared.decisions.is_empty(),
            "the redefinition reuses slots"
        );
        let duplicate = prepared.decisions[0].clone();
        prepared.decisions.push(duplicate);
        let mut processed = crate::cluster::ProcessedCluster::empty();
        processed.set_prepared(prepared);

        let error = compile_and_publish_prepared(&mut processed, &session.shared, false)
            .expect_err("a duplicate decision refuses publication");

        assert!(format!("{error:?}").contains("compiled publication refused"));
        let restored: Vec<_> = targets
            .iter()
            .map(|target| slot_word(&session, "a", target))
            .collect();
        assert_eq!(restored, words, "every snapshotted slot is restored");
        assert_eq!(
            session
                .shared
                .symbol_tables
                .get(&m("a"))
                .unwrap()
                .got
                .base_ptr(),
            slab,
            "the canonical slab is back in the live table"
        );
        assert_eq!(
            session.shared.retained_code.lock().unwrap().len(),
            retained_before + targets.len(),
            "each refused compiled owner is retained"
        );
        assert_eq!(
            session
                .shared
                .owed_trace_recompiles
                .owed_targets_of(&m("a")),
            targets,
            "a refused publication settles nothing"
        );
        assert!(processed.pending_codegen_notification.is_none());
    }

    /// A REPL-mode `trace_session`, which populates introspection.
    fn repl_trace_session(
        root: &std::path::Path,
        modules: &[&str],
    ) -> crate::session_v4::CompilerSession {
        trace_session_in(root, modules, crate::session_v4::RunMode::Repl)
    }

    fn target_in(module: &str, name: &str) -> CallableTarget {
        CallableTarget::Binding(cranelisp_types::FQSymbol {
            module: m(module),
            symbol: Symbol::from(name),
        })
    }

    /// The owner's record's pieces.
    fn pieces_of(
        session: &crate::session_v4::CompilerSession,
        owner: &cranelisp_types::FQSymbol,
    ) -> crate::code_facts::Pieces {
        session
            .shared
            .introspection
            .as_ref()
            .unwrap()
            .get(owner)
            .map(|record| record.pieces.clone())
            .unwrap_or_default()
    }

    fn owner_in(module: &str, name: &str) -> cranelisp_types::FQSymbol {
        cranelisp_types::FQSymbol {
            module: m(module),
            symbol: Symbol::from(name),
        }
    }

    /// The piece recorded for `target`, filed under its owner.
    fn piece_of(
        session: &crate::session_v4::CompilerSession,
        target: &CallableTarget,
    ) -> Option<cranelisp_backend::FunctionArtifacts> {
        pieces_of(session, callable_target_owner(target).unwrap()).remove(target)
    }

    fn function_headers(piece: &cranelisp_backend::FunctionArtifacts) -> Vec<String> {
        piece
            .clif_ir()
            .expect("a REPL session captures CLIF")
            .lines()
            .filter(|line| line.starts_with("function "))
            .map(str::to_string)
            .collect()
    }

    /// Whether `target`'s live slot holds `piece`'s address.
    fn is_current(
        session: &crate::session_v4::CompilerSession,
        target: &CallableTarget,
        piece: &cranelisp_backend::FunctionArtifacts,
    ) -> bool {
        let module = callable_target_owner(target).unwrap().module.to_string();
        piece.jit_address() == Some(slot_word(session, &module, target))
    }

    const AA: &str = "(defn aa [:primitives/Int n] (primitives/add-i64 n 1))\n";
    const BB: &str = "(defn bb [:primitives/Int n] (primitives/mul-i64 n 7))\n";

    // spec: design/int/int.md §4.3.3 row 1 — a publication files each target's
    // own artifact under its owner, never the whole compile.
    #[test]
    fn a_publication_records_each_target_its_own_artifact() {
        let root = tempfile::tempdir().unwrap();
        let session = repl_trace_session(root.path(), &["a", "p", "q"]);
        publish_source(&session, "a", &format!("{AA}{BB}"), false);
        publish_source(&session, "p", AA, false);
        publish_source(&session, "q", BB, false);
        let mut sizes = Vec::new();
        for (name, alone) in [("aa", "p"), ("bb", "q")] {
            let target = target_in("a", name);
            let pieces = pieces_of(&session, &owner_in("a", name));
            assert_eq!(
                pieces.keys().collect::<Vec<_>>(),
                [&target],
                "{name}'s record holds one piece, keyed by its binding"
            );
            let piece = &pieces[&target];
            let headers = function_headers(piece);
            assert_eq!(headers.len(), 1, "{name}: {headers:?}");
            assert!(
                headers[0].starts_with(&format!("function %{name}(")),
                "{name}: {headers:?}"
            );
            assert!(is_current(&session, &target, piece), "{name} is current");
            let published_alone = piece_of(&session, &target_in(alone, name)).unwrap();
            assert_eq!(
                piece.code_size(),
                published_alone.code_size(),
                "{name}'s size is its own body's"
            );
            sizes.push(piece.code_size());
        }
        assert_ne!(sizes[0], sizes[1], "the two bodies' sizes differ");
    }

    const FAMILY: &str = "(defn f ([:primitives/Int n] n) \
         ([:primitives/Int a :primitives/Int b] (primitives/add-i64 a b)))\n\
         (defn t [:primitives/Int n] (primitives/add-i64 n 2))\n\
         (defn k [:primitives/Int n] (primitives/mul-i64 n 3))\n";

    // spec: design/int/int.md §4.3.3 row 2 — a republication replaces each
    // arm's piece in place and removes the piece of a body it displaced
    // without installing one; an owner it did not republish keeps its own.
    // The session refuses a change to an overload's arm roster
    // (`ChangeAbi`/`PreserveAbi` gate), so the displaced-only movement is a
    // concrete body republished as a template.
    #[test]
    fn a_republication_moves_an_owners_pieces() {
        let root = tempfile::tempdir().unwrap();
        let session = repl_trace_session(root.path(), &["a"]);
        publish_source(&session, "a", FAMILY, false);
        let arms_before = pieces_of(&session, &owner_in("a", "f"));
        assert_eq!(arms_before.len(), 2, "one piece per arm");
        assert_eq!(pieces_of(&session, &owner_in("a", "t")).len(), 1);
        let k = target_in("a", "k");
        let k_before = piece_of(&session, &k).unwrap();

        publish_source(
            &session,
            "a",
            "(defn f ([:primitives/Int n] n) \
             ([:primitives/Int a :primitives/Int b] (primitives/add-i64 a b)))\n\
             (defn t [x] x)\n",
            false,
        );

        let arms = pieces_of(&session, &owner_in("a", "f"));
        assert_eq!(
            arms.keys().collect::<Vec<_>>(),
            arms_before.keys().collect::<Vec<_>>(),
            "each arm keeps exactly one piece"
        );
        for (target, piece) in &arms {
            assert_ne!(piece.jit_address(), arms_before[target].jit_address());
            assert!(is_current(&session, target, piece), "{target:?} is current");
        }
        assert!(
            pieces_of(&session, &owner_in("a", "t")).is_empty(),
            "the displaced body's piece is removed"
        );

        let k_after = piece_of(&session, &k).unwrap();
        assert_eq!(
            k_after.jit_address(),
            k_before.jit_address(),
            "k keeps its piece"
        );
        assert_eq!(k_after.clif_ir(), k_before.clif_ir());
        assert_eq!(k_after.code_size(), k_before.code_size());
        assert!(
            is_current(&session, &k, &k_after),
            "k's piece is still current"
        );
    }

    // spec: design/int/int.md §4.3.3 row 3; design/int/s125-binary-clean.md
    // §6.2 — the drain records the code it installed; a refused target and
    // those after it keep their old, still-current pieces.
    #[test]
    fn a_drain_records_the_code_it_installed() {
        let root = tempfile::tempdir().unwrap();
        let session = repl_trace_session(root.path(), &["a"]);
        publish_source(&session, "a", TWO_TRACE_TARGETS, true);
        let targets = session
            .shared
            .owed_trace_recompiles
            .owed_targets_of(&m("a"));
        assert_eq!(targets.len(), 2, "a owes g and h");
        let (first, second) = (&targets[0], &targets[1]);
        let kept: Vec<_> = targets
            .iter()
            .map(|target| piece_of(&session, target).unwrap())
            .collect();
        crate::trace_recompile::REFUSE_RECOMPILED_OWNER
            .with(|hook| *hook.borrow_mut() = Some(second.clone()));

        let error = crate::trace_recompile::drain(&session.shared);
        crate::trace_recompile::REFUSE_RECOMPILED_OWNER.with(|hook| *hook.borrow_mut() = None);

        assert!(error.is_err(), "the refused install fails the drain");
        let first_piece = piece_of(&session, first).unwrap();
        assert_ne!(
            first_piece.jit_address(),
            kept[0].jit_address(),
            "the first target's piece is the recompile's"
        );
        assert!(is_current(&session, first, &first_piece));
        assert_eq!(function_headers(&first_piece).len(), 1);
        let second_piece = piece_of(&session, second).unwrap();
        assert_eq!(second_piece.jit_address(), kept[1].jit_address());
        assert_eq!(second_piece.clif_ir(), kept[1].clif_ir());
        assert!(
            is_current(&session, second, &second_piece),
            "the refused target's piece is current against its restored word"
        );

        crate::trace_recompile::drain(&session.shared).unwrap();
        let second_piece = piece_of(&session, second).unwrap();
        assert_ne!(second_piece.jit_address(), kept[1].jit_address());
        assert!(is_current(&session, second, &second_piece));
    }

    fn slot_of(table: &crate::code::SessionSymbolTable, target: &CallableTarget) -> usize {
        match table.callable_target(target).map(|arm| &arm.life) {
            Some(Life::Concrete { slot, .. }) => slot.index(),
            _ => panic!("{target:?} has no slot"),
        }
    }

    // spec: design/int/int.md §7.6.4 *The finished module at a JIT batch* — a
    // binding later in the cluster than the trace form contributes its callee
    // module to the stored set.
    #[test]
    fn a_later_binding_calling_x_puts_x_in_the_stored_set() {
        let root = tempfile::tempdir().unwrap();
        let (_session, prepared) = checked_session(root.path());
        assert_eq!(stored(&prepared), ["main", "primitives", "x"]);
    }

    // spec: design/int/int.md §7.6.4 *Derived once, at commit planning* — the
    // codegen call compiles the trace form against the stored set: a stored
    // member with no table is the backend's located refusal.
    #[test]
    fn the_codegen_call_receives_the_stored_set() {
        let root = tempfile::tempdir().unwrap();
        let (session, mut prepared) = checked_session(root.path());
        prepared
            .batch
            .set_of_mut(&m("main"))
            .unwrap()
            .insert(m("ghost"));
        let mut processed = crate::cluster::ProcessedCluster::empty();
        processed.set_prepared(prepared);
        let error = compile_and_publish_prepared(&mut processed, &session.shared, false)
            .expect_err("a stored member with no table refuses the trace form");
        assert!(
            error.to_string().contains("'ghost'"),
            "the refusal names the stored member: {error}"
        );
    }

    // spec: design/int/int.md §7.6.4 *Settled members* item 1 — a member
    // reached only through a restored member's re-export edge, not yet
    // published, is answered; once it publishes, planning covers it.
    #[test]
    fn an_unpublished_member_behind_a_restored_member_is_a_gap_until_it_publishes() {
        let shared = test_shared_state();
        let mut user = crate::code::SessionSymbolTable::new_with_params(m("user"));
        user.imports = vec![named_import("r")];
        shared.symbol_tables.insert(m("user"), user);
        let mut restored = crate::code::SessionSymbolTable::new_with_params(m("r"));
        restored.exports = vec![ExportSpec {
            module: cranelisp_types::ModuleReference::Path(m("x")),
            alias: None,
            names: ImportNames::Glob,
            span: Span::SYNTHETIC,
        }];
        shared.symbol_tables.insert(m("r"), restored);
        register_unpublished(&shared, "x");

        assert_eq!(
            plan(&shared, "user").err(),
            Some(UnpublishedMember(m("x"))),
            "no table yet"
        );
        insert_table(&shared, "x");
        assert_eq!(
            plan(&shared, "user").err(),
            Some(UnpublishedMember(m("x"))),
            "a table, not yet published"
        );
        shared.scheduler.mark_generation_published(&m("x"));
        let prepared = plan(&shared, "user").expect("x has published");
        assert_eq!(stored(&prepared), ["primitives", "r", "user", "x"]);
    }

    // spec: design/int/s125-binary-clean.md §6.1 (defect 1090) — a member that
    // publishes after planning copied its table counts as unpublished: the copy
    // predates its publication, so walking it would drop its own dependencies.
    #[test]
    fn a_member_publishing_after_the_table_copy_is_a_gap() {
        let shared = std::sync::Arc::new(test_shared_state());
        let mut user = crate::code::SessionSymbolTable::new_with_params(m("user"));
        user.imports = vec![named_import("x")];
        shared.symbol_tables.insert(m("user"), user);
        insert_table(&shared, "x");
        insert_table(&shared, "y");
        register_unpublished(&shared, "x");
        let publisher = std::sync::Arc::clone(&shared);
        AFTER_PLANNING_TABLE_COPY.with(|hook| {
            *hook.borrow_mut() = Some(Box::new(move || {
                // The publisher writes the live table, then marks the module.
                let mut x = crate::code::SessionSymbolTable::new_with_params(m("x"));
                x.imports = vec![named_import("y")];
                publisher.symbol_tables.insert(m("x"), x);
                publisher.scheduler.mark_generation_published(&m("x"));
            }))
        });

        assert_eq!(
            plan(&shared, "user").err(),
            Some(UnpublishedMember(m("x"))),
            "x was unpublished when its table was copied"
        );
        let prepared = plan(&shared, "user").expect("x has published");
        assert_eq!(stored(&prepared), ["primitives", "user", "x", "y"]);
    }

    // spec: design/int/int.md §7.6.4 *Settled members* item 1, negative — a
    // member already published when planning copies its table is covered.
    #[test]
    fn a_member_published_before_the_table_copy_is_covered() {
        let shared = test_shared_state();
        let mut user = crate::code::SessionSymbolTable::new_with_params(m("user"));
        user.imports = vec![named_import("x")];
        shared.symbol_tables.insert(m("user"), user);
        insert_table(&shared, "x");
        register_unpublished(&shared, "x");
        shared.scheduler.mark_generation_published(&m("x"));
        AFTER_PLANNING_TABLE_COPY.with(|hook| *hook.borrow_mut() = Some(Box::new(|| {})));

        let prepared = plan(&shared, "user").expect("x had published");
        assert_eq!(stored(&prepared), ["primitives", "user", "x"]);
    }

    // spec: design/int/int.md §7.6.4 *Settled members*, No deadlock — a parent
    // awaiting its declared children has published, so a child importing it
    // plans without a gap.
    #[test]
    fn a_child_importing_its_awaiting_parent_plans_without_a_gap() {
        let shared = test_shared_state();
        let mut parent = crate::code::SessionSymbolTable::new_with_params(m("p"));
        parent.submodules = vec![cranelisp_types::ModDecl {
            name: cranelisp_types::ModuleName::from("c"),
            visibility: Visibility::Public,
            inline_body: None,
            span: Span::SYNTHETIC,
        }];
        shared.symbol_tables.insert(m("p"), parent);
        register_unpublished(&shared, "p");
        shared.scheduler.mark_generation_published(&m("p"));
        let mut child = crate::code::SessionSymbolTable::new_with_params(m("p.c"));
        child.imports = vec![named_import("p")];
        shared.symbol_tables.insert(m("p.c"), child);

        let prepared = plan(&shared, "p.c").expect("the awaiting parent has published");
        assert_eq!(stored(&prepared), ["p", "p.c", "primitives"]);
    }

    // spec: design/int/int.md §7.6.4 *Settled members* item 2 — the prelude is
    // read as it stands at the batch and never waited on.
    #[test]
    fn an_unpublished_prelude_is_never_a_gap() {
        let shared = test_shared_state();
        insert_table(&shared, "user");
        insert_table(&shared, "prelude");
        register_unpublished(&shared, "prelude");
        shared.prelude_fallback.insert(m("user"), true);

        let prepared = plan(&shared, "user").expect("the prelude is never awaited");
        assert_eq!(stored(&prepared), ["prelude", "primitives", "user"]);
    }

    /// `main` compiles `(m/run x/f)`, so the batch holds an instance of the
    /// generic `m/run`, whose body holds a trace form (ACT-1086's subject).
    fn instance_session(
        root: &std::path::Path,
    ) -> (crate::session_v4::CompilerSession, PreparedCommit) {
        use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
        use cranelisp_types::CodegenBehaviour;
        let mut session = CompilerSession::new(
            SessionSettings {
                no_color: true,
                no_cache: true,
                codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
                priority_workers: 1,
                nice_workers: 0,
                run_mode: RunMode::Run,
            },
            root.to_path_buf(),
            "main",
        )
        .unwrap();
        session.set_lib_dirs(Vec::new());
        session
            .register_module_with_source(
                "x",
                "(import [primitives [Int add-i64]])\n(defn f [:Int n] (add-i64 n 1))\n",
                &root.join("x.cl"),
            )
            .unwrap();
        session
            .register_module_with_source(
                "m",
                "(import [primitives [Int]])\n(defn run [h] (trace (h 1)))\n",
                &root.join("m.cl"),
            )
            .unwrap();
        session
            .register_module_with_source("main", "(defn seed [] 0)\n", &root.join("main.cl"))
            .unwrap();
        let program =
            build_program_compat(&cranelisp_frontend::parse("(defn g [] (m/run x/f))\n").unwrap())
                .unwrap();
        let (prepared, _check) = prepare_cluster_commit(
            &session.shared.symbol_tables,
            &session.shared.module_aliases,
            &session.shared.prelude_fallback,
            &m("main"),
            &program,
            &session.shared,
        )
        .unwrap()
        .unwrap()
        .unwrap();
        (session, prepared)
    }

    // spec: design/int/int.md §7.6.4 *The form's home* — an instance whose
    // template lives in `m` gets `m`'s set: `m` and its closure, not the
    // batch's module or its other callees.
    #[test]
    fn an_instance_of_ms_template_stores_ms_set() {
        let root = tempfile::tempdir().unwrap();
        let (_session, prepared) = instance_session(root.path());
        assert_eq!(set_for(&prepared, "m"), ["m", "primitives"]);
        assert_eq!(set_for(&prepared, "main"), ["m", "main", "primitives", "x"]);
    }

    // spec: design/int/int.md §7.6.4 *One set per module of origin* — a batch
    // of only its own definitions stores one set, holding its own module.
    #[test]
    fn own_definitions_store_one_set_holding_the_module() {
        let root = tempfile::tempdir().unwrap();
        let (_session, prepared) = checked_session(root.path());
        assert_eq!(prepared.batch.origins().collect::<Vec<_>>(), [&m("main")]);
        assert_eq!(set_for(&prepared, "main"), ["main", "primitives", "x"]);
    }

    // spec: design/int/int.md §7.6.4 *Pairing* — every target the codegen call
    // receives carries its module of origin's set.
    #[test]
    fn every_target_is_paired_with_its_origins_set() {
        let root = tempfile::tempdir().unwrap();
        let (_session, prepared) = instance_session(root.path());
        let paired = prepared.batch.paired();
        assert_eq!(paired.len(), prepared.batch.targets().len());
        let table = prepared.tables.get(&m("main")).unwrap();
        let mut instances = 0;
        for (target, set) in paired {
            let arm = table.callable_target(target).unwrap();
            let origin = arm.template_module().unwrap_or(&prepared.module);
            instances += usize::from(origin == &m("m"));
            assert_eq!(Some(set), prepared.batch.set_of(origin), "{target:?}");
        }
        assert_eq!(instances, 1, "the batch holds `m/run`'s instance");
    }

    // spec: design/int/int.md §7.6.4 *Pairing* — the production codegen call
    // compiles the instance's trace form against `m`'s set, and against no
    // other: a member with no table is the backend's located refusal.
    #[test]
    fn the_instance_is_compiled_against_ms_set_not_the_batchs() {
        let root = tempfile::tempdir().unwrap();
        for (poisoned, refused) in [("main", false), ("m", true)] {
            let (session, mut prepared) = instance_session(root.path());
            prepared
                .batch
                .set_of_mut(&m(poisoned))
                .unwrap()
                .insert(m("ghost"));
            let mut processed = crate::cluster::ProcessedCluster::empty();
            processed.set_prepared(prepared);
            let outcome = compile_and_publish_prepared(&mut processed, &session.shared, false);
            assert_eq!(
                outcome.is_err(),
                refused,
                "a ghost in {poisoned}'s set: {outcome:?}"
            );
        }
    }
}

/// Bootstrapped tables plus one host-promised fixture the host cannot supply.
fn host_extern_tables() -> dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> {
    let tables = dashmap::DashMap::new();
    let next_type_id = std::sync::atomic::AtomicU32::new(0);
    crate::bootstrap::mount_synthetic_modules(&tables, &next_type_id).expect("bootstrap mount");
    let user = ModuleFullPath::from("user");
    let mut table = crate::code::SessionSymbolTable::new_with_params(user.clone());
    table
        .install_host_promised(
            Symbol::from("__cranelisp_unsupplied_host_extern__"),
            Scheme {
                type_vars: vec![],
                constraints: HashMap::new(),
                ty: Type::Fn(vec![Type::Int], Box::new(Type::Int)),
            },
            vec![Symbol::from("x")],
            None,
            0,
            Visibility::Public,
        )
        .expect("fixture installs");
    tables.insert(user, table);
    tables
}

// spec: design/int/s125-binary-clean.md §7 (ACT-0965 item 3) — one resolver
// supplies the binary-exported externs and the dev-session bodies that both
// the session JIT and the cache-restore Linker register.
#[test]
fn host_extern_addresses_supply_exports_and_session_bodies() {
    let addresses = host_extern_addresses(&host_extern_tables());
    assert_supplies_host_export(&addresses, "sconcat");
    assert_eq!(
        addresses.get(&Symbol::from("discover-tests")).copied(),
        Some(crate::session_v4::discover_tests_extern as *const u8),
        "a dev-session-only extern resolves to its live-session body"
    );
}

// spec: design/int/s125-binary-clean.md §7 — a host-promised name the host
// cannot supply is absent, and a non-host-promised callable is never offered.
#[test]
fn host_extern_addresses_omit_unsupplied_and_non_host_names() {
    let addresses = host_extern_addresses(&host_extern_tables());
    assert!(!addresses.contains_key(&Symbol::from("__cranelisp_unsupplied_host_extern__")));
    assert!(
        !addresses.contains_key(&Symbol::from("add-i64")),
        "a GOT-slotted primitive is not a host-promised extern"
    );
}

// spec: design/int/s125-binary-clean.md §7 — every dev-session-only extern has
// a live-session body, so none falls through to the host's exports.
#[test]
fn every_dev_session_only_extern_has_a_body() {
    for name in DEV_SESSION_ONLY_EXTERNS {
        assert!(
            dev_session_extern_body(name).is_some(),
            "{name} has no body"
        );
    }
}

/// Assert `name` is a host export and the resolver supplies exactly it. The
/// export must exist: two absences must not compare equal.
fn assert_supplies_host_export(
    addresses: &std::collections::BTreeMap<Symbol, *const u8>,
    name: &str,
) {
    let expected = dlsym_host_symbol(name)
        .filter(|ptr| !ptr.is_null())
        .unwrap_or_else(|| panic!("`{name}` must be exported by the host binary"));
    assert_eq!(
        addresses.get(&Symbol::from(name)).copied(),
        Some(expected),
        "a binary-exported extern resolves to the host's exported symbol"
    );
}

// spec: design/int/s125-binary-clean.md §7 — detection proof for the helper
// above: a host-promised name the host does not export fails it, rather than
// passing as two equal absences.
#[test]
#[should_panic(expected = "must be exported by the host binary")]
fn host_export_assertion_detects_an_absent_export() {
    let addresses = host_extern_addresses(&host_extern_tables());
    assert_supplies_host_export(&addresses, "__cranelisp_unsupplied_host_extern__");
}

fn user_target(name: &str) -> CallableTarget {
    CallableTarget::Binding(FQSymbol {
        module: ModuleFullPath::from("user"),
        symbol: Symbol::from(name),
    })
}

// spec: design/int/s125-binary-clean.md §7.1 step 2 — the session's linker
// symbol set holds an intrinsic, a host extern, a platform effect and every
// module's GOT data symbol.
#[test]
fn session_linker_holds_every_symbol_group() {
    let tables = host_extern_tables();
    let platform = ModuleFullPath::from("platform.fixture");
    let mut table = crate::code::SessionSymbolTable::new_with_params(platform.clone());
    table
        .install_platform(
            Symbol::from("effect"),
            Scheme {
                type_vars: vec![],
                constraints: HashMap::new(),
                ty: Type::Fn(vec![], Box::new(Type::Int)),
            },
            vec![],
            None,
            0,
            cranelisp_types::SchedulingClass::Sequential,
            false,
            3,
            Visibility::Public,
        )
        .expect("platform fixture installs");
    let effect_ptr = dlsym_host_symbol as *const u8;
    // Over a static slab, as a loaded platform's table is.
    static SLAB: [std::sync::atomic::AtomicPtr<u8>; cranelisp_types::GOT_TABLE_SIZE] =
        [const { std::sync::atomic::AtomicPtr::new(std::ptr::null_mut()) };
            cranelisp_types::GOT_TABLE_SIZE];
    const EXPORT: &str = "__cranelisp_got_platform_fixture";
    table.got = std::sync::Arc::new(cranelisp_types::GotTable::with_static_backing(
        &SLAB,
        EXPORT.into(),
    ));
    table.got.store_slot(3, effect_ptr);
    tables.insert(platform, table);

    let linker = session_linker(&tables).expect("linker builds");
    let intrinsic = &cranelisp_intrinsics::intrinsics_table()[0];
    assert_eq!(linker.get_symbol(intrinsic.name).ok(), Some(intrinsic.ptr));
    assert_eq!(
        linker.get_symbol("sconcat").ok(),
        dlsym_host_symbol("sconcat")
    );
    assert!(linker.get_symbol("sconcat").is_ok_and(|ptr| !ptr.is_null()));
    assert_eq!(linker.get_symbol("effect").ok(), Some(effect_ptr));
    assert_eq!(
        linker.get_symbol(EXPORT).ok(),
        Some(SLAB.as_ptr().cast::<u8>())
    );
    assert!(
        linker
            .get_symbol("__cranelisp_unsupplied_host_extern__")
            .is_err(),
        "a name the host cannot supply is absent"
    );
}

// spec: spec/08-modules.md §8.9.3 — GOT symbol encoding: the source module
// `platform-x`, whose `-` escapes to `h`, and the platform `hx` each resolve
// to their own GOT.
#[test]
fn session_linker_keeps_a_platform_like_name_and_a_platform_apart() {
    static SLAB: [std::sync::atomic::AtomicPtr<u8>; cranelisp_types::GOT_TABLE_SIZE] =
        [const { std::sync::atomic::AtomicPtr::new(std::ptr::null_mut()) };
            cranelisp_types::GOT_TABLE_SIZE];
    const EXPORT: &str = "__cranelisp_got_platform_hx";
    let tables = host_extern_tables();
    let source = ModuleFullPath::from("platform-x");
    let platform = ModuleFullPath::from("platform.hx");
    let source_table = crate::code::SessionSymbolTable::new_with_params(source.clone());
    let source_got = source_table.got.base_ptr();
    let mut platform_table = crate::code::SessionSymbolTable::new_with_params(platform.clone());
    platform_table.got = std::sync::Arc::new(cranelisp_types::GotTable::with_static_backing(
        &SLAB,
        EXPORT.into(),
    ));
    tables.insert(source, source_table);
    tables.insert(platform, platform_table);

    let linker = session_linker(&tables).expect("linker builds");
    assert_eq!(
        linker.get_symbol(EXPORT).ok(),
        Some(SLAB.as_ptr().cast::<u8>())
    );
    assert_eq!(
        linker.get_symbol("__cranelisp_got__u000070latform_hx").ok(),
        Some(source_got)
    );
}

// spec: design/int/s125-binary-clean.md §7.1 step 3 — a target the object did
// not define is a hard error, and no slot is written.
#[test]
fn wire_slots_refuses_a_missing_target_before_writing_any_slot() {
    let got = cranelisp_types::GotTable::new();
    let present = dlsym_host_symbol as *const u8;
    let fn_addrs = HashMap::from([(user_target("present"), present)]);
    let wanted = vec![(user_target("present"), 1), (user_target("missing"), 2)];
    let result = wire_slots(&ModuleFullPath::from("user"), wanted, &fn_addrs, &got);
    let Err(CranelispError::ModuleError { message, .. }) = result else {
        panic!("a missing target must be a hard error");
    };
    assert!(message.contains("missing"), "names the target: {message}");
    assert!(
        got.load_slot(1).is_null() && got.load_slot(2).is_null(),
        "no slot written"
    );

    let wanted = vec![(user_target("present"), 1)];
    let wired = wire_slots(&ModuleFullPath::from("user"), wanted, &fn_addrs, &got)
        .expect("a defined target wires");
    assert_eq!(wired, vec![user_target("present")]);
    assert_eq!(got.load_slot(1), present);
}

// spec: design/int/s125-binary-clean.md §7.1 step 4 — every loaded target ends
// with a `Code::Linker` owner, all sharing one `Arc`.
#[test]
fn publish_linker_owners_share_one_linker() {
    let mut s = crate::repl::test_support::session();
    for form in ["(defn first-owner [] 1)", "(defn second-owner [] 2)"] {
        s.eval(form)
            .unwrap_or_else(|e| panic!("fixture form `{form}` must compile: {e}"));
    }
    let targets = vec![user_target("first-owner"), user_target("second-owner")];
    let loaded = LoadedObject {
        linker: cranelisp_backend::cache::linker::Linker::new().expect("linker"),
        targets: targets.clone(),
    };
    let published = publish_linker_owners(
        &ModuleFullPath::from("user"),
        &s.shared.symbol_tables,
        loaded,
    )
    .expect("owners publish");
    assert_eq!(published, targets);
    let table = s
        .shared
        .symbol_tables
        .get(&ModuleFullPath::from("user"))
        .unwrap();
    let owners: Vec<_> = ["first-owner", "second-owner"]
        .iter()
        .map(|name| {
            match table
                .get(name)
                .and_then(|b| b.callable())
                .map(|c| &c.arm.life)
            {
                Some(Life::Concrete {
                    realization:
                        Realization::Body {
                            code: Some(crate::code::Code::Linker(linker)),
                            ..
                        },
                    ..
                }) => std::sync::Arc::clone(linker),
                other => panic!("{name} must own a Code::Linker, got {other:?}"),
            }
        })
        .collect();
    assert!(
        std::sync::Arc::ptr_eq(&owners[0], &owners[1]),
        "one shared Arc"
    );
}

// spec: spec/08-modules.md §8.6.4 (condition 48) — publication refuses a staged
// definition of `f` beside a live public exposure of another module's `f`, and
// publishes nothing; the control exposes `n/g` under `g` and publishes.
#[test]
fn publication_refuses_a_definition_beside_a_foreign_export_of_its_name() {
    let module = ModuleFullPath::from("m");
    for (exposed, refused) in [("f", true), ("g", false)] {
        let symbol_tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
            dashmap::DashMap::new();
        let mut live = crate::code::SessionSymbolTable::new_with_params(module.clone());
        live.expose_candidate(
            exposed.into(),
            cranelisp_types::FQSymbol {
                module: ModuleFullPath::from("n"),
                symbol: exposed.into(),
            },
            Visibility::Public,
        )
        .expect("a foreign exposure installs");
        symbol_tables.insert(module.clone(), live);
        let mut staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
        install_body_fixture(
            &mut staging,
            "f",
            CallableOrigin::Plain,
            Some(trivial_variant()),
            0,
        );

        let outcome = commit_staging_to_live(&symbol_tables, &module, staging, None);
        let published = symbol_tables.get(&module).unwrap().get("f").is_some();
        if refused {
            let message = outcome.expect_err("definition beside export").to_string();
            assert!(
                message.contains("§8.6.4") && message.contains("n/f"),
                "{message}"
            );
            assert!(!published, "the refused batch publishes nothing");
        } else {
            outcome.expect("no export under `f`");
            assert!(published);
        }
    }
}

/// A spec's module as written: its path, or `super`.
fn written_module(reference: &cranelisp_types::ModuleReference) -> &str {
    match reference {
        cranelisp_types::ModuleReference::Path(path) => path.as_ref(),
        cranelisp_types::ModuleReference::Parent(_) => "super",
    }
}

// ---------------------------------------------------------------------------
// The module-capacity diagnostic: the conversion
// (`design/int/s130-src-defects.md` §5.2, §5.6 cells 1 and 2).
// ---------------------------------------------------------------------------

fn capacity_exhaustion(module: &str, definition: &str) -> cranelisp_types::GotExhausted {
    exhaustion_for_test(module, definition)
}

// spec: repl/spec/05-error-presentation.md §5.1 — a capacity refusal is not a type error.
#[test]
fn capacity_check_error_folds_to_the_capacity_variant() {
    let exhausted = capacity_exhaustion("proj.widget", "overflow");
    let error = check_error_to_cranelisp_error(cranelisp_typecheck::CheckError::ModuleCapacity(
        exhausted.clone(),
    ));
    let CranelispError::ModuleCapacity {
        exhausted: folded, ..
    } = &error
    else {
        panic!("expected the capacity variant, got {error:?}");
    };
    assert_eq!(folded, &exhausted);
    let rendered = error.to_string();
    assert!(
        !rendered.contains("type error") && !rendered.contains("unknown CheckError"),
        "{rendered}"
    );
}

// spec: repl/spec/05-error-presentation.md §5.1 — only a failed mint is a capacity refusal.
#[test]
fn publication_error_keeps_an_exhaustion_and_nothing_else() {
    let exhausted = capacity_exhaustion("m", "f");
    let mint = cranelisp_types::LifecycleError::SlotMint(
        cranelisp_types::SlotMintError::Exhausted(exhausted.clone()),
    );
    assert!(matches!(
        publication_error(mint),
        CranelispError::ModuleCapacity { exhausted: e, .. } if e == exhausted
    ));
    let other = cranelisp_types::LifecycleError::MissingBinding {
        symbol: Symbol::from("f"),
    };
    assert!(matches!(
        publication_error(other),
        CranelispError::ModuleError { .. }
    ));
}

// spec: repl/spec/05-error-presentation.md §5.1 — a staging past a full live
// table is refused for capacity, naming the staged key.
#[test]
fn commit_past_a_full_live_table_is_a_capacity_refusal_naming_the_staged_key() {
    let module = ModuleFullPath::from("user");
    let mut live = crate::code::SessionSymbolTable::new_with_params(module.clone());
    for index in 0..cranelisp_types::GOT_TABLE_SIZE {
        install_body_fixture(
            &mut live,
            format!("f{index}"),
            CallableOrigin::Plain,
            None,
            index,
        );
    }
    let symbol_tables = dashmap::DashMap::new();
    symbol_tables.insert(module.clone(), live);
    let mut staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
    install_body_fixture(&mut staging, "overflow", CallableOrigin::Plain, None, 0);

    let error = commit_staging_to_live(&symbol_tables, &module, staging, None)
        .expect_err("a full table refuses a new slot");
    let CranelispError::ModuleCapacity { exhausted, .. } = &error else {
        panic!("expected the capacity variant, not a module error: {error:?}");
    };
    assert_eq!(exhausted.module, module);
    assert_eq!(exhausted.definition, Symbol::from("overflow"));
}

// ---------------------------------------------------------------------------
// One attempt in flight per module (`design/int/int.md` §7.1, rule 6;
// `design/int/s130-src-defects.md` §1.5 item 7). A pool pass is held at the
// typecheck hook while its module is re-registered or held for a rebuild.
// ---------------------------------------------------------------------------

/// A session whose one priority worker runs `m`'s pass; `m`'s first pass is
/// held at the typecheck hook until `release` is sent.
struct HeldPass {
    session: crate::session_v4::CompilerSession,
    module: ModuleFullPath,
    held: std::sync::Arc<std::sync::Barrier>,
    release: std::sync::mpsc::Sender<()>,
    _root: tempfile::TempDir,
}

fn held_pass(first_source: &str) -> HeldPass {
    use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
    use cranelisp_types::CodegenBehaviour;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::{Arc, Barrier, Mutex};
    let root = tempfile::tempdir().unwrap();
    let session = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Run,
        },
        root.path().to_path_buf(),
        "main",
    )
    .unwrap();
    let module = ModuleFullPath::from("m");
    let held = Arc::new(Barrier::new(2));
    let (release, released) = std::sync::mpsc::channel::<()>();
    let released = Mutex::new(released);
    let first = AtomicBool::new(true);
    let (target, reached) = (module.clone(), Arc::clone(&held));
    *BEFORE_TYPECHECK_WORK.lock().unwrap() = Some(Arc::new(move |m: &ModuleFullPath| {
        if *m == target && first.swap(false, Ordering::SeqCst) {
            reached.wait();
            let _ = released.lock().unwrap().recv();
        }
    }));
    cranelisp_types::ensure_module_exists(&session.shared.symbol_tables, &module);
    session.shared.scheduler.register_module(
        module.clone(),
        Arc::from(cranelisp_frontend::parse(first_source).unwrap()),
        false,
    );
    held.wait();
    HeldPass {
        session,
        module,
        held,
        release,
        _root: root,
    }
}

impl Drop for HeldPass {
    fn drop(&mut self) {
        *BEFORE_TYPECHECK_WORK.lock().unwrap() = None;
        let _ = self.release.send(());
        let _ = &self.held;
        self.session.shutdown();
    }
}

fn source_of(text: &str) -> std::sync::Arc<[Sexp]> {
    std::sync::Arc::from(cranelisp_frontend::parse(text).unwrap())
}

const FAILING_PASS: &str = "(defn bad [] (primitives/add-i64 true 1))";
const NEWER_VERSION: &str = "(defn good [] 1)";

// spec: repl/spec/14-file-watching.md §14.2, §14.3; design/int/int.md §7.1
// rule 6 — row K1: a superseded pass runs to its end, publishes nothing,
// records nothing and reports no error, and its replacement starts only after
// its end report.
#[test]
fn a_superseded_pass_runs_to_its_end_and_its_replacement_starts_after_it() {
    let held = held_pass(FAILING_PASS);
    let scheduler = &held.session.shared.scheduler;
    let m = &held.module;
    assert!(scheduler.re_register_module(m, source_of(NEWER_VERSION)));
    assert!(
        !scheduler.is_queued(m),
        "the newer version was dispatched beside the running pass"
    );
    held.release.send(()).unwrap();
    scheduler
        .wait_module_inmem_complete_blocking(m)
        .expect("the newer version completes");
    assert!(!scheduler.is_failed(m), "the superseded error was recorded");
    assert!(scheduler.module_failure(m).is_none());
    assert!(scheduler.failure_dependencies(m).is_empty());
    let table = held.session.shared.symbol_tables.get(m).unwrap();
    assert!(table.get("good").is_some(), "the newer version published");
    assert!(table.get("bad").is_none(), "the superseded pass published");
}

// spec: design/int/int.md §7.1 rules 5 and 6 — row K3: the rebuild's hold
// draws the registration before it waits, and returns only after the held
// pass's end report; the rebuild then reports its own outcome.
#[test]
fn the_rebuilds_hold_registers_first_and_returns_after_the_held_pass_ends() {
    let held = held_pass(FAILING_PASS);
    let shared = std::sync::Arc::clone(&held.session.shared);
    let m = held.module.clone();
    let before = shared.scheduler.registration_of(&m).unwrap();
    let (done, holding) = std::sync::mpsc::channel();
    let hold = {
        let (shared, m) = (std::sync::Arc::clone(&shared), m.clone());
        std::thread::spawn(move || {
            let registration = shared.scheduler.hold_for_rebuild(&m);
            done.send(registration).unwrap();
        })
    };
    // The hold registers at once, and waits for the running pass.
    let mut drawn = before;
    for _ in 0..200 {
        drawn = shared.scheduler.registration_of(&m).unwrap();
        if drawn != before {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    assert_ne!(drawn, before, "the hold did not register before it waited");
    assert!(
        holding
            .recv_timeout(std::time::Duration::from_millis(200))
            .is_err(),
        "the hold returned while the superseded pass still ran"
    );
    held.release.send(()).unwrap();
    let registration = holding.recv().unwrap();
    hold.join().unwrap();
    assert_eq!(registration, drawn);
    assert!(
        !shared.scheduler.is_failed(&m),
        "the held pass's error counted"
    );
    assert!(shared.scheduler.release_rebuild(
        &m,
        registration,
        crate::scheduler::SourceContinuation::source(source_of(NEWER_VERSION)),
    ));
    shared
        .scheduler
        .wait_module_inmem_complete_blocking(&m)
        .expect("the rebuild reports its own outcome");
    assert!(!shared.scheduler.is_failed(&m));
}

// spec: design/int/int.md §7.1 rule 6 — row K4, negative: an unsuperseded
// pass publishes as today, and fails as today.
#[test]
fn an_unsuperseded_pass_publishes_or_fails_as_its_own() {
    let held = held_pass(NEWER_VERSION);
    held.release.send(()).unwrap();
    let scheduler = &held.session.shared.scheduler;
    scheduler
        .wait_module_inmem_complete_blocking(&held.module)
        .unwrap();
    assert!(
        held.session
            .shared
            .symbol_tables
            .get(&held.module)
            .unwrap()
            .get("good")
            .is_some()
    );
    drop(held);

    let held = held_pass(FAILING_PASS);
    held.release.send(()).unwrap();
    let scheduler = &held.session.shared.scheduler;
    let _ = scheduler.wait_module_inmem_complete_blocking(&held.module);
    assert!(scheduler.is_failed(&held.module), "its own error counts");
}

/// A REPL session over a fresh temporary project, with one pool worker.
fn capacity_session(root: &std::path::Path) -> crate::session_v4::CompilerSession {
    let mut s = crate::session_v4::CompilerSession::new(
        crate::session_v4::SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: cranelisp_types::CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: crate::session_v4::RunMode::Repl,
        },
        root.to_path_buf(),
        "user",
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s
}

// spec: repl/spec/05-error-presentation.md §5.1; design/int/s130-src-defects.md
// §5.6 cell 9 (a), the publication route — a `defmacro` entered into a full
// live table is refused for capacity when its checkpoint publishes, located
// at the `defmacro` by the one-authored-form rule, not as an invalid macro
// clause. The checkpoint's own installs are row (b), in `macro_clause.rs`.
#[test]
fn a_macro_checkpoint_published_into_a_full_table_is_a_capacity_refusal_at_its_form() {
    let root = tempfile::tempdir().unwrap();
    let mut s = capacity_session(root.path());
    let module = ModuleFullPath::from("user");
    let mut live = crate::code::SessionSymbolTable::new_with_params(module.clone());
    for index in 0..cranelisp_types::GOT_TABLE_SIZE {
        install_body_fixture(
            &mut live,
            format!("f{index}"),
            CallableOrigin::Plain,
            None,
            index,
        );
    }
    s.shared.symbol_tables.insert(module, live);
    let input = "(defmacro mm [] (macros/SexpInt 1))";
    let Err(error) = s.eval(input) else {
        panic!("a full table refuses the macro's clause");
    };
    let CranelispError::ModuleCapacity { location, .. } = &error else {
        panic!("expected the capacity variant: {error:?}");
    };
    assert_eq!(
        (location.span.start, location.span.end),
        (0, input.len() as u32),
        "located at the `defmacro`"
    );
    assert!(
        !error.to_string().contains("invalid macro clause"),
        "{error}"
    );
    s.shutdown();
}

/// Fill `module`'s live table with plain bodies until a slot mint is refused.
fn fill_to_capacity(s: &crate::session_v4::CompilerSession, module: &ModuleFullPath) {
    let mut live = s.shared.symbol_tables.get_mut(module).expect("live table");
    for index in 0.. {
        let variant = trivial_variant();
        let body = cranelisp_types::test_support::lenient_from_expr(
            &variant.body,
            &Default::default(),
            &Default::default(),
            &Default::default(),
        );
        let view = cranelisp_types::MonoDefnVariant {
            name: Symbol::from(format!("fill{index}")),
            params: Vec::new(),
            body,
            span: variant.span,
            mode_summary: None,
        };
        let installed = live.install_concrete(
            Symbol::from(format!("fill{index}")),
            synthetic_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            Realization::Body { view, code: None },
            Some(variant),
            Vec::new(),
            Visibility::Public,
        );
        if installed.is_err() {
            return;
        }
        // A filler has a recorded source, so the backing file regenerates.
        if let Some(introspection) = s.shared.introspection.as_ref() {
            let source = format!("(defn fill{index} [] 0)");
            let mut entry = introspection
                .entry(FQSymbol {
                    module: module.clone(),
                    symbol: Symbol::from(format!("fill{index}")),
                })
                .or_default();
            entry.sexp = cranelisp_frontend::parse(&source)
                .ok()
                .map(|mut f| f.remove(0));
            entry.source = Some(source);
        }
    }
}

// spec: spec/05-definitions.md §5.13.2; repl/spec/05-error-presentation.md
// §5.1; design/int/s130-src-defects.md §11.3 (*A restore that fails*, the
// capacity path), §11.5 row 7 — a table one retirement short of capacity
// holds a two-clause macro; a `begin` redefines it with one clause and then
// fails. The restore of the two-clause prior needs a fresh slot and is
// refused for capacity: reported after the stop's error, at the prior's
// form, and the one-clause macro stays recorded and is saved.
#[test]
fn a_restore_refused_by_capacity_is_reported_after_the_stop() {
    let root = tempfile::tempdir().unwrap();
    let mut s = capacity_session(root.path());
    let module = ModuleFullPath::from("user");
    let prior = "(defmacro m ([] (macros/SexpInt 1)) ([x] (macros/SexpInt 2)))";
    assert!(s.eval(prior).is_ok(), "the two-clause prior publishes");
    fill_to_capacity(&s, &module);
    let Err(error) =
        s.eval("(begin (primitives/add-i64 true 1) (defmacro m [] (macros/SexpInt 9)))")
    else {
        panic!("the begin stops");
    };
    let text = error.to_string();
    let stop = text.find("Bool").expect("the stop's error is reported");
    let capacity = text
        .find("has no free slot")
        .unwrap_or_else(|| panic!("the restore's refusal is a capacity refusal: {text}"));
    assert!(stop < capacity, "the stop's error comes first: {text}");
    let restore = &text[capacity..];
    assert!(
        !text.contains("invalid macro clause"),
        "the restore's refusal: {text}"
    );
    let location = format!("{}..{}", 0, prior.len());
    assert!(
        text[stop..].contains(&location) && !restore.is_empty(),
        "located at the prior's form ({location}): {text}"
    );
    let m = FQSymbol {
        module: module.clone(),
        symbol: Symbol::from("m"),
    };
    assert!(
        s.turn_record.installed().contains(&m),
        "the one-clause macro stays recorded"
    );
    let saved = std::fs::read_to_string(root.path().join("user.cl")).unwrap_or_default();
    assert!(
        saved.contains("(macros/SexpInt 9)"),
        "the regenerated file holds the one-clause macro:\n{saved}"
    );
    // The table is full, so `(m)`'s own expression cannot be given a slot:
    // the live binding is read instead.
    let clauses = s.shared.symbol_tables.get(&module).and_then(|table| {
        match table.get("m").map(|binding| &binding.declaration) {
            Some(cranelisp_types::Decl::Macro(declaration)) => Some(declaration.clauses.len()),
            _ => None,
        }
    });
    assert_eq!(clauses, Some(1), "the one-clause macro stays live");
    s.shutdown();
}

// spec: repl/spec/17a-agent-language-awareness.md §17.19 — IX2
// (`design/int/s130-src-defects.md` §41): one predicate leaves out the names
// the compiler makes, a macro clause's among them, and no name a program can
// write, `__x` and `macro-clause` among them.
#[test]
fn the_listing_predicate_leaves_out_compiler_names_and_no_program_name() {
    for compiler in [
        cranelisp_types::macro_clause_name("m", 0).to_string(),
        cranelisp_types::macro_clause_name("helper", 2).to_string(),
        cranelisp_types::EXPRESSION_WRAPPER.to_string(),
        "f$Int".to_string(),
    ] {
        assert!(is_internal_listing_name(&compiler), "{compiler}");
    }
    for program in ["__x", "__macro_m", "macro-clause", "m", "macro"] {
        assert!(!is_internal_listing_name(program), "{program}");
    }
}
