// spec: design/int/int.md §7.6 — the dependency record's edge set and the
// settled-state builder (S122 CL-D). Session state is constructed directly;
// the real restore path that stores a restored member's record is observed
// e2e by `tests/cache.rs` CL-C.

use std::collections::HashSet;
use std::sync::Arc;

use cranelisp_types::{ImportNames, ModuleName, Span, Visibility};

use super::*;
use crate::cache::{ObjectCache, RestorableMeta};
use crate::session_setup::CacheState;

fn m(path: &str) -> ModuleFullPath {
    ModuleFullPath::from(path)
}

fn import(target: &str, alias: Option<&str>, names: ImportNames) -> ImportSpec {
    ImportSpec {
        module: cranelisp_types::ModuleReference::Path(m(target)),
        alias: alias.map(ModuleName::from),
        names,
        span: Span::SYNTHETIC,
    }
}

fn named_import(target: &str) -> ImportSpec {
    import(
        target,
        None,
        ImportNames::Specific(vec![crate::imports::plain_entry("f")]),
    )
}

fn reexport(target: &str) -> ExportSpec {
    ExportSpec {
        module: cranelisp_types::ModuleReference::Path(m(target)),
        alias: None,
        names: ImportNames::Glob,
        span: Span::SYNTHETIC,
    }
}

fn child(name: &str) -> ModDecl {
    ModDecl {
        name: ModuleName::from(name),
        visibility: Visibility::Private,
        inline_body: None,
        span: Span::SYNTHETIC,
    }
}

fn edges_of(
    imports: &[ImportSpec],
    exports: &[ExportSpec],
    children: &[ModDecl],
    fallback: bool,
) -> Vec<String> {
    let ModuleEdges(edges, _) =
        ModuleEdges::of_declarations(&m("m"), imports, exports, children, fallback);
    edges.into_iter().map(|edge| edge.to_string()).collect()
}

fn record_of(outcome: RecordOutcome) -> Vec<(String, String)> {
    let RecordOutcome::Settled(record) = outcome else {
        panic!("expected a settled record, got {outcome:?}");
    };
    record
        .members()
        .map(|(member, hash)| (member.to_string(), hash.to_string()))
        .collect()
}

// ---------------------------------------------------------------------------
// Edge kinds
// ---------------------------------------------------------------------------

#[test]
fn every_edge_kind_is_a_member() {
    let cases: [(&str, Vec<String>, &str); 3] = [
        (
            "named import",
            edges_of(&[named_import("d")], &[], &[], false),
            "d",
        ),
        (
            "re-export target",
            edges_of(&[], &[reexport("d")], &[], false),
            "d",
        ),
        (
            "prelude with the fallback bit",
            edges_of(&[], &[], &[], true),
            "prelude",
        ),
    ];
    for (kind, edges, expected) in cases {
        assert_eq!(edges, [expected], "{kind}");
    }
}

// spec: spec/08-modules.md §8.11.2.1; design/int/s130-src-defects.md §29 — a
// declared child is no edge by its declaration, and is one by an import.
#[test]
fn a_declared_child_is_an_edge_by_its_use_alone() {
    let kid = [child("kid")];
    assert_eq!(edges_of(&[], &[], &kid, false), [""; 0]);
    assert_eq!(
        edges_of(&[named_import("m.kid")], &[], &kid, false),
        ["m.kid"]
    );
}

// spec: spec/08-modules.md §8.11.2.1 — a bare import or re-export target
// names the top-level `q` beside `(mod q)`; undeclared, the target is the
// same `q`.
#[test]
fn bare_target_is_an_edge_to_the_top_level_module() {
    let declared = edges_of(&[named_import("q")], &[reexport("q")], &[child("q")], false);
    assert_eq!(declared, ["q"], "declared `(mod q)`");
    let undeclared = edges_of(&[named_import("q")], &[reexport("q")], &[], false);
    assert_eq!(undeclared, ["q"], "no `(mod q)`");
}

#[test]
fn prelude_is_not_an_edge_when_the_fallback_bit_is_clear() {
    assert!(
        edges_of(&[named_import("d")], &[], &[], false)
            .iter()
            .all(|edge| edge != "prelude")
    );
}

#[test]
fn compiler_owned_modules_and_the_module_itself_are_not_edges() {
    let edges = edges_of(
        &[
            named_import("primitives"),
            named_import("macros"),
            named_import("platform.io"),
            named_import("m"),
        ],
        &[reexport("primitives")],
        &[],
        false,
    );
    assert!(edges.is_empty(), "{edges:?}");
}

// ---------------------------------------------------------------------------
// Builder over session state
// ---------------------------------------------------------------------------

/// Session state with caching enabled and no modules loaded.
struct Session {
    shared: crate::session_v4::SharedState,
    _cache_dir: tempfile::TempDir,
}

impl Session {
    fn new() -> Self {
        use std::sync::Mutex;
        use std::sync::atomic::{AtomicBool, AtomicU32};
        let cache_dir = tempfile::tempdir().unwrap();
        let cache = ObjectCache::new(
            Some(cache_dir.path().to_path_buf()),
            Some(CacheState::new(cache_dir.path().to_path_buf())),
        );
        let shared = crate::session_v4::SharedState {
            this: std::sync::Weak::new(),
            parked_shell_homes: Default::default(),
            scheduler: crate::scheduler::CompileScheduler::new(),
            project_root: PathBuf::new(),
            lib_dirs: Mutex::new(Vec::new()),
            platform_dirs: Mutex::new(Vec::new()),
            module_aliases: cranelisp_types::ModuleAliases::default(),
            prelude_fallback: cranelisp_typecheck::PreludeFallback::default(),
            declared_exports: crate::imports::DeclaredExports::default(),
            cache: Arc::new(cache),
            promote_nice_workers: AtomicBool::new(false),
            file_to_module: Mutex::new(HashMap::new()),
            recorded_sources: dashmap::DashMap::new(),
            symbol_tables: dashmap::DashMap::new(),
            next_type_id: AtomicU32::new(0),
            typecheck_products: dashmap::DashMap::new(),
            kept_dlls: Mutex::new(Vec::new()),
            owed_platform_releases: Default::default(),
            platform_interfaces: Default::default(),
            introspection: None,
            importable_indices: crate::session_v4::ImportableIndices::default(),
            retained_code: Mutex::new(Vec::new()),
            owed_trace_recompiles: Default::default(),
            fresh_jit_drop_glues: dashmap::DashMap::new(),
            run_mode: crate::session_v4::RunMode::Run,
            entry_module: cranelisp_types::ModuleFullPath::from("user"),
            entered_forms: std::sync::atomic::AtomicU64::new(0),
            test_runner_state: Box::new(crate::session_v4::TestRunnerState::stub()),
        };
        Session {
            shared,
            _cache_dir: cache_dir,
        }
    }

    fn install_table(&self, module: &str, imports: &[&str]) {
        let mut table = SessionSymbolTable::new_with_params(m(module));
        table.imports = imports.iter().map(|target| named_import(target)).collect();
        self.shared.symbol_tables.insert(m(module), table);
    }

    /// A fresh registration whose typecheck has completed.
    fn fresh(&self, module: &str, hash: &str, imports: &[&str]) {
        self.install_table(module, imports);
        drop(
            self.shared
                .scheduler
                .register_module_cached(m(module), HashSet::new(), Vec::new()),
        );
        self.shared.scheduler.end_restore(&m(module), &Ok(()));
        self.shared.cache.record_source_hash(
            &crate::scheduler::OpenGeneration::detached(&m(module)),
            hash.to_string(),
        );
    }

    /// A cache restore that validated under `record`; its table's imports
    /// are deliberately unloaded, so walking them would be unsettled.
    fn restored(&self, module: &str, hash: &str, record: &[(&str, &str)]) {
        self.install_table(module, &["never-loaded"]);
        drop(
            self.shared
                .scheduler
                .register_module_cached(m(module), HashSet::new(), Vec::new()),
        );
        self.shared.scheduler.end_restore(&m(module), &Ok(()));
        let record = DependencyRecord(
            record
                .iter()
                .map(|(member, hash)| (m(member), hash.to_string()))
                .collect(),
        );
        self.shared
            .cache
            .record_cache_hit(&m(module), hash.to_string(), record);
    }

    fn build(&self, module: &str, imports: &[&str]) -> RecordOutcome {
        let imports: Vec<ImportSpec> = imports.iter().map(|target| named_import(target)).collect();
        build_dependency_record(
            &self.shared,
            &m(module),
            ModuleEdges::of_declarations(&m(module), &imports, &[], &[], false),
        )
    }
}

/// The derivation key of a walked member whose live table assigns no slot.
fn key(source_hash: &str) -> String {
    AuthoredSlotLayout(BTreeMap::new()).derivation_key(source_hash)
}

fn pairs(expected: &[(&str, &str)]) -> Vec<(String, String)> {
    expected
        .iter()
        .map(|(member, hash)| (member.to_string(), hash.to_string()))
        .collect()
}

#[test]
fn fresh_chain_records_the_transitive_member() {
    let session = Session::new();
    session.fresh("e", "hash-e", &[]);
    session.fresh("d", "hash-d", &["e"]);
    assert_eq!(
        record_of(session.build("m", &["d"])),
        pairs(&[("d", &key("hash-d")), ("e", &key("hash-e"))])
    );
}

// spec: design/int/s130-src-defects.md §7.2 — the builder records a platform
// a fresh member declares, keyed by its published interface, with the
// platform's signature module; a platform with no published interface leaves
// the record unsettled.
#[test]
fn a_platform_member_is_keyed_by_its_published_interface() {
    let session = Session::new();
    session.fresh("sig", "hash-sig", &[]);
    session.fresh("a", "hash-a", &[]);
    session
        .shared
        .symbol_tables
        .get_mut(&m("a"))
        .unwrap()
        .platforms
        .push(cranelisp_types::PlatformSpec {
            name: "p".to_string(),
            span: cranelisp_types::Span::SYNTHETIC,
        });
    assert_eq!(
        session.build("m", &["a"]),
        RecordOutcome::Unsettled {
            member: m("platform.p")
        },
        "a platform with no published interface"
    );
    session.shared.platform_interfaces.publish_for_test(
        m("platform.p"),
        "platform:k",
        vec![m("sig")],
    );
    assert_eq!(
        record_of(session.build("m", &["a"])),
        pairs(&[
            ("a", &key("hash-a")),
            ("platform.p", "platform:k"),
            ("sig", &key("hash-sig")),
        ])
    );
}

// spec: design/int/s130-src-defects.md §7.1, §7.2 — a platform member's
// current key is the interface the session published for it, read before any
// file resolution: equal to the same key, different from another, and none
// when the session holds no platform of that name.
#[test]
fn a_platform_members_current_key_is_its_published_interface() {
    let root = tempfile::tempdir().unwrap();
    let tables = dashmap::DashMap::new();
    let cache = ObjectCache::new(None, None);
    let platforms = crate::platform::PlatformInterfaces::default();
    let manifest = cranelisp_backend::cache::manifest::CacheManifest::new_for_host();
    let current = |platforms: &crate::platform::PlatformInterfaces| {
        let sources = ModuleSources::new(root.path(), &[], &tables, &cache, platforms);
        ValidityQuery::new(&manifest, &sources).current_key(&m("platform.p"))
    };
    assert_eq!(current(&platforms), None, "no platform published");
    platforms.publish_for_test(m("platform.p"), "platform:one", Vec::new());
    assert_eq!(current(&platforms).as_deref(), Some("platform:one"));
    platforms.publish_for_test(m("platform.p"), "platform:two", Vec::new());
    assert_eq!(
        current(&platforms).as_deref(),
        Some("platform:two"),
        "a reload replaces the key"
    );
}

// spec: design/int/s130-src-defects.md §19.3 — a record that names
// `platform.x` by a source key misses: the path names no source module, so
// the member has no key. The same record over `plat.x` validates.
#[test]
fn a_record_naming_a_source_module_under_platform_misses() {
    const SOURCE: &str = "(defn f [] 5)";
    let root = tempfile::tempdir().unwrap();
    let tables = dashmap::DashMap::new();
    let cache = ObjectCache::new(None, None);
    let platforms = crate::platform::PlatformInterfaces::default();
    for (directory, validates) in [("platform", false), ("plat", true)] {
        std::fs::create_dir(root.path().join(directory)).unwrap();
        std::fs::write(root.path().join(directory).join("x.cl"), SOURCE).unwrap();
        let member = m(&format!("{directory}.x"));
        tables.insert(
            member.clone(),
            SessionSymbolTable::new_with_params(member.clone()),
        );
        let hash = cranelisp_backend::cache::manifest::hash_source(SOURCE);
        let key = AuthoredSlotLayout::of(&tables.get(&member).unwrap()).derivation_key(&hash);
        let mut manifest = cranelisp_backend::cache::manifest::CacheManifest::new_for_host();
        manifest.upsert_module(
            &m("a"),
            "hash-a".to_string(),
            std::collections::HashMap::from([(member.to_string(), key)]),
        );
        let sources = ModuleSources::new(root.path(), &[], &tables, &cache, &platforms);
        assert_eq!(
            ValidityQuery::new(&manifest, &sources)
                .validate_entry(&m("a"), "hash-a")
                .is_some(),
            validates,
            "{directory}.x"
        );
    }
}

#[test]
fn restored_member_contributes_its_stored_record_without_walking_its_table() {
    let session = Session::new();
    session.restored("d", "hash-d", &[("e", "hash-e")]);
    assert_eq!(
        record_of(session.build("m", &["d"])),
        pairs(&[("d", &key("hash-d")), ("e", "hash-e")])
    );
}

#[test]
fn hashes_are_the_versions_this_session_loaded() {
    let session = Session::new();
    // `e` reaches `m` both directly (loaded fresh) and through restored `d`'s
    // record; the loaded version wins, and no file is read to decide it.
    session.fresh("e", "loaded-e", &[]);
    session.restored("d", "hash-d", &[("e", "recorded-e")]);
    assert_eq!(
        record_of(session.build("m", &["d", "e"])),
        pairs(&[("d", &key("hash-d")), ("e", &key("loaded-e"))])
    );
}

#[test]
fn a_cycle_back_to_the_module_is_not_a_member() {
    let session = Session::new();
    session.fresh("m", "hash-m", &["d"]);
    session.fresh("d", "hash-d", &["m"]);
    session.restored("r", "hash-r", &[("m", "hash-m")]);
    assert_eq!(
        record_of(session.build("m", &["d", "r"])),
        pairs(&[("d", &key("hash-d")), ("r", &key("hash-r"))])
    );
}

#[test]
fn prelude_the_session_never_loaded_is_dropped() {
    let session = Session::new();
    let outcome = build_dependency_record(
        &session.shared,
        &m("m"),
        ModuleEdges::of_declarations(&m("m"), &[], &[], &[], true),
    );
    assert_eq!(outcome, RecordOutcome::Settled(DependencyRecord::default()));
}

#[test]
fn loaded_prelude_is_recorded_with_its_own_edges() {
    let session = Session::new();
    session.fresh("text", "hash-text", &[]);
    session.fresh("prelude", "hash-prelude", &["text"]);
    let outcome = build_dependency_record(
        &session.shared,
        &m("m"),
        ModuleEdges::of_declarations(&m("m"), &[], &[], &[], true),
    );
    assert_eq!(
        record_of(outcome),
        pairs(&[
            ("prelude", &key("hash-prelude")),
            ("text", &key("hash-text"))
        ])
    );
}

#[test]
fn a_fresh_member_with_the_fallback_bit_reaches_the_prelude() {
    let session = Session::new();
    session.fresh("prelude", "hash-prelude", &[]);
    session.fresh("d", "hash-d", &[]);
    session.shared.prelude_fallback.insert(m("d"), true);
    assert_eq!(
        record_of(session.build("m", &["d"])),
        pairs(&[("d", &key("hash-d")), ("prelude", &key("hash-prelude"))])
    );
}

/// The manifest entry `module` would restore under in the next session.
fn persisted_record(session: &Session, module: &str) -> Option<Vec<(String, String)>> {
    session.shared.cache.flush_manifest();
    let dir = session.shared.cache.cache_dir().unwrap();
    let manifest = cranelisp_backend::cache::manifest::read_manifest(&dir)?;
    let entry = manifest.get_module(&m(module))?;
    let record = DependencyRecord::from_manifest(&entry.dependency_hashes);
    Some(
        record
            .members()
            .map(|(member, hash)| (member.to_string(), hash.to_string()))
            .collect(),
    )
}

// A declared child that imports its parent typechecks while the parent still
// waits on it (ancestors are exempt from the signature barrier), so the
// child's write sees an unsettled parent. Its entry lands once the parent has
// settled, before the manifest flush.
#[test]
fn a_child_written_before_its_parent_settles_is_recorded_once_it_has() {
    let session = Session::new();
    session.install_table("p", &[]);
    session.shared.scheduler.register_module(
        m("p"),
        Arc::from(Vec::<cranelisp_types::Sexp>::new()),
        true,
    );
    session.shared.cache.record_source_hash(
        &crate::scheduler::OpenGeneration::detached(&m("p")),
        "hash-p".to_string(),
    );
    let child_edges =
        ModuleEdges::of_declarations(&m("p.test"), &[named_import("p")], &[], &[], false);

    record_manifest_entry(
        &session.shared,
        &m("p.test"),
        0,
        "hash-t".to_string(),
        child_edges,
    );
    assert_eq!(persisted_record(&session, "p.test"), None);

    session.shared.scheduler.notify_typecheck_done(&m("p"));
    record_deferred_entries(&session.shared);
    assert_eq!(
        persisted_record(&session, "p.test"),
        Some(pairs(&[("p", &key("hash-p"))]))
    );
}

// Each unsettled case yields no record — never an empty or partial one. A
// restored member without a stored record is unrepresentable:
// `LoadedSource::Restored` carries its record.

#[test]
fn unsettled_when_a_member_is_not_loaded() {
    let session = Session::new();
    session.fresh("d", "hash-d", &["e"]);
    assert_eq!(
        session.build("m", &["d"]),
        RecordOutcome::Unsettled { member: m("e") }
    );
}

#[test]
fn unsettled_when_a_member_has_not_finished_typechecking() {
    let session = Session::new();
    session.install_table("d", &[]);
    session.shared.scheduler.register_module(
        m("d"),
        Arc::from(Vec::<cranelisp_types::Sexp>::new()),
        true,
    );
    session.shared.cache.record_source_hash(
        &crate::scheduler::OpenGeneration::detached(&m("d")),
        "hash-d".to_string(),
    );
    assert_eq!(
        session.build("m", &["d"]),
        RecordOutcome::Unsettled { member: m("d") }
    );
}

#[test]
fn unsettled_when_a_typechecked_member_has_no_stashed_hash() {
    let session = Session::new();
    session.install_table("d", &[]);
    drop(
        session
            .shared
            .scheduler
            .register_module_cached(m("d"), HashSet::new(), Vec::new()),
    );
    session.shared.scheduler.end_restore(&m("d"), &Ok(()));
    assert_eq!(
        session.build("m", &["d"]),
        RecordOutcome::Unsettled { member: m("d") }
    );
}

// ---------------------------------------------------------------------------
// Callee-module edges (`design/int/int.md` §7.6.1)
// ---------------------------------------------------------------------------

mod callee_modules {
    use std::collections::HashMap as StdHashMap;

    use cranelisp_types::{
        CallableArmDraft, CallableOrigin, CodeStore, DefnVariant, Expr, FQSymbol, MacroClauseDraft,
        MonoDefnVariant, Realization, Scheme, Sexp, Symbol, SymbolTable, TemplateBody,
        TemplateKind, Type,
    };

    use super::*;

    fn callees(modules: &[&str]) -> Vec<FQSymbol> {
        modules
            .iter()
            .map(|module| FQSymbol {
                module: m(module),
                symbol: Symbol::from("f"),
            })
            .collect()
    }

    fn scheme(ty: Type) -> Scheme {
        Scheme {
            type_vars: cranelisp_types::free_vars(&ty).into_iter().collect(),
            constraints: StdHashMap::new(),
            ty,
        }
    }

    fn concrete_ty(arity: usize) -> Type {
        Type::Fn(vec![Type::Int; arity], Box::new(Type::Int))
    }

    fn template_ty() -> Type {
        Type::Fn(vec![Type::Var(0)], Box::new(Type::Int))
    }

    fn body(name: &str) -> (DefnVariant, MonoDefnVariant) {
        let ast = DefnVariant {
            params: Vec::new(),
            body: Expr::IntLit {
                value: 0,
                span: Span::SYNTHETIC,
                inferred_type: Some(Box::new(Type::Int)),
            },
            span: Span::SYNTHETIC,
        };
        let view = MonoDefnVariant {
            name: Symbol::from(name),
            params: Vec::new(),
            body: cranelisp_types::test_support::lenient_from_expr(
                &ast.body,
                &Default::default(),
                &Default::default(),
                &Default::default(),
            ),
            span: Span::SYNTHETIC,
            mode_summary: None,
        };
        (ast, view)
    }

    pub(super) fn concrete<C: CodeStore>(
        table: &mut SymbolTable<C, ()>,
        name: &str,
        modules: &[&str],
    ) {
        let (ast, view) = body(name);
        table
            .install_concrete(
                Symbol::from(name),
                scheme(concrete_ty(0)),
                Vec::new(),
                None,
                0,
                CallableOrigin::Plain,
                Realization::Body { view, code: None },
                Some(ast),
                callees(modules),
                Visibility::Public,
            )
            .unwrap();
    }

    fn template<C: CodeStore>(table: &mut SymbolTable<C, ()>, name: &str, modules: &[&str]) {
        let (ast, _) = body(name);
        table
            .install_template(
                Symbol::from(name),
                scheme(template_ty()),
                Vec::new(),
                None,
                0,
                CallableOrigin::Plain,
                TemplateBody::Ast(ast),
                TemplateKind::Parametric,
                callees(modules),
                Visibility::Public,
            )
            .unwrap();
    }

    fn concrete_arm(name: &str, arity: usize, modules: &[&str]) -> CallableArmDraft {
        let (ast, view) = body(name);
        CallableArmDraft::concrete_body(
            scheme(concrete_ty(arity)),
            Vec::new(),
            ast,
            view,
            callees(modules),
        )
    }

    fn template_arm(name: &str, modules: &[&str]) -> CallableArmDraft {
        let (ast, _) = body(name);
        CallableArmDraft::template(
            scheme(template_ty()),
            Vec::new(),
            TemplateBody::Ast(ast),
            TemplateKind::Parametric,
            callees(modules),
        )
    }

    /// One binding of every callable kind, each calling a distinct module:
    /// concrete and template callables, an overload with a template and a
    /// concrete arm, and a macro clause.
    fn every_callable_kind<C: CodeStore>(table: &mut SymbolTable<C, ()>) {
        concrete(table, "plain", &["c-concrete"]);
        template(table, "generic", &["c-template"]);
        table
            .install_overloaded(
                Symbol::from("multi"),
                None,
                0,
                vec![
                    template_arm("multi-generic", &["c-arm-template"]),
                    concrete_arm("multi-binary", 2, &["c-arm-concrete"]),
                ],
                Visibility::Public,
            )
            .unwrap();
        let clause = MacroClauseDraft::new(Vec::new(), None, concrete_arm("mac", 0, &["c-macro"]));
        table
            .install_macro(
                Symbol::from("mac"),
                None,
                0,
                Sexp::List(Vec::new(), Span::SYNTHETIC),
                vec![clause],
                Visibility::Public,
            )
            .unwrap();
    }

    const EVERY_KIND: [&str; 5] = [
        "c-arm-concrete",
        "c-arm-template",
        "c-concrete",
        "c-macro",
        "c-template",
    ];

    fn table_edges(table: &SessionSymbolTable) -> Vec<String> {
        let ModuleEdges(edges, _) = ModuleEdges::of_table(&m("m"), table, false);
        edges.into_iter().map(|edge| edge.to_string()).collect()
    }

    #[test]
    fn every_callable_kind_contributes_its_callee_modules() {
        let mut table = SessionSymbolTable::new_with_params(m("m"));
        every_callable_kind(&mut table);
        assert_eq!(table_edges(&table), EVERY_KIND);
    }

    // The restore walk reads a decoded table before installing it.
    #[test]
    fn a_decoded_table_yields_the_same_callee_modules() {
        let mut table = SymbolTable::<(), ()>::new_with_params(m("m"));
        every_callable_kind(&mut table);
        let modules: Vec<String> = callee_modules(&m("m"), &table)
            .into_iter()
            .map(|module| module.to_string())
            .collect();
        assert_eq!(modules, EVERY_KIND);
    }

    #[test]
    fn own_module_and_compiler_owned_callees_are_not_edges() {
        let mut table = SessionSymbolTable::new_with_params(m("m"));
        concrete(
            &mut table,
            "plain",
            &["m", "primitives", "macros", "platform.io"],
        );
        assert!(table_edges(&table).is_empty(), "{:?}", table_edges(&table));
    }

    #[test]
    fn a_table_without_callees_yields_exactly_its_declared_edges() {
        let mut table = SessionSymbolTable::new_with_params(m("m"));
        concrete(&mut table, "plain", &[]);
        template(&mut table, "generic", &[]);
        table.imports = vec![named_import("d"), import("n", None, ImportNames::None)];
        table.exports = vec![reexport("e")];
        table.submodules = vec![child("kid")];
        assert_eq!(
            ModuleEdges::of_table(&m("m"), &table, true),
            ModuleEdges::of_declarations(
                &m("m"),
                &table.imports,
                &table.exports,
                &table.submodules,
                true,
            )
        );
    }

    #[test]
    fn a_fresh_member_linked_only_by_a_callee_is_in_the_closure() {
        let session = Session::new();
        session.fresh("e", "hash-e", &[]);
        session.fresh("d", "hash-d", &[]);
        concrete(
            &mut session.shared.symbol_tables.get_mut(&m("d")).unwrap(),
            "g",
            &["e"],
        );
        let d_key = AuthoredSlotLayout::of(&session.shared.symbol_tables.get(&m("d")).unwrap())
            .derivation_key("hash-d");
        assert_ne!(d_key, key("hash-d"), "`g`'s slot is part of `d`'s layout");
        assert_eq!(
            record_of(session.build("m", &["d"])),
            pairs(&[("d", &d_key), ("e", &key("hash-e"))])
        );
    }

    #[test]
    fn unsettled_when_a_callee_module_has_no_loaded_source() {
        let session = Session::new();
        session.fresh("d", "hash-d", &[]);
        concrete(
            &mut session.shared.symbol_tables.get_mut(&m("d")).unwrap(),
            "g",
            &["e"],
        );
        assert_eq!(
            session.build("m", &["d"]),
            RecordOutcome::Unsettled { member: m("e") }
        );
    }
}

// ---------------------------------------------------------------------------
// Lookup dependencies (`design/int/int.md` §7.6.2)
// ---------------------------------------------------------------------------

mod lookup_dependencies {
    use cranelisp_types::{CodeStore, SymbolTable};

    use super::*;

    /// Callee edges to `c-callee` and `shared`, lookup dependencies on
    /// `l-lookup` and `shared`, plus records the union must filter out.
    fn record_both<C: CodeStore>(table: &mut SymbolTable<C, ()>) {
        callee_modules::concrete(table, "g", &["c-callee", "shared", "primitives"]);
        for module in ["l-lookup", "shared", "macros", "platform.io", "m"] {
            table.record_lookup_dependency(m(module));
        }
    }

    const UNION: [&str; 3] = ["c-callee", "l-lookup", "shared"];

    #[test]
    fn recorded_edges_are_the_union_of_callee_modules_and_lookup_dependencies() {
        let mut table = SessionSymbolTable::new_with_params(m("m"));
        record_both(&mut table);
        let ModuleEdges(edges, _) = ModuleEdges::of_table(&m("m"), &table, false);
        let edges: Vec<String> = edges.iter().map(ToString::to_string).collect();
        assert_eq!(edges, UNION);
    }

    // design/int/s127-module-load-drive.md §5 — a lookup dependency on `p.d`
    // puts its derived ancestor `p` in the cache closure only: the recorded
    // edges and the reload edges, which order and the cycle checks read, do not
    // hold it.
    #[test]
    fn derived_ancestors_join_the_cache_closure_and_no_recorded_or_reload_edge() {
        let mut table = SessionSymbolTable::new_with_params(m("m"));
        table.record_lookup_dependency(m("p.d"));
        table.record_lookup_dependency(m("m.c"));
        let names = |edges: &BTreeSet<ModuleFullPath>| -> Vec<String> {
            edges.iter().map(ToString::to_string).collect()
        };
        let ModuleEdges(closure, _) = ModuleEdges::of_table(&m("m"), &table, false);
        assert_eq!(names(&closure), ["m.c", "p", "p.d"]);
        assert_eq!(names(&recorded_edges(&m("m"), &table)), ["m.c", "p.d"]);
        assert_eq!(names(&reload_edges(&m("m"), &table, false)), ["m.c", "p.d"]);
    }

    #[test]
    fn a_decoded_table_yields_the_same_recorded_edges() {
        let mut table = SymbolTable::<(), ()>::new_with_params(m("m"));
        record_both(&mut table);
        let edges: Vec<String> = recorded_edges(&m("m"), &table)
            .iter()
            .map(ToString::to_string)
            .collect();
        assert_eq!(edges, UNION);
    }

    #[test]
    fn a_fresh_member_linked_only_by_a_lookup_dependency_is_in_the_closure() {
        let session = Session::new();
        session.fresh("f", "hash-f", &[]);
        session.fresh("e", "hash-e", &["f"]);
        session.fresh("d", "hash-d", &[]);
        session
            .shared
            .symbol_tables
            .get_mut(&m("d"))
            .unwrap()
            .record_lookup_dependency(m("e"));
        assert_eq!(
            record_of(session.build("m", &["d"])),
            pairs(&[
                ("d", &key("hash-d")),
                ("e", &key("hash-e")),
                ("f", &key("hash-f"))
            ])
        );
    }

    #[test]
    fn unsettled_when_a_lookup_dependency_has_no_loaded_source() {
        let session = Session::new();
        session.fresh("d", "hash-d", &[]);
        session
            .shared
            .symbol_tables
            .get_mut(&m("d"))
            .unwrap()
            .record_lookup_dependency(m("e"));
        assert_eq!(
            session.build("m", &["d"]),
            RecordOutcome::Unsettled { member: m("e") }
        );
    }

    // Restore loads no lookup dependency, so a restored member's table may
    // name one this session never loaded; its validated record stands in.
    #[test]
    fn a_restored_member_settles_without_its_lookup_dependencies_loaded() {
        let session = Session::new();
        session.restored("d", "hash-d", &[("e", "hash-e")]);
        session
            .shared
            .symbol_tables
            .get_mut(&m("d"))
            .unwrap()
            .record_lookup_dependency(m("e"));
        assert_eq!(
            record_of(session.build("m", &["d"])),
            pairs(&[("d", &key("hash-d")), ("e", "hash-e")])
        );
    }
}

// ---------------------------------------------------------------------------
// Reload edges (design/int/repl-lifecycle.md §1.2; design/int/int.md §6.12)
// ---------------------------------------------------------------------------

fn reload_edges_of(imports: Vec<ImportSpec>, fallback: bool) -> Vec<String> {
    let mut table = SessionSymbolTable::new_with_params(m("x"));
    table.imports = imports;
    reload_edges(&m("x"), &table, fallback)
        .iter()
        .map(ToString::to_string)
        .collect()
}

// spec: design/int/int.md §6.12 — the bit alone gives the prelude edge,
// whatever else the module depends on or whatever reaches it.
#[test]
fn reload_edges_follow_the_prelude_fallback_bit() {
    assert_eq!(reload_edges_of(Vec::new(), true), ["prelude"]);
    assert!(reload_edges_of(Vec::new(), false).is_empty());
}

// spec: spec/08-modules.md §8.3.7; design/int/int.md §6.12 — a null import,
// plain or aliased, loads nothing and is no reload edge; a named import of
// the prelude is one.
#[test]
fn a_null_import_is_no_reload_edge_and_a_named_prelude_import_is_one() {
    assert!(reload_edges_of(vec![import("prelude", None, ImportNames::None)], false).is_empty());
    assert!(reload_edges_of(vec![import("y", Some("w"), ImportNames::None)], false).is_empty());
    assert_eq!(
        reload_edges_of(vec![named_import("prelude")], false),
        ["prelude"]
    );
}

fn null_export(target: &str) -> ExportSpec {
    ExportSpec {
        names: ImportNames::None,
        ..reexport(target)
    }
}

/// `(import [o []])`, `(import [(o2 p) []])` and `(export [o3 []])`.
fn name_less_specs() -> (Vec<ImportSpec>, Vec<ExportSpec>) {
    (
        vec![
            import("o", None, ImportNames::None),
            import("o2", Some("p"), ImportNames::None),
        ],
        vec![null_export("o3")],
    )
}

// spec: spec/08-modules.md §8.3.7; design/int/s130-src-defects.md §18 row 1 —
// a name-less import or export, plain or aliased, is no edge of the record; a
// named import of the same target is one.
#[test]
fn a_name_less_import_or_export_is_no_edge() {
    let (imports, exports) = name_less_specs();
    let mut table = SessionSymbolTable::new_with_params(m("m"));
    table.imports = imports;
    table.exports = exports;
    let ModuleEdges(edges, _) = ModuleEdges::of_table(&m("m"), &table, false);
    assert!(edges.is_empty(), "{edges:?}");
    table.imports = vec![named_import("o")];
    let ModuleEdges(edges, _) = ModuleEdges::of_table(&m("m"), &table, false);
    assert_eq!(edges, BTreeSet::from([m("o")]));
}

// spec: §18 row 2 — with `o` never loaded, the record of a module that
// null-imports it settles, and its manifest entry is written, not deferred.
#[test]
fn a_null_import_of_an_unloaded_module_settles_and_writes_the_entry() {
    let session = Session::new();
    let (imports, exports) = name_less_specs();
    let edges = ModuleEdges::of_declarations(&m("a"), &imports, &exports, &[], false);
    assert_eq!(
        build_dependency_record(&session.shared, &m("a"), edges.clone()),
        RecordOutcome::Settled(DependencyRecord(BTreeMap::new()))
    );
    record_manifest_entry(&session.shared, &m("a"), 1, "hash-a".to_string(), edges);
    assert_eq!(persisted_record(&session, "a"), Some(Vec::new()));
}

// spec: §18 row 3 — a qualified use through an alias-only spec is recorded
// where it is read: a lookup dependency on the loaded `o2` puts it in the
// record, keyed by its source.
#[test]
fn a_lookup_through_an_alias_only_spec_is_recorded_by_its_source() {
    let session = Session::new();
    session.fresh("o2", "hash-o2", &[]);
    let (imports, exports) = name_less_specs();
    let mut table = SessionSymbolTable::new_with_params(m("a"));
    table.imports = imports;
    table.exports = exports;
    table.record_lookup_dependency(m("o2"));
    let edges = ModuleEdges::of_table(&m("a"), &table, false);
    assert_eq!(
        record_of(build_dependency_record(&session.shared, &m("a"), edges)),
        pairs(&[("o2", &key("hash-o2"))])
    );
}

// ---------------------------------------------------------------------------
// Slot-layout identity (`design/int/int.md` §7.6.3, ACT-1052)
// ---------------------------------------------------------------------------

mod slot_layout {
    use cranelisp_types::{
        CallableOrigin, CallableTarget, ConcreteType, DefnVariant, Expr, FQSymbol, InstanceLink,
        MonoDefnVariant, Realization, Scheme, Symbol, Type,
    };

    use super::callee_modules::concrete;
    use super::*;

    const SOURCE: &str = "(defn f [] 1)";

    /// A project holding `dep.cl`, whose current key `ModuleSources` reads
    /// against `tables` and the cache directory.
    pub(super) struct Project {
        root: tempfile::TempDir,
        pub(super) cache_dir: tempfile::TempDir,
        tables: dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
    }

    impl Project {
        pub(super) fn new() -> Self {
            let project = Project {
                root: tempfile::tempdir().unwrap(),
                cache_dir: tempfile::tempdir().unwrap(),
                tables: dashmap::DashMap::new(),
            };
            std::fs::write(project.root.path().join("dep.cl"), SOURCE).unwrap();
            project
        }

        /// `dep`'s current key in a query over a manifest with no entries.
        fn current_key(&self) -> Option<String> {
            let cache = ObjectCache::new(Some(self.cache_dir.path().to_path_buf()), None);
            let platforms = crate::platform::PlatformInterfaces::default();
            let sources =
                ModuleSources::new(self.root.path(), &[], &self.tables, &cache, &platforms);
            let manifest = cranelisp_backend::cache::manifest::CacheManifest::new_for_host();
            ValidityQuery::new(&manifest, &sources).current_key(&m("dep"))
        }

        /// Give `dep`'s stored `.meta` an object, so it passes the restore
        /// gates.
        pub(super) fn store_object(&self) {
            let (_, object) =
                cranelisp_backend::cache::module_cache_path(self.cache_dir.path(), &m("dep"));
            std::fs::write(object, "an object").unwrap();
        }
    }

    fn hash() -> String {
        cranelisp_backend::cache::manifest::hash_source(SOURCE)
    }

    /// `dep`'s table defining `f`; after `moves` language-type changes with no
    /// caller, `f`'s earlier slots are retired and it holds a fresh one.
    pub(super) fn table_with_f_after(moves: usize) -> SessionSymbolTable {
        let mut table = SessionSymbolTable::new_with_params(m("dep"));
        concrete(&mut table, "f", &[]);
        for _ in 0..moves {
            table.retire_abi_changing(&Symbol::from("f")).unwrap();
            concrete(&mut table, "f", &[]);
        }
        table
    }

    /// Install a minted `(id Int)` instance and the synthetic `(expression)`.
    fn add_restaged_slots(table: &mut SessionSymbolTable) {
        concrete(table, cranelisp_types::EXPRESSION_WRAPPER, &[]);
        let template = FQSymbol {
            module: m("dep"),
            symbol: Symbol::from("id"),
        };
        let template_scheme = Scheme {
            type_vars: vec![0],
            constraints: Default::default(),
            ty: Type::Fn(vec![Type::Var(0)], Box::new(Type::Int)),
        };
        let link = InstanceLink::from_type_args(
            CallableTarget::Binding(template),
            vec![ConcreteType::Int],
        );
        let name = link.instance_key(&template_scheme).unwrap();
        let ast = DefnVariant {
            params: Vec::new(),
            body: Expr::IntLit {
                value: 0,
                span: Span::SYNTHETIC,
                inferred_type: Some(Box::new(Type::Int)),
            },
            span: Span::SYNTHETIC,
        };
        let view = MonoDefnVariant {
            name,
            params: Vec::new(),
            body: cranelisp_types::test_support::lenient_from_expr(
                &ast.body,
                &Default::default(),
                &Default::default(),
                &Default::default(),
            ),
            span: Span::SYNTHETIC,
            mode_summary: None,
        };
        table
            .install_instance(
                link,
                Scheme {
                    type_vars: Vec::new(),
                    constraints: Default::default(),
                    ty: Type::Fn(vec![Type::Int], Box::new(Type::Int)),
                },
                Vec::new(),
                None,
                0,
                CallableOrigin::Plain,
                Realization::Body { view, code: None },
                Some(ast),
                Vec::new(),
            )
            .unwrap();
    }

    // spec: design/int/int.md §7.6.3 — the current key of an unchanged source
    // and layout matches the recorded key; a moved authored slot with the
    // same source does not, so an importer compiled against the old slot
    // misses (ACT-1052).
    #[test]
    fn a_moved_authored_slot_changes_the_key_and_an_unchanged_one_does_not() {
        let recorded = AuthoredSlotLayout::of(&table_with_f_after(0)).derivation_key(&hash());
        let project = Project::new();
        project.tables.insert(m("dep"), table_with_f_after(0));
        assert_eq!(project.current_key(), Some(recorded.clone()));

        project.tables.insert(m("dep"), table_with_f_after(2));
        assert_ne!(project.current_key(), Some(recorded));
    }

    // spec: design/int/int.md §7.6.3 — the stored-layout memo ends with the
    // `.meta` it decoded: a session overwrite of a member it holds no table
    // for, as the index worker writes one, is what the next validation reads.
    #[test]
    fn a_stored_meta_overwrite_is_read_by_the_next_validation() {
        let project = Project::new();
        let cache = ObjectCache::new(Some(project.cache_dir.path().to_path_buf()), None);
        let (meta, _) =
            cranelisp_backend::cache::module_cache_path(project.cache_dir.path(), &m("dep"));
        std::fs::create_dir_all(meta.parent().unwrap()).unwrap();
        for moves in [0, 2] {
            let table = table_with_f_after(moves);
            cache.write_meta(&m("dep"), &table).unwrap();
            project.store_object();
            assert_eq!(
                cache.restorable_layout(&m("dep")),
                Some(AuthoredSlotLayout::of(&table)),
                "after {moves} moves"
            );
        }
    }

    /// A cache holding `dep`'s stored `.meta` written from `table`, with no
    /// object, and the path of that file.
    pub(super) fn cache_storing(
        project: &Project,
        table: &SessionSymbolTable,
    ) -> (ObjectCache, PathBuf) {
        let cache = ObjectCache::new(Some(project.cache_dir.path().to_path_buf()), None);
        let (meta, _) =
            cranelisp_backend::cache::module_cache_path(project.cache_dir.path(), &m("dep"));
        std::fs::create_dir_all(meta.parent().unwrap()).unwrap();
        cache.write_meta(&m("dep"), table).unwrap();
        (cache, meta)
    }

    fn restorable_layout_of(restorable: Option<RestorableMeta>) -> AuthoredSlotLayout {
        AuthoredSlotLayout::of(&restorable.expect("a restorable module").module.symbol_table)
    }

    // spec: design/int/int.md §7.6.3 — validation's read of a member's stored
    // layout and the member's restore share one decode: once validation has
    // read it, the restore takes that value without reading the file, and
    // the value is taken, not kept.
    #[test]
    fn a_validated_member_restores_from_the_decode_validation_made() {
        let project = Project::new();
        let (cache, meta) = cache_storing(&project, &table_with_f_after(1));
        project.store_object();
        assert!(cache.restorable_layout(&m("dep")).is_some());

        std::fs::remove_file(&meta).unwrap();
        assert_eq!(
            restorable_layout_of(cache.take_restorable(&m("dep"))),
            AuthoredSlotLayout::of(&table_with_f_after(1))
        );
        assert!(cache.take_restorable(&m("dep")).is_none());
    }

    // spec: design/int/int.md §7.6.3 — a rewrite of the `.meta` between
    // validation and restore ends the held decode; the restore reads the new
    // file.
    #[test]
    fn a_meta_rewritten_after_validation_is_what_the_restore_reads() {
        let project = Project::new();
        let (cache, _) = cache_storing(&project, &table_with_f_after(0));
        project.store_object();
        assert!(cache.restorable_layout(&m("dep")).is_some());

        cache.write_meta(&m("dep"), &table_with_f_after(2)).unwrap();
        project.store_object();
        assert_eq!(
            restorable_layout_of(cache.take_restorable(&m("dep"))),
            AuthoredSlotLayout::of(&table_with_f_after(2))
        );
    }

    // spec: design/int/int.md §7.6.3 — a member loaded fresh after validation
    // holds no decoded value: its fresh registration ends the hold.
    #[test]
    fn a_member_loaded_fresh_after_validation_holds_no_decode() {
        let project = Project::new();
        let (cache, meta) = cache_storing(&project, &table_with_f_after(0));
        project.store_object();
        assert!(cache.restorable_layout(&m("dep")).is_some());

        cache.record_source_hash(
            &crate::scheduler::OpenGeneration::detached(&m("dep")),
            hash(),
        );
        std::fs::remove_file(&meta).unwrap();
        assert!(cache.take_restorable(&m("dep")).is_none());
    }

    // spec: design/int/int.md §7.6.3 — minted instances and `(expression)` are
    // restaged by every recompile, so their slots are not part of the layout.
    #[test]
    fn minted_instances_and_the_expression_wrapper_are_not_layout() {
        let plain = table_with_f_after(0);
        let mut restaged = table_with_f_after(0);
        add_restaged_slots(&mut restaged);
        assert!(restaged.all_symbols().count() > plain.all_symbols().count());
        assert_eq!(
            AuthoredSlotLayout::of(&restaged),
            AuthoredSlotLayout::of(&plain)
        );
    }

    // spec: design/int/int.md §7.6.3 — a member being built fresh holds an
    // empty live table, which matches no recorded layout; a member with no
    // live table and no stored `.meta` has no key.
    #[test]
    fn a_fresh_build_and_an_absent_member_are_misses() {
        let recorded = AuthoredSlotLayout::of(&table_with_f_after(0)).derivation_key(&hash());
        let project = Project::new();
        assert_eq!(project.current_key(), None, "no live table, no .meta");

        project
            .tables
            .insert(m("dep"), SessionSymbolTable::new_with_params(m("dep")));
        assert_ne!(project.current_key(), Some(recorded));
    }

    // spec: design/int/int.md §7.6.3 — a key never equals a bare source hash,
    // so a record written before keys carried the layout is a miss.
    #[test]
    fn a_key_is_never_a_bare_source_hash() {
        let project = Project::new();
        project.tables.insert(m("dep"), table_with_f_after(0));
        assert_ne!(project.current_key(), Some(hash()));
    }
}

// ---------------------------------------------------------------------------
// One generation beside an entry (`design/int/int.md` §7.7, ACT-1083)
// ---------------------------------------------------------------------------

mod one_generation {
    use super::slot_layout::{Project, cache_storing, table_with_f_after};
    use super::*;
    use crate::cache::StoredObject;

    fn object_path(project: &Project) -> PathBuf {
        cranelisp_backend::cache::module_cache_path(project.cache_dir.path(), &m("dep")).1
    }

    fn stored_object(project: &Project) -> StoredObject {
        let stored =
            cranelisp_backend::cache::try_load_cached_module(project.cache_dir.path(), &m("dep"))
                .unwrap()
                .expect("a stored module");
        StoredObject::of(&stored)
    }

    // spec: design/int/int.md §7.7 — every `.meta` write retires the module's
    // object first, so a new `.meta` never stands beside an older `.o`.
    #[test]
    fn a_meta_write_retires_the_modules_object() {
        let project = Project::new();
        let (cache, _) = cache_storing(&project, &table_with_f_after(0));
        std::fs::write(object_path(&project), "the earlier generation's object").unwrap();
        assert_eq!(stored_object(&project), StoredObject::Load);

        cache.write_meta(&m("dep"), &table_with_f_after(0)).unwrap();
        assert!(!object_path(&project).exists());
    }

    // spec: design/int/int.md §7.7 — when the object pass writes no `.o` after
    // its `.meta` (its codegen or `.o` write failed), the `.meta` has codegen
    // targets and no object, which the restore's object gate misses whatever
    // entry keys it.
    #[test]
    fn a_meta_left_without_its_object_is_a_miss_at_restore() {
        let project = Project::new();
        let (cache, _) = cache_storing(&project, &table_with_f_after(0));
        std::fs::write(object_path(&project), "the earlier generation's object").unwrap();

        cache.write_meta(&m("dep"), &table_with_f_after(2)).unwrap();
        assert_eq!(stored_object(&project), StoredObject::Missing);
        assert!(cache.restorable_layout(&m("dep")).is_none());
        assert!(cache.take_restorable(&m("dep")).is_none());
    }

    // spec: design/int/int.md §7.7 — an object that cannot be removed stops
    // the write: the earlier `.meta` and `.o` stand as one generation.
    #[test]
    fn an_object_that_cannot_be_removed_stops_the_meta_write() {
        let project = Project::new();
        let (cache, meta) = cache_storing(&project, &table_with_f_after(0));
        std::fs::create_dir(object_path(&project)).unwrap();

        assert!(cache.write_meta(&m("dep"), &table_with_f_after(2)).is_err());
        assert_eq!(
            AuthoredSlotLayout::of(&cranelisp_backend::cache::serialize::load_meta(&meta).unwrap()),
            AuthoredSlotLayout::of(&table_with_f_after(0)),
            "the earlier `.meta` stands"
        );
    }
}

// ---------------------------------------------------------------------------
// A member that will not restore (`design/int/int.md` §7.6.5, condition 33)
// ---------------------------------------------------------------------------

mod restore_verdict {
    use super::callee_modules::concrete;
    use super::*;
    use crate::cache::regeneration_key;
    use crate::session_setup::CacheValidity;
    use cranelisp_backend::cache::manifest::{self, CacheManifest};
    use std::collections::HashMap;

    /// A project whose cache stores a `.meta` (and, unless removed, an
    /// object) for each module, and whose manifest is written by the row.
    struct Stored {
        root: tempfile::TempDir,
        cache_dir: tempfile::TempDir,
        manifest: CacheManifest,
        tables: dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
    }

    fn source(module: &str) -> String {
        format!("(defn f [] \"{module}\")\n")
    }

    fn plain_hash(module: &str) -> String {
        manifest::hash_source(&source(module))
    }

    /// `module`'s table: one authored callable, so its `.meta` has a codegen
    /// target and needs an object.
    fn table(module: &str) -> SessionSymbolTable {
        let mut table = SessionSymbolTable::new_with_params(m(module));
        concrete(&mut table, "f", &[]);
        table
    }

    /// The key an importer records for `module` from its file and stored
    /// layout.
    fn recorded_key(module: &str) -> String {
        AuthoredSlotLayout::of(&table(module)).derivation_key(&plain_hash(module))
    }

    impl Stored {
        /// Each of `modules` has a file, a stored `.meta` and an object.
        fn new(modules: &[&str]) -> Self {
            let stored = Stored {
                root: tempfile::tempdir().unwrap(),
                cache_dir: tempfile::tempdir().unwrap(),
                manifest: CacheManifest::new_for_host(),
                tables: dashmap::DashMap::new(),
            };
            let writer = ObjectCache::new(Some(stored.cache_dir.path().to_path_buf()), None);
            for module in modules {
                std::fs::write(
                    stored.root.path().join(format!("{module}.cl")),
                    source(module),
                )
                .unwrap();
                let (meta, object) = cranelisp_backend::cache::module_cache_path(
                    stored.cache_dir.path(),
                    &m(module),
                );
                std::fs::create_dir_all(meta.parent().unwrap()).unwrap();
                writer.write_meta(&m(module), &table(module)).unwrap();
                std::fs::write(object, "an object").unwrap();
            }
            stored
        }

        /// Record `module`'s entry under `own_key` with `members` recorded
        /// against their files and stored layouts.
        fn entry(&mut self, module: &str, own_key: String, members: &[&str]) {
            let record = members
                .iter()
                .map(|member| (member.to_string(), recorded_key(member)))
                .collect::<HashMap<_, _>>();
            self.manifest.upsert_module(&m(module), own_key, record);
        }

        fn valid_entry(&mut self, module: &str, members: &[&str]) {
            self.entry(module, plain_hash(module), members);
        }

        fn remove_object(&self, module: &str) {
            let (_, object) =
                cranelisp_backend::cache::module_cache_path(self.cache_dir.path(), &m(module));
            std::fs::remove_file(object).unwrap();
        }

        fn validate(&self, module: &str) -> CacheValidity {
            manifest::write_manifest(self.cache_dir.path(), &self.manifest).unwrap();
            let dir = self.cache_dir.path().to_path_buf();
            let cache = ObjectCache::new(Some(dir.clone()), Some(CacheState::new(dir)));
            let platforms = crate::platform::PlatformInterfaces::default();
            let sources =
                ModuleSources::new(self.root.path(), &[], &self.tables, &cache, &platforms);
            cache.validate(&m(module), &plain_hash(module), &sources)
        }

        fn restores(&self, module: &str) -> bool {
            matches!(self.validate(module), CacheValidity::Valid { .. })
        }
    }

    /// `q` imports `dep`, and `q`'s entry records `dep` against its file and
    /// stored layout.
    fn importer() -> Stored {
        let mut stored = Stored::new(&["q", "dep"]);
        stored.valid_entry("q", &["dep"]);
        stored
    }

    // spec: design/int/int.md §7.6.5 (A member that will not restore) — a
    // member whose own entry holds a regeneration key does not restore, so
    // its stored layout predicts nothing and the importer misses.
    #[test]
    fn a_member_whose_entry_holds_a_regeneration_key_fails_its_importer() {
        let mut stored = importer();
        stored.entry("dep", regeneration_key(&plain_hash("dep")), &[]);
        assert!(!stored.restores("q"));
    }

    // spec: design/int/int.md §7.6.5 — a `.meta` with no manifest entry, as a
    // deferred-and-dropped entry leaves it, does not restore.
    #[test]
    fn a_member_with_a_meta_and_no_entry_fails_its_importer() {
        let stored = importer();
        assert!(!stored.restores("q"));
    }

    // spec: design/int/int.md §7.6.5; §7.7 — a member whose `.meta` has
    // codegen targets and no object misses at the object gate, so its
    // importer misses.
    #[test]
    fn a_member_whose_object_is_missing_fails_its_importer() {
        let mut stored = importer();
        stored.valid_entry("dep", &[]);
        stored.remove_object("dep");
        assert!(!stored.restores("q"));
    }

    // spec: design/int/int.md §7.6.5 — the negative leg: a member that will
    // restore keeps its importer valid.
    #[test]
    fn a_member_that_restores_keeps_its_importer_valid() {
        let mut stored = importer();
        stored.valid_entry("dep", &[]);
        assert!(stored.restores("dep"));
        assert!(stored.restores("q"));
    }

    // spec: design/int/int.md §7.6.3 rule 1 — a member with a live table is
    // keyed by that table, whatever its own entry says.
    #[test]
    fn a_member_with_a_matching_live_table_is_keyed_by_it_alone() {
        let mut stored = importer();
        stored.entry("dep", regeneration_key(&plain_hash("dep")), &[]);
        stored.tables.insert(m("dep"), table("dep"));
        assert!(stored.restores("q"));
    }

    // spec: design/int/int.md §7.6.5 (Recursion) — mutual imports terminate:
    // a module met again while its verdict is in progress counts as
    // restoring, so the cycle restores exactly when each member's own
    // conditions hold.
    #[test]
    fn mutual_imports_terminate_and_restore_only_together() {
        let mut stored = Stored::new(&["a", "b"]);
        stored.valid_entry("a", &["b"]);
        stored.valid_entry("b", &["a"]);
        assert!(stored.restores("a"));
        assert!(stored.restores("b"));

        stored.entry("b", regeneration_key(&plain_hash("b")), &["a"]);
        assert!(!stored.restores("a"));
    }
}

// ---------------------------------------------------------------------------
// Reference edges (`design/int/int.md` §7.6.4, row B10 step 1)
// ---------------------------------------------------------------------------

mod reference_edges {
    use super::callee_modules::concrete;
    use super::*;

    fn edges(table: &SessionSymbolTable, prelude: PreludeEdge) -> Vec<String> {
        reference_edges(&m("m"), table, prelude)
            .iter()
            .map(ToString::to_string)
            .collect()
    }

    fn tables_with(modules: &[&str]) -> dashmap::DashMap<ModuleFullPath, SessionSymbolTable> {
        let tables = dashmap::DashMap::new();
        for module in modules {
            tables.insert(m(module), SessionSymbolTable::new_with_params(m(module)));
        }
        tables
    }

    // spec: spec/08-modules.md §8.3.7 — a null import loads nothing; a use
    // through it makes its target a callee module.
    #[test]
    fn a_null_import_is_an_edge_only_through_a_use() {
        let mut table = SessionSymbolTable::new_with_params(m("m"));
        table.imports = vec![
            import("n", None, ImportNames::None),
            import("a", Some("aa"), ImportNames::None),
        ];
        assert!(
            edges(&table, PreludeEdge::Absent).is_empty(),
            "no use: {:?}",
            edges(&table, PreludeEdge::Absent)
        );
        concrete(&mut table, "g", &["n"]);
        assert_eq!(edges(&table, PreludeEdge::Absent), ["n"], "qualified use");
    }

    // spec: spec/08-modules.md §8.11.2.1 — an import spelled like a declared
    // child is an edge to the top-level module; the declaration alone is none.
    #[test]
    fn an_import_spelled_like_a_declared_child_is_an_edge_to_the_top_level_module() {
        let mut table = SessionSymbolTable::new_with_params(m("m"));
        table.submodules = vec![child("q"), child("unused")];
        table.imports = vec![named_import("q")];
        table.exports = vec![reexport("r")];
        assert_eq!(edges(&table, PreludeEdge::Absent), ["q", "r"]);
    }

    // spec: design/int/int.md §7.6 *Prelude edge* — the fallback bit and a
    // session prelude table together, and neither alone.
    #[test]
    fn the_prelude_is_an_edge_with_the_fallback_bit_and_a_prelude_table() {
        let table = SessionSymbolTable::new_with_params(m("m"));
        let with_prelude = tables_with(&["prelude"]);
        let without_prelude = tables_with(&["m"]);
        let cases = [
            (
                "bit and table",
                PreludeEdge::of(true, &with_prelude),
                vec!["prelude"],
            ),
            (
                "table, no bit",
                PreludeEdge::of(false, &with_prelude),
                vec![],
            ),
            (
                "bit, no table",
                PreludeEdge::of(true, &without_prelude),
                vec![],
            ),
        ];
        for (case, prelude, expected) in cases {
            assert_eq!(edges(&table, prelude), expected, "{case}");
        }
    }

    // spec: design/arch/tracing.md §5.1 — a platform module the module calls
    // is a reference edge, though the record excludes it; the module is not.
    #[test]
    fn a_platform_callee_module_is_an_edge_and_the_module_itself_is_not() {
        let mut table = SessionSymbolTable::new_with_params(m("m"));
        concrete(&mut table, "g", &["platform.stdio", "m"]);
        table.imports = vec![named_import("m")];
        assert_eq!(edges(&table, PreludeEdge::Absent), ["platform.stdio"]);
    }
}

// ---------------------------------------------------------------------------
// The covered set (`design/int/int.md` §7.6.4, row B10 step 2)
// ---------------------------------------------------------------------------

mod covered_set {
    use super::callee_modules::concrete;
    use super::*;

    fn table(module: &str) -> SessionSymbolTable {
        SessionSymbolTable::new_with_params(m(module))
    }

    /// `e` imports `u` and calls into `macros`; `u` calls `x`; `e` declares a
    /// child `c` it never imports, which has a table of its own.
    fn chain() -> dashmap::DashMap<ModuleFullPath, SessionSymbolTable> {
        let tables = dashmap::DashMap::new();
        let mut e = table("e");
        e.imports = vec![named_import("u")];
        e.submodules = vec![child("c")];
        concrete(&mut e, "run", &["macros"]);
        let mut u = table("u");
        concrete(&mut u, "f", &["x"]);
        for (module, table) in [
            ("e", e),
            ("u", u),
            ("x", table("x")),
            ("e.c", table("e.c")),
            ("primitives", table("primitives")),
            ("macros", table("macros")),
        ] {
            tables.insert(m(module), table);
        }
        tables
    }

    const PLANNING: UnpublishedPrelude = UnpublishedPrelude::ReadAsItStands;
    const OBJECT_PASS: UnpublishedPrelude = UnpublishedPrelude::Answer;

    fn covered(modules: &[&str]) -> CoveredSet {
        CoveredSet::Covered(modules.iter().map(|module| m(module)).collect())
    }

    // spec: design/arch/tracing.md §5.1 — the closure from the form's module,
    // plus `primitives`, less the module itself, `macros` and a declared child
    // the module does not import.
    #[test]
    fn the_covered_set_is_the_closure_plus_primitives() {
        let set = covered_set(&m("e"), &chain(), &Default::default(), PLANNING, |_| true);
        assert_eq!(set, covered(&["primitives", "u", "x"]));
    }

    // spec: design/int/int.md §7.6.4 *Settled members* — the first member that
    // has not published is answered, and one with no table is unpublished.
    #[test]
    fn an_unpublished_or_absent_member_is_answered() {
        let tables = chain();
        let unpublished = covered_set(&m("e"), &tables, &Default::default(), PLANNING, |module| {
            module.as_ref() != "x"
        });
        assert_eq!(unpublished, CoveredSet::Unpublished(m("x")));
        tables.remove(&m("x"));
        let absent = covered_set(&m("e"), &tables, &Default::default(), PLANNING, |_| true);
        assert_eq!(absent, CoveredSet::Unpublished(m("x")));
    }

    // spec: spec/08-modules.md §8.4.4 — an import or export through a mount
    // names a path with no table: the walk follows it to the module the
    // owner's export mounts there, through a chain of mounts, and covers that
    // module. Before the fix the path itself was the unpublished member, and
    // the attempt waited on it forever.
    #[test]
    fn a_mounted_path_is_covered_as_the_module_it_mounts() {
        let tables = chain();
        let mount = |target: &str, alias: &str| ExportSpec {
            alias: Some(ModuleName::from(alias)),
            names: ImportNames::Specific(Vec::new()),
            ..reexport(target)
        };
        let mut a = table("a");
        a.exports = vec![mount("cs", "str")];
        let mut cs = table("cs");
        cs.exports = vec![mount("x", "deep")];
        tables.insert(m("a"), a);
        tables.insert(m("cs"), cs);
        let mut u = table("u");
        u.imports = vec![named_import("a.str")];
        tables.insert(m("u"), u.clone());
        let through_one = covered_set(&m("u"), &tables, &Default::default(), PLANNING, |_| true);
        assert_eq!(through_one, covered(&["cs", "primitives"]));
        u.imports = vec![named_import("a.str.deep")];
        tables.insert(m("u"), u);
        let through_two = covered_set(&m("u"), &tables, &Default::default(), PLANNING, |_| true);
        assert_eq!(through_two, covered(&["primitives", "x"]));
        tables.remove(&m("a"));
        let no_owner = covered_set(&m("u"), &tables, &Default::default(), PLANNING, |_| true);
        assert_eq!(no_owner, CoveredSet::Unpublished(m("a.str.deep")));
    }

    // spec: design/int/int.md §7.6.4 *Settled members* item 2 — an unpublished
    // prelude is covered as it stands and its edges are not followed; a
    // published one is walked like any member.
    #[test]
    fn an_unpublished_prelude_is_read_as_it_stands() {
        let tables = chain();
        let mut prelude = table("prelude");
        prelude.imports = vec![named_import("p")];
        tables.insert(m("prelude"), prelude);
        tables.insert(m("p"), table("p"));
        let fallback = cranelisp_typecheck::PreludeFallback::default();
        fallback.insert(m("e"), true);
        let unpublished = covered_set(&m("e"), &tables, &fallback, PLANNING, |module| {
            !matches!(module.as_ref(), "prelude" | "p")
        });
        assert_eq!(unpublished, covered(&["prelude", "primitives", "u", "x"]));
        let published = covered_set(&m("e"), &tables, &fallback, PLANNING, |_| true);
        assert_eq!(
            published,
            covered(&["p", "prelude", "primitives", "u", "x"])
        );
    }

    fn derive_e(
        tables: &dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
        fallback: &cranelisp_typecheck::PreludeFallback,
        published: impl Fn(&ModuleFullPath) -> bool,
    ) -> CoveredBatch {
        match CoveredBatch::derive(&m("e"), Vec::new(), tables, fallback, PLANNING, published) {
            Covered::Covered(batch) => batch,
            Covered::Unpublished(member) => panic!("unexpected unpublished member {member}"),
        }
    }

    // spec: design/int/s125-binary-clean.md §6.2 item 1 — a batch reports that
    // its set read an unpublished prelude as it stands; a published prelude,
    // or one the walk never reaches, is not reported.
    #[test]
    fn a_batch_reports_an_unpublished_prelude_read_as_it_stands() {
        let tables = chain();
        let mut prelude = table("prelude");
        prelude.imports = vec![named_import("p")];
        tables.insert(m("prelude"), prelude);
        tables.insert(m("p"), table("p"));
        let fallback = cranelisp_typecheck::PreludeFallback::default();
        fallback.insert(m("e"), true);
        let unpublished = derive_e(&tables, &fallback, |module| {
            !matches!(module.as_ref(), "prelude" | "p")
        });
        assert!(unpublished.read_an_unpublished_prelude());
        assert!(!derive_e(&tables, &fallback, |_| true).read_an_unpublished_prelude());
        let unreached = derive_e(&tables, &Default::default(), |module| {
            module.as_ref() != "prelude"
        });
        assert!(!unreached.read_an_unpublished_prelude());
    }

    // spec: design/int/int.md §7.6.4 *The object pass waits* — the walk the
    // object pass asks for answers an unpublished prelude like any member, and
    // reads a published one as commit planning does.
    #[test]
    fn the_object_pass_walk_answers_an_unpublished_prelude() {
        let tables = chain();
        let mut prelude = table("prelude");
        prelude.imports = vec![named_import("p")];
        tables.insert(m("prelude"), prelude);
        tables.insert(m("p"), table("p"));
        let fallback = cranelisp_typecheck::PreludeFallback::default();
        fallback.insert(m("e"), true);
        let unpublished = covered_set(&m("e"), &tables, &fallback, OBJECT_PASS, |module| {
            module.as_ref() != "prelude"
        });
        assert_eq!(unpublished, CoveredSet::Unpublished(m("prelude")));
        let published = covered_set(&m("e"), &tables, &fallback, OBJECT_PASS, |_| true);
        assert_eq!(
            published,
            covered(&["p", "prelude", "primitives", "u", "x"])
        );
    }
}
