use super::*;
use cranelisp_types::{
    Binding, CallableTarget, CodegenBehaviour, CranelispError, Life, Realization, Sexp, Symbol,
    Visibility,
};
use std::path::Path;

const BACKING: &str = "(defn kept [] 1)\n(defn gone [] 2)\n";

/// A REPL session whose `user` table holds `kept` with an authored record and,
/// when `with_orphan`, `orphan` with none; the backing file defines `kept` and
/// a non-live `gone`, but never `orphan`, so rehydration cannot supply it.
fn session_with_backing(with_orphan: bool) -> (CompilerSession, PathBuf) {
    let (s, root) = super::info_source_tests::isolated_session();
    let user = ModuleFullPath::from("user");
    let mut table = SessionSymbolTable::new_with_params(user.clone());
    let _ = crate::repl::test_support::install_userfn(&mut table, "kept", None, Visibility::Public);
    if with_orphan {
        let _ = crate::repl::test_support::install_userfn(
            &mut table,
            "orphan",
            None,
            Visibility::Public,
        );
    }
    s.shared.symbol_tables.insert(user.clone(), table);
    let kept = cranelisp_frontend::parse("(defn kept [] 1)")
        .expect("fixture parses")
        .remove(0);
    s.shared
        .introspection
        .as_ref()
        .expect("REPL session populates introspection")
        .entry(FQSymbol {
            module: user,
            symbol: Symbol::from("kept"),
        })
        .or_default()
        .sexp = Some(kept);
    std::fs::write(root.join("user.cl"), BACKING).expect("write backing file");
    // As the load of `user.cl` would have recorded it.
    s.shared.record_source(
        &root.join("user.cl"),
        crate::watch::FileState::of_source(BACKING),
    );
    (s, root)
}

// spec: design/int/session-persistence.md §2.4.3 — an entry with no authored
// form refuses the write: the backing file keeps its bytes, so the next start
// cannot lose the entry's source.
#[test]
fn regeneration_refusal_leaves_backing_file_bytes_unchanged() {
    let (mut s, root) = session_with_backing(true);
    s.regenerate_backing_file();
    let after = std::fs::read_to_string(root.join("user.cl")).expect("backing file present");
    let _ = std::fs::remove_dir_all(&root);
    assert_eq!(after, BACKING);
}

// spec: design/int/session-persistence.md §2.4.3 negative — a fully recorded
// module is written as usual.
#[test]
fn regeneration_writes_fully_recorded_module() {
    let (mut s, root) = session_with_backing(false);
    s.regenerate_backing_file();
    let after = std::fs::read_to_string(root.join("user.cl")).expect("backing file present");
    let _ = std::fs::remove_dir_all(&root);
    // A form the session does not hold stays (§22.3, *What may leave the
    // file*).
    assert_eq!(after, BACKING);
}

// ---------------------------------------------------------------------------
// Publication writer and `/mod` recompile
// (design/int/session-persistence.md §2.4.1, §2.4.5; repl-lifecycle.md §1.2)
// ---------------------------------------------------------------------------

/// A REPL session over `root` with one pool worker, so reloads and
/// dependency loads run.
fn repl_session(root: &Path) -> CompilerSession {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        "user",
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s
}

fn record_of(s: &CompilerSession, module: &str, name: &str) -> Option<Introspection> {
    s.shared
        .introspection
        .as_ref()
        .expect("REPL session keeps introspection")
        .get(&FQSymbol {
            module: ModuleFullPath::from(module),
            symbol: Symbol::from(name),
        })
        .map(|record| record.clone())
}

/// The record's authored carriers, comparable across generations.
fn authored(record: &Introspection) -> (Option<String>, Option<String>, Option<String>, String) {
    (
        record.sexp.as_ref().map(Sexp::format_flat),
        record.expanded.as_ref().map(Sexp::format_flat),
        record.source.clone(),
        format!("{:?}", record.ast),
    )
}

fn flat(text: &str) -> String {
    cranelisp_frontend::parse(text)
        .expect("fixture parses")
        .remove(0)
        .format_flat()
}

/// `rejected` redefines `f` and fails; `f`'s record keeps its published
/// generation, and so does regeneration.
fn assert_rejected_redefinition_keeps_record(rejected: &str) {
    const F: &str = "(defn f [:Int x] (add-i64 x 1))";
    let root = tempfile::tempdir().unwrap();
    let mut s = repl_session(root.path());
    s.eval("(import [primitives [*]])").unwrap();
    s.eval(F).unwrap();
    s.eval("(defn k [:Int y] (f y))").unwrap();
    let published = authored(&record_of(&s, "user", "f").unwrap());
    assert_eq!(published.0, Some(flat(F)), "precondition: `f` is recorded");

    assert!(
        s.eval(rejected).is_err(),
        "precondition: `{rejected}` is rejected"
    );

    assert_eq!(authored(&record_of(&s, "user", "f").unwrap()), published);
    s.regenerate_backing_file();
    let saved = std::fs::read_to_string(root.path().join("user.cl")).unwrap();
    assert!(
        saved.contains(F) && !saved.contains(rejected),
        "user.cl:\n{saved}"
    );
    s.shutdown();
}

// spec: repl/spec/18-redefinition.md §18.8 — a redefinition rejected at
// typecheck changes no record (design/int/session-persistence.md §2.4.1).
#[test]
fn typecheck_rejected_redefinition_keeps_the_published_record() {
    assert_rejected_redefinition_keeps_record("(defn f [:Int x] (nope x))");
}

// spec: repl/spec/18-redefinition.md §18.8 — a redefinition the commit gate
// refuses (its type change breaks the dependent `k`) changes no record.
#[test]
fn commit_gate_rejected_redefinition_keeps_the_published_record() {
    assert_rejected_redefinition_keeps_record("(defn f [:String s] (str-len s))");
}

// spec: design/int/session-persistence.md §2.4.1 — an accepted replacement
// replaces form, expansion, AST and text; the new generation's codegen facts
// are present. A written form cannot replace a generated one (spec §9.6.1),
// so the cleared-expansion leg is `process_form::tests`' macro record.
#[test]
fn accepted_replacement_replaces_every_authored_carrier() {
    let root = tempfile::tempdir().unwrap();
    let mut s = repl_session(root.path());
    s.eval("(defmacro mkg [] `(defn g [] 1))").unwrap();
    s.eval("(defn g [] 1)").unwrap();
    let written = record_of(&s, "user", "g").unwrap();
    assert!(
        written.expanded.is_none(),
        "precondition: a written form has no expansion"
    );

    // A macro call over a written definition is an ordinary replacement
    // (`spec/09-macros.md` §9.6.1 restricts only generated definitions).
    s.eval("(mkg)").unwrap();
    let expanded = record_of(&s, "user", "g").unwrap();
    assert_eq!(
        expanded.sexp.as_ref().map(Sexp::format_flat),
        Some(flat("(mkg)"))
    );
    assert!(expanded.expanded.is_some(), "an expansion is recorded");

    // Re-entering the same call after its macro changed replaces it again.
    s.eval("(defmacro mkg [] `(defn g [] 2))").unwrap();
    s.eval("(mkg)").unwrap();
    let replaced = record_of(&s, "user", "g").unwrap();
    assert_eq!(
        replaced.sexp.as_ref().map(Sexp::format_flat),
        Some(flat("(mkg)"))
    );
    assert_ne!(
        replaced.expanded.as_ref().map(Sexp::format_flat),
        expanded.expanded.as_ref().map(Sexp::format_flat),
        "the expansion is the new generation's"
    );
    assert_eq!(replaced.source.as_deref(), Some("(mkg)"));
    assert!(replaced.ast.is_some());
    assert_ne!(format!("{:?}", replaced.ast), format!("{:?}", expanded.ast));
    assert!(
        !replaced.pieces.is_empty(),
        "the codegen facts publication wrote stay"
    );
    assert_eq!(s.eval("(g)").unwrap().unwrap().value(), 2);
    s.shutdown();
}

// spec: design/int/session-persistence.md §2.4.1 — a definition whose
// dependency cannot be loaded fails and installs none of the record it staged
// before the gap; a definition whose dependency loads is recorded after the retry. The
// qualified references are type annotations, which expansion does not load, so
// the record is staged first. Both attempts of the retried definition stage the
// same record, so this does not observe when it was installed.
#[test]
fn unloadable_dependency_installs_no_record_and_loaded_retry_is_recorded() {
    const RETRIED: &str = "(defn h [:dep/T x] x)";
    let root = tempfile::tempdir().unwrap();
    std::fs::write(
        root.path().join("dep.cl"),
        "(deftype T [:primitives/Int v])\n",
    )
    .unwrap();
    let mut s = repl_session(root.path());

    assert!(s.eval("(defn lost [:absent/T x] x)").is_err());
    assert!(record_of(&s, "user", "lost").is_none());

    s.eval(RETRIED).unwrap();
    let record = record_of(&s, "user", "h").unwrap();
    assert_eq!(
        record.sexp.as_ref().map(Sexp::format_flat),
        Some(flat(RETRIED))
    );
    s.shutdown();
}

const DECLS_V1: &str = "(import [primitives [*]])\n(deftype T [:Int v])\n\
                        (deftrait Disp (dp [x] Int))\n(impl Disp T (defn dp [t] 42))\n";
const DECLS_V2: &str = "(import [primitives [*]])\n(deftype T \"edited\" [:Int v])\n\
                        (deftrait Disp (dp [x] Int))\n(impl Disp T (defn dp [t] 43))\n";
const DECLS_BROKEN: &str = "(import [primitives [*]])\n(deftype T \"edited\" [:Int v])\n\
                            (deftrait Disp (dp [x] Int))\n(impl Disp T (defn dp [t] (nope)))\n";

// spec: repl/spec/15-session-persistence.md §15.3 — an accepted reload
// replaces the records of the declarations it changed
// (design/int/session-persistence.md §2.4.1); a failed reload leaves the
// module cleared (repl/spec/14-file-watching.md §14.5 items 1–2), so none of
// its displaced records remains (design/int/session-transaction.md §7.3.1).
// The type edit is docstring-only: a structural one is refused (§14.8).
#[test]
fn reload_replaces_declaration_records_and_failed_reload_clears_them() {
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("user.cl");
    std::fs::write(&path, DECLS_V1).unwrap();
    let mut s = repl_session(root.path());
    s.register_module("user").unwrap();
    let user = ModuleFullPath::from("user");
    let type_v1 = record_of(&s, "user", "T").unwrap();
    assert_eq!(
        type_v1.sexp.as_ref().map(Sexp::format_flat),
        Some(flat("(deftype T [:Int v])"))
    );

    std::fs::write(&path, DECLS_V2).unwrap();
    attempt(s.reload_module(&user, &path, Default::default(), &Default::default())).unwrap();
    let type_v2 = record_of(&s, "user", "T").unwrap();
    let impl_key = cranelisp_types::trait_impl_key(
        &cranelisp_types::FQTypeName::new(user.clone(), "T".into()),
        &cranelisp_types::FQTraitName::new(user.clone(), "Disp".into()),
    );
    let impl_v2 = record_of(&s, "user", impl_key.as_ref()).unwrap();
    assert_eq!(
        type_v2.sexp.as_ref().map(Sexp::format_flat),
        Some(flat("(deftype T \"edited\" [:Int v])"))
    );
    assert_eq!(
        type_v2.source.as_deref(),
        Some("(deftype T \"edited\" [:Int v])")
    );
    assert_eq!(
        impl_v2.sexp.as_ref().map(Sexp::format_flat),
        Some(flat("(impl Disp T (defn dp [t] 43))"))
    );

    std::fs::write(&path, DECLS_BROKEN).unwrap();
    assert!(
        attempt(s.reload_module(&user, &path, Default::default(), &Default::default())).is_err()
    );
    assert!(record_of(&s, "user", "T").is_none());
    assert!(record_of(&s, "user", impl_key.as_ref()).is_none());
    s.shutdown();
}

const MACRO_LIB: &str = "(defmacro mk [] `(begin (defn x-def [] 1) (defmacro x [] `(x-def))))\n\
                         (mk)\n(defn base [] 5)\n";

/// Make `lib` look cache-installed: flagged in the scheduler, with no records
/// and no recorded text, as a cache restore leaves it.
fn mark_cache_installed(s: &CompilerSession, module: &str) {
    let module = ModuleFullPath::from(module);
    s.shared.scheduler.cached_module_insert(module.clone());
    s.shared
        .introspection
        .as_ref()
        .unwrap()
        .retain(|key, _| key.module != module);
    if let Some(mut product) = s.shared.typecheck_products.get_mut(&module) {
        product.source_text = None;
    }
}

/// A session whose entry imports `lib`, compiled from `root/lib.cl`.
fn session_importing_lib(root: &Path) -> CompilerSession {
    std::fs::write(root.join("lib.cl"), MACRO_LIB).unwrap();
    let mut s = repl_session(root);
    s.eval("(import [lib [base]])").unwrap();
    s
}

// spec: design/int/session-persistence.md §2.4.5 — `/mod` into a
// cache-installed module recompiles it from its backing file, so the
// definitions its top-level macro call produced are recorded under that call.
#[test]
fn mod_into_cache_installed_module_recompiles_it_from_source() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session_importing_lib(root.path());
    mark_cache_installed(&s, "lib");
    let lib = ModuleFullPath::from("lib");

    assert_eq!(s.handle_mod("lib"), None);

    assert!(!s.shared.scheduler.is_cached_module(&lib));
    assert_eq!(s.current_module_path(), lib);
    let x_def = record_of(&s, "lib", "x-def").expect("the macro call's product is recorded");
    assert_eq!(
        x_def.sexp.as_ref().map(Sexp::format_flat),
        Some(flat("(mk)"))
    );
    let product = s.shared.typecheck_products.get(&lib).unwrap();
    assert_eq!(
        product.file_path.as_deref(),
        Some(root.path().join("lib.cl").as_path())
    );
    assert_eq!(product.source_text.as_deref(), Some(MACRO_LIB));
    drop(product);
    s.shutdown();
}

// spec: design/int/session-persistence.md §2.4.5 negative — `/mod` into a
// module compiled from source this session or into the entry module switches
// without recompiling.
#[test]
fn mod_without_cache_installed_target_does_not_recompile() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session_importing_lib(root.path());
    let lib = ModuleFullPath::from("lib");
    let user = ModuleFullPath::from("user");
    s.shared
        .introspection
        .as_ref()
        .unwrap()
        .retain(|key, _| key.module != lib);

    assert_eq!(s.handle_mod("lib"), None);
    assert!(
        record_of(&s, "lib", "base").is_none(),
        "a module compiled from source is not recompiled"
    );

    let entry_file = root.path().join("user.cl");
    std::fs::write(&entry_file, "(defn entry-only [] 1)\n").unwrap();
    crate::worker::ensure_typecheck_product(&s.shared.typecheck_products, &user);
    s.shared
        .typecheck_products
        .get_mut(&user)
        .unwrap()
        .file_path = Some(entry_file);
    s.shared.scheduler.cached_module_insert(user.clone());
    assert_eq!(s.handle_mod(""), None);
    assert!(
        record_of(&s, "user", "entry-only").is_none(),
        "the entry module is never recompiled by `/mod`"
    );
    s.shutdown();
}

// spec: design/int/repl-lifecycle.md §1.2 — a reload keeps the module's
// backing path and records its text, so regeneration of a library-directory
// module writes its own file and never `{project_root}/{module}.cl`.
#[test]
fn reload_keeps_backing_path_for_library_module_regeneration() {
    let root = tempfile::tempdir().unwrap();
    let libs = root.path().join("libs");
    std::fs::create_dir_all(&libs).unwrap();
    let lib_file = libs.join("libm.cl");
    std::fs::write(&lib_file, "(defn base [] 5)\n").unwrap();
    let mut s = repl_session(root.path());
    s.set_lib_dirs(vec![libs.clone()]);
    s.eval("(import [libm [base]])").unwrap();
    let libm = ModuleFullPath::from("libm");

    std::fs::write(&lib_file, "(defn base [] 6)\n").unwrap();
    attempt(s.reload_module(&libm, &lib_file, Default::default(), &Default::default())).unwrap();
    let product = s.shared.typecheck_products.get(&libm).unwrap();
    assert_eq!(product.file_path.as_deref(), Some(lib_file.as_path()));
    assert_eq!(product.source_text.as_deref(), Some("(defn base [] 6)\n"));
    drop(product);

    assert_eq!(s.handle_mod("libm"), None);
    s.eval("(defn later [] 2)").unwrap();
    s.regenerate_backing_file();

    let saved = std::fs::read_to_string(&lib_file).unwrap();
    assert!(
        saved.contains("(defn base [] 6)") && saved.contains("(defn later [] 2)"),
        "libs/libm.cl:\n{saved}"
    );
    assert!(!root.path().join("libm.cl").exists());
    s.shutdown();
}

// ---------------------------------------------------------------------------
// Failed modules: failed source and restart-required
// (repl/spec/14-file-watching.md §14.5 (session lock), §14.8;
// design/int/repl-lifecycle.md §1.3.1)
// ---------------------------------------------------------------------------

const TYPE_V1: &str = "(import [primitives [*]])\n(deftype T [:Int v])\n(defn g [] 1)\n";
const TYPE_STRUCTURAL: &str = "(import [primitives [*]])\n(deftype T [:String v])\n(defn g [] 1)\n";
const TYPE_BODY_ERROR: &str =
    "(import [primitives [*]])\n(deftype T [:Int v])\n(defn g [] (nope))\n";
const TYPE_PARSE_ERROR: &str = "(import [primitives [*]])\n(deftype T [:Int v])\n(defn g [] \n";

/// A REPL session whose `user` module was loaded from `root/user.cl` holding
/// `TYPE_V1`.
fn session_with_live_type(root: &Path) -> (CompilerSession, PathBuf) {
    let path = root.join("user.cl");
    std::fs::write(&path, TYPE_V1).unwrap();
    let mut s = repl_session(root);
    s.register_module("user").unwrap();
    (s, path)
}

/// Save `source` to `path` and rebuild its module and dependents as the
/// watcher does; whether the module's own rebuild succeeded.
fn save_and_reload(s: &mut CompilerSession, path: &Path, source: &str) -> bool {
    std::fs::write(path, source).unwrap();
    let module = ModuleFullPath::from(path.file_stem().unwrap().to_str().unwrap());
    s.run_reload_plan(vec![(module.clone(), path.to_path_buf())])
        .iter()
        .any(|outcome| outcome.module == module && outcome.status.is_rebuilt())
}

/// A module's own attempt as a result. The callers reload a module no failed
/// dependency refuses, so a wait fails the test.
fn attempt(reload: lifecycle::ReloadAttempt) -> Result<(), CranelispError> {
    match reload.attempt {
        lifecycle::Attempt::Settled(ReloadStatus::Rebuilt) => Ok(()),
        lifecycle::Attempt::Settled(ReloadStatus::Failed(error)) => Err(*error),
        lifecycle::Attempt::Settled(ReloadStatus::Waiting) => {
            panic!("the attempt waits on a failed dependency")
        }
        lifecycle::Attempt::Deferred(_) => panic!("the attempt is deferred"),
    }
}

fn restart_required_type(s: &CompilerSession, module: &str) -> Option<String> {
    match &s.failed_modules.get(&ModuleFullPath::from(module))?.cause {
        FailureCause::RestartRequired(type_name) => Some(type_name.to_string()),
        FailureCause::FailedSource
        | FailureCause::Undeclared(_)
        | FailureCause::Unsaved(_)
        | FailureCause::SourceUnavailable(_)
        | FailureCause::Cycle(_)
        | FailureCause::Missing { .. } => None,
    }
}

/// The cause `module` stands failed with, if it does.
fn lock_of(s: &CompilerSession, module: &str) -> Option<FailureCause> {
    s.failed_modules
        .get(&ModuleFullPath::from(module))
        .map(|failed| failed.cause.clone())
}

// spec: repl/spec/14-file-watching.md §14.5 (session lock) — a reload that
// fails to parse, in an unlocked session, stands the module failed with failed
// source.
#[test]
fn reload_parse_failure_locks_the_module_with_failed_source() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, path) = session_with_live_type(root.path());
    assert_eq!(lock_of(&s, "user"), None, "precondition");

    assert!(!save_and_reload(&mut s, &path, TYPE_PARSE_ERROR));
    assert_eq!(lock_of(&s, "user"), Some(FailureCause::FailedSource));
    assert!(s.is_locked());
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.5 (session lock), §14.8 — a type
// error stands the module failed with failed source; a later structural
// refusal replaces that cause with restart-required.
#[test]
fn reload_failure_locks_with_its_cause_and_a_structural_refusal_upgrades_it() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, path) = session_with_live_type(root.path());
    let user = ModuleFullPath::from("user");

    assert!(!save_and_reload(&mut s, &path, TYPE_BODY_ERROR));
    assert_eq!(
        lock_of(&s, "user"),
        Some(FailureCause::FailedSource),
        "type error"
    );
    assert!(!save_and_reload(&mut s, &path, TYPE_PARSE_ERROR));
    assert_eq!(
        lock_of(&s, "user"),
        Some(FailureCause::FailedSource),
        "parse error"
    );

    assert!(!save_and_reload(&mut s, &path, TYPE_STRUCTURAL));
    assert_eq!(restart_required_type(&s, "user").as_deref(), Some("user/T"));
    assert!(s.failed_modules.contains_key(&user) && s.is_locked());
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.5 (session lock), §14.6 — a module
// standing failed with failed source stays failed through `/reset`, and a
// successful reload releases it and the session lock.
#[test]
fn failed_source_lock_stands_until_a_successful_reload() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, path) = session_with_live_type(root.path());
    let user = ModuleFullPath::from("user");
    assert!(!save_and_reload(&mut s, &path, TYPE_BODY_ERROR));

    s.dispatch_command(crate::repl::ReplCommand::Reset, &mut Vec::new());
    assert_eq!(
        lock_of(&s, "user"),
        Some(FailureCause::FailedSource),
        "/reset"
    );
    assert!(s.is_locked(), "/reset keeps the session locked");

    assert!(save_and_reload(&mut s, &path, TYPE_V1));
    assert_eq!(lock_of(&s, "user"), None);
    assert!(!s.failed_modules.contains_key(&user) && !s.is_locked());
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.5 (session lock) — while the module
// stands failed with failed source, no regeneration writes the saved file, and
// a definition turn is refused naming the file with the save remedy, leaving
// the session unchanged; an expression is refused too.
#[test]
fn failed_source_module_keeps_saved_file_and_refuses_definition_turns() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, path) = session_with_live_type(root.path());
    assert!(!save_and_reload(&mut s, &path, TYPE_BODY_ERROR));

    s.regenerate_backing_file();
    assert_eq!(std::fs::read_to_string(&path).unwrap(), TYPE_BODY_ERROR);

    let CommandResult::Final(refused) = s.process_commands("(defn h [] 2)", &mut Vec::new()) else {
        panic!("a definition turn in a locked session must be refused");
    };
    assert!(
        refused.contains("user.cl") && refused.contains("does not compile"),
        "{refused}"
    );
    assert!(!refused.contains("restart"), "{refused}");
    let user_table = s.shared.symbol_tables.get(&ModuleFullPath::from("user"));
    assert!(user_table.unwrap().get("h").is_none());
    let CommandResult::Final(expression) = s.process_commands("(g)", &mut Vec::new()) else {
        panic!("an expression is refused while locked");
    };
    assert!(expression.starts_with("Cannot evaluate"), "{expression}");
    s.shutdown();
}

// spec: design/int/session-transaction.md §2.6 — the type pass precedes the
// per-key guard, so a sum type's visibility change is refused with the restart
// remedy rather than the declaration-visibility refusal's reload remedy.
#[test]
fn sum_visibility_reload_is_refused_with_the_restart_remedy() {
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("user.cl");
    std::fs::write(&path, "(deftype S A B)\n").unwrap();
    let mut s = repl_session(root.path());
    s.register_module("user").unwrap();

    std::fs::write(&path, "(deftype- S A B)\n").unwrap();
    let error = attempt(s.reload_module(
        &ModuleFullPath::from("user"),
        &path,
        Default::default(),
        &Default::default(),
    ))
    .unwrap_err()
    .to_string();
    assert!(
        error.contains("user/S") && error.contains("restart"),
        "{error}"
    );
    assert!(!error.contains("reload"), "{error}");
    assert_eq!(restart_required_type(&s, "user").as_deref(), Some("user/S"));
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.8, §14.5 (session lock);
// design/int/repl-lifecycle.md §1.3.1 (Status is the last attempt) — the
// restart-required failure stands through `/reset`; a later failing save that
// is not structural records failed source, and a successful reload releases
// the module.
#[test]
fn restart_required_stands_until_a_successful_reload() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, path) = session_with_live_type(root.path());
    let user = ModuleFullPath::from("user");
    assert!(!save_and_reload(&mut s, &path, TYPE_STRUCTURAL));

    s.dispatch_command(crate::repl::ReplCommand::Reset, &mut Vec::new());
    assert_eq!(
        restart_required_type(&s, "user").as_deref(),
        Some("user/T"),
        "/reset"
    );
    assert!(!save_and_reload(&mut s, &path, TYPE_BODY_ERROR));
    assert_eq!(
        lock_of(&s, "user"),
        Some(FailureCause::FailedSource),
        "later failure"
    );

    assert!(save_and_reload(&mut s, &path, TYPE_V1));
    assert_eq!(lock_of(&s, "user"), None);
    assert!(!s.failed_modules.contains_key(&user) && !s.is_locked());
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.8, §14.5 (session lock) — no
// regeneration writes the retained file, and a definition turn is refused
// naming the file, the type and the restart, leaving the session unchanged; an
// expression is refused too.
#[test]
fn restart_required_module_keeps_saved_file_and_refuses_definition_turns() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, path) = session_with_live_type(root.path());
    assert!(!save_and_reload(&mut s, &path, TYPE_STRUCTURAL));

    s.regenerate_backing_file();
    assert_eq!(std::fs::read_to_string(&path).unwrap(), TYPE_STRUCTURAL);

    let CommandResult::Final(refused) = s.process_commands("(defn h [] 2)", &mut Vec::new()) else {
        panic!("a definition turn in a restart-required module must be refused");
    };
    assert!(
        refused.contains("user.cl") && refused.contains("user/T") && refused.contains("restart"),
        "{refused}"
    );
    let user_table = s.shared.symbol_tables.get(&ModuleFullPath::from("user"));
    assert!(user_table.unwrap().get("h").is_none());
    let CommandResult::Final(expression) = s.process_commands("(g)", &mut Vec::new()) else {
        panic!("an expression is refused while locked");
    };
    assert!(expression.starts_with("Cannot evaluate"), "{expression}");
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.5 (session lock), §14.8;
// design/int/repl-lifecycle.md §1.2 (Waiting), §1.3.1 — the lock is one
// session state: after a structural refusal of `shapes`, its dependent `user`
// waits rather than failing, a saved `user` still importing `shapes` waits
// too, and a definition in the unrelated module `other` is refused, leaving
// every file as saved.
#[test]
fn session_lock_holds_in_every_module_while_a_dependent_waits() {
    const SHAPES_V1: &str = "(import [primitives [*]])\n(deftype T [:Int v])\n";
    const SHAPES_STRUCTURAL: &str = "(import [primitives [*]])\n(deftype T [:String v])\n";
    const USER: &str = "(import [shapes [T]])\n(import [other [base]])\n(defn one [] 1)\n";
    const OTHER: &str = "(defn base [] 5)\n";
    let root = tempfile::tempdir().unwrap();
    let shapes = root.path().join("shapes.cl");
    std::fs::write(&shapes, SHAPES_V1).unwrap();
    let other_file = root.path().join("other.cl");
    std::fs::write(&other_file, OTHER).unwrap();
    let user_file = root.path().join("user.cl");
    std::fs::write(&user_file, USER).unwrap();
    let mut s = repl_session(root.path());
    s.register_module("user").unwrap();

    assert!(!save_and_reload(&mut s, &shapes, SHAPES_STRUCTURAL));
    assert_eq!(
        restart_required_type(&s, "shapes").as_deref(),
        Some("shapes/T")
    );
    assert_eq!(lock_of(&s, "user"), None, "the dependent waits");
    assert!(!save_and_reload(&mut s, &user_file, USER));
    assert_eq!(lock_of(&s, "user"), None, "the saved dependent waits");

    assert_eq!(s.handle_mod("other"), None);
    let refused = s.process_commands("(defn h [] 2)", &mut Vec::new());
    assert!(
        refusal_names(&refused, &["shapes.cl"]),
        "{}",
        shown(&refused)
    );
    s.regenerate_backing_file();
    assert_eq!(std::fs::read_to_string(&other_file).unwrap(), OTHER);
    assert_eq!(std::fs::read_to_string(&user_file).unwrap(), USER);
    assert_eq!(std::fs::read_to_string(&shapes).unwrap(), SHAPES_STRUCTURAL);
    s.shutdown();
}

// ---------------------------------------------------------------------------
// Startup recovery (repl/spec/15-session-persistence.md §15.2.3)
// ---------------------------------------------------------------------------

// spec: repl/spec/14-file-watching.md §14.6; repl/spec/15-session-persistence.md
// §15.1, §15.2.3 — an imported module that fails at startup stands failed and
// the entry waits. Recovery purges the dependency's never-compiled table, so
// `/mod` to it reloads it, reports its failure and stays put
// (design/int/int.md §8.5.1); the dependency still stands failed and no
// regeneration writes its file.
#[test]
fn startup_failed_dependency_stands_failed_through_a_mod_load_and_keeps_its_file() {
    const FAILING_LIB: &str = "(defn keep-me [] (nope))\n";
    let root = tempfile::tempdir().unwrap();
    let lib_path = root.path().join("lib.cl");
    write_files(
        root.path(),
        &[
            ("lib.cl", FAILING_LIB),
            ("user.cl", "(import [lib [keep-me]])\n(defn g [] 1)\n"),
        ],
    );
    let (mut s, report) = started_session(root.path());

    assert!(report.is_some(), "the startup failure is reported");
    assert_eq!(lock_of(&s, "lib"), Some(FailureCause::FailedSource));
    assert_eq!(lock_of(&s, "user"), None, "the entry waits");

    assert!(matches!(
        s.handle_mod("lib"),
        Some(crate::repl::commands::ModReport::Refused(_))
    ));
    assert_eq!(s.current_module_path(), ModuleFullPath::from("user"));
    assert_eq!(lock_of(&s, "lib"), Some(FailureCause::FailedSource));
    s.regenerate_backing_file();
    assert_eq!(std::fs::read_to_string(&lib_path).unwrap(), FAILING_LIB);
    s.shutdown();
}

const SIBLING_V1: &str = "(import [primitives [*]])\n(defn sib [] 1)\n";
const SIBLING_BODY_ERROR: &str = "(import [primitives [*]])\n(defn sib [] (nope))\n";

/// A REPL session whose entry imports `lib` (holding `TYPE_V1`) and `count`
/// modules unrelated to it; returns `lib`'s file and theirs.
fn session_with_siblings(root: &Path, count: usize) -> (CompilerSession, PathBuf, Vec<PathBuf>) {
    let lib = root.join("lib.cl");
    std::fs::write(&lib, TYPE_V1).unwrap();
    let mut entry = String::from("(import [lib [T]])\n");
    let mut siblings = Vec::new();
    for i in 0..count {
        let file = root.join(format!("sib{i}.cl"));
        std::fs::write(&file, SIBLING_V1).unwrap();
        // Each sibling's `sib` is bound under its own spelling: two same-typed
        // `sib` exposures in one module are refused (spec §8.6.4).
        entry.push_str(&format!("(import [sib{i} [(sib sib{i})]])\n"));
        siblings.push(file);
    }
    std::fs::write(root.join("user.cl"), entry).unwrap();
    let mut s = repl_session(root);
    s.register_module("user").unwrap();
    (s, lib, siblings)
}

/// Leave each sibling standing `Failed` through a reload with a body error.
fn fail_siblings(s: &mut CompilerSession, siblings: &[PathBuf]) {
    for file in siblings {
        assert!(!save_and_reload(s, file, SIBLING_BODY_ERROR));
    }
}

// spec: repl/spec/14-file-watching.md §14.8; design/int/repl-lifecycle.md §1.3
// Outcome — a structural reload beside a standing failure reports its own
// refusal and records its own marker. Fresh sessions reseed the scheduler's map
// order; the every-module wait was right only when `lib` came first among the
// failed modules.
#[test]
fn structural_reload_beside_a_failed_module_reports_its_own_refusal() {
    const SESSIONS: usize = 5;
    const SIBLINGS: usize = 3;
    let lib = ModuleFullPath::from("lib");
    for run in 0..SESSIONS {
        let root = tempfile::tempdir().unwrap();
        let (mut s, lib_file, siblings) = session_with_siblings(root.path(), SIBLINGS);
        fail_siblings(&mut s, &siblings);

        std::fs::write(&lib_file, TYPE_STRUCTURAL).unwrap();
        let error =
            attempt(s.reload_module(&lib, &lib_file, Default::default(), &Default::default()))
                .unwrap_err()
                .to_string();
        assert!(
            error.contains("lib/T") && error.contains("restart"),
            "run {run}: {error}"
        );
        assert_eq!(
            restart_required_type(&s, "lib").as_deref(),
            Some("lib/T"),
            "run {run}"
        );
        s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.8; design/int/repl-lifecycle.md §1.3
// Outcome — a successful reload succeeds while another module stands `Failed`,
// and releases the module from the failed set with its restart marker.
#[test]
fn reload_beside_a_failed_module_succeeds_and_lifts_its_restart_marker() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, lib_file, siblings) = session_with_siblings(root.path(), 1);
    let lib = ModuleFullPath::from("lib");
    assert!(!save_and_reload(&mut s, &lib_file, TYPE_STRUCTURAL));
    assert_eq!(restart_required_type(&s, "lib").as_deref(), Some("lib/T"));
    fail_siblings(&mut s, &siblings);

    std::fs::write(&lib_file, TYPE_V1).unwrap();
    attempt(s.reload_module(&lib, &lib_file, Default::default(), &Default::default())).unwrap();
    assert_eq!(restart_required_type(&s, "lib"), None);
    assert!(!s.failed_modules.contains_key(&lib));
    assert!(s.shared.scheduler.is_failed(&ModuleFullPath::from("sib0")));
    s.shutdown();
}

// ---------------------------------------------------------------------------
// Whole-file rebuild (design/int/session-transaction.md §7.3.4) and the one
// reload executor (design/int/repl-lifecycle.md §1.2, §1.3.1)
// ---------------------------------------------------------------------------

const REBUILD_V1: &str = "(defn g [] 1)\n(defn h [] 2)\n";

/// A REPL session whose `user` module was loaded from `root/user.cl` holding
/// `source`.
fn rebuild_session(root: &Path, source: &str) -> (CompilerSession, PathBuf) {
    let path = root.join("user.cl");
    std::fs::write(&path, source).unwrap();
    let mut s = repl_session(root);
    s.register_module("user").unwrap();
    (s, path)
}

/// Save `source` to `path` and rebuild `user` alone from it.
fn rebuild_user(s: &mut CompilerSession, path: &Path, source: &str) -> Result<(), CranelispError> {
    std::fs::write(path, source).unwrap();
    reload_user(s, path)
}

fn table_of(s: &CompilerSession, module: &str) -> SessionSymbolTable {
    s.shared
        .symbol_tables
        .get(&ModuleFullPath::from(module))
        .expect("module has a table")
        .clone()
}

fn symbol_names(table: &SessionSymbolTable) -> Vec<String> {
    let mut names: Vec<String> = table
        .all_symbols()
        .map(|(name, _)| name.to_string())
        .collect();
    names.sort();
    names
}

/// Every compiled owner `table` holds, as `(owner symbol, slot)`.
fn compiled_owners(table: &SessionSymbolTable) -> Vec<(String, usize)> {
    table
        .codegen_targets()
        .filter_map(|(target, arm)| {
            let owner = match &target {
                CallableTarget::Binding(owner)
                | CallableTarget::OverloadArm { owner, .. }
                | CallableTarget::MacroClause { owner, .. } => owner,
                _ => return None,
            };
            match &arm.life {
                Life::Concrete {
                    slot,
                    realization: Realization::Body { code: Some(_), .. },
                    ..
                } => Some((owner.symbol.to_string(), slot.index())),
                _ => None,
            }
        })
        .collect()
}

fn pooled(s: &CompilerSession) -> Vec<(String, Option<usize>)> {
    s.shared
        .retained_code
        .lock()
        .unwrap()
        .iter()
        .map(|retained| (retained.fq.symbol.to_string(), retained.slot))
        .collect()
}

fn locked_with_failed_source(s: &CompilerSession, module: &str) -> bool {
    lock_of(s, module) == Some(FailureCause::FailedSource)
}

// spec: design/int/session-transaction.md §7.3.1 — a rebuild whose source
// omits `h` leaves it absent with no record, pools its compiled owner and
// tombstones nothing; the module keeps its GOT.
#[test]
fn rebuild_omitting_a_function_leaves_it_absent_with_its_owner_pooled() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, path) = rebuild_session(root.path(), REBUILD_V1);
    let before = table_of(&s, "user");
    let h_slot = before
        .get("h")
        .and_then(Binding::callable_got_slot)
        .expect("precondition: `h` has a slot");
    assert!(record_of(&s, "user", "h").is_some(), "precondition");

    rebuild_user(&mut s, &path, "(defn g [] 1)\n").unwrap();

    let after = table_of(&s, "user");
    assert!(after.get("h").is_none(), "binding");
    assert!(record_of(&s, "user", "h").is_none(), "record");
    assert!(after.get("g").is_some(), "control: `g` is rebuilt");
    assert!(after.retired_slots().is_empty(), "no tombstone");
    assert!(Arc::ptr_eq(&after.got, &before.got), "the GOT is kept");
    assert!(
        pooled(&s).contains(&("h".to_string(), Some(h_slot))),
        "the displaced owner is pooled"
    );
    s.shutdown();
}

const PROLOGUE_LIB: &str = "(import [primitives [*]])\n(deftrait Sh (sh [x] Int))\n\
                            (defn id [x] x)\n";
const PROLOGUE_FULL: &str = ";; The user module.\n\n(import [primitives [*]])\n\
                             (import [lib [id Sh]])\n(import [(lib l) []])\n(mod child)\n\
                             (export [(lib lm) []])\n\
                             (defn plain [] 1)\n(defn fam ([:Int x] x) ([:String s] (str-len s)))\n\
                             (defn tid [x] x)\n(defn uses-tid [] (tid 1))\n(deftype P [:Int a])\n\
                             (deftrait Tr (tr [x] Int))\n(impl Sh Int (defn sh [x] 1))\n\
                             (defmacro m [] `1)\n";

// spec: design/int/session-transaction.md §7.3.1, §7.3.4 (Prologue) — a
// rebuild keeping every kind of declaration records each once; a rebuild
// omitting them leaves every one absent, with the session state they
// established outside the table reset, no tombstone, the GOT kept and every
// displaced compiled owner pooled.
#[test]
fn rebuild_prologue_establishes_exactly_what_the_saved_source_keeps() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("lib.cl"), PROLOGUE_LIB).unwrap();
    std::fs::create_dir_all(root.path().join("user")).unwrap();
    std::fs::write(root.path().join("user").join("child.cl"), "(defn c [] 3)\n").unwrap();
    let (mut s, path) = rebuild_session(root.path(), PROLOGUE_FULL);
    let user = ModuleFullPath::from("user");
    let alias = |name: &str| cranelisp_types::module_alias_key(&user, name);
    let shell = cranelisp_types::trait_impl_key(
        &cranelisp_types::FQTypeName::new(
            ModuleFullPath::from("primitives"),
            cranelisp_types::TypeName::from("Int"),
        ),
        &cranelisp_types::FQTraitName::new(
            ModuleFullPath::from("lib"),
            cranelisp_types::TraitName::from("Sh"),
        ),
    );
    let declarations = ["P", "Tr", "fam", "m", "plain", "tid", "uses-tid"];

    rebuild_user(&mut s, &path, PROLOGUE_FULL).unwrap();
    let kept = table_of(&s, "user");
    assert_eq!(
        (
            kept.imports.len(),
            kept.submodules.len(),
            kept.written_trait_impls.len()
        ),
        (3, 1, 1),
        "each structural record once"
    );
    assert!(kept.module_preamble.is_some(), "preamble");
    for name in declarations {
        assert!(kept.get(name).is_some(), "`{name}` is kept");
    }
    let imported_id = s
        .explicit_import_sources(&user)
        .into_iter()
        .filter(|(name, _)| name == "id")
        .count();
    assert_eq!(imported_id, 1, "`id` is imported once");
    assert!(s.shared.module_aliases.get(&alias("l")).is_some());
    assert!(
        s.shared.module_aliases.get(&alias("child")).is_none(),
        "a `mod` declaration writes no alias (spec §8.11.2.1)"
    );
    assert_eq!(
        s.shared
            .module_aliases
            .get(&alias("lm"))
            .map(|entry| entry.visibility),
        Some(cranelisp_types::Visibility::Public),
        "the export mount"
    );
    assert!(table_of(&s, "lib").get(shell.as_ref()).is_some());

    let owners = compiled_owners(&kept);
    assert!(!owners.is_empty(), "precondition: compiled owners");
    rebuild_user(&mut s, &path, "(defn z [] 0)\n").unwrap();

    let bare = table_of(&s, "user");
    assert_eq!(symbol_names(&bare), ["z"], "only what the source keeps");
    assert!(bare.imports.is_empty() && bare.submodules.is_empty());
    assert!(bare.written_trait_impls.is_empty());
    assert!(bare.module_preamble.is_none(), "preamble");
    assert!(bare.retired_slots().is_empty(), "no tombstone");
    assert!(Arc::ptr_eq(&bare.got, &kept.got), "the GOT is kept");
    assert!(
        s.explicit_import_sources(&user)
            .iter()
            .all(|(name, _)| name != "id")
    );
    assert!(s.eval("(id 5)").is_err(), "`id` is unresolved");
    assert!(s.shared.module_aliases.get(&alias("l")).is_none());
    assert!(s.shared.module_aliases.get(&alias("child")).is_none());
    assert!(
        s.shared.module_aliases.get(&alias("lm")).is_none(),
        "the rebuild removes the mount"
    );
    assert!(
        table_of(&s, "lib").get(shell.as_ref()).is_none(),
        "the foreign trait home holds no shell"
    );
    let pool = pooled(&s);
    for (owner, slot) in owners {
        assert!(
            pool.contains(&(owner.clone(), Some(slot))),
            "`{owner}` at slot {slot} is pooled"
        );
    }
    s.shutdown();
}

// spec: design/int/session-transaction.md §7.3.4 (Prelude bit);
// spec/08-modules.md §8.8.1 — a rebuild that adds an explicit prelude import
// turns the fallback off; one that removes it turns the fallback on again.
#[test]
fn rebuild_recomputes_the_prelude_fallback_from_the_saved_source() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("prelude.cl"), "(defn pid [x] x)\n").unwrap();
    let (mut s, path) = rebuild_session(root.path(), "(defn g [] 1)\n");
    let user = ModuleFullPath::from("user");
    let fallback = |s: &CompilerSession| {
        s.shared
            .prelude_fallback
            .get(&user)
            .is_some_and(|enabled| *enabled)
    };
    assert!(fallback(&s), "precondition");

    rebuild_user(&mut s, &path, "(import [prelude [pid]])\n(defn g [] 1)\n").unwrap();
    assert!(!fallback(&s), "an explicit prelude import");
    rebuild_user(&mut s, &path, "(defn g [] 1)\n").unwrap();
    assert!(fallback(&s), "the import removed");
    s.shutdown();
}

// spec: design/int/session-transaction.md §7.3.4 (Unresolved omission);
// repl/spec/14-file-watching.md §14.2 steps 2–3, §14.5 (session lock) — a remaining
// definition naming an omitted function, in call or value position or from a
// template, fails as an unresolved name and leaves the module standing failed
// with failed source.
#[test]
fn rebuild_naming_an_omitted_function_fails_unresolved_and_locks() {
    for (v1, reloaded) in [
        (REBUILD_V1, "(defn g [] (h))\n"),
        (REBUILD_V1, "(defn g [] h)\n"),
        ("(defn h [] 2)\n(defn t [x] (h))\n", "(defn t [x] (h))\n"),
    ] {
        let root = tempfile::tempdir().unwrap();
        let (mut s, path) = rebuild_session(root.path(), v1);
        let error = rebuild_user(&mut s, &path, reloaded)
            .expect_err(reloaded)
            .to_string();
        assert!(error.contains('h'), "{reloaded}: {error}");
        assert!(table_of(&s, "user").get("h").is_none(), "{reloaded}");
        assert!(locked_with_failed_source(&s, "user"), "{reloaded}");
        s.shutdown();
    }
}

// spec: design/int/session-transaction.md §7.3.4 (Unresolved omission) — a
// body naming a function whose import the saved source omits fails as an
// unresolved name and stands the module failed.
#[test]
fn rebuild_naming_an_omitted_import_fails_unresolved_and_locks() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("lib.cl"), "(defn id [x] x)\n").unwrap();
    let (mut s, path) = rebuild_session(root.path(), "(import [lib [id]])\n(defn k [] (id 1))\n");

    let error = rebuild_user(&mut s, &path, "(defn k [] (id 1))\n")
        .expect_err("the import is omitted")
        .to_string();
    assert!(error.contains("id"), "{error}");
    assert!(locked_with_failed_source(&s, "user"));
    s.shutdown();
}

// spec: design/int/session-transaction.md §7.3.4 (Empty source) — a rebuild
// from a source with no checkable form succeeds with an empty table.
#[test]
fn rebuild_from_an_empty_source_leaves_an_empty_table() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, path) = rebuild_session(root.path(), REBUILD_V1);
    rebuild_user(&mut s, &path, "").unwrap();
    assert!(symbol_names(&table_of(&s, "user")).is_empty());
    s.shutdown();
}

// spec: design/int/session-transaction.md §7.3.1 — a gap keeps the attempt's
// provenance: a rebuild whose body autoloads a module mid-check still leaves
// the definition it omits absent.
#[test]
fn rebuild_resumed_after_a_dependency_gap_still_omits_the_function() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("lib.cl"), "(defn a [] 1)\n").unwrap();
    let (mut s, path) = rebuild_session(root.path(), REBUILD_V1);
    let lib = ModuleFullPath::from("lib");
    assert!(
        s.shared.scheduler.module_pool(&lib).is_none(),
        "precondition"
    );

    rebuild_user(&mut s, &path, "(defn g [] (lib/a))\n").unwrap();

    assert!(
        s.shared.scheduler.module_pool(&lib).is_some(),
        "the rebuild took the dependency gap"
    );
    let table = table_of(&s, "user");
    assert!(table.get("g").is_some() && table.get("h").is_none());
    s.shutdown();
}

// spec: design/int/session-transaction.md §7.3.2, §7.3.4 (Reference);
// repl/spec/14-file-watching.md §14.8 — the first failing rebuild holds the
// established table, and later failing rebuilds keep it, so a structural type
// change refuses every time, also after a dependency gap. Success drops it,
// and a type a successful rebuild removed may return with another structure.
#[test]
fn established_reference_survives_failures_and_drops_on_success() {
    const GAPPED_STRUCTURAL: &str =
        "(import [primitives [*]])\n(deftype T [:String v])\n(defn g [] (dep/a))\n";
    const WITHOUT_T: &str = "(import [primitives [*]])\n(defn g [] 1)\n";
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("dep.cl"), "(defn a [] 1)\n").unwrap();
    let (mut s, path) = session_with_live_type(root.path());
    let user = ModuleFullPath::from("user");
    let established = table_of(&s, "user");

    let refusal = rebuild_user(&mut s, &path, TYPE_STRUCTURAL).unwrap_err();
    assert!(refusal.to_string().contains("restart"), "{refusal}");
    let held = Arc::clone(s.reload_references.get(&user).expect("reference held"));
    assert_eq!(
        symbol_names(&held),
        symbol_names(&established),
        "the established table"
    );

    for (attempt, source) in [TYPE_STRUCTURAL, GAPPED_STRUCTURAL].into_iter().enumerate() {
        let refusal = rebuild_user(&mut s, &path, source).unwrap_err();
        assert!(
            refusal.to_string().contains("restart"),
            "attempt {attempt}: {refusal}"
        );
        assert!(
            Arc::ptr_eq(&held, s.reload_references.get(&user).unwrap()),
            "attempt {attempt} keeps the first reference"
        );
    }
    assert!(
        s.shared
            .scheduler
            .module_pool(&ModuleFullPath::from("dep"))
            .is_some(),
        "the gapped attempt loaded its dependency"
    );

    rebuild_user(&mut s, &path, WITHOUT_T).unwrap();
    assert!(!s.reload_references.contains_key(&user), "success drops it");
    rebuild_user(&mut s, &path, TYPE_STRUCTURAL).expect("`T` returns with a new structure");
    s.shutdown();
}

// spec: design/int/session-transaction.md §7.3.3, §7.3.4 (GOT reuse), §7.5 —
// rebuilds reuse slot indices on the module's one GOT: more rebuilds of a
// module whose every callable changes type than the GOT has slots all succeed,
// retiring nothing. An increment's type-changing redefinition still retires
// its slot, and the next mint does not reissue it.
#[test]
fn repeated_rebuilds_reuse_got_slots_while_increments_retire_theirs() {
    const CALLABLES: usize = 128;
    const REBUILDS: usize = 9;
    assert!(CALLABLES * REBUILDS > cranelisp_types::GOT_TABLE_SIZE);
    let generation = |n: usize| -> String {
        (0..CALLABLES)
            .map(|i| {
                if n % 2 == 0 {
                    format!("(defn f{i} [] {i})\n")
                } else {
                    format!("(defn f{i} [] \"{i}\")\n")
                }
            })
            .collect()
    };
    let root = tempfile::tempdir().unwrap();
    let (mut s, path) = rebuild_session(root.path(), &generation(0));
    let got = Arc::clone(&table_of(&s, "user").got);

    for n in 1..=REBUILDS {
        rebuild_user(&mut s, &path, &generation(n)).unwrap_or_else(|e| panic!("rebuild {n}: {e}"));
        let table = table_of(&s, "user");
        assert!(Arc::ptr_eq(&table.got, &got), "rebuild {n} keeps the GOT");
        assert!(
            table.retired_slots().is_empty(),
            "rebuild {n} retires nothing"
        );
    }

    s.eval("(defn q [] 1)").unwrap();
    let q_slot = table_of(&s, "user")
        .get("q")
        .and_then(Binding::callable_got_slot)
        .unwrap();
    s.eval("(defn q [] \"one\")").unwrap();
    let table = table_of(&s, "user");
    assert!(
        table
            .retired_slots()
            .iter()
            .any(|retired| retired.slot.index() == q_slot),
        "the increment retires `q`'s slot"
    );
    s.eval("(defn r [] 2)").unwrap();
    assert_ne!(
        table_of(&s, "user")
            .get("r")
            .and_then(Binding::callable_got_slot),
        Some(q_slot),
        "no reissue"
    );
    s.shutdown();
}

// spec: design/int/repl-lifecycle.md §1.2 (Order check) — two modules change
// together and the earlier-sorting one's new source adds a qualified call into
// the other: the plan built it first, against the other's displaced
// generation, so the order check rebuilds it after the other and the call
// reaches the new definition rather than the slot it vacated.
#[test]
fn order_check_rebuilds_a_new_qualified_caller_after_its_callee() {
    let root = tempfile::tempdir().unwrap();
    let zlib = root.path().join("zlib.cl");
    let app = root.path().join("app.cl");
    std::fs::write(&zlib, "(defn b [] 1)\n(defn f [] 2)\n").unwrap();
    std::fs::write(&app, "(defn run [] 0)\n").unwrap();
    let mut s = repl_session(root.path());
    s.eval("(import [zlib [f]])").unwrap();
    s.eval("(import [app [run]])").unwrap();
    let run = |s: &mut CompilerSession| s.eval("(app/run)").unwrap().expect("a value").value();
    assert_eq!(run(&mut s), 0, "precondition");

    std::fs::write(&app, "(defn run [] (zlib/f))\n").unwrap();
    std::fs::write(&zlib, "(defn f [] 5)\n").unwrap();
    let outcomes = s.run_reload_plan(vec![
        (ModuleFullPath::from("app"), app),
        (ModuleFullPath::from("zlib"), zlib),
    ]);

    assert!(
        outcomes.iter().all(|outcome| outcome.status.is_rebuilt()),
        "{:?}",
        outcomes
            .iter()
            .filter_map(|o| o.notice())
            .collect::<Vec<_>>()
    );
    // `user`, whose import turns wrote `user.cl`, is rebuilt as a dependent.
    assert_eq!(
        outcomes
            .iter()
            .filter(|outcome| outcome.module.as_ref() != "user")
            .count(),
        2,
        "one outcome per changed module"
    );
    assert_eq!(run(&mut s), 5);
    s.shutdown();
}

// spec: design/int/repl-lifecycle.md §1.3.1 — a dependent that fails in a
// watcher plan rooted at its changed dependency stands failed, while the
// dependency that compiled does not.
#[test]
fn watcher_plan_locks_a_failed_dependent() {
    let root = tempfile::tempdir().unwrap();
    let lib = root.path().join("lib.cl");
    std::fs::write(&lib, "(defn f [] 1)\n").unwrap();
    let (mut s, _path) = rebuild_session(root.path(), "(import [lib [f]])\n(defn k [] (f))\n");

    assert!(save_and_reload(&mut s, &lib, "(defn f2 [] 1)\n"));

    assert_eq!(lock_of(&s, "lib"), None);
    assert!(locked_with_failed_source(&s, "user"));
    s.shutdown();
}

// spec: design/int/repl-lifecycle.md §1.3.1; design/int/session-persistence.md
// §2.4.5 — `/mod`'s recompile of a cache-installed module runs through the
// executor: its failure is reported and leaves the module standing failed.
#[test]
fn mod_recompile_failure_locks_the_module() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session_importing_lib(root.path());
    mark_cache_installed(&s, "lib");
    std::fs::write(root.path().join("lib.cl"), "(defn base [] (nope))\n").unwrap();

    let Some(crate::repl::commands::ModReport::RecompileFailed(failure)) = s.handle_mod("lib")
    else {
        panic!("the failed recompile is reported");
    };

    assert!(failure.starts_with("[errors: lib.cl]"), "{failure}");
    assert!(locked_with_failed_source(&s, "lib"));
    s.shutdown();
}

// ---------------------------------------------------------------------------
// Reload next basket: failure dependencies and the startup reset
// (design/int/repl-lifecycle.md §1.2.1, §1.3.1), module cycles at publication
// (design/int/int.md §6.11) and the `/mod` target (int.md §8.5.1)
// ---------------------------------------------------------------------------

/// Start a REPL over `root` as `main.rs` does: load the entry `user`, and
/// recover from the failed start when that fails. Returns the startup
/// report.
fn started_session(root: &Path) -> (CompilerSession, Option<String>) {
    let mut s = repl_session(root);
    let started = s
        .register_module("user")
        .and_then(|_| s.wait_inmem_complete().map_err(CranelispError::from));
    let report = match started {
        Ok(()) => None,
        Err(error) => recover(&mut s, "user", &error),
    };
    s.mark_entry_eval_owned();
    (s, report)
}

/// Recover from `error`, the failed start of `entry`, as `main.rs` does;
/// returns the startup report.
fn recover(s: &mut CompilerSession, entry: &str, error: &CranelispError) -> Option<String> {
    s.recover_startup_failure(entry, error)
        .report()
        .map(str::to_string)
}

/// Start a REPL over `root` as `main.rs` does and return its restore notice.
fn restore_notice_after_start(root: &Path) -> Option<String> {
    let mut s = repl_session(root);
    let started = s
        .register_module("user")
        .and_then(|_| s.wait_inmem_complete().map_err(CranelispError::from));
    let recovery = started
        .err()
        .map(|error| s.recover_startup_failure("user", &error));
    let notice = s.startup_restore_notice(&ModuleFullPath::from("user"), recovery.as_ref());
    s.shutdown();
    notice
}

fn write_files(root: &Path, files: &[(&str, &str)]) {
    for (name, text) in files {
        let path = root.join(name);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::write(path, text).unwrap();
    }
}

fn has_table(s: &CompilerSession, module: &str) -> bool {
    s.shared
        .symbol_tables
        .contains_key(&ModuleFullPath::from(module))
}

fn maps_file(s: &CompilerSession, file: &Path) -> bool {
    let canonical = file.canonicalize().unwrap();
    s.shared
        .file_to_module
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .contains_key(&canonical)
}

fn failure_dependencies_of(s: &CompilerSession, module: &str) -> Vec<String> {
    s.failure_dependencies
        .get(&ModuleFullPath::from(module))
        .map(|dependencies| dependencies.iter().map(|m| m.to_string()).collect())
        .unwrap_or_default()
}

/// The import chain `user` → `lib` → `base` whose `base` fails at startup.
const CHAIN_FAILING_BASE: &[(&str, &str)] = &[
    ("base.cl", "(defn b [] (undefined-name 1))\n"),
    ("lib.cl", "(import [base [b]])\n(defn f [] (b))\n"),
    ("user.cl", "(import [lib [f]])\n(defn g [] 1)\n"),
];

// spec: design/int/repl-lifecycle.md §1.3.1 (A failed load's record,
// Startup), §1.2.1 — recovery leaves no table for a dependency that never
// compiled while keeping it mapped for the watcher: `base`, which failed in
// its own source, stands failed and `lib`, refused through it, waits. The
// entry keeps a table and waits, and each module's failure dependency is
// recorded.
#[test]
fn startup_reset_purges_never_compiled_dependencies_and_records_their_failure_dependencies() {
    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), CHAIN_FAILING_BASE);
    let (mut s, report) = started_session(root.path());
    assert!(
        report.is_some(),
        "precondition: the startup failure is reported"
    );

    for dependency in ["lib", "base"] {
        assert!(!has_table(&s, dependency), "`{dependency}` keeps no table");
        assert!(maps_file(&s, &root.path().join(format!("{dependency}.cl"))));
    }
    assert_eq!(lock_of(&s, "base"), Some(FailureCause::FailedSource));
    assert_eq!(lock_of(&s, "lib"), None, "`lib` waits");
    assert!(has_table(&s, "user"), "the entry keeps a table");
    assert_eq!(lock_of(&s, "user"), None, "the entry waits");
    assert_eq!(failure_dependencies_of(&s, "lib"), vec!["base"]);
    assert_eq!(failure_dependencies_of(&s, "user"), vec!["lib"]);
    assert_eq!(
        failure_dependencies_of(&s, "base"),
        vec!["prelude"],
        "`base` failed in its own source, which names only its implicit prelude"
    );
    s.shutdown();
}

/// Start a REPL over `user` → `lib` → `base` in which `lib` fails in its own
/// source against `base`, and return the session.
fn own_source_failure_session(root: &Path, base: &str, lib: &str) -> CompilerSession {
    write_files(
        root,
        &[
            ("base.cl", base),
            ("lib.cl", lib),
            ("user.cl", "(import [lib [f]])\n(defn g [] 1)\n"),
        ],
    );
    let (s, report) = started_session(root);
    assert!(
        report.is_some(),
        "precondition: the startup failure is reported"
    );
    assert!(!has_table(&s, "lib"), "precondition: recovery purged `lib`");
    s
}

const BASE_B: &str = "(defn b [] 1)\n";

/// `(base source, lib source)` pairs in which `lib` fails in its own source
/// against `base` at each stage of its attempt.
const OWN_SOURCE_FAILURES: &[(&str, &str, &str)] = &[
    (
        "Pass 0 import of a name `base` lacks",
        BASE_B,
        "(import [base [c]])\n(defn f [] 1)\n",
    ),
    (
        "Pass 0 export of a name `base` lacks",
        BASE_B,
        "(export [base [c]])\n(defn f [] 1)\n",
    ),
    (
        "Pass 1 expansion of a macro imported from `base`",
        "(defmacro m [x] x)\n",
        "(import [base [m]])\n(defn f [] (m))\n",
    ),
    (
        "type pass through an import",
        BASE_B,
        "(import [base [b]])\n(defn f [] (b 1))\n",
    ),
    (
        "type pass through a qualified reference",
        BASE_B,
        "(defn f [] (base/b 1))\n",
    ),
    (
        "type pass through an import alias",
        BASE_B,
        "(import [(base bs) []])\n(defn f [] (bs/b 1))\n",
    ),
    (
        "type pass on a reference only a macro's expansion wrote",
        BASE_B,
        "(defmacro call-b [] `(base/b 1))\n(defn f [] (call-b))\n",
    ),
    (
        "macro checkpoint's type pass",
        BASE_B,
        "(defmacro bad [] (let [v (base/b 1)] `1))\n(defn f [] 1)\n",
    ),
];

// spec: design/int/repl-lifecycle.md §1.2.1 (The attempt failure exit) — a
// failure of `lib` in its own source against `base`, at every stage of its
// attempt, leaves `base` in `lib`'s failure dependencies, and startup
// recovery carries them past the purge of `lib`'s table.
#[test]
fn own_source_failure_at_every_stage_records_the_dependency_it_failed_against() {
    let mut missing = Vec::new();
    for (stage, base, lib) in OWN_SOURCE_FAILURES {
        let root = tempfile::tempdir().unwrap();
        let mut s = own_source_failure_session(root.path(), base, lib);
        let recorded = failure_dependencies_of(&s, "lib");
        if !recorded.contains(&"base".to_string()) {
            missing.push(format!("{stage}: {recorded:?}"));
        }
        s.shutdown();
    }
    assert!(missing.is_empty(), "`base` not recorded: {missing:#?}");
}

// spec: design/int/repl-lifecycle.md §1.2.1 — a qualified symbol inside
// reader-quoted data is data, not a dependency.
#[test]
fn own_source_failure_does_not_record_a_module_named_only_in_quoted_data() {
    let root = tempfile::tempdir().unwrap();
    let mut s = own_source_failure_session(
        root.path(),
        BASE_B,
        "(defn f [] (let [q (quote base/b)] (nope)))\n",
    );
    assert!(
        !failure_dependencies_of(&s, "lib").contains(&"base".to_string()),
        "{:?}",
        failure_dependencies_of(&s, "lib")
    );
    s.shutdown();
}

// spec: design/int/repl-lifecycle.md §1.2.1 — an increment's failure changes
// nothing and records nothing.
#[test]
fn a_failed_increment_records_no_failure_dependency() {
    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), &[("base.cl", BASE_B)]);
    let mut s = repl_session(root.path());
    assert!(s.eval("(defn k [] (base/b 1))").is_err());
    assert!(
        s.shared
            .scheduler
            .failure_dependencies(&ModuleFullPath::from("user"))
            .is_empty()
    );
    s.shutdown();
}

// spec: design/int/repl-lifecycle.md §1.2 (Guards), §1.2.1 — after startup
// recovery of `user` → `lib` → `base` with `lib` failing in its own source
// against `base`, in Pass 0 or in its type pass, a save of `base` selects
// `lib` and then `user`, and both recompile.
#[test]
fn dependency_save_selects_a_module_failed_against_it_in_its_own_source() {
    for (stage, lib, fixed_base) in [
        (
            "Pass 0",
            "(import [base [c]])\n(defn f [] (c))\n",
            "(defn c [] 2)\n",
        ),
        (
            "type pass",
            "(import [base [b]])\n(defn f [] (b 1))\n",
            "(defn b [x] x)\n",
        ),
    ] {
        let root = tempfile::tempdir().unwrap();
        let mut s = own_source_failure_session(root.path(), BASE_B, lib);
        let base_file = root.path().join("base.cl");
        std::fs::write(&base_file, fixed_base).unwrap();

        let outcomes = s.run_reload_plan(vec![(ModuleFullPath::from("base"), base_file)]);

        let order: Vec<&str> = outcomes.iter().map(|o| o.module.as_ref()).collect();
        let notices: Vec<String> = outcomes.iter().filter_map(|o| o.notice()).collect();
        assert_eq!(order, ["base", "lib", "user"], "{stage}: {notices:?}");
        assert!(
            outcomes.iter().all(|outcome| outcome.status.is_rebuilt()),
            "{stage}: {notices:?}"
        );
        s.shutdown();
    }
}

/// `b` calls `a/f`; the session loads both.
fn qualified_pair_session(root: &Path, b_source: &str) -> CompilerSession {
    write_files(root, &[("a.cl", "(defn f [] 1)\n"), ("b.cl", b_source)]);
    let mut s = repl_session(root);
    s.eval("(b/g)").unwrap();
    s.eval("(a/f)").unwrap();
    s
}

fn defines(s: &CompilerSession, module: &str, name: &str) -> bool {
    symbol_names(&table_of(s, module))
        .iter()
        .any(|defined| defined == name)
}

// spec: design/int/int.md §6.11 — an increment in `a` whose staged callee
// reaches `b`, while `b`'s live table reaches `a`, is refused naming
// `a -> b -> a` and leaves `a`'s table without it; the same turn is accepted
// when `b` does not reach `a`.
#[test]
fn increment_closing_a_qualified_cycle_is_refused_with_the_table_unchanged() {
    let root = tempfile::tempdir().unwrap();
    let mut s = qualified_pair_session(root.path(), "(defn g [] (a/f))\n");
    assert_eq!(s.handle_mod("a"), None);
    let error = s
        .eval("(defn h [] (b/g))")
        .err()
        .expect("the cyclic turn is refused")
        .to_string();
    assert!(
        error.contains("circular dependency detected: a -> b -> a"),
        "{error}"
    );
    assert!(!defines(&s, "a", "h"));
    s.shutdown();

    let control = tempfile::tempdir().unwrap();
    let mut s = qualified_pair_session(control.path(), "(defn g [] 3)\n");
    assert_eq!(s.handle_mod("a"), None);
    s.eval("(defn h [] (b/g))").unwrap();
    assert!(defines(&s, "a", "h"));
    s.shutdown();
}

/// A `defmacro` in `a` whose clause calls `b/g`.
const MACRO_CALLING_B: &str = "(defmacro m [] (let [v (b/g)] `1))";

// spec: design/int/int.md §6.11 (Where) — a macro checkpoint in `a` whose
// clause calls `b/g`, while `b`'s live table reaches `a`, is refused naming
// `a -> b -> a` and publishes no macro; the same checkpoint is accepted when
// `b` does not reach `a`.
#[test]
fn macro_checkpoint_closing_a_qualified_cycle_is_refused_and_publishes_nothing() {
    let root = tempfile::tempdir().unwrap();
    let mut s = qualified_pair_session(root.path(), "(defn g [] (a/f))\n");
    assert_eq!(s.handle_mod("a"), None);
    let error = s
        .eval(MACRO_CALLING_B)
        .err()
        .expect("the cyclic checkpoint is refused")
        .to_string();
    assert!(
        error.contains("circular dependency detected: a -> b -> a"),
        "{error}"
    );
    assert!(!defines(&s, "a", "m"));
    s.shutdown();

    let control = tempfile::tempdir().unwrap();
    let mut s = qualified_pair_session(control.path(), "(defn g [] 3)\n");
    assert_eq!(s.handle_mod("a"), None);
    s.eval(MACRO_CALLING_B).unwrap();
    assert!(defines(&s, "a", "m"));
    s.shutdown();
}

// spec: design/int/int.md §6.11 (Unsettled members) — a rebuild of `a` whose
// macro checkpoint calls `b/g` is accepted while `b`, whose pre-plan table
// still reaches `a`, is among the members the pass rebuilds later.
#[test]
fn macro_checkpoint_in_a_rebuild_skips_members_rebuilt_later() {
    let root = tempfile::tempdir().unwrap();
    let mut s = qualified_pair_session(root.path(), "(defn g [] (a/f))\n");
    let (a_file, b_file) = (root.path().join("a.cl"), root.path().join("b.cl"));
    std::fs::write(&a_file, format!("(defn f [] 1)\n{MACRO_CALLING_B}\n")).unwrap();
    std::fs::write(&b_file, "(defn g [] 3)\n").unwrap();

    let outcomes = s.run_reload_plan(vec![
        (ModuleFullPath::from("a"), a_file),
        (ModuleFullPath::from("b"), b_file),
    ]);

    let notices: Vec<String> = outcomes.iter().filter_map(|o| o.notice()).collect();
    assert!(
        outcomes.iter().all(|outcome| outcome.status.is_rebuilt()),
        "{notices:?}"
    );
    assert!(defines(&s, "a", "m"));
    s.shutdown();
}

// spec: design/int/repl-lifecycle.md §1.2 (Cycles), §1.3.1 — a plan whose root
// closes a qualified cycle ends with the refused member failed, naming the
// cycle, and the member that depends on it waiting, so the session is
// locked; its acyclic twin rebuilds every member.
#[test]
fn reload_plan_closing_a_qualified_cycle_fails_one_member_and_the_other_waits() {
    for (h_body, cyclic) in [("(b/g)", true), ("2", false)] {
        let root = tempfile::tempdir().unwrap();
        let mut s = qualified_pair_session(root.path(), "(defn g [] (a/f))\n");
        let a_file = root.path().join("a.cl");
        std::fs::write(&a_file, format!("(defn h [] {h_body})\n(defn f [] 5)\n")).unwrap();

        let outcomes = s.run_reload_plan(vec![(ModuleFullPath::from("a"), a_file)]);

        let notices: Vec<String> = outcomes.iter().filter_map(|o| o.notice()).collect();
        let failed: Vec<&str> = ["a", "b"]
            .into_iter()
            .filter(|member| stands_failed(&s, member))
            .collect();
        if cyclic {
            assert_eq!(failed.len(), 1, "{notices:?}");
            let waiting = if failed == ["a"] { "b" } else { "a" };
            assert_eq!(notice_of(&outcomes, waiting), None, "{notices:?}");
            assert!(
                notice_of(&outcomes, failed[0])
                    .is_some_and(|notice| notice.contains("circular dependency detected")),
                "{notices:?}"
            );
        } else {
            assert!(failed.is_empty(), "{notices:?}");
            assert!(
                outcomes.iter().all(|outcome| outcome.status.is_rebuilt()),
                "{notices:?}"
            );
        }
        s.shutdown();
    }
}

// spec: design/int/repl-lifecycle.md §1.2 (Cycles); design/int/int.md §6.11
// (Unsettled members) — two roots change together: `b` drops its reference to
// `a` and `a` adds one to `b`. The plan rebuilds `a` first, while `b`'s live
// table still holds its pre-plan edge to `a`; that edge does not refuse `a`,
// and both succeed.
#[test]
fn reload_plan_swapping_a_reference_between_two_roots_rebuilds_both() {
    let root = tempfile::tempdir().unwrap();
    let mut s = qualified_pair_session(root.path(), "(defn g [] (a/f))\n");
    let (a_file, b_file) = (root.path().join("a.cl"), root.path().join("b.cl"));
    std::fs::write(&b_file, "(defn g [] 2)\n").unwrap();
    std::fs::write(&a_file, "(defn f [] (b/g))\n").unwrap();

    let outcomes = s.run_reload_plan(vec![
        (ModuleFullPath::from("a"), a_file),
        (ModuleFullPath::from("b"), b_file),
    ]);

    assert!(
        outcomes.iter().all(|outcome| outcome.status.is_rebuilt()),
        "{:?}",
        outcomes
            .iter()
            .filter_map(|outcome| outcome.notice())
            .collect::<Vec<_>>()
    );
    assert_eq!(s.eval("(a/f)").unwrap().expect("a value").value(), 2);
    s.shutdown();
}

fn tables_held(s: &CompilerSession) -> std::collections::BTreeSet<String> {
    s.shared
        .symbol_tables
        .iter()
        .map(|entry| entry.key().to_string())
        .collect()
}

// spec: design/int/int.md §8.5.1 — `/mod` on a name with no module reports an
// error naming it and leaves the current module and the set of tables
// unchanged.
#[test]
fn mod_unknown_name_is_refused_leaving_module_and_tables_unchanged() {
    let root = tempfile::tempdir().unwrap();
    let mut s = repl_session(root.path());
    let before = tables_held(&s);

    let report = s.handle_mod("nonexistent");

    let Some(crate::repl::commands::ModReport::Refused(refusal)) = report else {
        panic!("the unknown module is refused: {report:?}");
    };
    assert!(
        refusal.contains("'nonexistent'") && refusal.contains("not found"),
        "{refusal}"
    );
    assert_eq!(s.current_module_path(), ModuleFullPath::from("user"));
    assert_eq!(tables_held(&s), before);
    s.shutdown();
}

// spec: design/int/int.md §8.5.1 — `/mod` on a module not yet loaded loads its
// file and switches to it, and the module's definitions resolve there.
#[test]
fn mod_loads_an_unloaded_file_backed_module_and_switches_to_it() {
    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), &[("lib.cl", "(defn keep-me [] 42)\n")]);
    let mut s = repl_session(root.path());

    assert_eq!(s.handle_mod("lib"), None);

    assert_eq!(s.current_module_path(), ModuleFullPath::from("lib"));
    assert_eq!(s.eval("(keep-me)").unwrap().expect("a value").value(), 42);
    s.shutdown();
}

// spec: design/int/int.md §8.5.1, §8.5.2; spec/08-modules.md §8.11.2.1 — from
// a module declaring `(mod y)`, `/mod y` targets the root `y`, as it does
// without the declaration; `/mod user.y` targets the child.
#[test]
fn mod_resolves_a_declared_submodules_short_name_to_the_root_module() {
    for (user, name, target) in [
        ("(mod y)\n(defn g [] 0)\n", "y", "y"),
        ("(defn g [] 0)\n", "y", "y"),
        ("(mod y)\n(defn g [] 0)\n", "user.y", "user.y"),
    ] {
        let root = tempfile::tempdir().unwrap();
        write_files(
            root.path(),
            &[
                ("y.cl", "(defn which [] 2)\n"),
                ("user/y.cl", "(defn which [] 1)\n"),
                ("user.cl", user),
            ],
        );
        let (mut s, report) = started_session(root.path());
        assert_eq!(report, None, "precondition: the entry loads");

        assert_eq!(s.handle_mod(name), None);

        assert_eq!(s.current_module_path(), ModuleFullPath::from(target));
        s.shutdown();
    }
}

// spec: design/int/int.md §8.5.1 — `/mod` on a file that fails to compile
// reports its error, stays in the current module and leaves no table.
#[test]
fn mod_on_a_failing_file_reports_its_error_and_stays_put() {
    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), &[("lib.cl", "(defn keep-me [] (nope))\n")]);
    let mut s = repl_session(root.path());

    let report = s.handle_mod("lib");

    let Some(crate::repl::commands::ModReport::Refused(refusal)) = report else {
        panic!("the failed load is reported: {report:?}");
    };
    assert!(refusal.contains("nope"), "{refusal}");
    assert_eq!(s.current_module_path(), ModuleFullPath::from("user"));
    assert!(!has_table(&s, "lib"));
    s.shutdown();
}

/// `mymod.cl` for a prelude that imports it: opted out of the implicit prelude
/// with a null import (spec §8.3.7), or carrying the fallback bit.
fn mymod_source(opted_out: bool) -> &'static str {
    if opted_out {
        "(import [prelude []])\n(defn val [] 42)\n"
    } else {
        "(defn val [] 42)\n"
    }
}

/// A session over a prelude that imports `mymod` and defines `two`; the
/// entry's turn importing `two` loads the prelude.
fn prelude_dependency_session(
    root: &Path,
    opted_out: bool,
) -> (CompilerSession, Result<(), CranelispError>) {
    write_files(
        root,
        &[
            (
                "prelude.cl",
                "(export [primitives [*]])\n(import [mymod [val]])\n(defn two [] 2)\n",
            ),
            ("mymod.cl", mymod_source(opted_out)),
        ],
    );
    let mut s = repl_session(root);
    let loaded = s.eval("(import [prelude [two]])").map(|_| ());
    (s, loaded)
}

// spec: spec/08-modules.md §8.8.1, §8.10.2; design/int/int.md §6.12 — a
// prelude importing a module with the fallback bit on closes a cycle through
// that module's implicit prelude dependency, which is refused.
#[test]
fn prelude_importing_a_module_with_the_fallback_bit_is_refused_as_a_cycle() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, loaded) = prelude_dependency_session(root.path(), false);
    let error = loaded
        .expect_err("the cyclic prelude is refused")
        .to_string();
    assert!(
        error.contains("circular dependency detected: mymod -> prelude -> mymod"),
        "{error}"
    );
    s.shutdown();
}

// spec: spec/08-modules.md §8.3.7; design/int/int.md §6.12 (face C, probes
// N2–N4) — with `mymod` opted out, the prelude publishing a definition while
// importing it is accepted, an increment in `mymod` is accepted, a save of
// `mymod` rebuilds it before the prelude, and a save of the prelude succeeds.
#[test]
fn opted_out_prelude_dependency_loads_accepts_increments_and_reloads() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, loaded) = prelude_dependency_session(root.path(), true);
    loaded.expect("the prelude and its opted-out import load");
    assert!(defines(&s, "prelude", "two"));

    assert_eq!(s.handle_mod("mymod"), None);
    s.eval("(defn z [] 1)").unwrap();
    assert!(defines(&s, "mymod", "z"));

    let mymod_file = root.path().join("mymod.cl");
    std::fs::write(&mymod_file, "(import [prelude []])\n(defn val [] 99)\n").unwrap();
    let outcomes = s.run_reload_plan(vec![(ModuleFullPath::from("mymod"), mymod_file)]);
    let notices: Vec<String> = outcomes.iter().filter_map(|o| o.notice()).collect();
    assert!(
        outcomes.iter().all(|outcome| outcome.status.is_rebuilt()),
        "{notices:?}"
    );
    let position = |module: &str| outcomes.iter().position(|o| o.module.as_ref() == module);
    assert!(
        position("mymod") < position("prelude") && position("prelude").is_some(),
        "{notices:?}"
    );

    let prelude_file = root.path().join("prelude.cl");
    let outcomes = s.run_reload_plan(vec![(ModuleFullPath::from("prelude"), prelude_file)]);
    let notices: Vec<String> = outcomes.iter().filter_map(|o| o.notice()).collect();
    assert!(
        outcomes.iter().all(|outcome| outcome.status.is_rebuilt()),
        "{notices:?}"
    );
    s.shutdown();
}

/// Whether `x` and the prelude each compiled: a table on a module that does
/// not stand `Failed`.
fn helper_and_prelude_standing(s: &CompilerSession) -> [(&'static str, bool); 2] {
    ["x", "prelude"].map(|module| {
        let compiled =
            has_table(s, module) && !s.shared.scheduler.is_failed(&ModuleFullPath::from(module));
        (module, compiled)
    })
}

/// One direction of the helper-end cycle: the files a session loads, the
/// saved module, the save that closes the cycle and the save that opens it.
struct HelperCycleLeg {
    prelude: &'static str,
    x: &'static str,
    saved: &'static str,
    closing: &'static str,
    restoring: &'static str,
}

impl HelperCycleLeg {
    /// The leg's failures against ACT-1014's condition: the closing save names
    /// the cycle and no unresolved name, and ends as a fresh session on the
    /// saved files; the restoring save is accepted.
    fn failures(&self) -> Vec<String> {
        let label = format!("{} saving {:?}", self.saved, self.closing);
        let root = tempfile::tempdir().unwrap();
        write_files(
            root.path(),
            &[("prelude.cl", self.prelude), ("x.cl", self.x)],
        );
        let file = root.path().join(format!("{}.cl", self.saved));
        let load = |s: &mut CompilerSession| {
            let _ = s.eval("(import [prelude [two]])");
            let _ = s.eval("(import [x [one]])");
        };
        let save = |s: &mut CompilerSession, source: &str| -> Vec<String> {
            std::fs::write(&file, source).unwrap();
            s.run_reload_plan(vec![(ModuleFullPath::from(self.saved), file.clone())])
                .iter()
                .filter_map(|outcome| outcome.notice())
                .collect()
        };

        let mut s = repl_session(root.path());
        load(&mut s);
        assert_eq!(
            helper_and_prelude_standing(&s),
            [("x", true), ("prelude", true)],
            "precondition: {label} starts acyclic"
        );
        let closed = save(&mut s, self.closing);
        let session_standing = helper_and_prelude_standing(&s);
        let restored = save(&mut s, self.restoring);
        s.shutdown();

        // The restart starts on an entry file that holds the imports, so one
        // startup load decides the cycle (`design/int/int.md` §6.12), not two
        // code turns whose refusal discards what the first loaded (§2.3).
        std::fs::write(&file, self.closing).unwrap();
        std::fs::write(
            root.path().join("user.cl"),
            "(import [prelude [two]])\n(import [x [one]])\n",
        )
        .unwrap();
        let mut restart = repl_session(root.path());
        let _ = restart.register_module("user");
        let restart_standing = helper_and_prelude_standing(&restart);
        restart.shutdown();

        let mut failures = Vec::new();
        if restart_standing != [("x", false), ("prelude", false)] {
            failures.push(format!(
                "a restart on {label} refuses `x`, and the prelude by it, got {restart_standing:?}"
            ));
        }
        let names_the_cycle = closed
            .iter()
            .any(|notice| notice.contains("circular dependency detected: x -> prelude -> x"));
        if !names_the_cycle || closed.iter().any(|n| n.contains("not found in module")) {
            failures.push(format!("{label}: closing save {closed:#?}"));
        }
        if session_standing != restart_standing {
            failures.push(format!(
                "{label}: session {session_standing:?}, restart {restart_standing:?}"
            ));
        }
        if !restored
            .iter()
            .all(|notice| notice.starts_with("[updated:"))
        {
            failures.push(format!("{label}: restoring save {restored:#?}"));
        }
        failures
    }
}

// spec: spec/08-modules.md §8.8.1, §8.10.2; repl/spec/14-file-watching.md
// §14.6; design/int/int.md §6.11 (Pass-0 fail-fast), §6.12 (the helper end,
// restart parity) — the prelude reaches `x` by `export` or by `x/one`, which
// the static gate does not follow. A save that closes the cycle through `x`'s
// implicit prelude edge, by dropping `x`'s opt-out or, in the twin direction,
// by adding the prelude's reach, names the cycle, reports no unresolved name
// and ends as a restart on the saved files does: `x` refused, as the first
// module the prelude reaches that receives it, and the prelude failed by it
// (`design/int/s130-src-defects.md` §38, PR1e). The save that opens the cycle again is accepted.
#[test]
fn helper_save_dropping_its_prelude_opt_out_is_refused_as_a_cycle() {
    const X_OPTED_OUT: &str = "(import [prelude []])\n(defn one [] 1)\n";
    const X_WITH_BIT: &str = "(defn one [] 1)\n";
    const PRELUDE_ALONE: &str = "(defn two [] 2)\n";
    let mut failures = Vec::new();
    for reaching_prelude in [
        "(export [x [one]])\n(defn two [] 2)\n",
        "(defn two [] (x/one))\n",
    ] {
        let helper_end = HelperCycleLeg {
            prelude: reaching_prelude,
            x: X_OPTED_OUT,
            saved: "x",
            closing: X_WITH_BIT,
            restoring: X_OPTED_OUT,
        };
        let twin = HelperCycleLeg {
            prelude: PRELUDE_ALONE,
            x: X_WITH_BIT,
            saved: "prelude",
            closing: reaching_prelude,
            restoring: PRELUDE_ALONE,
        };
        failures.extend(helper_end.failures());
        failures.extend(twin.failures());
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

/// Each of `modules` as `(name, compiled, stands failed)`. A module standing
/// failed, or waiting on one it records as a failure dependency, is not
/// compiled, whatever its scheduler entry holds: a startup's recovery and a
/// reload hold a waiting module differently.
fn standing_of<const N: usize>(
    s: &CompilerSession,
    modules: [&'static str; N],
) -> [(&'static str, bool, bool); N] {
    modules.map(|module| {
        let failed = stands_failed(s, module);
        let compiled = has_table(s, module)
            && !s.shared.scheduler.is_failed(&ModuleFullPath::from(module))
            && !failed
            && failure_dependencies_of(s, module).is_empty();
        (module, compiled, failed)
    })
}

// spec: repl/spec/14-file-watching.md §14.6; design/int/repl-lifecycle.md
// §1.2 (Settling a cycle by a fresh load), §1.3.2 — the helper end with the
// imports in a `user.cl` entry, both directions and both reaches: the closing
// save ends as a restart on the saved files started in the same test: `x`
// alone stands failed, and the prelude and `user` wait on it, `user` through
// the prelude. The restoring save updates both members.
#[test]
fn helper_end_cycle_with_a_user_file_ends_as_a_restart_does() {
    const X_OPTED_OUT: &str = "(import [prelude []])\n(defn one [] 1)\n";
    const X_WITH_BIT: &str = "(defn one [] 1)\n";
    const PRELUDE_ALONE: &str = "(defn two [] 2)\n";
    const USER: &str = "(import [prelude [two]])\n(import [x [one]])\n";
    let mut failures = Vec::new();
    for reaching_prelude in [
        "(export [x [one]])\n(defn two [] 2)\n",
        "(defn two [] (x/one))\n",
    ] {
        for (prelude, x, saved, closing, restoring) in [
            (reaching_prelude, X_OPTED_OUT, "x", X_WITH_BIT, X_OPTED_OUT),
            (
                PRELUDE_ALONE,
                X_WITH_BIT,
                "prelude",
                reaching_prelude,
                PRELUDE_ALONE,
            ),
        ] {
            let label = format!("{saved} saving {closing:?}");
            let root = tempfile::tempdir().unwrap();
            write_files(
                root.path(),
                &[("prelude.cl", prelude), ("x.cl", x), ("user.cl", USER)],
            );
            let (mut s, _) = started_session(root.path());
            let file = root.path().join(format!("{saved}.cl"));
            std::fs::write(&file, closing).unwrap();
            let closed = s.run_reload_passes(vec![(ModuleFullPath::from(saved), file.clone())]);
            let session = standing_of(&s, ["x", "prelude", "user"]);
            std::fs::write(&file, restoring).unwrap();
            let restored = s.run_reload_plan(vec![(ModuleFullPath::from(saved), file.clone())]);
            s.shutdown();
            std::fs::write(&file, closing).unwrap();
            let (mut restart, _) = started_session(root.path());
            let restart_standing = standing_of(&restart, ["x", "prelude", "user"]);
            restart.shutdown();
            let expected = [
                ("x", false, true),
                ("prelude", false, false),
                ("user", false, false),
            ];
            if session != expected
                || restart_standing != expected
                || closed.settled_cycles.len() != 1
            {
                failures.push(format!(
                    "{label}: session {session:?}, restart {restart_standing:?}, {:?}",
                    closed.notices()
                ));
            }
            for module in ["x", "prelude"] {
                if !notice_of(&restored, module).is_some_and(|n| n.starts_with("[updated:")) {
                    let notices: Vec<_> = restored.iter().filter_map(|o| o.notice()).collect();
                    failures.push(format!("{label}: restoring {module}: {notices:#?}"));
                }
            }
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

// spec: repl/spec/14-file-watching.md §14.6; design/int/repl-lifecycle.md
// §1.2 (Settling a cycle by a fresh load), §1.3.2 — a save that closes
// `a -> b -> a` by imports, the entry importing `a` first, ends as a restart
// on the saved files does, where the static gate refuses the cycle at the
// entry. Negative leg: a save that closes no cycle re-enters nothing.
#[test]
fn import_cycle_ends_as_a_restart_does() {
    const A: &str = "(import [b [fb]])\n(defn fa [] (fb))\n";
    const B_CLOSING: &str = "(import [a [fa]])\n(defn fb [] 2)\n";
    const USER: &str = "(import [a [fa]])\n(import [b [fb]])\n";
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[("a.cl", A), ("b.cl", "(defn fb [] 2)\n"), ("user.cl", USER)],
    );
    let (mut s, _) = started_session(root.path());
    assert_eq!(
        standing_of(&s, ["a", "b"]),
        [("a", true, false), ("b", true, false)],
        "precondition: acyclic"
    );
    let b = root.path().join("b.cl");

    std::fs::write(&b, "(defn fb [] 3)\n").unwrap();
    let acyclic = s.run_reload_passes(vec![(ModuleFullPath::from("b"), b.clone())]);
    assert!(acyclic.settled_cycles.is_empty(), "{:?}", acyclic.notices());

    std::fs::write(&b, B_CLOSING).unwrap();
    let closed = s.run_reload_passes(vec![(ModuleFullPath::from("b"), b.clone())]);
    let session = standing_of(&s, ["a", "b", "user"]);
    s.shutdown();
    let (mut restart, report) = started_session(root.path());
    let restart_standing = standing_of(&restart, ["a", "b", "user"]);
    restart.shutdown();
    assert!(
        report.is_some_and(|report| report.contains("circular dependency detected")),
        "precondition: the restart refuses the cycle"
    );
    assert_eq!(session, restart_standing, "{:?}", closed.notices());
    assert_eq!(closed.settled_cycles.len(), 1, "{:?}", closed.notices());
}

// spec: repl/spec/14-file-watching.md §14.5, §14.6;
// design/int/repl-lifecycle.md §1.2 (Settling a cycle by a fresh load, the
// entry re-entered) — a save that closes a cycle through the file-backed
// entry, `user -> b -> user` by qualified references, re-enters the entry: the
// session ends as a restart on the saved files does and stays locked, with
// the entry's table kept.
#[test]
fn cycle_through_the_entry_ends_as_a_restart_does() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("user.cl", "(defn f [] 1)\n(defn g [] (b/h))\n"),
            ("b.cl", "(defn h [] 2)\n"),
        ],
    );
    let (mut s, _) = started_session(root.path());
    assert_eq!(
        standing_of(&s, ["user", "b"]),
        [("user", true, false), ("b", true, false)],
        "precondition: acyclic"
    );
    let b = root.path().join("b.cl");
    std::fs::write(&b, "(defn h [] (user/f))\n").unwrap();
    let closed = s.run_reload_passes(vec![(ModuleFullPath::from("b"), b)]);
    let session = standing_of(&s, ["user", "b"]);
    let locked = session_locked(&s);
    let entry_table = has_table(&s, "user");
    s.shutdown();
    let (mut restart, report) = started_session(root.path());
    let restart_standing = standing_of(&restart, ["user", "b"]);
    let restart_locked = session_locked(&restart);
    restart.shutdown();
    assert!(
        report.is_some_and(|report| report.contains("circular dependency detected")),
        "precondition: the restart refuses the cycle"
    );
    assert_eq!(session, restart_standing, "{:?}", closed.notices());
    assert_eq!(locked, restart_locked, "{:?}", closed.notices());
    assert!(entry_table, "{:?}", closed.notices());
}

// spec: repl/spec/14-file-watching.md §14.5, §14.6;
// design/int/repl-lifecycle.md §1.2 (Waiting on a later member is not
// settled), §1.3.2 (Waiting on a later member) — with `x` standing failed and
// the prelude held waiting on it, a save restoring `x`'s opt-out rebuilds `x`
// and then the prelude in a follow-on; the failed set empties. Negative leg:
// when `x`'s rebuild fails, the prelude waits as it stood.
#[test]
fn a_member_waiting_on_a_later_rebuilt_member_is_attempted_in_the_follow_on() {
    // Opted out, so the saved files hold no cycle; the edge to the prelude
    // stays on `x`'s established reference, which orders the prelude first.
    const X_BROKEN: &str = "(import [prelude []])\n(defn one [] (nope))\n";
    const PRELUDE_REACHING: &str = "(export [x [one]])\n(defn two [] 2)\n";
    for (restoring, x_compiles) in [
        ("(import [prelude []])\n(defn one [] 1)\n", true),
        ("(import [prelude []])\n(defn one [] (nope))\n", false),
    ] {
        let root = tempfile::tempdir().unwrap();
        write_files(
            root.path(),
            &[
                ("prelude.cl", "(defn two [] 2)\n"),
                ("x.cl", "(defn one [] 1)\n"),
            ],
        );
        let mut s = repl_session(root.path());
        let _ = s.eval("(import [prelude [two]])");
        let _ = s.eval("(import [x [one]])");
        save_all(&mut s, root.path(), &[("x.cl", X_BROKEN)]);
        save_all(&mut s, root.path(), &[("prelude.cl", PRELUDE_REACHING)]);
        assert!(stands_failed(&s, "x"), "precondition: x stands failed");
        assert!(
            !stands_failed(&s, "prelude")
                && s.shared
                    .scheduler
                    .is_failed(&ModuleFullPath::from("prelude")),
            "precondition: the prelude waits"
        );

        let outcomes = save_all(&mut s, root.path(), &[("x.cl", restoring)]);
        let notices: Vec<String> = outcomes.iter().filter_map(|o| o.notice()).collect();
        if x_compiles {
            assert!(
                ["x", "prelude"]
                    .iter()
                    .all(|module| notice_of(&outcomes, module)
                        .is_some_and(|n| n.starts_with("[updated:"))),
                "{notices:#?}"
            );
            assert!(!session_locked(&s), "{notices:#?}");
        } else {
            assert!(stands_failed(&s, "x"), "{notices:#?}");
            assert_eq!(notice_of(&outcomes, "prelude"), None, "{notices:#?}");
            assert_eq!(refusing_dependency_of(&s, "prelude").as_deref(), Some("x"));
            assert!(!stands_failed(&s, "prelude"));
        }
        s.shutdown();
    }
}

// ---------------------------------------------------------------------------
// Session lock (repl/spec/14-file-watching.md §14.5 (session lock);
// design/int/repl-lifecycle.md §1.2 Waiting, §1.3.1, §1.3.2)
// ---------------------------------------------------------------------------

/// Whether `module` stands failed (`design/int/repl-lifecycle.md` §1.3.1).
fn stands_failed(s: &CompilerSession, module: &str) -> bool {
    s.failed_modules.contains_key(&ModuleFullPath::from(module))
}

/// Whether the session is locked: some module stands failed.
fn session_locked(s: &CompilerSession) -> bool {
    s.is_locked()
}

/// The cause `module` stands failed with: `failed source`, or `restart: <type>`.
fn cause_of(s: &CompilerSession, module: &str) -> Option<String> {
    match lock_of(s, module)? {
        FailureCause::RestartRequired(type_name) => Some(format!("restart: {type_name}")),
        FailureCause::FailedSource => Some("failed source".to_string()),
        FailureCause::Undeclared(undeclared) => Some(format!("undeclared: {undeclared:?}")),
        FailureCause::Unsaved(saves) => Some(format!("unsaved, against {saves:?}")),
        FailureCause::SourceUnavailable(reason) => Some(format!("unavailable: {reason}")),
        FailureCause::Cycle(cycle) => Some(format!("cycle: {cycle:?}")),
        FailureCause::Missing { file, .. } => Some(format!("missing: {}", file.display())),
    }
}

/// Make `module` stand failed with failed source, its file `file`.
fn plant_failed(s: &mut CompilerSession, module: &str, file: &Path) {
    s.stand_failed(
        &ModuleFullPath::from(module),
        file,
        FailureCause::FailedSource,
    );
}

/// Reload `user` from `path` alone; the module's own attempt.
fn reload_user(s: &mut CompilerSession, path: &Path) -> Result<(), CranelispError> {
    attempt(s.reload_module(
        &ModuleFullPath::from("user"),
        path,
        Default::default(),
        &Default::default(),
    ))
}

/// The notification `module`'s outcome prints, if it has one.
fn notice_of(outcomes: &[lifecycle::ReloadOutcome], module: &str) -> Option<String> {
    outcomes
        .iter()
        .find(|outcome| outcome.module.as_ref() == module)
        .and_then(|outcome| outcome.notice())
}

/// The error the scheduler holds `module` `Failed` with.
fn scheduler_error(s: &CompilerSession, module: &str) -> Option<String> {
    let module = ModuleFullPath::from(module);
    if !s.shared.scheduler.is_failed(&module) {
        return None;
    }
    match s
        .shared
        .scheduler
        .wait_module_inmem_complete_blocking(&module)
    {
        Err(crate::scheduler::SchedulerError::ModuleFailed { message, .. }) => Some(message),
        _ => None,
    }
}

fn refusing_dependency_of(s: &CompilerSession, module: &str) -> Option<String> {
    s.shared
        .scheduler
        .refusing_dependency(&ModuleFullPath::from(module))
        .map(|dependency| dependency.to_string())
}

/// Save `files` and run one reload plan rooted at them.
fn save_all(
    s: &mut CompilerSession,
    root: &Path,
    files: &[(&str, &str)],
) -> Vec<lifecycle::ReloadOutcome> {
    write_files(root, files);
    let roots = files
        .iter()
        .map(|(name, _)| {
            let module = name.trim_end_matches(".cl");
            (ModuleFullPath::from(module), root.join(name))
        })
        .collect();
    s.run_reload_plan(roots)
}

/// The text a command result displays, for assertion messages.
fn shown(result: &CommandResult) -> &str {
    match result {
        CommandResult::Final(text) | CommandResult::Compile(text) => text,
        _ => "",
    }
}

/// A refusal of a code turn: names each of `files` and the save remedy.
fn refusal_names(result: &CommandResult, files: &[&str]) -> bool {
    let CommandResult::Final(text) = result else {
        return false;
    };
    files.iter().all(|file| text.contains(file)) && text.to_lowercase().contains("save")
}

// spec: repl/spec/14-file-watching.md §14.2 step 2, §14.5 items 1–2;
// design/int/repl-lifecycle.md §1.3.2 (Rebuild, parse failure; ACT-1044) — a
// reload from a file that does not parse, or that cannot be read, keeps no
// record of the module's previous definitions, holds it `Failed` in the
// scheduler with that error and leaves it standing failed with failed source.
// The type-failure leg of
// `reload_replaces_declaration_records_and_failed_reload_clears_them` is the
// control.
#[test]
fn reload_that_cannot_parse_or_read_keeps_nothing_of_the_module() {
    type BreakFile = fn(&Path);
    let legs: [(&str, BreakFile); 2] = [
        ("parse", |path| {
            std::fs::write(path, "(defn sq [x] x\n").unwrap()
        }),
        ("read", |path| std::fs::remove_file(path).unwrap()),
    ];
    for (leg, break_file) in legs {
        let root = tempfile::tempdir().unwrap();
        let (mut s, path) = rebuild_session(root.path(), "(defn sq [x] x)\n");
        assert!(
            table_of(&s, "user").get("sq").is_some() && record_of(&s, "user", "sq").is_some(),
            "{leg}: precondition"
        );

        break_file(&path);
        let error = reload_user(&mut s, &path).expect_err(leg);
        let error = error.message();

        assert!(table_of(&s, "user").get("sq").is_none(), "{leg}: binding");
        assert!(record_of(&s, "user", "sq").is_none(), "{leg}: record");
        let held = scheduler_error(&s, "user");
        assert!(
            held.as_deref().is_some_and(|held| held.contains(error)),
            "{leg}: the scheduler holds `user` Failed with {error:?}, got {held:?}"
        );
        assert_eq!(
            cause_of(&s, "user").as_deref(),
            Some("failed source"),
            "{leg}"
        );
        s.shutdown();
    }
}

/// `math` and its dependents: `mid` imports `sq`, `q` calls `math/sq` by a
/// qualified reference only, and the entry `user` imports both; `z` is
/// unrelated.
const WAIT_FILES: &[(&str, &str)] = &[
    ("math.cl", "(defn sq [x] x)\n"),
    ("mid.cl", "(import [math [sq]])\n(defn m [] (sq 3))\n"),
    ("q.cl", "(defn qq [] (math/sq 4))\n"),
    ("z.cl", "(defn zz [] 1)\n"),
    (
        "user.cl",
        "(import [mid [m]])\n(import [q [qq]])\n(import [z [zz]])\n(defn g [] 1)\n",
    ),
];
const MATH_BROKEN: &str = "(defn sq [x] (nope x))\n";

fn wait_session(root: &Path) -> CompilerSession {
    write_files(root, WAIT_FILES);
    let (s, report) = started_session(root);
    assert_eq!(report, None, "precondition: the session starts");
    s
}

// spec: repl/spec/14-file-watching.md §14.2 step 4, §14.5 (session lock);
// design/int/repl-lifecycle.md §1.2 (Waiting, before its attempt), §1.3.2 —
// after `math` fails, the plan members that reach it and are not roots, by
// import, by a qualified reference or transitively, are not attempted: each
// holds a fresh table, the scheduler holds it `Failed` with `math` as its
// refusing dependency, `math` is among its failure dependencies, it does not
// stand failed and it has no notification. An unrelated root of the same plan
// rebuilds. Once `math` compiles, the waiting modules rebuild after it in the
// same pass, each notifying `[updated:]`, and the session unlocks.
#[test]
fn dependents_of_a_failed_module_wait_unattempted_until_it_compiles() {
    let root = tempfile::tempdir().unwrap();
    let mut s = wait_session(root.path());

    let outcomes = save_all(
        &mut s,
        root.path(),
        &[("math.cl", MATH_BROKEN), ("z.cl", "(defn zz [] 2)\n")],
    );

    assert!(
        notice_of(&outcomes, "math").is_some_and(|n| n.starts_with("[errors: math.cl]")),
        "{:?}",
        notice_of(&outcomes, "math")
    );
    assert_eq!(
        notice_of(&outcomes, "z").as_deref(),
        Some("[updated: z.cl]")
    );
    for (module, defined) in [("mid", "m"), ("q", "qq"), ("user", "g")] {
        assert_eq!(
            notice_of(&outcomes, module),
            None,
            "`{module}` is not reported"
        );
        assert!(
            table_of(&s, module).get(defined).is_none(),
            "`{module}` holds a fresh table"
        );
        assert!(
            !stands_failed(&s, module),
            "`{module}` does not stand failed"
        );
        assert_eq!(
            refusing_dependency_of(&s, module).as_deref(),
            Some("math"),
            "`{module}`'s refusing dependency"
        );
        assert!(
            failure_dependencies_of(&s, module).contains(&"math".to_string()),
            "`{module}`'s failure dependencies"
        );
    }
    assert!(stands_failed(&s, "math") && session_locked(&s));

    let outcomes = save_all(
        &mut s,
        root.path(),
        &[("math.cl", "(defn sq [x] (primitives/add-i64 x x))\n")],
    );

    let order: Vec<&str> = outcomes.iter().map(|o| o.module.as_ref()).collect();
    let position = |module: &str| order.iter().position(|m| *m == module).unwrap();
    for module in ["mid", "q", "user"] {
        assert_eq!(
            notice_of(&outcomes, module),
            Some(format!("[updated: {module}.cl]")),
            "{order:?}"
        );
        assert!(position("math") < position(module), "{order:?}");
    }
    assert!(!session_locked(&s));
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.5 (session lock);
// design/int/repl-lifecycle.md §1.2 (Waiting, at its attempt), §1.3.2 — a saved
// root whose source still imports a module standing failed is attempted,
// waits and leaves the failed set it stood in; a saved root whose source drops
// that import rebuilds.
#[test]
fn saved_root_still_importing_a_failed_module_waits_and_dropping_the_import_rebuilds() {
    let root = tempfile::tempdir().unwrap();
    let mut s = wait_session(root.path());
    save_all(&mut s, root.path(), &[("math.cl", MATH_BROKEN)]);
    save_all(&mut s, root.path(), &[("mid.cl", "(defn m [] (nope))\n")]);
    assert!(
        stands_failed(&s, "mid"),
        "precondition: `mid` stands failed"
    );

    let outcomes = save_all(
        &mut s,
        root.path(),
        &[("mid.cl", "(import [math [sq]])\n(defn m [] (sq 3))\n")],
    );

    assert_eq!(
        notice_of(&outcomes, "mid"),
        None,
        "the waiting root is not reported"
    );
    assert!(!stands_failed(&s, "mid"), "it leaves the failed set");
    assert_eq!(refusing_dependency_of(&s, "mid").as_deref(), Some("math"));

    let outcomes = save_all(&mut s, root.path(), &[("mid.cl", "(defn m [] 3)\n")]);
    assert_eq!(
        notice_of(&outcomes, "mid").as_deref(),
        Some("[updated: mid.cl]")
    );
    assert!(
        stands_failed(&s, "math"),
        "control: `math` still stands failed"
    );
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.5 (session lock), §14.8;
// design/int/repl-lifecycle.md §1.3.1 (Status is the last attempt), §1.3.2 — a
// parse failure after a §14.8 refusal records failed source, the refusal
// returns with its type once the file parses again, and a successful reload
// removes the module's entry.
#[test]
fn each_attempt_sets_the_failure_cause_from_its_own_outcome() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, path) = session_with_live_type(root.path());

    assert!(!save_and_reload(&mut s, &path, TYPE_STRUCTURAL));
    assert_eq!(cause_of(&s, "user").as_deref(), Some("restart: user/T"));
    assert!(!save_and_reload(&mut s, &path, TYPE_PARSE_ERROR));
    assert_eq!(cause_of(&s, "user").as_deref(), Some("failed source"));
    assert!(!save_and_reload(&mut s, &path, TYPE_STRUCTURAL));
    assert_eq!(cause_of(&s, "user").as_deref(), Some("restart: user/T"));
    assert!(save_and_reload(&mut s, &path, TYPE_V1));
    assert_eq!(cause_of(&s, "user"), None);
    assert!(!session_locked(&s));
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.5 (session lock), §14.6 — the lock
// holds until no module stands failed: with two siblings failed, a fix of one
// keeps the session locked and the refusal names only the other's file; the
// second fix releases it.
#[test]
fn session_lock_holds_until_every_failed_module_reloads() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, _lib, siblings) = session_with_siblings(root.path(), 2);
    fail_siblings(&mut s, &siblings);

    let refused = s.process_commands("(defn h [] 2)", &mut Vec::new());
    assert!(
        refusal_names(&refused, &["sib0.cl", "sib1.cl"]),
        "{}",
        shown(&refused)
    );

    assert!(save_and_reload(&mut s, &siblings[0], SIBLING_V1));
    let refused = s.process_commands("(defn h [] 2)", &mut Vec::new());
    assert!(refusal_names(&refused, &["sib1.cl"]), "{}", shown(&refused));
    assert!(
        matches!(&refused, CommandResult::Final(text) if !text.contains("sib0.cl")),
        "{}",
        shown(&refused)
    );

    assert!(save_and_reload(&mut s, &siblings[1], SIBLING_V1));
    assert!(!session_locked(&s));
    assert!(matches!(
        s.process_commands("(defn h [] 2)", &mut Vec::new()),
        CommandResult::Compile(_)
    ));
    s.shutdown();
}

// spec: repl/spec/15-session-persistence.md §15.1; repl/spec/14-file-watching.md
// §14.5 (session lock); design/int/repl-lifecycle.md §1.3.2 (Chokepoint) —
// while any module stands failed, regeneration writes nothing, for a current
// module that does not stand failed.
#[test]
fn regeneration_writes_nothing_while_another_module_stands_failed() {
    let (mut s, root) = session_with_backing(false);
    plant_failed(&mut s, "lib", &root.join("lib.cl"));
    assert!(!stands_failed(&s, "user"), "precondition");

    s.regenerate_backing_file();

    let after = std::fs::read_to_string(root.join("user.cl")).expect("backing file present");
    let _ = std::fs::remove_dir_all(&root);
    assert_eq!(after, BACKING);
}

// spec: repl/spec/14-file-watching.md §14.5 (session lock),
// repl/spec/03-slash-commands.md §3.9; design/int/repl-lifecycle.md §1.3.1 (A
// failed load's record), §1.3.2 (Load reset) — a failed `/mod` load while
// `math` stands failed resets only the modules the load left `Failed`: `math`
// stays `Failed` in the scheduler and the failed target stands failed.
#[test]
fn failed_mod_load_resets_only_what_the_load_left_failed() {
    let root = tempfile::tempdir().unwrap();
    let mut s = wait_session(root.path());
    save_all(&mut s, root.path(), &[("math.cl", MATH_BROKEN)]);
    write_files(root.path(), &[("bad.cl", "(defn x [] (nope))\n")]);

    assert!(matches!(
        s.handle_mod("bad"),
        Some(crate::repl::commands::ModReport::Refused(_))
    ));

    assert!(s.shared.scheduler.is_failed(&ModuleFullPath::from("math")));
    assert!(
        s.shared.scheduler.is_failed(&ModuleFullPath::from("mid")),
        "a waiting module"
    );
    assert!(stands_failed(&s, "bad") && stands_failed(&s, "math"));
    s.shutdown();
}

// spec: repl/spec/03-slash-commands.md §3.9; repl/spec/14-file-watching.md
// §14.5 (session lock); design/int/repl-lifecycle.md §1.3.2 (`/mod` load) — a
// `/mod` target failing in its own source stands failed, leaves no table and
// leaves the active module unchanged; a target importing a module standing
// failed waits. A code turn importing a failing module while the session is
// unlocked records nothing.
#[test]
fn mod_load_failure_stands_failed_or_waits_and_a_code_turn_records_nothing() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("bad.cl", "(defn x [] (nope))\n"),
            ("base.cl", "(defn b [] (nope))\n"),
            ("over.cl", "(import [base [b]])\n(defn o [] (b))\n"),
        ],
    );
    let mut s = repl_session(root.path());

    assert!(s.eval("(import [bad [x]])").is_err());
    assert!(!session_locked(&s), "a code turn locks nothing");
    assert!(!s.shared.scheduler.is_failed(&ModuleFullPath::from("bad")));
    assert!(failure_dependencies_of(&s, "user").is_empty());

    assert!(s.handle_mod("bad").is_some());
    assert!(stands_failed(&s, "bad"), "the target stands failed");
    assert!(!has_table(&s, "bad"));
    assert_eq!(s.current_module_path(), ModuleFullPath::from("user"));

    assert!(s.handle_mod("base").is_some());
    assert!(s.handle_mod("over").is_some());
    assert!(stands_failed(&s, "base"));
    assert!(!stands_failed(&s, "over"), "`over` waits on `base`");
    assert!(failure_dependencies_of(&s, "over").contains(&"base".to_string()));
    assert_eq!(s.current_module_path(), ModuleFullPath::from("user"));
    s.shutdown();
}

/// An entry `user` that imports `f` from `lib` and defines `good`.
const STARTUP_USER: &str = "(import [lib [f]])\n(defn good [] 10)\n(defn g [] (f))\n";

// spec: repl/spec/15-session-persistence.md §15.2.3; repl/spec/14-file-watching.md
// §14.5 (session lock); design/int/repl-lifecycle.md §1.3.1 (Startup), §1.3.2
// (a) — an entry that fails at startup in its own source stands failed with
// no definition, its green `good` included: there is no form-by-form repair.
// It is terminal and eval-owned, and the report holds `[errors: user.cl]` and
// the error. The displacement of
// a populated entry table is
// `worker::tests::startup_recovery_of_an_uncompiled_entry_keeps_its_got_and_no_definition`.
#[test]
fn startup_entry_type_failure_stands_failed_holding_no_definition() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[("lib.cl", "(defn other [] 1)\n"), ("user.cl", STARTUP_USER)],
    );
    let (mut s, report) = started_session(root.path());

    assert!(stands_failed(&s, "user"));
    let table = table_of(&s, "user");
    assert!(
        table.get("good").is_none() && table.get("g").is_none(),
        "{:?}",
        symbol_names(&table)
    );
    assert_eq!(
        s.shared
            .scheduler
            .module_pool(&ModuleFullPath::from("user")),
        Some(crate::scheduler::ModulePool::TypecheckDone),
        "terminal and eval-owned"
    );
    let report = report.expect("the failure is reported");
    assert!(
        report.starts_with("[errors: user.cl]") && report.contains('f'),
        "{report}"
    );
    s.shutdown();
}

// spec: repl/spec/15-session-persistence.md §15.2.3; design/int/repl-lifecycle.md
// §1.3.2 Startup (b) — an entry file that does not parse stands failed with the
// parse error, and a refused definition leaves the file unchanged.
#[test]
fn startup_unparsable_entry_stands_failed_and_keeps_its_file() {
    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), &[("user.cl", TYPE_PARSE_ERROR)]);
    let (mut s, report) = started_session(root.path());

    assert!(stands_failed(&s, "user"));
    let report = report.expect("the parse failure is reported");
    assert!(report.starts_with("[errors: user.cl]"), "{report}");
    let refused = s.process_commands("(defn h [] 2)", &mut Vec::new());
    assert!(refusal_names(&refused, &["user.cl"]), "{}", shown(&refused));
    s.regenerate_backing_file();
    assert_eq!(
        std::fs::read_to_string(root.path().join("user.cl")).unwrap(),
        TYPE_PARSE_ERROR
    );
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.5 (session lock: dependents of a
// module that failed at startup wait); design/int/repl-lifecycle.md §1.3.2
// Startup (c) — a dependency failing at startup stands failed, and the entry
// waits, holding it as a failure dependency; only the dependency is reported.
#[test]
fn startup_failing_dependency_stands_failed_and_the_entry_waits() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("lib.cl", "(defn f [] (nope))\n"),
            ("user.cl", STARTUP_USER),
        ],
    );
    let (mut s, report) = started_session(root.path());

    assert!(stands_failed(&s, "lib"));
    assert!(!stands_failed(&s, "user"), "the entry waits");
    assert!(failure_dependencies_of(&s, "user").contains(&"lib".to_string()));
    let report = report.expect("the dependency's failure is reported");
    assert!(report.starts_with("[errors: lib.cl]"), "{report}");
    assert!(!report.contains("user.cl"), "{report}");
    let refused = s.process_commands("(defn h [] 2)", &mut Vec::new());
    assert!(refusal_names(&refused, &["lib.cl"]), "{}", shown(&refused));
    s.shutdown();
}

// spec: repl/spec/05-error-presentation.md §5.5; design/int/io-integration.md
// §1 (the definition-origin span) — a definition expanded before a dependency
// gap keeps its written form's span when the attempt resumes, as does one
// expanded after it.
#[test]
fn definition_origin_survives_a_dependency_retry() {
    let user =
        "(defmacro mk [n] `(defn ~n [] 1))\n(mk early)\n(defn use [] (late/id 1))\n(mk after)\n";
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[("late.cl", "(defn id [x] x)\n"), ("user.cl", user)],
    );
    let (mut s, report) = started_session(root.path());
    assert_eq!(report, None);
    for (name, written) in [("early", "(mk early)"), ("after", "(mk after)")] {
        assert_eq!(
            written_origin(&s, "user", name),
            Some(span_in(user, written)),
            "{name}"
        );
    }
    s.shutdown();
}

/// The written origin `module`'s live table records for `name`
/// (`design/int/io-integration.md` §1.4).
fn written_origin(s: &CompilerSession, module: &str, name: &str) -> Option<cranelisp_types::Span> {
    s.module_table(&ModuleFullPath::from(module))
        .and_then(|table| table.written_origin(&Symbol::from(name)))
}

/// The span of the first occurrence of `written` in `text`.
fn span_in(text: &str, written: &str) -> cranelisp_types::Span {
    let start = text.find(written).unwrap();
    cranelisp_types::Span::new(start as u32, (start + written.len()) as u32)
}

/// A session in `run_mode` over `root`, with the project cache on or off.
fn session_in(root: &Path, run_mode: RunMode, no_cache: bool) -> CompilerSession {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 1,
            run_mode,
        },
        root.to_path_buf(),
        "user",
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s
}

const ORIGINS_USER: &str = "(import [primitives [*]])\n\
                            (defmacro mk [n] `(defn ~n [] 1))\n\
                            (defn direct [] 2)\n\
                            (mk made)\n\
                            (deftype T [:Int v])\n\
                            (deftrait Disp (dp [x] Int))\n\
                            (impl Disp T (defn dp [t] 42))\n";

// spec: repl/spec/05-error-presentation.md §5.5; spec/09-macros.md §9.3.5;
// design/int/io-integration.md §1.4 (Producers) — a cold batch session's
// table carries the written origin of a direct `defn`, of a `defn` a macro
// call produced (the call), of a written `defmacro`, and of a written `impl`
// under its `trait_impl_key`.
#[test]
fn a_cold_batch_table_carries_each_written_origin() {
    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), &[("user.cl", ORIGINS_USER)]);
    let mut s = session_in(root.path(), RunMode::Run, true);
    s.register_module("user").unwrap();
    s.wait_inmem_complete().unwrap();
    let user = ModuleFullPath::from("user");
    let impl_key = cranelisp_types::trait_impl_key(
        &cranelisp_types::FQTypeName::new(user.clone(), "T".into()),
        &cranelisp_types::FQTraitName::new(user, "Disp".into()),
    );
    for (name, written) in [
        ("direct", "(defn direct [] 2)"),
        ("made", "(mk made)"),
        ("mk", "(defmacro mk [n] `(defn ~n [] 1))"),
        (impl_key.as_ref(), "(impl Disp T (defn dp [t] 42))"),
    ] {
        assert_eq!(
            written_origin(&s, "user", name),
            Some(span_in(ORIGINS_USER, written)),
            "{name}"
        );
    }
    s.shutdown();
}

const T1036_M: &str =
    "(defmacro make [] `(defn bad [] (primitives/discover-tests [])))\n\n(make)\n";

// spec: repl/spec/05-error-presentation.md §5.5; design/int/io-integration.md
// §1.4 (Restore: no step) — the unit twin of
// tests/spec_09_macros.rs::s125_1036_cached_written_location: a module
// restored from the cache carries the written origin of the function its
// macro call produced.
#[test]
fn a_cache_restored_table_carries_the_macro_call_origin() {
    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), &[("m.cl", T1036_M), ("user.cl", "")]);
    let mut warm = session_in(root.path(), RunMode::Repl, false);
    warm.eval("(import [m [bad]])").unwrap();
    warm.wait_object_complete().unwrap();
    warm.shutdown();

    let mut s = session_in(root.path(), RunMode::Repl, false);
    s.eval("(import [m [bad]])").unwrap();
    assert!(
        s.shared
            .scheduler
            .is_cached_module(&ModuleFullPath::from("m")),
        "precondition: `m` is restored from the cache"
    );
    assert_eq!(
        written_origin(&s, "m", "bad"),
        Some(span_in(T1036_M, "(make)"))
    );
    s.shutdown();
}

/// The R-META-SPAN fixture: blank lines before `(make)` put the call where no
/// regeneration renders it.
const META_SPAN_M: &str =
    "(defmacro make [] `(defn bad [] (primitives/discover-tests [])))\n\n\n\n\n\n\n\n(make)\n";

/// What a REPL session left after defining in `m`, which rewrote `m.cl`.
struct RewrittenM {
    text: String,
    cache_dir: PathBuf,
}

/// Session 1: a REPL turn imports `m`, `/mod m` enters it, each of `turns`
/// is defined there and the file is regenerated; then, from `user`, each of
/// `then_import` is imported. Objects are drained before shutdown.
fn rewrite_m_at_the_repl(root: &Path, turns: &[&str], then_import: &[&str]) -> RewrittenM {
    let mut s = session_in(root, RunMode::Repl, false);
    s.eval("(import [m [bad]])").unwrap();
    // `user` has a file this session never read, so the import is not saved.
    assert!(s.take_save_error().is_some());
    assert_eq!(s.handle_mod("m"), None);
    for turn in turns {
        s.eval(turn).unwrap();
    }
    s.regenerate_backing_file();
    assert_eq!(s.handle_mod("user"), None);
    for import in then_import {
        s.eval(import).unwrap();
    }
    s.wait_object_complete().unwrap();
    let cache_dir = s.shared.cache.cache_dir().unwrap();
    s.shutdown();

    let text = std::fs::read_to_string(root.join("m.cl")).unwrap();
    assert_ne!(text, META_SPAN_M, "precondition: the REPL rewrote m.cl");
    let (meta, _) =
        cranelisp_backend::cache::module_cache_path(&cache_dir, &ModuleFullPath::from("m"));
    assert!(meta.exists(), "precondition: m's .meta is written");
    RewrittenM { text, cache_dir }
}

/// Session 2: a batch session that registers `entry` from its file.
fn batch_registering(root: &Path, entry: &str) -> CompilerSession {
    let mut s = session_in(root, RunMode::Run, false);
    s.register_module(entry).unwrap();
    s.wait_inmem_complete().unwrap();
    s
}

fn is_cached(s: &CompilerSession, module: &str) -> bool {
    s.shared
        .scheduler
        .is_cached_module(&ModuleFullPath::from(module))
}

// spec: design/int/int.md §7.6.5 (A wholesale restore refuses it);
// design/int/io-integration.md §1.4 — after a REPL definition rewrites a
// dependency's file, the next batch run compiles it from that file, so its
// written origins are positions in the rewritten text.
#[test]
fn a_regenerated_dependency_is_compiled_from_its_rewritten_file() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("m.cl", META_SPAN_M),
            ("user.cl", ""),
            (
                "p.cl",
                "(import [m [bad]])\n(defn main [] (primitives/pure 0))\n",
            ),
        ],
    );
    let m = rewrite_m_at_the_repl(root.path(), &["(defn extra [] 1)"], &[]);

    let mut s = batch_registering(root.path(), "p");
    assert_eq!(
        written_origin(&s, "m", "bad"),
        Some(span_in(&m.text, "(make)"))
    );
    assert!(!is_cached(&s, "m"), "a regenerated module is not restored");
    s.shutdown();
}

// spec: design/int/int.md §7.6.5 (Importers miss) — a module that imported
// `m` after the REPL rewrote it keys `m` by the regeneration key, so the next
// batch run does not restore it either.
#[test]
fn an_importer_of_a_regenerated_module_is_not_restored() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("m.cl", META_SPAN_M),
            ("user.cl", ""),
            ("q.cl", "(import [m [extra]])\n(defn qf [] (extra))\n"),
            (
                "p.cl",
                "(import [q [qf]])\n(defn main [] (primitives/pure (qf)))\n",
            ),
        ],
    );
    let m = rewrite_m_at_the_repl(root.path(), &["(defn extra [] 1)"], &["(import [q [qf]])"]);
    let (q_meta, _) =
        cranelisp_backend::cache::module_cache_path(&m.cache_dir, &ModuleFullPath::from("q"));
    assert!(q_meta.exists(), "precondition: q's .meta is written");

    let mut s = batch_registering(root.path(), "p");
    assert!(
        !is_cached(&s, "q"),
        "an importer of a regenerated module is not restored"
    );
    s.shutdown();
}

/// Condition 33's fixture: `q` calls `m`'s `f`, and `p` runs `q`.
const C33_M: &str = "(defn a [] 10)\n\n(defn f [] 20)\n";

/// A REPL session whose entry is `m`, started as `main.rs` starts it.
fn repl_entered_at_m(root: &Path) -> CompilerSession {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: false,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 1,
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        "m",
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s.register_module("m").unwrap();
    s.wait_inmem_complete().unwrap();
    s.mark_entry_eval_owned();
    s
}

/// Condition 33's session: the prompt moves `f` to a slot a fresh numbering
/// does not give and rewrites `m.cl` byte for byte, then loads `q`.
///
/// The subject is `q` recorded against that layout under the key of a text that
/// was read. No session makes this state: it moves a slot only with a turn, and
/// a turn's save gives the key of a regeneration. So `q`'s record of `m` is
/// altered by hand, and `m`'s own key too when `restorable`.
fn importer_recorded_before_regeneration(root: &Path, restorable: bool) {
    let before = std::fs::read_to_string(root.join("m.cl")).unwrap();
    let mut a = repl_entered_at_m(root);
    a.eval("(defn f [] \"s\")").unwrap();
    a.eval("(defn f [] 20)").unwrap();
    assert_eq!(a.handle_mod("w"), None);
    a.eval("(import [q [qf]])").unwrap();
    a.wait_object_complete().unwrap();
    let cache_dir = a.shared.cache.cache_dir().unwrap();
    a.shutdown();
    assert_eq!(
        std::fs::read_to_string(root.join("m.cl")).unwrap(),
        before,
        "precondition: the regeneration is byte-identical"
    );
    let q = ModuleFullPath::from("q");
    let (q_meta, _) = cranelisp_backend::cache::module_cache_path(&cache_dir, &q);
    assert!(q_meta.exists(), "precondition: q's .meta is written");

    let mut manifest = cranelisp_backend::cache::manifest::read_manifest(&cache_dir).unwrap();
    let as_read = |key: &mut String| {
        *key = key
            .strip_prefix("regenerated:")
            .expect("precondition: m was regenerated")
            .to_string();
    };
    let stored_q = manifest.modules.get_mut("q").unwrap();
    as_read(
        stored_q
            .dependency_hashes
            .get_mut("m")
            .expect("precondition: q's entry records m"),
    );
    if restorable {
        as_read(&mut manifest.modules.get_mut("m").unwrap().source_hash);
    }
    cranelisp_backend::cache::manifest::write_manifest(&cache_dir, &manifest).unwrap();
}

/// Every member of a restored module's validated record that the session
/// neither restored nor holds with the recorded layout (`design/int/int.md`
/// §7.6.5, test 5's invariant).
fn members_linked_against_another_layout(s: &CompilerSession, root: &Path) -> Vec<String> {
    let restored: Vec<ModuleFullPath> = s
        .shared
        .symbol_tables
        .iter()
        .map(|entry| entry.key().clone())
        .filter(|module| s.shared.scheduler.is_cached_module(module))
        .collect();
    let mut wrong = Vec::new();
    for module in restored {
        let Some(crate::cache::dependency_record::LoadedSource::Restored { record, .. }) =
            s.shared.cache.loaded_source(&module)
        else {
            unreachable!("invariant: a restored module records its validated record");
        };
        for (member, recorded) in record.members() {
            if s.shared.scheduler.is_cached_module(member) {
                continue;
            }
            let file = root.join(format!("{member}.cl"));
            let hash = cranelisp_backend::cache::manifest::hash_source(
                &std::fs::read_to_string(file).unwrap(),
            );
            let live = s.shared.symbol_tables.get(member).map(|table| {
                crate::cache::dependency_record::AuthoredSlotLayout::of(&table)
                    .derivation_key(&hash)
            });
            if live.as_deref() != Some(recorded) {
                wrong.push(format!("{module} -> {member}"));
            }
        }
    }
    wrong
}

fn condition_33_project() -> tempfile::TempDir {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("m.cl", C33_M),
            ("w.cl", ""),
            ("q.cl", "(import [m [f]])\n(defn qf [] (f))\n"),
            (
                "p.cl",
                "(import [q [qf]])\n(defn main [] (primitives/pure (qf)))\n",
            ),
        ],
    );
    root
}

// spec: design/int/int.md §7.6.5 (A member that will not restore, condition
// 33) — an importer recorded before a byte-identical regeneration of its
// member is not restored over that member's fresh build: every restored
// module links only against members restored too or held with the recorded
// layout. The control, whose member is restorable too, restores both.
#[test]
fn an_importer_recorded_before_a_regeneration_is_not_restored_over_a_fresh_member() {
    let root = condition_33_project();
    importer_recorded_before_regeneration(root.path(), false);
    let mut s = batch_registering(root.path(), "p");
    assert_eq!(
        members_linked_against_another_layout(&s, root.path()),
        Vec::<String>::new()
    );
    assert!(!is_cached(&s, "q"), "q is not restored");
    s.shutdown();

    let control = condition_33_project();
    importer_recorded_before_regeneration(control.path(), true);
    let mut s = batch_registering(control.path(), "p");
    assert!(
        is_cached(&s, "q") && is_cached(&s, "m"),
        "control: q and m restore"
    );
    assert_eq!(
        members_linked_against_another_layout(&s, control.path()),
        Vec::<String>::new()
    );
    s.shutdown();
}

// spec: design/int/int.md §7.6.5 — a regenerated
// module registered as the entry is compiled from its file, so its written
// origins are positions in the rewritten text. It is numbered afresh: the slots
// the session gave are not kept across this start. `extra` was redefined at a
// new slot, so the two numberings differ.
#[test]
fn a_regenerated_entry_is_numbered_afresh_and_relocates_from_its_file() {
    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), &[("m.cl", META_SPAN_M), ("user.cl", "")]);
    let m = rewrite_m_at_the_repl(
        root.path(),
        &["(defn extra [] 1)", "(defn extra [] \"one\")"],
        &[],
    );
    let persisted =
        cranelisp_backend::cache::try_load_cached_module(&m.cache_dir, &ModuleFullPath::from("m"))
            .unwrap()
            .expect("m's .meta loads")
            .symbol_table;
    let live_slot = |s: &CompilerSession, name: &str| {
        table_of(s, "m")
            .get(name)
            .and_then(Binding::callable_got_slot)
    };

    let mut fresh = session_in(root.path(), RunMode::Run, true);
    fresh.register_module("m").unwrap();
    fresh.wait_inmem_complete().unwrap();
    let numbered = ["bad", "extra"].map(|name| live_slot(&fresh, name));
    fresh.shutdown();
    assert_ne!(
        numbered[1],
        persisted.get("extra").and_then(Binding::callable_got_slot),
        "control: the session's numbering differs"
    );

    let mut s = batch_registering(root.path(), "m");
    assert_eq!(["bad", "extra"].map(|name| live_slot(&s, name)), numbered);
    assert_eq!(
        written_origin(&s, "m", "bad"),
        Some(span_in(&m.text, "(make)"))
    );
    s.shutdown();
}

// spec: design/int/io-integration.md §1.4 (Which forms record) — a form the
// REPL enters records no written origin: an entered `defn`, `defmacro` and
// macro call leave none in the session module's table, while a module loaded
// from its file records one.
#[test]
fn an_entered_form_records_no_written_origin() {
    let root = tempfile::tempdir().unwrap();
    let user = "(defmacro mk [n] `(defn ~n [] 1))\n";
    let lib = "(defn f [] 7)\n";
    write_files(root.path(), &[("user.cl", user), ("lib.cl", lib)]);
    let (mut s, report) = started_session(root.path());
    assert_eq!(report, None);
    for entered in [
        "(defn typed [] 2)",
        "(defmacro mk2 [n] `(defn ~n [] 3))",
        "(mk made)",
        "(import [lib [f]])",
    ] {
        s.eval(entered).unwrap();
    }
    for name in ["typed", "mk2", "made"] {
        assert_eq!(written_origin(&s, "user", name), None, "entered `{name}`");
    }
    assert_eq!(
        written_origin(&s, "user", "mk"),
        Some(span_in(user, "(defmacro mk [n] `(defn ~n [] 1))"))
    );
    assert_eq!(
        written_origin(&s, "lib", "f"),
        Some(span_in(lib, "(defn f [] 7)"))
    );
    s.shutdown();
}

// spec: spec/08-modules.md §8.3.8, §8.4.0; design/int/int.md §6.11
// (Declaration readiness, the published fact) — a parent publishes before it
// drives a declared child, so the child's export of `super` reads the
// published parent instead of waiting on a parent that waits on it.
#[test]
fn startup_child_export_of_its_parent_reads_the_published_parent() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("user.cl", "(mod child)\n(defn x [] 49)\n"),
            ("user/child.cl", "(export [super [x]])\n"),
        ],
    );
    let (mut s, report) = started_session(root.path());
    assert_eq!(report, None);
    assert!(!stands_failed(&s, "user") && !stands_failed(&s, "user.child"));
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.5 (session lock);
// spec/08-modules.md §8.5.4 edge 6; design/int/repl-lifecycle.md §1.3.2
// Startup (d) — a startup qualified cycle leaves the refused member standing
// failed with the circular-dependency error, and the other member waits.
#[test]
fn startup_cycle_leaves_the_refused_member_failed_and_the_other_waiting() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("a.cl", "(defn f [] (b/g))\n"),
            ("b.cl", "(defn g [] (a/f))\n"),
            (
                "user.cl",
                "(import [primitives [pure]])\n(defn main [] (pure (a/f)))\n",
            ),
        ],
    );
    let (mut s, report) = started_session(root.path());

    let report = report.expect("the failed start is reported");
    assert!(report.contains("circular dependency detected"), "{report}");
    let failed: Vec<&str> = ["a", "b"]
        .into_iter()
        .filter(|module| stands_failed(&s, module))
        .collect();
    assert_eq!(failed.len(), 1, "one refused member: {failed:?}\n{report}");
    let waiting = if failed == ["a"] { "b" } else { "a" };
    assert!(
        !failure_dependencies_of(&s, waiting).is_empty(),
        "`{waiting}` waits"
    );
    assert!(!stands_failed(&s, "user"), "the entry waits");
    assert!(!report.contains("in-memory codegen incomplete"), "{report}");
    s.shutdown();
}

// spec: repl/spec/15-session-persistence.md §15.2.2, §15.2.3;
// design/int/repl-lifecycle.md §1.3.1 (Startup, Restore notice), §1.3.2
// Startup (e) — there is no restore notice when the entry did not compile; an
// entry that compiles counts its file's definitions.
#[test]
fn startup_restore_notice_is_emitted_only_when_the_entry_compiled() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[("user.cl", "(defn good [] 1)\n(defn broken [] (nope))\n")],
    );
    assert_eq!(restore_notice_after_start(root.path()), None);

    let control = tempfile::tempdir().unwrap();
    write_files(
        control.path(),
        &[("user.cl", "(defn good [] 1)\n(defn other [] 2)\n")],
    );
    assert_eq!(
        restore_notice_after_start(control.path()).as_deref(),
        Some("; resumed 2 definitions from user.cl")
    );
}

// ---------------------------------------------------------------------------
// Review rulings (design/int/repl-lifecycle.md §1.2 Waiting, Refused by a
// later member; §1.3.1 Set sites, A failed load's record; design/int/int.md
// §6.12 Refusal by a failed prelude)
// ---------------------------------------------------------------------------

/// A project prelude defining `inc1`, an entry and a library `lib2` that use
/// it through the fallback bit, and an explicit-import pair `ctl` → `base`.
const PRELUDE_FILES: &[(&str, &str)] = &[
    ("prelude.cl", "(defn inc1 [x] (primitives/add-i64 x 1))\n"),
    ("lib2.cl", "(defn k [] (inc1 2))\n"),
    ("base.cl", "(defn b [] 1)\n"),
    ("ctl.cl", "(import [base [b]])\n(defn c [] (b))\n"),
    (
        "user.cl",
        "(import [lib2 [k]])\n(import [ctl [c]])\n(defn g [] (inc1 1))\n",
    ),
];
const PRELUDE_FIXED: &str = "(defn inc1 [x] (primitives/add-i64 x 2))\n";

/// Every module the scheduler holds `Failed` stands failed or waits on a
/// refusing dependency: the failed set accounts for it.
fn scheduler_failures_accounted(s: &CompilerSession) -> bool {
    s.shared.scheduler.failed_modules().iter().all(|module| {
        s.failed_modules.contains_key(module)
            || s.shared.scheduler.refusing_dependency(module).is_some()
    })
}

// spec: repl/spec/14-file-watching.md §14.5 (session lock), spec/08-modules.md
// §8.8.1; design/int/repl-lifecycle.md §1.2 (Waiting), §1.3.2 (Failing
// prelude) — a save of the project prelude that fails to parse, and
// separately to typecheck, leaves every module with the fallback bit on
// waiting: not reported, not standing failed, refused by the prelude; only
// the prelude stands failed. The prelude's compiling save rebuilds them. The
// control is the same shape through an explicit import: `base` failing leaves
// `ctl` waiting.
#[test]
fn failing_prelude_leaves_its_implicit_dependents_waiting() {
    for broken in [
        "(defn inc1 [x] (primitives/add-i64 x 1)\n",
        "(defn inc1 [x] (primitives/add-i64 x \"a\"))\n",
    ] {
        let root = tempfile::tempdir().unwrap();
        write_files(root.path(), PRELUDE_FILES);
        let (mut s, report) = started_session(root.path());
        assert_eq!(report, None, "precondition: the session starts");

        let outcomes = save_all(&mut s, root.path(), &[("prelude.cl", broken)]);

        let notices: Vec<String> = outcomes.iter().filter_map(|o| o.notice()).collect();
        assert_eq!(notices.len(), 1, "{broken}: {notices:?}");
        assert!(
            notices[0].starts_with("[errors: prelude.cl]"),
            "{notices:?}"
        );
        for module in ["lib2", "user"] {
            assert!(!stands_failed(&s, module), "{broken}: `{module}` waits");
            assert_eq!(
                refusing_dependency_of(&s, module).as_deref(),
                Some("prelude"),
                "{broken}: `{module}`"
            );
        }
        let refused = s.process_commands("(defn h [] 2)", &mut Vec::new());
        assert!(
            refusal_names(&refused, &["prelude.cl"]),
            "{}",
            shown(&refused)
        );
        assert!(!shown(&refused).contains("user.cl"), "{}", shown(&refused));
        assert!(scheduler_failures_accounted(&s));

        let outcomes = save_all(&mut s, root.path(), &[("prelude.cl", PRELUDE_FIXED)]);
        for module in ["prelude", "lib2", "user"] {
            assert_eq!(
                notice_of(&outcomes, module),
                Some(format!("[updated: {module}.cl]")),
                "{broken}"
            );
        }
        assert!(!session_locked(&s), "{broken}");
        s.shutdown();
    }

    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), PRELUDE_FILES);
    let (mut s, _) = started_session(root.path());
    let outcomes = save_all(&mut s, root.path(), &[("base.cl", "(defn b [] 1\n")]);
    assert_eq!(notice_of(&outcomes, "ctl"), None, "control: `ctl` waits");
    assert_eq!(refusing_dependency_of(&s, "ctl").as_deref(), Some("base"));
    assert!(stands_failed(&s, "base") && !stands_failed(&s, "ctl"));
    s.shutdown();
}

// spec: spec/08-modules.md §8.8.1; design/int/int.md §6.12 (Refusal by a
// failed prelude); design/int/repl-lifecycle.md §1.3.2 (Injection refusal) — a
// module with the fallback bit on, attempted while the prelude stands
// `Failed`, is refused with the prelude as its refusing dependency: a saved
// root at a reload, and a fresh `/mod` load. A module that opts out with a null
// import is not refused.
#[test]
fn injection_refuses_a_module_with_the_bit_on_while_the_prelude_stands_failed() {
    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), PRELUDE_FILES);
    write_files(
        root.path(),
        &[
            ("fresh.cl", "(defn fr [] (inc1 3))\n"),
            ("opt.cl", "(import [prelude []])\n(defn o [] 1)\n"),
        ],
    );
    let (mut s, _) = started_session(root.path());
    save_all(
        &mut s,
        root.path(),
        &[("prelude.cl", "(defn inc1 [x] (primitives/add-i64 x 1)\n")],
    );

    let outcomes = save_all(
        &mut s,
        root.path(),
        &[("lib2.cl", "(defn k [] (inc1 5))\n")],
    );
    assert_eq!(notice_of(&outcomes, "lib2"), None, "the saved root waits");
    assert_eq!(
        refusing_dependency_of(&s, "lib2").as_deref(),
        Some("prelude")
    );
    assert!(!stands_failed(&s, "lib2"));

    assert!(s.handle_mod("fresh").is_some(), "the fresh load is refused");
    assert!(!stands_failed(&s, "fresh"), "`fresh` waits");
    assert!(failure_dependencies_of(&s, "fresh").contains(&"prelude".to_string()));

    assert_eq!(s.handle_mod("opt"), None, "the null-importing module loads");
    assert_eq!(s.current_module_path(), ModuleFullPath::from("opt"));
    s.shutdown();
}

/// `a` and `b`, both imported by the entry.
const TWO_ROOT_FILES: &[(&str, &str)] = &[
    ("a.cl", "(defn ax [] 1)\n"),
    ("b.cl", "(defn bx [] 2)\n"),
    (
        "user.cl",
        "(import [a [ax]])\n(import [b [bx]])\n(defn g [] (primitives/add-i64 (ax) (bx)))\n",
    ),
];
const A_IMPORTING_B: &str = "(import [b [bx]])\n(defn ax [] (bx))\n";

// spec: repl/spec/14-file-watching.md §14.5 (session lock), §14.6;
// design/int/repl-lifecycle.md §1.2 (Refused by a later member), §1.3.2 — with
// `b` failed, one pass whose save repairs `b` while `a` newly imports it ends
// with both rebuilt and the session unlocked, as a restart on those files
// does. Twin: when `b` still fails, `a` waits and only `b` stands failed.
#[test]
fn a_member_refused_by_a_later_member_is_settled_by_that_member() {
    for (b_saved, repaired) in [("(defn bx [] 2)\n", true), ("(defn bx [] (nope))\n", false)] {
        let root = tempfile::tempdir().unwrap();
        write_files(root.path(), TWO_ROOT_FILES);
        let (mut s, _) = started_session(root.path());
        save_all(&mut s, root.path(), &[("b.cl", "(defn bx [] (nope))\n")]);
        assert!(stands_failed(&s, "b"), "precondition");

        let outcomes = save_all(
            &mut s,
            root.path(),
            &[("a.cl", A_IMPORTING_B), ("b.cl", b_saved)],
        );

        let notices: Vec<String> = outcomes.iter().filter_map(|o| o.notice()).collect();
        if repaired {
            for module in ["a", "b", "user"] {
                assert_eq!(
                    notice_of(&outcomes, module),
                    Some(format!("[updated: {module}.cl]")),
                    "{notices:?}"
                );
            }
            assert!(!session_locked(&s), "{notices:?}");
        } else {
            assert_eq!(notice_of(&outcomes, "a"), None, "{notices:?}");
            assert!(!stands_failed(&s, "a"), "`a` waits: {notices:?}");
            assert_eq!(
                s.failed_modules
                    .keys()
                    .map(|m| m.to_string())
                    .collect::<Vec<_>>(),
                ["b"],
                "{notices:?}"
            );
        }
        assert!(scheduler_failures_accounted(&s), "{notices:?}");
        s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.5 (session lock);
// design/int/repl-lifecycle.md §1.3.1 (Set sites, Invariants), §1.3.2 (Newly
// loaded failure) — a reload of `user` whose new import loads `n`, failing in
// its own source, leaves `n` standing failed with `n.cl`, reported as a failed
// module (§1.4), and `user` waiting. A
// later save of `user` dropping the import rebuilds `user` and leaves `n`
// standing failed, so the session stays locked naming `n.cl`; `n`'s compiling
// save releases it. The failed set accounts for every module the scheduler
// holds `Failed` at each step.
#[test]
fn a_newly_loaded_failing_module_stands_failed_and_its_importer_waits() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("n.cl", "(defn nx [] (nope))\n"),
            ("user.cl", "(defn g [] 1)\n"),
        ],
    );
    let (mut s, _) = started_session(root.path());

    let outcomes = save_all(
        &mut s,
        root.path(),
        &[("user.cl", "(import [n [nx]])\n(defn g [] 1)\n")],
    );
    assert_eq!(notice_of(&outcomes, "user"), None, "`user` waits");
    assert!(
        notice_of(&outcomes, "n").is_some_and(|notice| notice.starts_with("[errors: n.cl]")),
        "the newly loaded module is reported: {:?}",
        notice_of(&outcomes, "n")
    );
    assert_eq!(cause_of(&s, "n").as_deref(), Some("failed source"));
    assert!(!stands_failed(&s, "user"));
    let refused = s.process_commands("(g)", &mut Vec::new());
    assert!(refusal_names(&refused, &["n.cl"]), "{}", shown(&refused));
    assert!(scheduler_failures_accounted(&s));

    let outcomes = save_all(&mut s, root.path(), &[("user.cl", "(defn g [] 1)\n")]);
    assert_eq!(
        notice_of(&outcomes, "user").as_deref(),
        Some("[updated: user.cl]")
    );
    assert!(stands_failed(&s, "n") && session_locked(&s));
    assert!(scheduler_failures_accounted(&s));

    let outcomes = save_all(&mut s, root.path(), &[("n.cl", "(defn nx [] 5)\n")]);
    assert_eq!(
        notice_of(&outcomes, "n").as_deref(),
        Some("[updated: n.cl]")
    );
    assert!(!session_locked(&s));
    assert!(scheduler_failures_accounted(&s));
    s.shutdown();
}

// spec: design/int/repl-lifecycle.md §1.3.1 (A failed load's record, step 3),
// §1.3.2 (Record order) — the record over the same reset modules in either
// order gives the same failed set when one module is refused through a module
// whose refusal chain is broken: both stand failed, since a broken chain
// grounds no wait.
#[test]
fn failed_load_record_does_not_depend_on_reset_order() {
    let reset = |module: &str, refusing: Option<&str>| crate::scheduler::ResetModule {
        module: ModuleFullPath::from(module),
        failure_dependencies: Default::default(),
        refusing_dependency: refusing.map(ModuleFullPath::from),
        cycle: None,
        missing: Vec::new(),
        error: Some(CranelispError::ModuleError {
            message: format!("{module} failed"),
            location: cranelisp_types::ErrorLocation::from_span(cranelisp_types::Span::SYNTHETIC),
        }),
    };
    let mut results = Vec::new();
    for order in [["z", "y"], ["y", "z"]] {
        let root = tempfile::tempdir().unwrap();
        let mut s = repl_session(root.path());
        let mut modules: Vec<_> = order
            .iter()
            .map(|module| match *module {
                "z" => reset("z", Some("gone")),
                _ => reset("y", Some("z")),
            })
            .collect();
        s.record_failed_load(&mut modules);
        results.push(
            s.failed_modules
                .keys()
                .map(|m| m.to_string())
                .collect::<Vec<_>>(),
        );
        s.shutdown();
    }
    assert_eq!(results[0], results[1]);
    assert_eq!(results[0], ["y", "z"]);
}

// ---------------------------------------------------------------------------
// A dependency that fails before it registers (PF-1), the report of a newly
// loaded failure (LQ-4) and an unreadable entry (ACT-1019)
// (design/int/repl-lifecycle.md §1.2 Three outcomes, §1.3.1; design/int/int.md
// §6.1.1)
// ---------------------------------------------------------------------------

/// Bytes that are not UTF-8, so the file cannot be read as source.
const NOT_UTF8: &[u8] = b"(defn g [] \xff\xfe)\n";

// spec: design/int/repl-lifecycle.md §1.3.1 (A dependency that fails before it
// registers), §1.3.2 (Pre-registration failure) — a dependency whose file does
// not parse, loaded through an `import`, a qualified reference, a declared
// `mod` child and the prelude injection, is held `Failed` with its parse error
// located in its own file, and the loader's attempt is refused with it as its
// refusing dependency. A read failure takes the same path; the type twin, which
// registers and fails in its own pass, is classified alike.
#[test]
fn a_dependency_failing_before_it_registers_is_failed_and_refuses_its_loader() {
    const UNPARSEABLE: &str = "(defn x [] 1\n";
    /// A leg's name, its files, the failing dependency and its file.
    type Leg<'a> = (&'a str, &'a [(&'a str, &'a str)], &'a str, &'a str);
    let legs: &[Leg] = &[
        (
            "import",
            &[
                ("n.cl", UNPARSEABLE),
                ("user.cl", "(import [n [x]])\n(defn g [] (x))\n"),
            ],
            "n",
            "n.cl",
        ),
        (
            "qualified",
            &[("n.cl", UNPARSEABLE), ("user.cl", "(defn g [] (n/x))\n")],
            "n",
            "n.cl",
        ),
        (
            "mod child",
            &[
                ("user/child.cl", UNPARSEABLE),
                ("user.cl", "(mod child)\n(defn g [] 1)\n"),
            ],
            "user.child",
            "user/child.cl",
        ),
        (
            "prelude",
            &[("prelude.cl", UNPARSEABLE), ("user.cl", "(defn g [] 1)\n")],
            "prelude",
            "prelude.cl",
        ),
        (
            "type twin",
            &[
                ("n.cl", "(defn x [] (nope))\n"),
                ("user.cl", "(import [n [x]])\n(defn g [] (x))\n"),
            ],
            "n",
            "",
        ),
    ];
    for (leg, files, dependency, file) in legs {
        let root = tempfile::tempdir().unwrap();
        write_files(root.path(), files);
        let mut s = repl_session(root.path());
        let started = s
            .register_module("user")
            .and_then(|_| s.wait_inmem_complete().map_err(CranelispError::from));
        assert!(started.is_err(), "{leg}: precondition");
        let _ = s
            .shared
            .scheduler
            .wait_module_inmem_complete_blocking(&ModuleFullPath::from("user"));

        let dep = ModuleFullPath::from(*dependency);
        assert!(
            s.shared.scheduler.is_failed(&dep),
            "{leg}: the dependency is `Failed`"
        );
        if !file.is_empty() {
            assert_eq!(
                s.shared.scheduler.failure_file(&dep),
                Some(root.path().join(file)),
                "{leg}: located in its own file"
            );
        }
        assert_eq!(
            refusing_dependency_of(&s, "user").as_deref(),
            Some(*dependency),
            "{leg}: the loader is refused by it"
        );
        s.shutdown();
    }

    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[("user.cl", "(import [n [x]])\n(defn g [] (x))\n")],
    );
    std::fs::write(root.path().join("n.cl"), NOT_UTF8).unwrap();
    let mut s = repl_session(root.path());
    assert!(s.register_module("user").is_err(), "read leg: precondition");
    let _ = s
        .shared
        .scheduler
        .wait_module_inmem_complete_blocking(&ModuleFullPath::from("user"));
    assert!(
        s.shared.scheduler.is_failed(&ModuleFullPath::from("n")),
        "read leg"
    );
    assert_eq!(
        refusing_dependency_of(&s, "user").as_deref(),
        Some("n"),
        "read leg"
    );
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.5 (session lock), §15.2.3;
// design/int/repl-lifecycle.md §1.3.2 (PF-1 classification) — at startup, a
// `prelude.cl` and, separately, an imported `lib.cl` that does not parse stands
// failed and is reported, and the entry waits unreported. A reload of `user`
// newly importing an unparseable `n` makes `n` stand failed and notify
// `[errors: n.cl]` after the plan's own outcomes, and `user` waits (LQ-4). `/mod
// m`, where `m` imports an unparseable `n`, makes `n` stand failed while `m`
// waits, and the active module is unchanged.
#[test]
fn a_dependency_failing_before_it_registers_stands_failed_and_its_loader_waits() {
    for (dependency, files) in [
        (
            "prelude",
            &[
                ("prelude.cl", "(defn p [] 1\n"),
                ("user.cl", "(defn g [] 1)\n"),
            ][..],
        ),
        (
            "lib",
            &[
                ("lib.cl", "(defn f [] 1\n"),
                ("user.cl", "(import [lib [f]])\n(defn g [] (f))\n"),
            ][..],
        ),
    ] {
        let root = tempfile::tempdir().unwrap();
        write_files(root.path(), files);
        let (mut s, report) = started_session(root.path());
        let report = report.expect("the failed start is reported");
        assert!(stands_failed(&s, dependency), "{dependency}: {report}");
        assert!(!stands_failed(&s, "user"), "{dependency}: the entry waits");
        assert!(
            report.starts_with(&format!("[errors: {dependency}.cl]"))
                && !report.contains("user.cl"),
            "{report}"
        );
        s.shutdown();
    }

    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("n.cl", "(defn nx [] 1\n"),
            ("z.cl", "(defn zz [] 1)\n"),
            ("user.cl", "(defn g [] 1)\n"),
        ],
    );
    let (mut s, _) = started_session(root.path());
    let outcomes = save_all(
        &mut s,
        root.path(),
        &[
            ("user.cl", "(import [n [nx]])\n(defn g [] 1)\n"),
            ("z.cl", "(defn zz [] 2)\n"),
        ],
    );
    let notices: Vec<String> = outcomes.iter().filter_map(|o| o.notice()).collect();
    assert_eq!(notice_of(&outcomes, "user"), None, "{notices:?}");
    assert!(
        stands_failed(&s, "n") && !stands_failed(&s, "user"),
        "{notices:?}"
    );
    assert!(
        notices
            .last()
            .is_some_and(|notice| notice.starts_with("[errors: n.cl]")),
        "the newly loaded failure is reported after the plan's outcomes: {notices:?}"
    );
    s.shutdown();

    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("n.cl", "(defn nx [] 1\n"),
            ("m.cl", "(import [n [nx]])\n(defn mm [] (nx))\n"),
        ],
    );
    let mut s = repl_session(root.path());
    assert!(s.handle_mod("m").is_some(), "the load fails");
    assert!(stands_failed(&s, "n"), "`n` stands failed");
    assert!(!stands_failed(&s, "m"), "`m` waits");
    assert_eq!(s.current_module_path(), ModuleFullPath::from("user"));
    s.shutdown();
}

// spec: repl/spec/15-session-persistence.md §15.2.3; design/int/int.md §6.1.1
// (Unreadable entry); design/int/repl-lifecycle.md §1.3.1 (Startup, step 1) —
// an entry file that is not valid UTF-8 stands failed after startup recovery,
// named in the report, and its bytes are unchanged after a refused definition.
#[test]
fn startup_unreadable_entry_stands_failed_and_keeps_its_bytes() {
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("user.cl");
    std::fs::write(&path, NOT_UTF8).unwrap();
    let (mut s, report) = started_session(root.path());

    assert!(stands_failed(&s, "user"));
    let report = report.expect("the unreadable entry is reported");
    assert!(report.starts_with("[errors: user.cl]"), "{report}");
    let refused = s.process_commands("(defn h [] 2)", &mut Vec::new());
    assert!(refusal_names(&refused, &["user.cl"]), "{}", shown(&refused));
    s.regenerate_backing_file();
    assert_eq!(std::fs::read(&path).unwrap(), NOT_UTF8);
    s.shutdown();
}

// ---------------------------------------------------------------------------
// Re-review rulings: the span rule (R2), an unreadable save (R3) and a type
// error located in its own file (design/int/repl-lifecycle.md §1.2 Content
// hash, §1.3.1 PF-1 Spans)
// ---------------------------------------------------------------------------

/// `lib.cl` whose third line opens a form it never closes, and its offset.
const LIB_UNCLOSED_LINE3: &str = "(defn a [] 1)\n\n(defn inc1 [x] (primitives/add-i64 x 1)\n";
const LIB_UNCLOSED_AT: u32 = 15;

/// How many times `text` wraps an error in a module error.
fn module_wrappers(text: &str) -> usize {
    text.matches("module error").count()
}

// spec: design/int/repl-lifecycle.md §1.3.1 (A dependency that fails before it
// registers, Spans), §1.3.2 (Span rule) — a dependency failing to parse at a
// non-zero offset is located at that offset in its own file, at a batch start,
// a code turn and a reload; a dependency failing to read is located in its own
// file at an empty span, not at the loader's import span; the loader's error
// is wrapped once.
#[test]
fn a_pre_registration_failure_keeps_its_own_span_in_its_own_file() {
    const USER: &str = ";; pad\n(import [lib [inc1]])\n(defn main [] (inc1 1))\n";
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[("lib.cl", LIB_UNCLOSED_LINE3), ("user.cl", USER)],
    );
    let mut s = repl_session(root.path());
    let error = s
        .register_module("user")
        .and_then(|_| s.wait_inmem_complete().map_err(CranelispError::from))
        .expect_err("batch start: the start fails");
    let lib_file = root.path().join("lib.cl");
    assert_eq!(
        error.location().file(),
        Some(lib_file.as_path()),
        "batch start: {error}"
    );
    assert_eq!(error.span().start, LIB_UNCLOSED_AT, "batch start: {error}");
    assert_eq!(
        module_wrappers(&error.to_string()),
        1,
        "batch start: {error}"
    );
    s.shutdown();

    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("lib.cl", LIB_UNCLOSED_LINE3),
            ("user.cl", "(defn g [] 1)\n"),
        ],
    );
    let mut s = repl_session(root.path());
    let error = s
        .eval("(defn k [] (lib/inc1 1))")
        .err()
        .expect("code turn: the turn fails");
    assert_eq!(
        error.location().file(),
        Some(root.path().join("lib.cl").as_path()),
        "code turn: {error}"
    );
    assert_eq!(error.span().start, LIB_UNCLOSED_AT, "code turn: {error}");
    assert_eq!(module_wrappers(&error.to_string()), 1, "code turn: {error}");
    s.shutdown();

    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("lib.cl", LIB_UNCLOSED_LINE3),
            ("user.cl", "(defn g [] 1)\n"),
        ],
    );
    let (mut s, _) = started_session(root.path());
    let outcomes = save_all(&mut s, root.path(), &[("user.cl", USER)]);
    let notice = notice_of(&outcomes, "lib").expect("reload: `lib` is reported");
    assert!(
        notice.contains(&format!("at {LIB_UNCLOSED_AT}..")) && module_wrappers(&notice) <= 1,
        "reload: {notice}"
    );
    s.shutdown();

    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), &[("user.cl", USER)]);
    std::fs::write(root.path().join("lib.cl"), NOT_UTF8).unwrap();
    let mut s = repl_session(root.path());
    let error = s
        .register_module("user")
        .and_then(|_| s.wait_inmem_complete().map_err(CranelispError::from))
        .expect_err("read leg: the start fails");
    assert_eq!(
        error.location().file(),
        Some(root.path().join("lib.cl").as_path()),
        "read leg: {error}"
    );
    assert_eq!(
        error.span(),
        cranelisp_types::Span::new(0, 0),
        "read leg: {error}"
    );
    assert_eq!(module_wrappers(&error.to_string()), 1, "read leg: {error}");
    s.shutdown();
}

// spec: design/int/repl-lifecycle.md §1.3.1 (A dependency that fails before it
// registers, Batch) — a dependency that registers and fails to typecheck is
// reported at its own span in its own file at a batch start, not in the entry.
#[test]
fn a_dependency_type_error_is_located_in_its_own_file() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("lib.cl", "(defn inc1 [x] (primitives/add-i64 x \"a\"))\n"),
            (
                "user.cl",
                "(import [lib [inc1]])\n(defn main [] (inc1 1))\n",
            ),
        ],
    );
    let mut s = repl_session(root.path());
    let error = s
        .register_module("user")
        .and_then(|_| s.wait_inmem_complete().map_err(CranelispError::from))
        .expect_err("the start fails");
    assert_eq!(
        error.location().file(),
        Some(root.path().join("lib.cl").as_path()),
        "{error}"
    );
    assert_eq!(error.span(), cranelisp_types::Span::new(15, 41), "{error}");
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.5 (session lock);
// design/int/repl-lifecycle.md §1.2 (Content hash), §1.3.2 (Unreadable save,
// R3) — a reload of a module whose saved file is not valid UTF-8 leaves it
// standing failed with a read error located in its file at an empty span, a
// refused definition leaves the bytes unchanged, and a readable compiling save
// releases it.
#[test]
fn an_unreadable_save_stands_failed_and_keeps_its_bytes() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, path) = rebuild_session(root.path(), "(defn g [] 1)\n");
    std::fs::write(&path, NOT_UTF8).unwrap();

    let outcomes = s.run_reload_plan(vec![(ModuleFullPath::from("user"), path.clone())]);

    assert!(
        notice_of(&outcomes, "user").is_some_and(|n| n.starts_with("[errors: user.cl]")),
        "{:?}",
        notice_of(&outcomes, "user")
    );
    assert!(stands_failed(&s, "user"));
    let location = s
        .shared
        .scheduler
        .failure_location(&ModuleFullPath::from("user"))
        .expect("held `Failed`");
    assert_eq!(location.file(), Some(path.as_path()));
    assert_eq!(location.span, cranelisp_types::Span::new(0, 0));
    let refused = s.process_commands("(defn h [] 2)", &mut Vec::new());
    assert!(refusal_names(&refused, &["user.cl"]), "{}", shown(&refused));
    s.regenerate_backing_file();
    assert_eq!(std::fs::read(&path).unwrap(), NOT_UTF8);

    assert!(save_and_reload(&mut s, &path, "(defn g [] 2)\n"));
    assert!(!session_locked(&s));
    s.shutdown();
}

// spec: design/int/repl-lifecycle.md §1.3.1 (A failed load's record, step 3),
// §1.3.2 (Newly failed report, A2) — a module newly loaded by a reload that
// fails to typecheck reports `[errors: n.cl]` with its own error at its own
// span, not rebuilt from a string at `0..0`.
#[test]
fn a_newly_failed_module_reports_its_own_error_at_its_own_span() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("n.cl", "(defn nx [] (nope))\n"),
            ("user.cl", "(defn g [] 1)\n"),
        ],
    );
    let (mut s, _) = started_session(root.path());
    let outcomes = save_all(
        &mut s,
        root.path(),
        &[("user.cl", "(import [n [nx]])\n(defn g [] 1)\n")],
    );
    let notice = notice_of(&outcomes, "n").expect("`n` is reported");
    assert!(notice.starts_with("[errors: n.cl]"), "{notice}");
    assert!(notice.contains("at 13..17"), "its own span: {notice}");
    assert!(!notice.contains("0..0"), "{notice}");
    s.shutdown();
}

// ---------------------------------------------------------------------------
// A save while idle at the prompt (review N1, ACT-1045;
// design/int/repl-lifecycle.md §1.2 Poll points, §1.3.1 Write chokepoint)
// ---------------------------------------------------------------------------

// spec: repl/spec/15-session-persistence.md §15.1, repl/spec/14-file-watching.md
// §14.2; design/int/repl-lifecycle.md §1.3.1 (Write chokepoint, Unseen save),
// §1.3.2 (Unseen-save chokepoint) — with the backing file's content on disk
// differing from the recorded state, and separately with it unreadable,
// regeneration writes nothing and leaves the bytes unchanged; the next reload
// rebuilds from the save, or locks for the unreadable leg. A matching state
// writes, and a missing file is written. No OS watcher is running.
#[test]
fn regeneration_keeps_an_unseen_save() {
    for (leg, saved) in [
        ("readable", &b"(defn g [] 5)\n(defn k [] 9)\n"[..]),
        ("unreadable", NOT_UTF8),
    ] {
        let root = tempfile::tempdir().unwrap();
        let (mut s, path) = rebuild_session(root.path(), "(defn g [] 1)\n");
        assert!(s.watcher.is_none(), "{leg}: precondition: no OS watcher");
        std::fs::write(&path, saved).unwrap();

        s.eval("(defn h [] 2)").unwrap();
        s.regenerate_backing_file();

        assert_eq!(
            std::fs::read(&path).unwrap(),
            saved,
            "{leg}: the save is kept"
        );
        s.run_reload_plan(vec![(ModuleFullPath::from("user"), path.clone())]);
        if leg == "readable" {
            assert!(
                defines(&s, "user", "k"),
                "{leg}: the reload rebuilds from the save"
            );
        } else {
            assert!(stands_failed(&s, "user"), "{leg}: the reload locks");
        }
        s.shutdown();
    }

    let root = tempfile::tempdir().unwrap();
    let (mut s, path) = rebuild_session(root.path(), "(defn g [] 1)\n");
    s.eval("(defn h [] 2)").unwrap();
    s.regenerate_backing_file();
    let written = std::fs::read_to_string(&path).unwrap();
    assert!(
        written.contains("(defn h [] 2)"),
        "control: a matching state writes: {written}"
    );

    std::fs::remove_file(&path).unwrap();
    s.eval("(defn m [] 3)").unwrap();
    s.regenerate_backing_file();
    let written = std::fs::read_to_string(&path).unwrap_or_default();
    assert!(
        written.contains("(defn m [] 3)"),
        "a missing file is written: {written}"
    );
    s.shutdown();
}

/// Poll the session's watcher, as the read loop does before each turn, until
/// the queued save's event has been reloaded.
fn poll_until_reloaded(s: &mut CompilerSession) -> Vec<String> {
    for _ in 0..200 {
        let notices = s.poll_watcher();
        if !notices.is_empty() {
            return notices;
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    Vec::new()
}

// spec: repl/spec/14-file-watching.md §14.2 ("a save between turns is reloaded
// before the next evaluation"), §14.5; design/int/repl-lifecycle.md §1.2 (Poll
// points), §1.3.2 (Pre-turn poll) — the poll the read loop runs before
// dispatching a turn reloads a save made while idle: a definition turn after a
// readable save keeps the saved definition in the file and the session, an
// expression and a slash command observe the rebuilt module, and after an
// unreadable save the definition is refused with the bytes unchanged. With no
// queued event the poll changes nothing. The read loop's dispatch order is
// `main.rs` and is evidenced end to end (IS-1, IS-2).
#[test]
fn the_pre_turn_poll_reloads_an_idle_save_before_the_turn() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, path) = rebuild_session(root.path(), "(defn g [] 1)\n");
    s.init_watcher();
    if s.watcher.is_none() {
        s.shutdown();
        return; // the OS notification API is unavailable here
    }
    assert!(
        s.poll_watcher().is_empty(),
        "no queued event: nothing changes"
    );

    std::fs::write(&path, "(defn g [] 5)\n(defn k [] 9)\n").unwrap();
    let notices = poll_until_reloaded(&mut s);
    assert_eq!(notices, ["[updated: user.cl]"], "the save is reloaded");
    assert_eq!(s.eval("(k)").unwrap().expect("a value").value(), 9);
    let CommandResult::Final(sig) = s.process_commands("/sig g", &mut Vec::new()) else {
        panic!("`/sig` answers");
    };
    assert!(sig.contains("user/g"), "{sig}");
    s.eval("(defn h [] 2)").unwrap();
    s.regenerate_backing_file();
    let file = std::fs::read_to_string(&path).unwrap();
    assert!(
        file.contains("(defn k [] 9)")
            && file.contains("(defn h [] 2)")
            && !file.contains("(defn g [] 1)"),
        "{file}"
    );

    std::fs::write(&path, NOT_UTF8).unwrap();
    let notices = poll_until_reloaded(&mut s);
    assert!(
        notices
            .first()
            .is_some_and(|n| n.starts_with("[errors: user.cl]")),
        "{notices:?}"
    );
    let refused = s.process_commands("(defn h2 [] 3)", &mut Vec::new());
    assert!(refusal_names(&refused, &["user.cl"]), "{}", shown(&refused));
    assert_eq!(std::fs::read(&path).unwrap(), NOT_UTF8);
    s.shutdown();
}

// ---------------------------------------------------------------------------
// One record of what the session last saw (review N2, ACT-1046;
// design/int/repl-lifecycle.md §1.2 Content hash)
// ---------------------------------------------------------------------------

/// A save that lands after the session read `path` and before the watcher
/// first sees it: arm the watcher, poll until the save is reloaded, then
/// define `h` and regenerate. Returns the notices and the file afterwards;
/// `None` when the OS notification API is unavailable.
fn save_before_first_sight(
    s: &mut CompilerSession,
    path: &Path,
    saved: &str,
) -> Option<(Vec<String>, String)> {
    std::fs::write(path, saved).unwrap();
    s.init_watcher();
    s.watcher.as_ref()?;
    let notices = poll_until_reloaded(s);
    Some((notices, std::fs::read_to_string(path).unwrap_or_default()))
}

// spec: repl/spec/14-file-watching.md §14.2, repl/spec/15-session-persistence.md
// §15.1; design/int/repl-lifecycle.md §1.2 (Content hash), §1.3.2 (One record)
// — a save landing after entry registration's read and before the watcher's
// first sight is a change at the next poll: it is reloaded, and a later
// definition writes with no warning. The same holds for a dependency loaded by
// `register_dep`.
#[test]
fn a_save_before_the_watchers_first_sight_is_reloaded() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, path) = rebuild_session(root.path(), "(defn g [] 1)\n");
    let Some((notices, _)) =
        save_before_first_sight(&mut s, &path, "(defn g [] 1)\n(defn k [] 9)\n")
    else {
        s.shutdown();
        return;
    };
    assert_eq!(
        notices,
        ["[updated: user.cl]"],
        "entry: the save is reloaded"
    );
    assert_eq!(s.eval("(k)").unwrap().expect("a value").value(), 9);
    s.eval("(defn h [] 2)").unwrap();
    s.regenerate_backing_file();
    let file = std::fs::read_to_string(&path).unwrap();
    assert!(
        file.contains("(defn k [] 9)") && file.contains("(defn h [] 2)"),
        "entry: the definition reaches the file: {file}"
    );
    s.shutdown();

    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), &[("lib.cl", "(defn f [] 1)\n")]);
    let mut s = repl_session(root.path());
    s.eval("(import [lib [f]])").unwrap();
    let lib = root.path().join("lib.cl");
    let Some((notices, _)) = save_before_first_sight(&mut s, &lib, "(defn f [] 7)\n") else {
        s.shutdown();
        return;
    };
    // The import turn wrote `user.cl`, so `user` is file-backed and is
    // rebuilt as `lib`'s dependent.
    assert_eq!(
        notices,
        ["[updated: lib.cl]", "[updated: user.cl]"],
        "register_dep: the save is reloaded"
    );
    assert_eq!(s.eval("(f)").unwrap().expect("a value").value(), 7);
    s.shutdown();
}

// spec: design/int/repl-lifecycle.md §1.2 (Content hash, Writers), §1.3.2 (One
// record) — a module restored from the cache records the state it validated, so
// a save landing before the watcher's first sight is reloaded.
#[test]
fn a_cache_hit_restore_records_the_state_it_validated() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("lib.cl", "(defn f [] 1)\n"),
            ("user.cl", "(defn g [] 1)\n"),
        ],
    );
    let settings = || SessionSettings {
        no_color: true,
        no_cache: false,
        codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
        priority_workers: 1,
        nice_workers: 1,
        run_mode: RunMode::Repl,
    };
    let mut warm = CompilerSession::new(settings(), root.path().to_path_buf(), "user").unwrap();
    warm.set_lib_dirs(Vec::new());
    warm.eval("(import [lib [f]])").unwrap();
    warm.wait_object_complete().unwrap();
    warm.shutdown();

    let mut s = CompilerSession::new(settings(), root.path().to_path_buf(), "user").unwrap();
    s.set_lib_dirs(Vec::new());
    s.eval("(import [lib [f]])").unwrap();
    let lib_module = ModuleFullPath::from("lib");
    assert!(
        s.shared.scheduler.is_cached_module(&lib_module),
        "precondition: `lib` is restored from the cache"
    );
    let lib = root.path().join("lib.cl");
    assert!(
        s.shared.recorded_source(&lib).is_some(),
        "the restore records the state it validated"
    );
    let Some((notices, _)) = save_before_first_sight(&mut s, &lib, "(defn f [] 7)\n") else {
        s.shutdown();
        return;
    };
    assert_eq!(notices, ["[updated: lib.cl]"], "the save is reloaded");
    s.shutdown();
}

// spec: design/int/repl-lifecycle.md §1.2 (Content hash, The watcher compares,
// it does not record), §1.3.2 (One record) — a reload's read, not the poll,
// updates the record; an unreadable rebuild records unreadable, and a
// repeated unreadable event is no change.
#[test]
fn the_reload_read_updates_the_record_and_an_unreadable_rebuild_records_unreadable() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, path) = rebuild_session(root.path(), "(defn g [] 1)\n");
    s.init_watcher();
    if s.watcher.is_none() {
        s.shutdown();
        return;
    }
    assert!(
        s.poll_watcher().is_empty(),
        "an unchanged file is not reloaded at first sight"
    );

    std::fs::write(&path, NOT_UTF8).unwrap();
    let notices = poll_until_reloaded(&mut s);
    assert!(
        notices
            .first()
            .is_some_and(|n| n.starts_with("[errors: user.cl]")),
        "{notices:?}"
    );
    assert_eq!(
        s.shared.recorded_source(&path),
        Some(crate::watch::FileState::Unreadable),
        "the rebuild's read records unreadable"
    );
    std::fs::write(&path, NOT_UTF8).unwrap();
    std::thread::sleep(std::time::Duration::from_millis(200));
    assert!(
        s.poll_watcher().is_empty(),
        "a repeated unreadable event is no change"
    );
    s.shutdown();
}

// ---------------------------------------------------------------------------
// An entry registered with no backing file (ACT-1047, ACT-1020;
// design/int/repl-lifecycle.md §1.2 Absent is a recorded state, §1.3.1 Write
// chokepoint, §6 The entry file follows the module mapping)
// ---------------------------------------------------------------------------

/// A REPL session started with no file for `entry`.
fn absent_entry_session(root: &Path, entry: &str) -> CompilerSession {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        entry,
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s.register_module(entry).unwrap();
    s.mark_entry_eval_owned();
    s
}

// spec: repl/spec/15-session-persistence.md §15.1, repl/spec/14-file-watching.md
// §14.9; design/int/repl-lifecycle.md §1.3.2 (Appearance) — an entry registered
// with no file records absent; a file created at that path is kept by a
// definition admitted before the next poll and is loaded by the reload. No OS
// watcher is running, so the chokepoint holds without one.
#[test]
fn a_file_created_after_an_absent_entry_is_kept_and_reloaded() {
    let root = tempfile::tempdir().unwrap();
    let mut s = absent_entry_session(root.path(), "user");
    assert!(s.watcher.is_none(), "precondition: no OS watcher");
    let path = root.path().join("user.cl");
    std::fs::write(&path, "(defn k [] 9)\n").unwrap();

    s.eval("(defn h [] 2)").unwrap();
    s.regenerate_backing_file();
    assert!(s.take_save_error().is_some(), "`h` is not saved");
    assert_eq!(
        std::fs::read_to_string(&path).unwrap(),
        "(defn k [] 9)\n",
        "the created file is kept"
    );

    s.run_reload_plan(vec![(ModuleFullPath::from("user"), path.clone())]);
    assert_eq!(s.eval("(k)").unwrap().expect("a value").value(), 9);
    s.eval("(defn h [] 2)").unwrap();
    s.regenerate_backing_file();
    let file = std::fs::read_to_string(&path).unwrap();
    assert!(
        file.contains("(defn k [] 9)") && file.contains("(defn h [] 2)"),
        "the next definition is written with the loaded file: {file}"
    );
    s.shutdown();
}

// spec: repl/spec/15-session-persistence.md §15.2; design/int/repl-lifecycle.md
// §1.3.2 (Appearance, control) — a first session with no file creates it.
#[test]
fn a_first_session_with_no_file_creates_it_control() {
    let root = tempfile::tempdir().unwrap();
    let mut s = absent_entry_session(root.path(), "user");
    let path = root.path().join("user.cl");
    assert_eq!(
        s.shared.recorded_source(&path),
        Some(crate::watch::FileState::Absent),
        "registration records the entry absent"
    );
    s.eval("(defn g [] 1)").unwrap();
    s.regenerate_backing_file();
    let file = std::fs::read_to_string(&path).unwrap_or_default();
    assert!(file.contains("(defn g [] 1)"), "{file}");
    assert_eq!(
        s.shared.recorded_source(&path),
        Some(crate::watch::FileState::of_source(&file)),
        "the first write replaces absent with the state it wrote"
    );
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.9; design/int/repl-lifecycle.md §1.2
// (Absent is a recorded state) — the watcher maps the absent entry's path from
// registration, so a file created there is a change at the next poll.
#[test]
fn a_file_created_at_an_absent_entry_path_is_reloaded_at_the_next_poll() {
    let root = tempfile::tempdir().unwrap();
    let mut s = absent_entry_session(root.path(), "user");
    s.init_watcher();
    if s.watcher.is_none() {
        s.shutdown();
        return; // the OS notification API is unavailable here
    }
    assert!(s.poll_watcher().is_empty(), "nothing exists yet");
    let path = root.path().join("user.cl");
    std::fs::write(&path, "(defn k [] 9)\n").unwrap();
    let notices = poll_until_reloaded(&mut s);
    assert_eq!(
        notices,
        ["[updated: user.cl]"],
        "the created file is loaded"
    );
    assert_eq!(s.eval("(k)").unwrap().expect("a value").value(), 9);
    s.shutdown();
}

// spec: repl/spec/00-cli-invocation.md §0.5.6; spec/08-modules.md §8.1;
// design/int/repl-lifecycle.md §6 (The entry file follows the module mapping)
// — an absent dotted entry `core.str` is backed by `core/str.cl`; `user` is
// the undotted control. The parent `core` has a source declaring `str`: a
// dotted entry's ancestors load first and must declare it (spec §8.1.1,
// `design/int/s127-module-load-drive.md` §2.2).
#[test]
fn an_absent_dotted_entry_is_backed_by_its_module_path() {
    for (entry, file, not) in [
        ("core.str", "core/str.cl", Some("core.str.cl")),
        ("user", "user.cl", None),
    ] {
        let root = tempfile::tempdir().unwrap();
        if entry == "core.str" {
            write_files(root.path(), &[("core.cl", "(mod str)\n")]);
        }
        let mut s = absent_entry_session(root.path(), entry);
        s.eval("(defn answer [] 41)").unwrap();
        s.regenerate_backing_file();
        let written = std::fs::read_to_string(root.path().join(file)).unwrap_or_default();
        assert!(
            written.contains("(defn answer [] 41)"),
            "{entry}: {written:?}"
        );
        if let Some(not) = not {
            assert!(
                !root.path().join(not).exists(),
                "{entry}: no literal-dot file"
            );
        }
        s.shutdown();
    }
}

// design/int/s127-module-load-drive.md §2.3 (*The requested module's own
// failure*), §2.6 — a code turn refused because the module it imports fails
// unloads every module the turn registered, the compiled dependency
// included: no table and no watched file remain. The passing turn is the
// control: the same dependency stays loaded.
#[test]
fn a_refused_import_turn_unloads_the_compiled_dependency_it_loaded() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("a.cl", "(import [b [one]])\n(defn bad [] no-such-name)\n"),
            ("b.cl", "(defn one [] 1)\n"),
            ("c.cl", "(import [b [one]])\n(defn good [] (one))\n"),
        ],
    );
    let mut s = repl_session(root.path());
    assert!(s.eval("(import [a [bad]])").is_err(), "a fails to compile");
    let b = ModuleFullPath::from("b");
    for module in ["a", "b"] {
        assert!(
            !has_table(&s, module),
            "{module} has no table after the refusal"
        );
        assert!(
            !s.loaded_modules().contains(&ModuleFullPath::from(module)),
            "{module} is unloaded"
        );
    }
    assert!(!session_locked(&s), "a refused code turn does not lock");
    s.eval("(import [c [good]])").unwrap();
    assert!(
        has_table(&s, "b") && s.loaded_modules().contains(&b),
        "control"
    );
    s.shutdown();
}

/// Start a REPL on the dotted entry `text.str` over `root`, recovering a
/// failed start as `main.rs` does.
fn start_on_text_str(root: &Path) -> CompilerSession {
    let mut s = absent_entry_session_unregistered(root, "text.str");
    let started = s
        .register_module("text.str")
        .and_then(|_| s.wait_inmem_complete().map_err(CranelispError::from));
    if let Err(error) = started {
        let _ = s.recover_startup_failure("text.str", &error);
    }
    s
}

fn absent_entry_session_unregistered(root: &Path, entry: &str) -> CompilerSession {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        entry,
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s
}

// design/int/s127-module-load-drive.md §2.1 (*What a refusal that stands
// failed reports*), repl-lifecycle.md §1.3.1 *State* and *Refusal* — a step-5
// refusal stands failed with the undeclared cause: with no parent source the
// record awaits the module's own file and asks for the parent's file; with a
// parent that does not declare it, the record awaits the parent's file, whose
// save adding the declaration releases the lock. Failed source is the control:
// a declared entry that does not compile keeps its own file and remedy.
#[test]
fn a_step_five_refusal_stands_failed_as_undeclared_naming_the_file_to_save() {
    let entry = ModuleFullPath::from("text.str");
    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), &[("text/str.cl", "(defn s [] 1)\n")]);
    let s = start_on_text_str(root.path());
    let record = s
        .failed_modules
        .get(&entry)
        .cloned()
        .expect("stands failed");
    assert!(record.file.ends_with("text/str.cl"), "{record:?}");
    assert!(
        matches!(&record.cause, FailureCause::Undeclared(UndeclaredAncestor::NoSource { ancestor, .. }) if ancestor.as_ref() == "text"),
        "{record:?}"
    );
    let refusal = s.session_lock_refusal().unwrap_or_default();
    assert!(
        refusal.contains("text.cl") && refusal.contains("(mod str)"),
        "{refusal}"
    );
    drop(s);

    write_files(root.path(), &[("text.cl", "(defn t [] 2)\n")]);
    let mut s = start_on_text_str(root.path());
    let record = s
        .failed_modules
        .get(&entry)
        .cloned()
        .expect("stands failed");
    assert!(record.file.ends_with("text.cl"), "{record:?}");
    assert!(
        matches!(&record.cause, FailureCause::Undeclared(UndeclaredAncestor::NotDeclaring { segment, .. }) if segment == "str"),
        "{record:?}"
    );
    let text_file = root.path().join("text.cl");
    std::fs::write(&text_file, "(mod str)\n(defn t [] 2)\n").unwrap();
    let _ = s.run_reload_plan(vec![(ModuleFullPath::from("text"), text_file)]);
    assert!(
        !s.is_locked(),
        "the parent's save releases the lock: {:?}",
        s.failed_modules
    );
    s.shutdown();

    write_files(
        root.path(),
        &[
            ("text.cl", "(mod str)\n"),
            ("text/str.cl", "(defn s [] (undefined))\n"),
        ],
    );
    let s = start_on_text_str(root.path());
    let record = s
        .failed_modules
        .get(&entry)
        .cloned()
        .expect("stands failed");
    assert!(
        record.file.ends_with("text/str.cl") && record.cause == FailureCause::FailedSource,
        "control: {record:?}"
    );
}

/// A session holding `x` loaded from `x.cl`, beside `q`, whose source fails,
/// and its declared child `q.c`, which compiles.
fn ancestor_failure_session(root: &Path) -> (CompilerSession, PathBuf) {
    write_files(
        root,
        &[
            ("q.cl", "(mod c)\n(defn bad [] (no-such-q))\n"),
            ("q/c.cl", "(defn f [] 1)\n"),
            ("x.cl", "(defn y [] 1)\n"),
        ],
    );
    let mut s = repl_session(root);
    s.eval("(import [x [y]])").unwrap();
    (s, root.join("x.cl"))
}

// design/int/s127-module-load-drive.md §2.3 (*The save route: reported, not
// locked*) — a save whose rebuild reaches `q.c` loads its ancestor `q`, which
// fails. When `x` rebuilt, `x` is refused and `q` is held as an ancestor
// failure, and the session stays unlocked. When `x` also fails for its own
// cause, the session locks for `x` alone: `q` is still an ancestor failure,
// never in the failed set.
#[test]
fn a_save_holds_an_ancestor_failure_apart_from_the_modules_own_failure() {
    let x = ModuleFullPath::from("x");
    let q = ModuleFullPath::from("q");
    for (saved, x_fails) in [
        ("(defn y [] (q.c/f))\n", false),
        ("(defn y [] (q.c/f))\n(defn z [] (no-such-x))\n", true),
    ] {
        let root = tempfile::tempdir().unwrap();
        let (mut s, file) = ancestor_failure_session(root.path());
        std::fs::write(&file, saved).unwrap();
        let _ = s.run_reload_plan(vec![(x.clone(), file)]);
        assert!(
            s.ancestor_held.failures.contains_key(&q),
            "{saved:?}: q is an ancestor failure, {:?}",
            s.ancestor_held.failures
        );
        assert!(
            !s.failed_modules.contains_key(&q),
            "{saved:?}: q never locks"
        );
        assert_eq!(s.failed_modules.contains_key(&x), x_fails, "{saved:?}");
        assert_eq!(s.is_locked(), x_fails, "{saved:?}: {:?}", s.failed_modules);
        assert!(!has_table(&s, "q"), "{saved:?}: q's table is purged");
        s.shutdown();
    }
}

// spec: repl/spec/14-file-watching.md §14.5; design/int/repl-lifecycle.md
// §1.3.1 (Turn admission) — condition 69 (M-69): the held refusal names the
// refused module's file and the failing ancestor's, `q.cl`, not the file of
// the module referred to, `q/c.cl`; and it does not say the refused module is
// declared under the failing one, which is true of `q.c`, not of `x`.
#[test]
fn held_refusal_names_the_refused_file_and_the_failing_ancestors() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, file) = ancestor_failure_session(root.path());
    std::fs::write(&file, "(defn y [] (q.c/f))\n").unwrap();
    let _ = s.run_reload_plan(vec![(ModuleFullPath::from("x"), file)]);
    s.set_current_repl_module(ModuleFullPath::from("x"));
    let refusal = s.ancestor_held_refusal().expect("x is refused");
    assert!(
        refusal.contains("x.cl") && refusal.contains("q.cl"),
        "names the refused and the ancestor's files: {refusal}"
    );
    assert!(!refusal.contains("c.cl"), "{refusal}");
    assert!(!refusal.contains("declared under"), "{refusal}");
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.5; design/int/repl-lifecycle.md
// §1.3.1 (Turn admission) — condition 69 (M-69), two holds: `x` is held by
// `q` and `w` by `p`. A module that reaches one hold names that hold's file
// and its ancestor's, and neither file of the other.
#[test]
fn held_refusal_pairs_each_hold_with_its_own_ancestor() {
    let root = tempfile::tempdir().unwrap();
    let (mut s, x_file) = ancestor_failure_session(root.path());
    write_files(
        root.path(),
        &[
            ("p.cl", "(mod d)\n(defn bad [] (no-such-p))\n"),
            ("p/d.cl", "(defn g [] 2)\n"),
            ("w.cl", "(defn v [] 2)\n"),
        ],
    );
    s.eval("(import [w [v]])").unwrap();
    let w_file = root.path().join("w.cl");
    std::fs::write(&x_file, "(defn y [] (q.c/f))\n").unwrap();
    let _ = s.run_reload_plan(vec![(ModuleFullPath::from("x"), x_file)]);
    std::fs::write(&w_file, "(defn v [] (p.d/g))\n").unwrap();
    let _ = s.run_reload_plan(vec![(ModuleFullPath::from("w"), w_file)]);
    assert!(!s.is_locked(), "precondition: unlocked");
    for (current, named, other) in [
        ("x", ["x.cl", "q.cl"], ["w.cl", "p.cl"]),
        ("w", ["w.cl", "p.cl"], ["x.cl", "q.cl"]),
    ] {
        s.set_current_repl_module(ModuleFullPath::from(current));
        let refusal = s.ancestor_held_refusal().expect("refused");
        assert!(
            named.iter().all(|file| refusal.contains(file)),
            "{current}: names its hold: {refusal}"
        );
        assert!(
            !other.iter().any(|file| refusal.contains(file)),
            "{current}: does not name the other hold: {refusal}"
        );
    }
    s.shutdown();
}

// spec: repl/spec/14-file-watching.md §14.5; repl/spec/15-session-persistence.md
// §15.1; design/int/repl-lifecycle.md §1.3.1 (Write chokepoint), condition 66
// C-HELD-FILE-KEPT — unlocked, regeneration writes nothing for a current module
// an ancestor failure holds, so the saved file keeps the definitions only it
// has. A declaration on the table that the file lacks gives the save something
// to write. Control: when `q` compiles the same save rebuilds `x`, and the
// declaration is written into the saved source.
#[test]
fn regeneration_keeps_the_saved_file_of_an_ancestor_held_module() {
    let x = ModuleFullPath::from("x");
    let saved = "(defn y [] (q.c/f))\n(defn precious [] 7)\n";
    for q_compiles in [false, true] {
        let root = tempfile::tempdir().unwrap();
        let (mut s, file) = ancestor_failure_session(root.path());
        if q_compiles {
            write_files(root.path(), &[("q.cl", "(mod c)\n(defn ok [] 1)\n")]);
        }
        std::fs::write(&file, saved).unwrap();
        let _ = s.run_reload_plan(vec![(x.clone(), file.clone())]);
        s.set_current_repl_module(x.clone());
        assert!(!s.is_locked(), "q_compiles={q_compiles}: precondition");
        assert_eq!(
            s.ancestor_held_refusal().is_some(),
            !q_compiles,
            "q_compiles={q_compiles}: precondition"
        );
        s.shared
            .symbol_tables
            .get_mut(&x)
            .expect("x has a table")
            .submodules
            .push(cranelisp_types::ModDecl {
                name: "extra".into(),
                visibility: Visibility::Public,
                inline_body: None,
                span: cranelisp_types::Span::SYNTHETIC,
            });

        s.regenerate_backing_file();

        let after = std::fs::read_to_string(&file).unwrap();
        if q_compiles {
            assert_eq!(
                after,
                format!("(mod extra)\n\n{saved}"),
                "control: the declaration is written into the saved source"
            );
        } else {
            assert_eq!(after, saved, "the held module's saved file is kept");
        }
        s.shutdown();
    }
}

// design/int/s127-module-load-drive.md §2.3 (*What stays*), spec §5.13.2 — a
// literal `begin` runs in three steps: its definitions publish as one
// cluster, then each expression runs as its own unit. An expression refused
// because `p` fails leaves the definition published and the session unlocked;
// the control `begin` returns its last expression's value.
#[test]
fn a_begin_keeps_its_definitions_when_a_later_expression_is_refused() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("p.cl", "(mod c)\n(defn bad [] (no-such-p))\n"),
            ("p/c.cl", "(defn f [] 1)\n"),
        ],
    );
    let mut s = repl_session(root.path());
    let refused = s.eval("(begin (defn h [] 1) (p.c/f))");
    assert!(refused.is_err(), "the expression is refused");
    let h = s.eval("(h)").expect("h stays callable");
    assert_eq!(h.map(|result| result.value()), Some(1));
    assert!(!s.is_locked());
    let control = s.eval("(begin (defn k [] 5) (k))").unwrap();
    assert_eq!(control.map(|result| result.value()), Some(5));
    s.shutdown();
}

// design/int/concurrency-architecture.md §2.11 (row NL-1) — a REPL turn's
// compile walk runs on the compile thread's stack, not the caller's: a turn
// nested 300 levels deep evaluates from a test thread whose own stack the
// walk would exhaust.
#[test]
fn a_deep_repl_turn_compiles_on_the_compile_thread() {
    let root = tempfile::tempdir().unwrap();
    let mut s = repl_session(root.path());
    let depth = 300;
    let source = format!(
        "{}42{}",
        "(primitives/add-i64 0 ".repeat(depth),
        ")".repeat(depth)
    );
    let value = s.eval(&source).unwrap().map(|result| result.value());
    assert_eq!(value, Some(42));
    s.shutdown();
}

// design/int/concurrency-architecture.md §2.11 (row NL-1) — `/type` expands,
// builds and typechecks on the compile thread's stack, as a code turn does:
// a 300-level expression types from a test thread whose own stack the walk
// would exhaust.
#[test]
fn a_deep_type_query_runs_on_the_compile_thread() {
    let root = tempfile::tempdir().unwrap();
    let mut s = repl_session(root.path());
    let depth = 300;
    let source = format!(
        "{}42{}",
        "(primitives/add-i64 0 ".repeat(depth),
        ")".repeat(depth)
    );
    let ty = s.typecheck_only(&source).unwrap();
    assert_eq!(ty.to_string(), "Int");
    s.shutdown();
}

// spec §8.1.1; design/int/s127-module-load-drive.md §2.1, §2.2 (every route
// to a table takes the drive's step 5) — saving a refused dotted entry while
// its parent is still invalid rebuilds nothing: the entry stays failed with
// the undeclared cause, whether the parent has no source or does not declare
// it.
#[test]
fn saving_a_refused_dotted_entry_still_needs_its_declaring_parent() {
    let entry = ModuleFullPath::from("text.str");
    for parent in [None, Some("(defn t [] 2)\n")] {
        let root = tempfile::tempdir().unwrap();
        write_files(root.path(), &[("text/str.cl", "(defn s [] 1)\n")]);
        if let Some(parent) = parent {
            write_files(root.path(), &[("text.cl", parent)]);
        }
        let mut s = start_on_text_str(root.path());
        assert!(
            s.failed_modules.contains_key(&entry),
            "{parent:?}: refused at start"
        );
        let file = root.path().join("text/str.cl");
        std::fs::write(&file, "(defn s [] 3)\n").unwrap();
        let _ = s.run_reload_plan(vec![(entry.clone(), file)]);
        let record = s.failed_modules.get(&entry).cloned();
        assert!(
            matches!(
                &record,
                Some(FailedModule {
                    cause: FailureCause::Undeclared(_),
                    ..
                })
            ),
            "{parent:?}: the save leaves the entry refused, {record:?}"
        );
        assert!(
            !s.shared.symbol_tables.contains_key(&entry),
            "{parent:?}: the refused entry has no table"
        );
        s.shutdown();
    }
}

// spec §9.3.4 (defmacro before use); design/int/s127-module-load-drive.md §2.3
// — a `begin` whose expression uses, even nested, a macro the same `begin`
// defines later expands in source order: the use precedes the definition, so
// it does not expand with it, exactly as the one-cluster path.
#[test]
fn a_begin_expands_in_source_order_before_it_splits() {
    let root = tempfile::tempdir().unwrap();
    let mut s = repl_session(root.path());
    let split = s.eval("(begin (primitives/add-i64 (m) 1) (defmacro m [] (macros/SexpInt 7)))");
    assert!(
        !matches!(&split, Ok(Some(result)) if result.value() == 8),
        "a later defmacro does not expand an earlier use"
    );
    s.shutdown();
}

// design/int/s127-module-load-drive.md §2.3 (*A `begin` is refused per form*)
// — macro-call members are split by what they expand to: a call that writes
// a definition publishes with the definitions, keeping the call as its entry;
// a call that is an expression runs as its own unit. A later refused
// expression leaves both definitions callable and stops the `begin`.
#[test]
fn a_begin_splits_its_macro_call_members_by_their_expansion() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("p.cl", "(mod c)\n(defn bad [] (no-such-p))\n"),
            ("p/c.cl", "(defn f [] 1)\n"),
        ],
    );
    let mut s = repl_session(root.path());
    s.eval("(defmacro make [n] `(defn ~n [] 10))").unwrap();
    s.eval("(defmacro seven [] (macros/SexpInt 7))").unwrap();
    let refused = s.eval("(begin (defn h [] 1) (make g) (seven) (p.c/f))");
    assert!(refused.is_err(), "the last expression is refused");
    for (call, value) in [("(h)", 1), ("(g)", 10)] {
        let result = s.eval(call).unwrap_or_else(|e| panic!("{call}: {e}"));
        assert_eq!(result.map(|r| r.value()), Some(value), "{call}");
    }
    assert!(!s.is_locked());
    let control = s.eval("(begin (make k) (seven))").unwrap();
    assert_eq!(control.map(|r| r.value()), Some(7));
    s.shutdown();
}

/// A root where `p` fails and declares `c`, whose `f` is reachable only by
/// loading `p`.
fn failing_parent_root() -> tempfile::TempDir {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("p.cl", "(mod c)\n(defn bad [] (no-such-p))\n"),
            ("p/c.cl", "(defn f [] 1)\n"),
        ],
    );
    root
}

// design/int/s127-module-load-drive.md §2.3 (*A refusal at member k*, the
// expression case) — a `begin` refused while it expands an expression
// publishes what the members before it produced: the `defmacro` written in
// the same `begin`, and the definition, which stays callable.
#[test]
fn a_begin_refused_at_an_expression_keeps_its_earlier_definitions() {
    let root = failing_parent_root();
    let mut s = repl_session(root.path());
    let refused =
        s.eval("(begin (defmacro seven [] (macros/SexpInt 7)) (defn h [] 1) (seven) (p.c/f))");
    assert!(refused.is_err(), "(p.c/f) is refused");
    for (call, value) in [("(h)", 1), ("(seven)", 7)] {
        let result = s.eval(call).unwrap_or_else(|e| panic!("{call}: {e}"));
        assert_eq!(result.map(|r| r.value()), Some(value), "{call}");
    }
    assert!(!s.is_locked());
    s.shutdown();
}

// design/int/s127-module-load-drive.md §2.3 (*A refusal at member k*, the
// definition case) — a `begin` refused at a definition publishes no
// non-macro definition, while the `defmacro` checkpoint before it stays.
#[test]
fn a_begin_refused_at_a_definition_publishes_no_definition() {
    let root = failing_parent_root();
    let mut s = repl_session(root.path());
    let refused =
        s.eval("(begin (defmacro seven [] (macros/SexpInt 7)) (defn h [] 1) (defn g [] (p.c/f)))");
    assert!(refused.is_err(), "g is refused");
    assert!(s.eval("(h)").is_err(), "h is not published");
    assert!(s.eval("(g)").is_err(), "g is not published");
    let seven = s.eval("(seven)").expect("the checkpoint stays");
    assert_eq!(seven.map(|r| r.value()), Some(7));
    assert!(!s.is_locked());
    s.shutdown();
}

// spec §9.3.4 (defmacro before use), §5.13.2 (ruling 8);
// design/int/s127-module-load-drive.md §2.3 (*What this closes*) — a
// `defmacro` a call writes is checkpointed when the call expands, in source
// order, so an earlier member's `(m)` is an ordinary reference to a name that
// does not exist; that member's failure stops the `begin`, so the later
// checkpoint is withdrawn (design/int/s130-src-defects.md §11.3).
#[test]
fn a_generated_macro_is_not_visible_before_its_call() {
    let root = tempfile::tempdir().unwrap();
    let mut s = repl_session(root.path());
    s.eval("(defmacro make-m [] '(defmacro m [] (macros/SexpInt 7)))")
        .unwrap();
    let Err(error) = s.eval("(begin (primitives/add-i64 (m) 1) (make-m))") else {
        panic!("(m) does not expand through the later make-m");
    };
    assert!(
        error.to_string().contains("undefined") && error.to_string().contains('m'),
        "an unresolved reference to m: {error}"
    );
    assert!(
        s.eval("(m)").is_err(),
        "make-m's checkpoint follows the stop and is withdrawn"
    );
    s.shutdown();
}

// design/int/s127-module-load-drive.md §2.3 (*Each settle is a reference
// point*) — a refused turn discards only the loads since its last passing
// settle: the checkpoint of `m2`, which loaded `q` and published, keeps `q`
// when the turn's later definition is refused because `r` fails.
#[test]
fn a_refused_turn_keeps_the_loads_a_published_checkpoint_needs() {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("q.cl", "(defn seven [] 7)\n"),
            ("r.cl", "(mod c)\n(defn bad [] (no-such-r))\n"),
            ("r/c.cl", "(deftype T [:primitives/Int n])\n"),
        ],
    );
    let mut s = repl_session(root.path());
    s.eval(
        "(defmacro both [] '(begin (defmacro m2 [] (macros/SexpInt (q/seven))) \
         (defn g [:r.c/T x] x)))",
    )
    .unwrap();
    assert!(s.eval("(both)").is_err(), "g is refused");
    assert!(
        has_table(&s, "q"),
        "the checkpoint's dependency stays loaded"
    );
    let m2 = s.eval("(m2)").expect("the checkpoint stays");
    assert_eq!(m2.map(|r| r.value()), Some(7));
    assert!(!s.is_locked());
    s.shutdown();
}

// design/int/s127-module-load-drive.md §2.3 item 2; int.md §7.6.2 — a
// definition kept after a later member's refusal publishes with the
// macro-head module its expansion used.
#[test]
fn a_kept_begin_prefix_publishes_its_macro_head_edges() {
    let root = failing_parent_root();
    write_files(
        root.path(),
        &[("q.cl", "(defmacro make [n] `(defn ~n [] 5))\n")],
    );
    let mut s = repl_session(root.path());
    assert!(
        s.eval("(begin (q/make h) (p.c/f))").is_err(),
        "(p.c/f) is refused"
    );
    let h = s.eval("(h)").expect("h is kept");
    assert_eq!(h.map(|r| r.value()), Some(5));
    let edges: Vec<String> = s
        .shared
        .symbol_tables
        .get(&ModuleFullPath::from("user"))
        .map(|table| table.lookup_dependencies().map(|m| m.to_string()).collect())
        .unwrap_or_default();
    assert!(
        edges.contains(&"q".to_string()),
        "user's lookup edges: {edges:?}"
    );
    s.shutdown();
}

// design/int/s127-module-load-drive.md §2.3 (*A refusal at member k*) — a
// refusal inside a definition a call produced refuses the cluster: `h`, from
// an earlier member, does not publish.
#[test]
fn a_refusal_inside_a_generated_definition_refuses_the_cluster() {
    let root = failing_parent_root();
    let mut s = repl_session(root.path());
    s.eval("(defmacro make-g [] '(defn g [] (p.c/f)))").unwrap();
    assert!(
        s.eval("(begin (defn h [] 1) (make-g))").is_err(),
        "g is refused"
    );
    assert!(s.eval("(h)").is_err(), "h is not published");
    assert!(!s.is_locked());
    s.shutdown();
}

// design/int/s127-module-load-drive.md §2.3 item 2 — a gap inside a call's
// output resumes that output: the call is expanded once.
#[test]
fn a_gap_inside_a_calls_output_resumes_the_output() {
    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), &[("q.cl", "(defn f [] 3)\n")]);
    let mut s = repl_session(root.path());
    s.eval("(defmacro make-r [] '(defn r [] (q/f)))").unwrap();
    let before = crate::expander::invocations::count("make-r");
    let value = s.eval("(begin (make-r) (r))").unwrap();
    assert_eq!(value.map(|r| r.value()), Some(3));
    assert_eq!(crate::expander::invocations::count("make-r") - before, 1);
    s.shutdown();
}

// design/int/s127-module-load-drive.md §2.3 item 3 (load discovery) — a load
// named only in an annotation's type is discovered before anything
// publishes: the annotated expression is `k`, so `h` publishes and the later
// `g` does not.
#[test]
fn load_discovery_refuses_a_type_only_reference_before_publication() {
    let root = failing_parent_root();
    write_files(
        root.path(),
        &[("p/c.cl", "(deftype T [:primitives/Int n])\n")],
    );
    let mut s = repl_session(root.path());
    assert!(
        s.eval("(begin (defn h [] 1) :p.c/T 1 (defn g [] 2))")
            .is_err(),
        "the annotated expression is refused"
    );
    let h = s.eval("(h)").expect("h publishes");
    assert_eq!(h.map(|r| r.value()), Some(1));
    assert!(s.eval("(g)").is_err(), "g, after k, does not publish");
    assert!(!s.is_locked());
    s.shutdown();
}

// design/int/s127-module-load-drive.md §2.3 (*A refusal*) — the refused
// form decides the rule: a definition a call emitted refuses the cluster,
// even when the refused reference came from the call's arguments, so `h`
// does not publish.
#[test]
fn a_refused_definition_built_from_a_calls_arguments_refuses_the_cluster() {
    let root = failing_parent_root();
    let mut s = repl_session(root.path());
    s.eval("(defmacro wrap-def [n body] `(defn ~n [] ~body))")
        .unwrap();
    assert!(
        s.eval("(begin (defn h [] 1) (wrap-def g (p.c/f)))")
            .is_err()
    );
    assert!(s.eval("(h)").is_err(), "h is not published");
    assert!(s.eval("(g)").is_err(), "g is refused");
    s.shutdown();
}

// repl/spec §3.9; design/int/s127-module-load-drive.md §2.3 (*`/mod`: the
// lock stays*) — a `/mod` whose target compiled but whose parent failed is a
// failed load: it does not switch, it locks, and the target is unloaded with
// its failed parent's subtree.
#[test]
fn a_mod_whose_parent_fails_does_not_switch_and_unloads_the_target() {
    let root = failing_parent_root();
    let mut s = repl_session(root.path());
    let report = s.handle_mod("p.c");
    assert!(
        matches!(report, Some(crate::repl::commands::ModReport::Refused(_))),
        "{report:?}"
    );
    assert_eq!(s.current_module_path(), ModuleFullPath::from("user"));
    assert!(s.is_locked(), "the failed parent locks");
    assert!(s.failed_modules.contains_key(&ModuleFullPath::from("p")));
    assert!(
        !has_table(&s, "p.c"),
        "the target is unloaded with its parent"
    );
    s.shutdown();
}

/// A root where `p` compiles and declares `c`, and `q` and `r` each define
/// `f`, so every load a walk meets succeeds.
fn loading_root() -> tempfile::TempDir {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            ("p.cl", "(mod c)\n"),
            ("p/c.cl", "(defn f [] 1)\n"),
            ("q.cl", "(defn f [] 2)\n"),
            ("r.cl", "(defn f [] 3)\n"),
        ],
    );
    root
}

// design/int/s127-module-load-drive.md §2.3 (*The walk*) — a form's loads
// are discovered before the next form is expanded: the annotation's refusal
// comes before `later` is checkpointed, so `later` publishes nothing.
#[test]
fn a_later_checkpoint_waits_for_an_earlier_forms_discovery() {
    let root = failing_parent_root();
    write_files(
        root.path(),
        &[("p/c.cl", "(deftype T [:primitives/Int n])\n")],
    );
    let mut s = repl_session(root.path());
    assert!(
        s.eval("(begin :p.c/T 1 (defmacro later [] (macros/SexpInt 7)))")
            .is_err(),
        "the annotation is refused"
    );
    assert!(s.eval("(later)").is_err(), "later is not checkpointed");
    assert!(!s.is_locked());
    s.shutdown();
}

const INNER: &str = "(defmacro inner [] '(defn g [] (p.c/f)))";
const MAKE_G: &str = "(defmacro make-g [] '(inner))";

// design/int/s127-module-load-drive.md §2.3 (*A refusal*) — a definition
// emitted at any depth refuses the cluster: `make-g` emits `(inner)`, whose
// `g` needs failing `p`, so `h` does not publish.
#[test]
fn a_refused_definition_emitted_at_depth_refuses_the_cluster() {
    let root = failing_parent_root();
    let mut s = repl_session(root.path());
    s.eval(INNER).unwrap();
    s.eval(MAKE_G).unwrap();
    assert!(
        s.eval("(begin (defn h [] 1) (make-g))").is_err(),
        "g is refused"
    );
    assert!(s.eval("(h)").is_err(), "h is not published");
    s.shutdown();
}

// design/int/s127-module-load-drive.md §2.3 (*Waiting is in place*) — when
// `p` loads, the chain's calls are each invoked once and `g` publishes.
#[test]
fn a_gap_at_depth_invokes_each_held_call_once() {
    let root = loading_root();
    let mut s = repl_session(root.path());
    s.eval(INNER).unwrap();
    s.eval(MAKE_G).unwrap();
    let before = (
        crate::expander::invocations::count("make-g"),
        crate::expander::invocations::count("inner"),
    );
    s.eval("(begin (defn h [] 1) (make-g))").unwrap();
    let after = (
        crate::expander::invocations::count("make-g"),
        crate::expander::invocations::count("inner"),
    );
    assert_eq!((after.0 - before.0, after.1 - before.1), (1, 1));
    let g = s.eval("(g)").expect("g publishes");
    assert_eq!(g.map(|r| r.value()), Some(1));
    s.shutdown();
}

// design/int/s127-module-load-drive.md §2.3 (*Waiting is in place*) — a
// second gap resumes the latest state: `twice` emits `(inner2)`, whose two
// definitions each wait on a load; both publish and no call is invoked
// again.
#[test]
fn a_second_gap_keeps_the_output_produced_since_the_first() {
    let root = loading_root();
    let mut s = repl_session(root.path());
    s.eval("(defmacro inner2 [] '(begin (defn a [] (q/f)) (defn b [] (r/f))))")
        .unwrap();
    s.eval("(defmacro twice [] '(inner2))").unwrap();
    let before = (
        crate::expander::invocations::count("twice"),
        crate::expander::invocations::count("inner2"),
    );
    s.eval("(begin (twice) (primitives/add-i64 (a) (b)))")
        .unwrap();
    let after = (
        crate::expander::invocations::count("twice"),
        crate::expander::invocations::count("inner2"),
    );
    assert_eq!((after.0 - before.0, after.1 - before.1), (1, 1));
    for (call, value) in [("(a)", 2), ("(b)", 3)] {
        let result = s.eval(call).unwrap_or_else(|e| panic!("{call}: {e}"));
        assert_eq!(result.map(|r| r.value()), Some(value), "{call}");
    }
    s.shutdown();
}

// design/int/s127-module-load-drive.md §2.3 (*A refusal*) — a refused
// expression a call emitted refuses its member whole, the definition it
// emitted included; the earlier member's `h` publishes.
#[test]
fn a_refused_emitted_expression_refuses_its_member_whole() {
    let root = failing_parent_root();
    let mut s = repl_session(root.path());
    s.eval("(defmacro def-and-use [] '(begin (defn k [] 5) (p.c/f)))")
        .unwrap();
    assert!(s.eval("(begin (defn h [] 1) (def-and-use))").is_err());
    let h = s.eval("(h)").expect("h publishes");
    assert_eq!(h.map(|r| r.value()), Some(1));
    assert!(
        s.eval("(k)").is_err(),
        "k, of the refused member, does not publish"
    );
    assert!(!s.is_locked());
    s.shutdown();
}

const FACTORY: &str = "(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 11)) \
                       (defmacro b [] (macros/SexpInt 22))))";

fn entry_key_names(s: &CompilerSession, name: &str) -> Vec<String> {
    let record = record_of(s, "user", name).unwrap_or_else(|| panic!("no record for {name}"));
    let mut keys: Vec<String> = record
        .entry_keys
        .iter()
        .map(|key| key.to_string())
        .collect();
    keys.sort();
    keys
}

// spec/09-macros.md §9.6.1; design/int/s125-binary-clean.md §4.4 — a member
// that emits only `defmacro`s is one entry: every record it writes owns the
// whole set its expansion defined, not the part walked before it.
#[test]
fn a_macro_only_member_gives_each_record_the_whole_entry() {
    let root = tempfile::tempdir().unwrap();
    let mut s = repl_session(root.path());
    s.eval(FACTORY).unwrap();
    s.eval("(begin (factory))").unwrap();
    for name in ["a", "b"] {
        assert_eq!(
            entry_key_names(&s, name),
            vec!["a", "b"],
            "{name}'s entry keys"
        );
    }
    s.shutdown();
}

// spec/09-macros.md §9.6.1 — re-entering a macro-only member whose
// expansion no longer defines `b` is refused before anything live changes.
#[test]
fn a_shrinking_macro_only_member_is_refused_before_it_publishes() {
    let root = tempfile::tempdir().unwrap();
    let mut s = repl_session(root.path());
    s.eval(FACTORY).unwrap();
    s.eval("(begin (factory))").unwrap();
    s.eval("(defmacro factory [] '(defmacro a [] (macros/SexpInt 33)))")
        .unwrap();
    let Err(refused) = s.eval("(begin (factory))") else {
        panic!("the shrinking re-entry is refused");
    };
    assert!(refused.to_string().contains("`b`"), "{refused}");
    for (call, value) in [("(a)", 11), ("(b)", 22)] {
        let result = s.eval(call).unwrap_or_else(|e| panic!("{call}: {e}"));
        assert_eq!(result.map(|r| r.value()), Some(value), "{call}");
    }
    s.shutdown();
}

// design/int/s127-module-load-drive.md §2.3 (*The walk*, step 2) — discovery
// that waits on a mount's owner retries the reference: `p` provides no
// `ghost`, so the annotation is refused naming it before `later` is
// checkpointed.
#[test]
fn discovery_retries_its_reference_after_the_mount_owner_loads() {
    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), &[("p.cl", "(defn marker [] 3)\n")]);
    let mut s = repl_session(root.path());
    let Err(refused) = s.eval("(begin :p.ghost/T 1 (defmacro later [] (macros/SexpInt 7)))") else {
        panic!("the annotation is refused");
    };
    assert!(refused.to_string().contains("p.ghost"), "{refused}");
    assert!(s.eval("(later)").is_err(), "later is not checkpointed");
    assert!(!s.is_locked());
    s.shutdown();
}

fn nested_applications(depth: usize, leaf: &str) -> String {
    format!(
        "{}{leaf}{}",
        "(primitives/add-i64 0 ".repeat(depth),
        ")".repeat(depth)
    )
}

/// Evaluate each input in a fresh REPL session on a compile-sized stack,
/// reporting whether it compiled and ran.
fn evaluates_on_compile_stack(
    setup: &'static [&'static str],
    inputs: Vec<String>,
) -> Vec<Result<(), String>> {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            inputs
                .iter()
                .map(|input| {
                    let root = tempfile::tempdir().unwrap();
                    let mut s = repl_session(root.path());
                    for line in setup {
                        s.eval(line).unwrap();
                    }
                    let result = s.eval(input).map(|_| ()).map_err(|e| e.to_string());
                    s.shutdown();
                    result
                })
                .collect()
        })
        .unwrap()
        .join()
        .unwrap()
}

// design/arch/interfaces.md row NL-1 — a bare REPL expression of 512 nested
// applications is 512 levels: an atom takes none, so it compiles.
#[test]
fn a_bare_expression_at_the_nesting_limit_compiles() {
    let results = evaluates_on_compile_stack(&[], vec![nested_applications(512, "42")]);
    assert_eq!(results, vec![Ok(())]);
}

// design/arch/interfaces.md row NL-1 — a zero-argument macro's result stands
// where its symbol stood, one level below the list holding it: under 511
// applications it compiles; under 512 it passes the limit and is refused.
#[test]
fn a_symbol_macros_result_takes_the_level_below_its_holder() {
    const Z: &[&str] = &["(defmacro z [] '(primitives/add-i64 0 42))"];
    let results = evaluates_on_compile_stack(
        Z,
        vec![nested_applications(511, "z"), nested_applications(512, "z")],
    );
    assert_eq!(results[0], Ok(()));
    let refused = results[1].as_ref().expect_err("513 levels are refused");
    assert!(refused.contains("nesting limit of 512"), "{refused}");
}

/// The module the watcher maps `file` to, if any.
fn watched_module(s: &CompilerSession, file: &Path) -> Option<ModuleFullPath> {
    s.shared
        .file_to_module
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&crate::watch::source_key(file))
        .cloned()
}

/// Save the entry `text.str` with `source` and poll the watcher, comparing
/// every recorded source, as the REPL does at its next prompt; the
/// notifications it reports.
fn save_text_str(s: &mut CompilerSession, root: &Path, source: &str) -> Vec<String> {
    std::fs::write(root.join("text/str.cl"), source).unwrap();
    s.compare_recorded_sources_at_next_poll();
    s.poll_and_reload()
}

/// `text.str` started as the binary starts its REPL: entry owned by the
/// eval thread, the watcher armed.
fn start_watched_on_text_str(root: &Path) -> CompilerSession {
    let mut s = start_on_text_str(root);
    s.mark_entry_eval_owned();
    s.init_watcher();
    s
}

// design/int/s127-module-load-drive.md §2.1; design/int/repl-lifecycle.md
// §1.3.1 — a refused save of a dotted entry leaves it held and watched, so
// the entry's save after its parent is created is the remedy.
#[test]
fn a_refused_dotted_entry_save_stays_watched_and_its_later_save_recovers() {
    let entry = ModuleFullPath::from("text.str");
    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), &[("text/str.cl", "(defn s [] 1)\n")]);
    let mut s = start_watched_on_text_str(root.path());
    let first = save_text_str(&mut s, root.path(), "(defn s [] 3)\n");
    assert!(
        first.iter().any(|notice| notice.contains("[errors:")),
        "{first:?}"
    );
    assert_eq!(
        watched_module(&s, &root.path().join("text/str.cl")),
        Some(entry.clone()),
        "the refused entry stays watched"
    );
    assert!(
        matches!(
            s.failed_modules.get(&entry),
            Some(FailedModule {
                cause: FailureCause::Undeclared(_),
                ..
            })
        ),
        "the refused entry stays held as undeclared: {:?}",
        s.failed_modules
    );
    // A step-5 refusal registers nothing (load drive §2.1), so the parent's
    // later `(mod str)` loads the entry afresh rather than waiting on a stale
    // failed generation.
    assert!(
        !s.shared.scheduler.is_registered(&entry),
        "the refused save registers nothing"
    );
    write_files(root.path(), &[("text.cl", "(mod str)\n")]);
    let second = save_text_str(&mut s, root.path(), "; recovery save\n(defn s [] 3)\n");
    assert!(
        second.iter().any(|notice| notice.contains("[updated:")),
        "{second:?}"
    );
    assert!(
        !s.is_locked(),
        "the entry's save recovers it: {:?}",
        s.failed_modules
    );
    s.shutdown();
}

// Control for the above: with the parent created before any save, the
// entry's one save recovers it, so the recovery route itself works.
#[test]
fn a_dotted_entry_saved_once_after_its_parent_is_created_recovers() {
    let root = tempfile::tempdir().unwrap();
    write_files(root.path(), &[("text/str.cl", "(defn s [] 1)\n")]);
    let mut s = start_watched_on_text_str(root.path());
    write_files(root.path(), &[("text.cl", "(mod str)\n")]);
    let saved = save_text_str(&mut s, root.path(), "(defn s [] 3)\n");
    assert!(
        saved.iter().any(|notice| notice.contains("[updated:")),
        "{saved:?}"
    );
    assert!(
        !s.is_locked(),
        "the entry's save recovers it: {:?}",
        s.failed_modules
    );
    s.shutdown();
}

// spec/09-macros.md §9.3.4, §9.6 — a valid re-entry's generated checkpoint
// is available at its own position: the re-entered `f` expands with the new
// `a`, and the shrinking guard is decided from the call's output first.
#[test]
fn a_reentered_call_expands_its_later_forms_with_its_new_macro() {
    let root = tempfile::tempdir().unwrap();
    let mut s = repl_session(root.path());
    let factory = |value: i64| {
        format!(
            "(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt {value})) (defn f [] (a))))"
        )
    };
    s.eval(&factory(11)).unwrap();
    s.eval("(begin (factory))").unwrap();
    s.eval(&factory(33)).unwrap();
    s.eval("(begin (factory))").unwrap();
    for call in ["(f)", "(a)"] {
        let result = s.eval(call).unwrap_or_else(|e| panic!("{call}: {e}"));
        assert_eq!(result.map(|r| r.value()), Some(33), "{call}");
    }
    s.shutdown();
}

fn generated_user_factory(value: i64) -> String {
    format!(
        "(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt {value})) (defn f [] (a))))"
    )
}

// spec/09-macros.md §9.6, §9.3.4, §9.12.1 — a bare call's generated
// `defmacro` is checkpointed before the later forms of its own output: on
// first entry `f` expands with `a`.
#[test]
fn bare_call_generated_macro_visible_to_later_form_of_its_output() {
    let root = tempfile::tempdir().unwrap();
    let mut s = repl_session(root.path());
    s.eval(&generated_user_factory(11)).unwrap();
    s.eval("(factory)")
        .unwrap_or_else(|e| panic!("first entry: {e}"));
    let f = s.eval("(f)").unwrap_or_else(|e| panic!("(f): {e}"));
    assert_eq!(f.map(|r| r.value()), Some(11));
    s.shutdown();
}

// spec/09-macros.md §9.3.4, §9.6, §9.6.1 — a valid bare re-entry's later
// forms expand with its new macro.
#[test]
fn a_reentered_bare_call_expands_its_later_forms_with_its_new_macro() {
    let root = tempfile::tempdir().unwrap();
    let mut s = repl_session(root.path());
    s.eval(&generated_user_factory(11)).unwrap();
    s.eval("(factory)")
        .unwrap_or_else(|e| panic!("first entry: {e}"));
    s.eval(&generated_user_factory(33)).unwrap();
    s.eval("(factory)")
        .unwrap_or_else(|e| panic!("re-entry: {e}"));
    for call in ["(f)", "(a)"] {
        let result = s.eval(call).unwrap_or_else(|e| panic!("{call}: {e}"));
        assert_eq!(result.map(|r| r.value()), Some(33), "{call}");
    }
    s.shutdown();
}

// spec/09-macros.md §9.6.1 — a bare re-entry that drops a generated
// definition is refused before its new macro publishes.
#[test]
fn a_shrinking_bare_reentry_is_refused_before_its_macro_publishes() {
    let root = tempfile::tempdir().unwrap();
    let mut s = repl_session(root.path());
    s.eval(&generated_user_factory(11)).unwrap();
    s.eval("(factory)")
        .unwrap_or_else(|e| panic!("first entry: {e}"));
    s.eval("(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt 33)) (defn g [] (a))))")
        .unwrap();
    let Err(refused) = s.eval("(factory)") else {
        panic!("the shrinking re-entry is refused");
    };
    assert!(refused.to_string().contains("`f`"), "{refused}");
    let a = s.eval("(a)").unwrap_or_else(|e| panic!("(a): {e}"));
    assert_eq!(a.map(|r| r.value()), Some(11), "a is unchanged");
    s.shutdown();
}

/// The value `input` yields, or a panic naming it.
fn int_of(s: &mut CompilerSession, input: &str) -> i64 {
    let result = s.eval(input).unwrap_or_else(|e| panic!("{input}: {e}"));
    result
        .map(|r| r.value())
        .unwrap_or_else(|| panic!("{input} yields no value"))
}

/// A `factory` whose output checkpoints `a` at `value`, then `rest`.
fn factory_then(value: i64, rest: &str) -> String {
    format!("(defmacro factory [] '(begin (defmacro a [] (macros/SexpInt {value})) {rest}))")
}

const CALLS: [&str; 2] = ["(begin (factory))", "(factory)"];

// design/int/s127-module-load-drive.md §2.7 (*Checkpoints are never held*);
// spec/09-macros.md §9.3.4, §9.6, §9.6.1 — review finding 1's fixture: the
// re-entered output checkpoints `a` at 33 and its nested `(mk-f)` restores
// `f`, which expands against the new `a`, by `begin` and bare alike.
#[test]
fn a_reentered_calls_nested_definition_expands_with_its_new_macro() {
    for call in CALLS {
        let root = tempfile::tempdir().unwrap();
        let mut s = repl_session(root.path());
        s.eval("(defmacro mk-f [] '(defn f [] (a)))").unwrap();
        s.eval(&factory_then(11, "(defn f [] (a))")).unwrap();
        s.eval(call)
            .unwrap_or_else(|e| panic!("{call} first entry: {e}"));
        s.eval(&factory_then(33, "(mk-f)")).unwrap();
        s.eval(call)
            .unwrap_or_else(|e| panic!("{call} re-entry: {e}"));
        assert_eq!(
            (int_of(&mut s, "(a)"), int_of(&mut s, "(f)")),
            (33, 33),
            "{call}"
        );
        for name in ["a", "f"] {
            assert_eq!(
                entry_key_names(&s, name),
                vec!["a", "f"],
                "{call}: {name}'s entry keys"
            );
        }
        s.shutdown();
    }
}

// design/int/s127-module-load-drive.md §2.7; spec/09-macros.md §9.3.4, §9.6
// — `qa` §19.15 case (a): a bare call's expression after its generated
// `defmacro` expands against it.
#[test]
fn a_bare_calls_generated_macro_reaches_its_later_expression() {
    for call in CALLS {
        let root = tempfile::tempdir().unwrap();
        let mut s = repl_session(root.path());
        s.eval(&factory_then(11, "(a)")).unwrap();
        assert_eq!(int_of(&mut s, call), 11, "{call}");
        s.shutdown();
    }
}

// design/int/s127-module-load-drive.md §2.7 step 4; spec/09-macros.md
// §9.12.1 — a re-entry refused before its entry end keeps the checkpoint it
// made, and its entry keeps every key it owned.
#[test]
fn a_reentry_refused_before_its_entry_end_keeps_its_checkpoints() {
    for call in CALLS {
        let root = tempfile::tempdir().unwrap();
        let mut s = repl_session(root.path());
        s.eval("(defmacro needs-arg [x] x)").unwrap();
        s.eval(&factory_then(11, "(defmacro b [] (macros/SexpInt 22))"))
            .unwrap();
        s.eval(call)
            .unwrap_or_else(|e| panic!("{call} first entry: {e}"));
        s.eval(&factory_then(33, "(needs-arg)")).unwrap();
        let Err(refused) = s.eval(call) else {
            panic!("{call}: the failing re-entry is refused");
        };
        assert!(!refused.to_string().contains("9.6.1"), "{call}: {refused}");
        assert_eq!(
            (int_of(&mut s, "(a)"), int_of(&mut s, "(b)")),
            (33, 22),
            "{call}"
        );
        assert_eq!(entry_key_names(&s, "a"), vec!["a", "b"], "{call}");
        s.shutdown();
    }
}

// design/int/s127-module-load-drive.md §2.7 step 3, with the interim the
// dispatch of 2026-12-08 states pending the user's ruling: a shrink found
// only at the entry end is refused, keeps the macro it checkpointed and
// publishes none of its other definitions; the entry's keys never shrink.
#[test]
fn a_shrink_found_at_the_entry_end_keeps_its_checkpoints_and_publishes_nothing_else() {
    for call in CALLS {
        let root = tempfile::tempdir().unwrap();
        let mut s = repl_session(root.path());
        s.eval("(defmacro mk-none [] '(begin))").unwrap();
        s.eval(&factory_then(11, "(defn f [] (a))")).unwrap();
        s.eval(call)
            .unwrap_or_else(|e| panic!("{call} first entry: {e}"));
        s.eval(&factory_then(33, "(defn g [] 5) (mk-none)"))
            .unwrap();
        let Err(refused) = s.eval(call) else {
            panic!("{call}: the shrinking re-entry is refused");
        };
        assert!(refused.to_string().contains("`f`"), "{call}: {refused}");
        assert_eq!(
            (int_of(&mut s, "(a)"), int_of(&mut s, "(f)")),
            (33, 11),
            "{call}"
        );
        assert!(s.eval("(g)").is_err(), "{call}: g does not publish");
        assert_eq!(entry_key_names(&s, "a"), vec!["a", "f"], "{call}");
        s.shutdown();
    }
}

// spec/09-macros.md §9.6.1 (ruling 1 B) — a refused shrinking re-entry names
// the definitions it drops and, apart from them, the macros it checkpointed,
// which stay in effect. Control: a decided refusal checkpointed nothing and
// claims nothing kept.
#[test]
fn a_refused_shrink_names_the_macros_it_keeps_in_effect() {
    for call in CALLS {
        let root = tempfile::tempdir().unwrap();
        let mut s = repl_session(root.path());
        s.eval("(defmacro mk-none [] '(begin))").unwrap();
        s.eval(&factory_then(11, "(defn f [] (a))")).unwrap();
        s.eval(call)
            .unwrap_or_else(|e| panic!("{call} first entry: {e}"));
        s.eval(&factory_then(33, "(mk-none)")).unwrap();
        let Err(refused) = s.eval(call) else {
            panic!("{call}: the shrinking re-entry is refused");
        };
        let message = refused.to_string();
        assert!(
            message.contains("no longer defines `f`"),
            "{call}: {message}"
        );
        assert!(
            message.contains("macro `a` it defined first remains in effect"),
            "{call}: names the kept macro apart from the dropped definition: {message}"
        );

        let pair = call.replace("factory", "pair");
        s.eval("(defmacro pair [] '(begin (defn p [] 1) (defn q [] 2)))")
            .unwrap();
        s.eval(&pair)
            .unwrap_or_else(|e| panic!("{pair} first entry: {e}"));
        s.eval("(defmacro pair [] '(defn p [] 3))").unwrap();
        let Err(decided) = s.eval(&pair) else {
            panic!("{call}: the decided shrink is refused");
        };
        let message = decided.to_string();
        assert!(message.contains("`q`"), "{call}: {message}");
        assert!(
            !message.contains("in effect"),
            "{call}: nothing kept: {message}"
        );

        let twin = call.replace("factory", "twin");
        let twin_then = |rest: &str| {
            format!(
                "(defmacro twin [] '(begin (defmacro b [] (macros/SexpInt 1)) \
                 (defmacro c [] (macros/SexpInt 2)) {rest}))"
            )
        };
        s.eval(&twin_then("(defn t [] (b))")).unwrap();
        s.eval(&twin)
            .unwrap_or_else(|e| panic!("{twin} first entry: {e}"));
        s.eval(&twin_then("(mk-none)")).unwrap();
        let Err(plural) = s.eval(&twin) else {
            panic!("{twin}: the shrinking re-entry is refused");
        };
        let message = plural.to_string();
        assert!(
            message.contains("no longer defines `t`"),
            "{twin}: {message}"
        );
        assert!(
            message.contains("the macros `b`, `c` it defined first remain in effect"),
            "{twin}: names every kept macro: {message}"
        );
        s.shutdown();
    }
}

// design/int/s127-module-load-drive.md §2.7 (*One gap rule, two
// policies*) — a load met inside an entry, after its checkpoint, resumes the
// same entry: the call is invoked once, the later forms expand against `a`,
// and every record owns the entry's whole key set.
#[test]
fn a_load_inside_an_entry_resumes_it_without_invoking_the_call_again() {
    for call in CALLS {
        let root = tempfile::tempdir().unwrap();
        write_files(
            root.path(),
            // `q`'s template names only what `q` provides: a template's names
            // are read in its defining module (spec §9.8), and `a` is the
            // caller's macro.
            &[("q.cl", "(defmacro mac [] '(defn g [] 11))\n")],
        );
        let mut s = repl_session(root.path());
        s.eval(&factory_then(11, "(q/mac) (defn f [] (a))"))
            .unwrap();
        let before = crate::expander::invocations::count("factory");
        s.eval(call).unwrap_or_else(|e| panic!("{call}: {e}"));
        assert_eq!(
            crate::expander::invocations::count("factory") - before,
            1,
            "{call}"
        );
        assert_eq!(
            (int_of(&mut s, "(g)"), int_of(&mut s, "(f)")),
            (11, 11),
            "{call}"
        );
        for name in ["a", "f", "g"] {
            assert_eq!(
                entry_key_names(&s, name),
                vec!["a", "f", "g"],
                "{call}: {name}"
            );
        }
        s.shutdown();
    }
}

// design/int/s125-binary-clean.md §4.2; design/int/s127-module-load-drive.md
// §2.7 — a load met inside an entry before its first ordinary definition
// keeps the entry's position across the resumption: every record stands at
// the call's position and the regenerated file holds the call once.
#[test]
fn a_load_inside_an_entry_keeps_the_entrys_position() {
    for call in CALLS {
        let root = tempfile::tempdir().unwrap();
        write_files(
            root.path(),
            // `q`'s template names only what `q` provides: a template's names
            // are read in its defining module (spec §9.8), and `a` is the
            // caller's macro.
            &[("q.cl", "(defmacro mac [] '(defn g [] 11))\n")],
        );
        let mut s = repl_session(root.path());
        s.eval(&factory_then(11, "(q/mac) (defn f [] (a))"))
            .unwrap();
        s.eval(call).unwrap_or_else(|e| panic!("{call}: {e}"));
        let position = |name: &str| record_of(&s, "user", name).and_then(|record| record.position);
        assert!(position("a").is_some(), "{call}");
        assert_eq!(
            (position("f"), position("g")),
            (position("a"), position("a")),
            "{call}"
        );
        s.regenerate_backing_file();
        let saved = std::fs::read_to_string(root.path().join("user.cl")).unwrap();
        // A `begin` dissolves: its member is written as its own form.
        assert_eq!(
            saved.matches("(factory)").count(),
            1,
            "{call}: user.cl:\n{saved}"
        );
        s.shutdown();
    }
}

// design/int/s127-module-load-drive.md §2.7 step 4; spec/09-macros.md
// §9.6.1 — after a re-entry refused before its end, every surviving record
// of the entry owns the same key set, the name it checkpointed included, so
// a later re-entry that drops that name is refused.
#[test]
fn a_refused_reentrys_new_checkpoint_is_owned_by_every_record_of_its_entry() {
    for call in CALLS {
        let root = tempfile::tempdir().unwrap();
        let mut s = repl_session(root.path());
        s.eval("(defmacro needs-arg [x] x)").unwrap();
        s.eval(&factory_then(11, "(defn f [] (a))")).unwrap();
        s.eval(call)
            .unwrap_or_else(|e| panic!("{call} first entry: {e}"));
        s.eval(&factory_then(
            33,
            "(defmacro b [] (macros/SexpInt 22)) (needs-arg)",
        ))
        .unwrap();
        assert!(
            s.eval(call).is_err(),
            "{call}: the failing re-entry is refused"
        );
        for name in ["a", "b", "f"] {
            assert_eq!(
                entry_key_names(&s, name),
                vec!["a", "b", "f"],
                "{call}: {name}'s entry keys"
            );
        }
        s.eval(&factory_then(44, "(defn f [] (a))")).unwrap();
        let Err(refused) = s.eval(call) else {
            panic!("{call}: a re-entry dropping `b` is refused");
        };
        assert!(refused.to_string().contains("`b`"), "{call}: {refused}");
        s.shutdown();
    }
}

// design/int/s127-module-load-drive.md §2.7 steps 3 and 4; spec/09-macros.md
// §9.6.1 — a re-entry whose cluster fails to publish claims nothing it
// discarded: `g` never publishes, so `f`'s entry keeps owning `{f}` and the
// restored `factory`, which generates `f` alone, re-enters.
#[test]
fn a_reentry_whose_cluster_fails_claims_none_of_its_discarded_definitions() {
    for call in CALLS {
        let root = tempfile::tempdir().unwrap();
        let mut s = repl_session(root.path());
        let only_f = "(defmacro factory [] '(defn f [] 1))";
        s.eval(only_f).unwrap();
        s.eval(call)
            .unwrap_or_else(|e| panic!("{call} first entry: {e}"));
        s.eval(
            "(defmacro factory [] '(begin (defn f [] 1) (defn g [] (primitives/add-i64 true 1))))",
        )
        .unwrap();
        assert!(s.eval(call).is_err(), "{call}: g does not typecheck");
        assert_eq!(
            entry_key_names(&s, "f"),
            vec!["f"],
            "{call}: f's entry keys"
        );
        s.eval(only_f).unwrap();
        s.eval(call)
            .unwrap_or_else(|e| panic!("{call}: the restored factory re-enters: {e}"));
        assert_eq!(int_of(&mut s, "(f)"), 1, "{call}");
        s.shutdown();
    }
}

// spec/02-grammar.md §2.1 — a top-level expression is admitted only at the
// REPL: a module file holding one, written or emitted by a call, is refused
// at the form, naming the rule and no internal symbol. Control: the same
// expression entered at the REPL yields its value.
#[test]
fn a_files_top_level_expression_is_refused() {
    for (text, span_start) in [
        ("(defn x [] 1)\n2\n", 14),
        ("(defmacro emit [] '(begin 2))\n(defn x [] 1)\n(emit)\n", 44),
    ] {
        let root = tempfile::tempdir().unwrap();
        write_files(root.path(), &[("m.cl", text)]);
        let mut s = repl_session(root.path());
        let Err(refused) = s.eval("(m/x)") else {
            panic!("{text:?}: m is refused");
        };
        let message = refused.to_string();
        assert!(
            message.contains("§2.1") && !message.contains(cranelisp_types::EXPRESSION_WRAPPER),
            "{text:?}: {message}"
        );
        assert!(
            message.contains(&format!("{span_start}..")),
            "{text:?}: located at the form: {message}"
        );
        s.shutdown();
    }
    let root = tempfile::tempdir().unwrap();
    let mut s = repl_session(root.path());
    assert_eq!(int_of(&mut s, "2"), 2);
    s.shutdown();
}

/// A chain of `links` zero-argument macros, `c0` emitting `(c1)` and so on,
/// the last emitting 7; with `gap`, the middle link also emits a call into
/// the unloaded module `q` before the next link.
fn expansion_chain(s: &mut CompilerSession, links: usize, gap: bool) {
    for link in (0..links).rev() {
        let next = if link + 1 == links {
            "7".to_string()
        } else if gap && link == links / 2 {
            format!("(begin (q/noop) (c{}))", link + 1)
        } else {
            format!("(c{})", link + 1)
        };
        s.eval(&format!("(defmacro c{link} [] '{next})")).unwrap();
    }
}

// design/int/s127-module-load-drive.md §2.7 (*One gap rule, two policies*);
// spec/09-macros.md §9.3 — a chain of top-level splices deeper than the
// expansion limit is refused whether or not a load interrupts it: the
// depth survives the yield. Control: the same chain at the limit compiles.
#[test]
fn the_expansion_depth_limit_holds_across_a_yield() {
    let limit = crate::expander::EXPANSION_DEPTH_LIMIT;
    for gap in [false, true] {
        for (links, refused) in [(limit, false), (limit + 2, true)] {
            let root = tempfile::tempdir().unwrap();
            write_files(root.path(), &[("q.cl", "(defmacro noop [] '(begin))\n")]);
            let mut s = repl_session(root.path());
            expansion_chain(&mut s, links, gap);
            let outcome = s.eval("(c0)");
            match (refused, outcome) {
                (true, Err(error)) => assert!(
                    error.to_string().contains("depth limit"),
                    "gap={gap}: {error}"
                ),
                (false, Ok(value)) => assert_eq!(value.map(|r| r.value()), Some(7), "gap={gap}"),
                (refused, outcome) => panic!(
                    "gap={gap} links={links} refused={refused}: {:?}",
                    outcome.map(|r| r.map(|r| r.value()))
                ),
            }
            s.shutdown();
        }
    }
}

/// Holds `module`'s typecheck on its priority worker until `release` is set
/// or `bound` passes, recording which ended it; clears the hook on drop.
struct HeldCompile {
    release: std::sync::Arc<std::sync::atomic::AtomicBool>,
    timed_out: std::sync::Arc<std::sync::atomic::AtomicBool>,
}

impl HeldCompile {
    fn install(module: &str, bound: std::time::Duration) -> Self {
        use std::sync::atomic::Ordering;
        let module = ModuleFullPath::from(module);
        let release = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let timed_out = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let (hook_release, hook_timed_out) = (release.clone(), timed_out.clone());
        *crate::worker::BEFORE_TYPECHECK_WORK
            .lock()
            .unwrap_or_else(|e| e.into_inner()) =
            Some(std::sync::Arc::new(move |m: &ModuleFullPath| {
                if *m != module {
                    return;
                }
                let start = std::time::Instant::now();
                while !hook_release.load(Ordering::SeqCst) {
                    if start.elapsed() > bound {
                        hook_timed_out.store(true, Ordering::SeqCst);
                        return;
                    }
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
            }));
        HeldCompile { release, timed_out }
    }
}

impl Drop for HeldCompile {
    fn drop(&mut self) {
        self.release
            .store(true, std::sync::atomic::Ordering::SeqCst);
        *crate::worker::BEFORE_TYPECHECK_WORK
            .lock()
            .unwrap_or_else(|e| e.into_inner()) = None;
    }
}

// spec §8.5.4 edge 7; design/int/s127-module-load-drive.md §2.3 (the
// discard) — tests/plan/s127-evidence-delta.md §19.12. The hypothesis was a
// child compile outliving the refused turn's discard. Holding the child's
// compile on its worker shows the order cannot arise: the turn does not
// finish, so its discard does not run, until the held compile is let go.
// Nothing of the turn remains, and after the parent's repair the retry
// yields 42.
#[test]
fn a_refused_turns_discard_follows_its_childs_compile_and_leaves_nothing() {
    discard_follows_child_compile(false);
}

// As above, with the object cache on, as the e2e cell runs: `p.c` compiled
// on the refused turn is restorable from the cache on the retry.
#[test]
fn a_refused_turns_discard_follows_its_childs_compile_and_leaves_nothing_cached() {
    discard_follows_child_compile(true);
}

fn cached_repl_session(root: &Path) -> CompilerSession {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: false,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        "user",
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s
}

fn discard_follows_child_compile(cached: bool) {
    let root = tempfile::tempdir().unwrap();
    write_files(
        root.path(),
        &[
            (
                "p.cl",
                "(mod c)\n(defn broken [] (primitives/add-i64 true 1))\n",
            ),
            ("p/c.cl", "(defn f [] 42)\n"),
        ],
    );
    let held = HeldCompile::install("p.c", std::time::Duration::from_secs(1));
    let mut s = if cached {
        cached_repl_session(root.path())
    } else {
        repl_session(root.path())
    };
    let refused =
        std::thread::scope(|scope| scope.spawn(|| s.eval("(p.c/f)").is_err()).join().unwrap());
    assert!(refused, "the reference through failing p is refused");
    held.release
        .store(true, std::sync::atomic::Ordering::SeqCst);
    let ordered = !held.timed_out.load(std::sync::atomic::Ordering::SeqCst);
    assert!(
        !ordered,
        "the turn finished while its child's compile was held"
    );
    s.shared.scheduler.wait_no_load_in_flight();
    for module in ["p", "p.c"] {
        let module = ModuleFullPath::from(module);
        s.shared.scheduler.wait_module_typecheck_settled(&module);
        assert!(
            !has_table(&s, module.as_ref()),
            "{module}: no table of the turn remains (ordered: {ordered})"
        );
        assert!(
            !s.shared.scheduler.is_registered(&module),
            "{module}: no scheduler entry of the turn remains (ordered: {ordered})"
        );
    }
    drop(held);
    std::fs::write(root.path().join("p.cl"), "(mod c)\n(defn broken [] 1)\n").unwrap();
    let retry = s.eval("(p.c/f)").unwrap_or_else(|e| panic!("retry: {e}"));
    assert_eq!(retry.map(|r| r.value()), Some(42));
    s.shutdown();
}

// design/int/s125-binary-clean.md §4.2; design/int/s127-module-load-drive.md
// §2.7 — every record of one entry stands at the call's position, so the
// call is saved once: a macro the entry itself checkpointed does not fence
// the entry's later definitions after it.
#[test]
fn an_entrys_records_share_its_position() {
    for call in CALLS {
        let root = tempfile::tempdir().unwrap();
        let mut s = repl_session(root.path());
        s.eval(&generated_user_factory(11)).unwrap();
        s.eval(call).unwrap_or_else(|e| panic!("{call}: {e}"));
        let position = |name: &str| record_of(&s, "user", name).and_then(|record| record.position);
        assert!(position("a").is_some(), "{call}");
        assert_eq!(position("a"), position("f"), "{call}");
        s.shutdown();
    }
}

// spec: design/int/session-persistence.md §1.1; S130 band §3 (L-7) — a turn
// whose structural form was installed before the turn failed still records
// the installation, and the session regenerates its backing file from the
// table, which holds the declaration.
#[test]
fn a_failed_turn_records_the_structural_form_it_installed() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("m.cl"), "(defn h [] 2)\n").unwrap();
    let mut s = repl_session(root.path());
    assert!(s.eval("(import [m [h]]) (nope)").is_err());
    assert!(
        s.turn_record.installed_anything(),
        "the installed declaration is missing from the turn record"
    );
    let saved = std::fs::read_to_string(root.path().join("user.cl")).unwrap_or_default();
    assert!(saved.contains("(import [m [h]])"), "user.cl:\n{saved}");

    // Negative: a refused `mod` is not installed
    // (`design/int/s130-src-defects.md` §33).
    assert!(s.eval("(mod missing)").is_err());
    assert!(!s.turn_record.installed_anything());

    // Negative: a failed turn that installed nothing records nothing.
    assert!(s.eval("(nope)").is_err());
    assert!(!s.turn_record.installed_anything());
    s.shutdown();
}
