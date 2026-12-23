//! Row SH-1's binary discard routes (`design/int/s117-conformance-recovery.md`
//! §2.4.1; `tests/plan/s127-evidence-delta.md` §8.6). Each route checks a
//! cluster holding an `impl`, ends it, and reads the trait home's live table:
//! a discarded shell is gone, and the key takes a fresh implementation.

use super::*;
use crate::session_v4::{CompilerSession, RunMode, SessionSettings};

const TYPES: [&str; 2] = [
    "(deftype A MkA)",
    "(deftrait Size (size [self] primitives/Int) (weight [self] 0))",
];
const IMPL: &str = "(impl Size A (defn size [x] 1))";

fn session(root: &std::path::Path) -> CompilerSession {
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
    for form in TYPES {
        session.eval(form).unwrap();
    }
    session
}

fn user() -> ModuleFullPath {
    ModuleFullPath::from("user")
}

fn program(source: &str) -> Vec<TopLevel> {
    build_program_compat(&cranelisp_frontend::parse(source).unwrap()).unwrap()
}

/// The impl shells live in `user`'s table.
fn live_shells(session: &CompilerSession) -> Vec<Symbol> {
    let table = session.shared.symbol_tables.get(&user()).unwrap();
    table
        .all_symbols()
        .filter(|(_, binding)| matches!(binding.declaration, Decl::ImplShell(_)))
        .map(|(name, _)| name.clone())
        .collect()
}

fn prepared(session: &CompilerSession, source: &str) -> crate::cluster::ProcessedCluster {
    let (prepared, _check) = prepare_cluster_commit(
        &session.shared.symbol_tables,
        &session.shared.module_aliases,
        &session.shared.prelude_fallback,
        &user(),
        &program(source),
        &session.shared,
    )
    .unwrap()
    .unwrap()
    .unwrap();
    let mut processed = crate::cluster::ProcessedCluster::empty();
    processed.set_prepared(prepared);
    processed
}

fn size_of_a(session: &mut CompilerSession) -> i64 {
    let mut result = session.eval("(size MkA)").unwrap().unwrap();
    let value = result.value();
    result.release_program_result();
    value
}

/// The live shell record under `key`, method keys included.
fn shell_record(session: &CompilerSession, key: &Symbol) -> String {
    let table = session.shared.symbol_tables.get(&user()).unwrap();
    format!("{:?}", table.get(key.as_ref()))
}

/// The homes with a parked rollback the session has not yet visited
/// (row SH-2): one per home held when its owner dropped.
fn pending(session: &CompilerSession) -> usize {
    session.shared.parked_shell_homes.lock().unwrap().len()
}

/// The refusals reported on this thread.
fn refusals() -> Vec<String> {
    impl_shells::REFUSALS.with(|refusals| refusals.borrow().clone())
}

/// The session settles: no load is in flight and deferred rollbacks drain.
fn settle(session: &CompilerSession) {
    assert!(
        session
            .settle_loads(&std::collections::BTreeSet::new())
            .is_ok(),
        "the session settles"
    );
}

/// A publication exit releases its guard before its owner drops, so nothing
/// is deferred: the rollback has happened when the route returns.
fn assert_not_deferred(session: &CompilerSession, route: &str) {
    assert_eq!(pending(session), 0, "{route}: no rollback is deferred");
}

/// After the route returns and the session settles: the queue is empty, no
/// shell is left, no refusal was reported, and a fresh implementation of the
/// key publishes and runs.
fn assert_discarded(session: &mut CompilerSession, route: &str) {
    settle(session);
    assert_eq!(pending(session), 0, "{route}: the queue is drained");
    assert!(
        refusals().is_empty(),
        "{route}: no refusal: {:?}",
        refusals()
    );
    assert!(
        live_shells(session).is_empty(),
        "{route}: the discarded shell is rolled back: {:?}",
        live_shells(session)
    );
    session.eval("(impl Size A (defn size [x] 7))").unwrap();
    assert_eq!(size_of_a(session), 7, "{route}: the key takes a fresh impl");
}

// spec: design/arch/interfaces.md row SH-1 — a cluster that typechecks and
// then fails in codegen leaves no shell in the trait home's live table.
#[test]
fn a_codegen_failure_rolls_back_the_clusters_impl_shell() {
    let root = tempfile::tempdir().unwrap();
    let mut session = session(root.path());
    let mut processed = prepared(&session, IMPL);
    assert_eq!(live_shells(&session).len(), 1, "precondition: staged live");

    let error =
        compile_and_publish_prepared_with(&mut processed, &session.shared, false, |_, _, _| {
            Err(CranelispError::ModuleError {
                message: "injected codegen failure".to_string(),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            })
        })
        .expect_err("the injected codegen failure refuses publication");
    assert!(error.to_string().contains("injected codegen failure"));
    drop(processed);
    assert_not_deferred(&session, "codegen failure");
    assert_discarded(&mut session, "codegen failure");
}

// spec: design/arch/interfaces.md row SH-1 — a refused re-implementation
// leaves the prior impl running and the key free. It does not evidence the
// rollback: a re-impl of one key from one module stages a shell identical to
// the prior (a shell lists its trait's methods), so restoring it changes
// nothing a test can read. The restore itself is held in the types crate
// (`staged_impl_shell_rolls_back_absent_and_prior`); that the binary rolls
// back on this exit is structural, one `Drop` on every exit (qa §19.21).
#[test]
fn a_refused_publication_restores_the_prior_impl_shell() {
    let root = tempfile::tempdir().unwrap();
    let mut session = session(root.path());
    session
        .eval("(impl Size A (defn size [x] 1) (defn weight [x] 5))")
        .unwrap();
    let key = live_shells(&session).remove(0);
    let before = shell_record(&session, &key);
    let (mut prepared, _check) = prepare_cluster_commit(
        &session.shared.symbol_tables,
        &session.shared.module_aliases,
        &session.shared.prelude_fallback,
        &user(),
        &program("(impl Size A (defn size [x] 2))"),
        &session.shared,
    )
    .unwrap()
    .unwrap()
    .unwrap();
    assert!(!prepared.decisions.is_empty(), "the re-impl reuses slots");
    let duplicate = prepared.decisions[0].clone();
    prepared.decisions.push(duplicate);
    let mut processed = crate::cluster::ProcessedCluster::empty();
    processed.set_prepared(prepared);

    compile_and_publish_prepared(&mut processed, &session.shared, false)
        .expect_err("a duplicate decision refuses publication");
    drop(processed);
    assert_eq!(
        shell_record(&session, &key),
        before,
        "the live shell record is the one read before staging"
    );
    let mut weight = session.eval("(weight MkA)").unwrap().unwrap();
    assert_eq!(weight.value(), 5, "the prior impl's override dispatches");
    weight.release_program_result();
    assert!(refusals().is_empty(), "no refusal: {:?}", refusals());
    session.eval("(impl Size A (defn size [x] 7))").unwrap();
    assert_eq!(size_of_a(&mut session), 7, "the key takes a fresh impl");
}

// spec: design/arch/interfaces.md row SH-1 — a prepared cluster dropped
// unpublished, as when a later step of its attempt is refused, rolls back.
#[test]
fn an_unpublished_cluster_dropped_rolls_back_its_impl_shell() {
    let root = tempfile::tempdir().unwrap();
    let mut session = session(root.path());
    let processed = prepared(&session, IMPL);
    assert_eq!(live_shells(&session).len(), 1, "precondition: staged live");
    drop(processed);
    assert_discarded(&mut session, "dropped unpublished");
}

// spec: design/arch/interfaces.md row SH-1 — a check that never publishes
// (`check_cluster_to_staging`, under `/type`) always rolls back.
#[test]
fn a_check_to_staging_that_is_dropped_rolls_back_its_impl_shell() {
    let root = tempfile::tempdir().unwrap();
    let mut session = session(root.path());
    let checked = check_cluster_to_staging(
        &session.shared.symbol_tables,
        &session.shared.module_aliases,
        &session.shared.prelude_fallback,
        &user(),
        &program(IMPL),
        Some(&session.shared),
    )
    .unwrap()
    .unwrap()
    .unwrap();
    assert_eq!(live_shells(&session).len(), 1, "precondition: staged live");
    drop(checked);
    assert_discarded(&mut session, "check to staging");
}

// spec: design/arch/interfaces.md row SH-1 — the agent's dry run never
// publishes, so a clean validation rolls back.
#[cfg(feature = "agent")]
#[test]
fn the_dry_run_rolls_back_its_impl_shell() {
    let root = tempfile::tempdir().unwrap();
    let mut session = session(root.path());
    validate_forms_dry_run(
        &session.shared.symbol_tables,
        &session.shared.module_aliases,
        &session.shared.prelude_fallback,
        &user(),
        &program(IMPL),
    )
    .expect("the impl validates");
    assert_discarded(&mut session, "dry run");
}

// spec: design/arch/interfaces.md row SH-1 — the session-less path commits
// on publication; its shell stays and runs. A control: the routes above are
// discards.
#[test]
fn the_session_less_path_commits_its_impl_shell() {
    let root = tempfile::tempdir().unwrap();
    let mut session = session(root.path());
    process_cluster_with_staging(
        &session.shared.symbol_tables,
        &session.shared.module_aliases,
        &session.shared.prelude_fallback,
        &user(),
        &program(IMPL),
        None,
    )
    .unwrap();
    assert_eq!(live_shells(&session).len(), 1, "the shell is published");
    assert!(
        refusals().is_empty(),
        "committed, not dropped: {:?}",
        refusals()
    );
    session.eval("(impl Size A (defn size [x] 7))").unwrap();
    assert_eq!(size_of_a(&mut session), 7, "the key takes a re-impl");
}

// spec: design/int/s117-conformance-recovery.md §2.4.1 — a rollback the
// table refuses, because the key changed meanwhile, is reported.
#[test]
fn a_refused_rollback_is_reported() {
    let root = tempfile::tempdir().unwrap();
    let session = session(root.path());
    let processed = prepared(&session, IMPL);
    let key = live_shells(&session).remove(0);
    session
        .shared
        .symbol_tables
        .get_mut(&user())
        .unwrap()
        .remove_non_callable(&key)
        .unwrap();
    drop(processed);
    let refusals = refusals();
    assert_eq!(refusals.len(), 1, "one refusal reported: {refusals:?}");
    assert!(refusals[0].contains(&key.to_string()), "{refusals:?}");
}

// spec: design/int/s117-conformance-recovery.md §2.4.1 — a generation whose
// codegen target is refused, at publication's first exit, rolls back; the
// key takes a fresh impl after the settle.
#[test]
fn a_refused_target_rolls_back_the_clusters_impl_shell() {
    let root = tempfile::tempdir().unwrap();
    let mut session = session(root.path());
    let mut processed = prepared(&session, IMPL);
    if let Some(prepared) = processed.prepared.as_mut() {
        prepared.staging = crate::code::SessionSymbolTable::new_with_params(user());
    }
    let error = compile_and_publish_prepared(&mut processed, &session.shared, false)
        .expect_err("a batch target the staging does not hold is refused");
    assert!(!error.to_string().is_empty());
    drop(processed);
    assert_not_deferred(&session, "refused target");
    assert_discarded(&mut session, "refused target");
}

// spec: design/int/s117-conformance-recovery.md §2.4.1 (row SH-2) — a held
// home table parks the rollback with its home; nothing waits, and the
// settle's visit of the home applies it. Planted fault: a drain that skips
// the visit set leaves the shell live, and this row turns red.
#[test]
fn a_held_home_table_defers_the_rollback_to_the_settle() {
    let root = tempfile::tempdir().unwrap();
    let mut session = session(root.path());
    let processed = prepared(&session, IMPL);
    let (held_tx, held_rx) = std::sync::mpsc::channel();
    let (release_tx, release_rx) = std::sync::mpsc::channel::<()>();
    std::thread::scope(|scope| {
        let tables = &session.shared.symbol_tables;
        scope.spawn(move || {
            let guard = tables.get_mut(&user()).unwrap();
            held_tx.send(()).unwrap();
            release_rx.recv().unwrap();
            drop(guard);
        });
        held_rx.recv().unwrap();
        drop(processed);
        assert_eq!(pending(&session), 1, "the held table defers the rollback");
        release_tx.send(()).unwrap();
    });
    assert_eq!(
        live_shells(&session).len(),
        1,
        "deferred, not yet rolled back"
    );
    assert_discarded(&mut session, "held home table");
}

/// Hold the trait home's table on another thread while a publication fails
/// at its refused target, so the owner's drop defers the rollback; run
/// `held` with the table still held; then release it. The rollback is still
/// pending and the shell still live: only a drain site removes them.
fn defer_a_rollback(session: &mut CompilerSession, held: impl FnOnce(&mut CompilerSession)) {
    let mut processed = prepared(session, IMPL);
    if let Some(prepared) = processed.prepared.as_mut() {
        prepared.staging = crate::code::SessionSymbolTable::new_with_params(user());
    }
    let (held_tx, held_rx) = std::sync::mpsc::channel();
    let (release_tx, release_rx) = std::sync::mpsc::channel::<()>();
    let shared = std::sync::Arc::clone(&session.shared);
    let holder = std::thread::spawn(move || {
        let guard = shared.symbol_tables.get_mut(&user()).unwrap();
        held_tx.send(()).unwrap();
        release_rx.recv().unwrap();
        drop(guard);
    });
    held_rx.recv().unwrap();
    compile_and_publish_prepared(&mut processed, &session.shared, false)
        .expect_err("the refused target refuses publication");
    drop(processed);
    assert_eq!(pending(session), 1, "the held table defers the rollback");
    held(session);
    release_tx.send(()).unwrap();
    holder.join().unwrap();
    assert_eq!(pending(session), 1, "still pending after the release");
    assert_eq!(live_shells(session).len(), 1, "the shell is still live");
}

/// No rollback pending, no shell, no refusal.
fn assert_drained(session: &CompilerSession, site: &str) {
    assert_eq!(pending(session), 0, "{site}: nothing pending");
    assert!(live_shells(session).is_empty(), "{site}: no shell");
    assert!(
        refusals().is_empty(),
        "{site}: no refusal: {:?}",
        refusals()
    );
}

// spec: design/int/s117-conformance-recovery.md §2.4.1 drain site 3 — a code
// turn with no dependency gap drains a deferred rollback before it returns.
#[test]
fn a_code_turn_drains_a_deferred_rollback() {
    let root = tempfile::tempdir().unwrap();
    let mut session = session(root.path());
    defer_a_rollback(&mut session, |_| {});
    let mut sum = session.eval("(primitives/add-i64 1 2)").unwrap().unwrap();
    assert_eq!(sum.value(), 3);
    sum.release_program_result();
    assert_drained(&session, "code turn");
    session.eval(IMPL).unwrap();
    assert_eq!(
        size_of_a(&mut session),
        1,
        "the impl is accepted and dispatches"
    );
}

// spec: design/int/s117-conformance-recovery.md §2.4.1 drain site 3, negative
// leg — a turn that ends while the home table is still held leaves the
// rollback pending, and that is not a refusal.
#[test]
fn a_turn_ending_under_a_held_table_leaves_the_rollback_pending() {
    let root = tempfile::tempdir().unwrap();
    let mut session = session(root.path());
    defer_a_rollback(&mut session, |session| {
        // A turn refused at its parse reads no table, then reaches its end.
        assert!(session.eval("(").is_err(), "the turn ends refused");
        assert_eq!(pending(session), 1, "the held table keeps it pending");
        assert!(refusals().is_empty(), "not a refusal: {:?}", refusals());
    });
}

// spec: design/int/s117-conformance-recovery.md §2.4.1 drain site 4 — a
// compile worker's cluster pass drains a deferred rollback; no code turn.
#[test]
fn a_worker_cluster_pass_drains_a_deferred_rollback() {
    let root = tempfile::tempdir().unwrap();
    let mut session = session(root.path());
    defer_a_rollback(&mut session, |_| {});
    session
        .register_module_with_source("other", "(defn o [] 1)", &root.path().join("other.cl"))
        .unwrap();
    assert_drained(&session, "cluster pass");
}

// spec: design/int/s117-conformance-recovery.md §2.4.1 drain site 5 — the
// batch wait before `main` runs drains a deferred rollback.
#[test]
fn the_batch_wait_before_main_drains_a_deferred_rollback() {
    let root = tempfile::tempdir().unwrap();
    let mut session = session(root.path());
    defer_a_rollback(&mut session, |_| {});
    session.wait_inmem_complete().unwrap();
    assert_drained(&session, "batch wait");
}

/// Prepare `source` into `user` and make its publication fail at the refused
/// target, so its owner drops with no guard of its own held.
fn fail_publication(session: &CompilerSession, mut processed: crate::cluster::ProcessedCluster) {
    if let Some(prepared) = processed.prepared.as_mut() {
        prepared.staging = crate::code::SessionSymbolTable::new_with_params(user());
    }
    compile_and_publish_prepared(&mut processed, &session.shared, false)
        .expect_err("the refused target refuses publication");
}

/// Hold `module`'s table on another thread until the returned sender sends.
fn hold_table(
    session: &CompilerSession,
    module: &str,
) -> (std::sync::mpsc::Sender<()>, std::thread::JoinHandle<()>) {
    let (held_tx, held_rx) = std::sync::mpsc::channel();
    let (release_tx, release_rx) = std::sync::mpsc::channel::<()>();
    let shared = std::sync::Arc::clone(&session.shared);
    let module = ModuleFullPath::from(module);
    let holder = std::thread::spawn(move || {
        let guard = shared.symbol_tables.get_mut(&module).unwrap();
        held_tx.send(()).unwrap();
        release_rx.recv().unwrap();
        drop(guard);
    });
    held_rx.recv().unwrap();
    (release_tx, holder)
}

/// A module name whose table lands in another shard of the session's table
/// map than `module`'s. Two guards on one shard are one lock, so holding both
/// tables from two threads would deadlock the second holder (the hang
/// qa §19.58 saw, about one run in fifty on a 64-shard map).
fn name_apart_from(session: &CompilerSession, module: &str) -> String {
    let (release, holder) = hold_table(session, module);
    let tables = &session.shared.symbol_tables;
    let apart = (0..)
        .map(|n| format!("wt{n}"))
        .find(|name| {
            !matches!(
                tables.try_get_mut(&ModuleFullPath::from(name.as_str())),
                dashmap::try_result::TryResult::Locked
            )
        })
        .unwrap();
    release.send(()).unwrap();
    holder.join().unwrap();
    apart
}

fn shells_in(session: &CompilerSession, module: &str) -> usize {
    let table = session
        .shared
        .symbol_tables
        .get(&ModuleFullPath::from(module))
        .unwrap();
    table
        .all_symbols()
        .filter(|(_, binding)| matches!(binding.declaration, Decl::ImplShell(_)))
        .count()
}

// spec: design/int/s117-conformance-recovery.md §2.4.1 — two pending
// rollbacks for two homes, one held: a drain site rolls back the free one
// past the held one, which stays pending and unreported until a later site
// after its release (qa §19.21).
#[test]
fn a_held_home_holds_back_only_its_own_rollbacks() {
    let root = tempfile::tempdir().unwrap();
    let mut session = session(root.path());
    let home = name_apart_from(&session, "user");
    session
        .register_module_with_source(
            &home,
            "(deftrait Wt (wt [self] primitives/Int))",
            &root.path().join(format!("{home}.cl")),
        )
        .unwrap();
    session.eval(&format!("(import [{home} [Wt]])")).unwrap();
    let held_first = prepared(&session, IMPL);
    let free_later = prepared(&session, "(impl Wt A (defn wt [x] 3))");
    assert_eq!(
        (shells_in(&session, "user"), shells_in(&session, &home)),
        (1, 1)
    );

    let (release_user, user_holder) = hold_table(&session, "user");
    let (release_wt, wt_holder) = hold_table(&session, &home);
    fail_publication(&session, held_first);
    fail_publication(&session, free_later);
    assert_eq!(pending(&session), 2, "both homes held: both deferred");
    release_wt.send(()).unwrap();
    wt_holder.join().unwrap();

    session.wait_inmem_complete().unwrap();
    assert_eq!(
        shells_in(&session, &home),
        0,
        "the free home drains past the held one"
    );
    assert_eq!(
        pending(&session),
        1,
        "the held home's rollback stays pending"
    );
    assert!(
        refusals().is_empty(),
        "and is not a refusal: {:?}",
        refusals()
    );

    release_user.send(()).unwrap();
    user_holder.join().unwrap();
    session.wait_inmem_complete().unwrap();
    assert_drained(&session, "after the release");
}
