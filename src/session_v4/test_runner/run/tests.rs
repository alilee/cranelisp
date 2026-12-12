use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};

use cranelisp_types::{FQTypeName, Symbol, TAG_NONE, TypeName};

use super::*;
use crate::result_owner::test_support::{
    RecordingResolver, record, tables_with_adt, take_events, test_code,
};
use crate::session_v4::test_runner::child::{Record, RecordSink};

/// The last `(Some "boom")` box a failing test body returned.
static FAIL_VALUE: AtomicI64 = AtomicI64::new(0);

extern "C" fn passes() -> i64 {
    record("call pass");
    0
}

extern "C" fn fails() -> i64 {
    record("call fail");
    let reason = cranelisp_intrinsics::heap_string::alloc_string(b"boom") as i64;
    let some = cranelisp_intrinsics::alloc::alloc_with_rc(HeapAdt::payload_size(1));
    // SAFETY: a fresh one-field ADT payload: the `Some` tag, then its field.
    unsafe {
        *(some.add(HeapAdt::TAG_OFFSET as usize) as *mut i64) = 1;
        *(some.add(HeapAdt::field_offset(0) as usize) as *mut i64) = reason;
    }
    FAIL_VALUE.store(some as i64, Ordering::SeqCst);
    some as i64
}

fn user() -> ModuleFullPath {
    ModuleFullPath::from("user")
}

fn option_string() -> Type {
    Type::ADT(
        FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("Option")),
        vec![Type::String],
    )
}

fn prepared(name: &str, body: extern "C" fn() -> i64) -> PreparedTest {
    let tables = tables_with_adt(
        &ModuleFullPath::from("primitives"),
        "Option",
        &[("None", 0), ("Some", 1)],
    );
    let release = ReleasePlan::new(
        option_string(),
        None,
        &user(),
        &tables,
        &RecordingResolver::new(),
    )
    .expect("an (Option String) result has a release target");
    PreparedTest {
        id: id(name),
        call: Some(PreparedCall {
            code: body as *const u8,
            code_owner: test_code(),
            release,
        }),
    }
}

fn id(name: &str) -> FQSymbol {
    FQSymbol {
        module: user(),
        symbol: Symbol::from(name),
    }
}

/// Execute `prepared` into a fresh record file and read back its records.
fn records_of(prepared: Vec<PreparedTest>) -> Vec<Record> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("records");
    let mut sink = RecordSink::create(&path).unwrap();
    execute(
        prepared,
        &mut sink,
        &crate::readiness::ExecutionReady::of_idle_scheduler(),
    )
    .expect("records are writable");
    super::super::child::read_records(&path).expect("the records decode")
}

/// The `(test, outcome)` pairs `prepared` records, in order.
fn outcomes(prepared: Vec<PreparedTest>) -> Vec<(String, TestOutcome)> {
    let mut open = None;
    let mut out = Vec::new();
    for record in records_of(prepared) {
        match record {
            Record::Start(id) => open = Some(id.to_string()),
            Record::Outcome(outcome) => out.push((open.take().expect("started"), outcome)),
            other => panic!("execution records only starts and outcomes, got {other:?}"),
        }
    }
    out
}

// spec: design/int/test-runner.md §6.5 — the child records `start` before each
// call and the outcome after releasing its result, in order; a failure does
// not stop the run (§10 run row 1, with the panic leg in the supervisor rows).
#[test]
fn each_test_is_started_then_resolved_in_order() {
    take_events();
    let records = records_of(vec![
        prepared("test-a", passes),
        prepared("test-b", fails),
        prepared("test-c", passes),
    ]);
    let fail = FAIL_VALUE.load(Ordering::SeqCst);
    assert_eq!(
        records,
        [
            Record::Start(id("test-a")),
            Record::Outcome(TestOutcome::Pass),
            Record::Start(id("test-b")),
            Record::Outcome(TestOutcome::Fail {
                reason: "boom".to_string()
            }),
            Record::Start(id("test-c")),
            Record::Outcome(TestOutcome::Pass),
        ]
    );
    assert_eq!(
        take_events(),
        [
            "call pass".to_string(),
            "glue(0)".to_string(),
            "call fail".to_string(),
            format!("glue({fail})"),
            "call pass".to_string(),
            "glue(0)".to_string(),
        ]
    );
}

// spec: repl/spec/16-test-discovery.md §16.2 Running Tests — a failing test's
// `(Some reason)` is observed and then released exactly once (§10 run row 2).
#[test]
fn failing_value_is_observed_then_released_once() {
    take_events();
    let got = outcomes(vec![prepared("test-b", fails)]);
    assert_eq!(
        got[0].1,
        TestOutcome::Fail {
            reason: "boom".to_string()
        }
    );
    let fail = FAIL_VALUE.load(Ordering::SeqCst);
    assert_eq!(
        take_events(),
        ["call fail".to_string(), format!("glue({fail})")]
    );
}

// spec: repl/spec/16-test-discovery.md §16.2 Running Tests — a passing test's
// `None` is a `Mixed` result and is released exactly once too (§10 run row 3).
#[test]
fn passing_none_is_released_once() {
    take_events();
    assert_eq!(
        outcomes(vec![prepared("test-a", passes)])[0].1,
        TestOutcome::Pass
    );
    assert_eq!(take_events(), ["call pass", "glue(0)"]);
}

/// A `None` held as a block with no fields, as a `Blocks`-held `Option`
/// would build it.
extern "C" fn passes_as_block() -> i64 {
    let none = cranelisp_intrinsics::alloc::alloc_with_rc(HeapAdt::payload_size(0));
    // SAFETY: a fresh field-less ADT payload: the `None` tag only.
    unsafe { *(none.add(HeapAdt::TAG_OFFSET as usize) as *mut i64) = TAG_NONE };
    none as i64
}

// spec: repl/spec/16-test-discovery.md §16.2 Running Tests — `None` passes
// whether its word is the tag or a block storing the tag, and `Some` fails
// with its reason (`design/int/sum-type-words.md` §2).
#[test]
fn observe_reads_the_option_by_its_case() {
    take_events();
    let got = outcomes(vec![
        prepared("test-tag", passes),
        prepared("test-block", passes_as_block),
        prepared("test-some", fails),
    ]);
    assert_eq!(
        got.into_iter().map(|(_, o)| o).collect::<Vec<_>>(),
        [
            TestOutcome::Pass,
            TestOutcome::Pass,
            TestOutcome::Fail {
                reason: "boom".to_string()
            }
        ]
    );
}

// ---------------------------------------------------------------------------
// A test's spark tail ends before `run_one` returns (`design/int/test-runner.md`
// §6.2 step 1, §10 run rows 9 and 10). The stand-in test is a Rust function in
// the shape of the driver's own subject (`design/intrinsics/process-lifecycle.md`
// §3.6).
// ---------------------------------------------------------------------------

/// The stand-ins' shared flags; the two rows take `SPARK_TAIL_ROW` in turn.
static SPARK_TAIL_ROW: std::sync::Mutex<()> = std::sync::Mutex::new(());
static TAIL_CLAIMED: AtomicBool = AtomicBool::new(false);
static TAIL_RELEASED: AtomicBool = AtomicBool::new(false);
static CALLER_RELEASED: AtomicBool = AtomicBool::new(false);
const TAIL_BOUND: std::time::Duration = std::time::Duration::from_secs(5);

fn spin_until(done: impl Fn() -> bool) -> bool {
    let deadline = std::time::Instant::now() + TAIL_BOUND;
    while !done() {
        if std::time::Instant::now() >= deadline {
            return false;
        }
        std::hint::spin_loop();
    }
    true
}

/// A cell over a thunk whose code marks the claim and whose drop glue holds
/// the spark task's tail open for about 200 ms before marking the release.
/// The glue first waits for the caller's release, so the worker's reference
/// to the cell is the last one.
fn make_slow_release_cell() -> cranelisp_intrinsics::handle::Owned {
    use cranelisp_intrinsics::alloc::HeapClosure;
    extern "C" fn code(_env: i64) -> i64 {
        TAIL_CLAIMED.store(true, Ordering::SeqCst);
        5
    }
    extern "C" fn slow_drop_glue(_env: i64) -> i64 {
        assert!(
            spin_until(|| CALLER_RELEASED.load(Ordering::SeqCst)),
            "the caller releases its reference"
        );
        std::thread::sleep(std::time::Duration::from_millis(200));
        TAIL_RELEASED.store(true, Ordering::SeqCst);
        0
    }
    let thunk = cranelisp_intrinsics::alloc::alloc_with_rc(HeapClosure::payload_size(0));
    // SAFETY: a fresh closure block with no captures: its code and drop-glue
    // words lie inside the payload.
    unsafe {
        *(thunk.add(HeapClosure::CODE_PTR_OFFSET as usize) as *mut i64) = code as *const () as i64;
        *(thunk.add(HeapClosure::DROP_GLUE_PTR_OFFSET as usize) as *mut i64) =
            slow_drop_glue as *const () as i64;
    }
    // SAFETY: the fresh thunk's one reference transfers to the cell.
    cranelisp_intrinsics::ivar::ivar_create(unsafe {
        cranelisp_intrinsics::handle::Owned::from_abi(thunk as i64)
    })
}

/// The stand-in's common part: spark the cell, let a worker claim it, force
/// it and release the test's own reference. The worker owns the tail.
fn spark_claim_force_release() {
    use cranelisp_intrinsics::ivar::{ivar_force, ivar_spark, spark_budget_try_reserve};
    let cell = make_slow_release_cell();
    assert!(spark_budget_try_reserve(1), "one permit for the spark");
    ivar_spark(cell.as_borrowed());
    assert!(
        spin_until(|| TAIL_CLAIMED.load(Ordering::SeqCst)),
        "a worker claims the cell"
    );
    assert_eq!(ivar_force(cell.as_borrowed()), 5);
    let raw = cell.into_raw();
    // SAFETY: `raw` is the live cell, whose header holds an aligned atomic RC;
    // the spark task holds the other reference.
    let previous = unsafe {
        (*((raw + cranelisp_types::HeapHeader::RC_OFFSET as i64) as *const AtomicI64))
            .fetch_sub(1, Ordering::SeqCst)
    };
    assert!(previous > 1, "the spark task still holds the cell");
    CALLER_RELEASED.store(true, Ordering::SeqCst);
}

extern "C" fn sparks_and_leaves_a_tail() -> i64 {
    spark_claim_force_release();
    0
}

extern "C" fn sparks_and_awaits_its_tail() -> i64 {
    spark_claim_force_release();
    assert!(
        spin_until(|| TAIL_RELEASED.load(Ordering::SeqCst)),
        "the tail ends"
    );
    0
}

/// The bound on one stand-in run, driver included.
const RUN_BOUND: std::time::Duration = std::time::Duration::from_secs(10);

/// Run one stand-in test through `execute` and report whether its tail had
/// ended when the run returned. The run has its own host thread, so a driver
/// that never returns fails the row at `RUN_BOUND` instead of hanging it; the
/// stand-in's flags are then set so its tail can end.
fn tail_released_after_running(body: extern "C" fn() -> i64) -> bool {
    let _row = SPARK_TAIL_ROW.lock().unwrap_or_else(|e| e.into_inner());
    for flag in [&TAIL_CLAIMED, &TAIL_RELEASED, &CALLER_RELEASED] {
        flag.store(false, Ordering::SeqCst);
    }
    take_events();
    let (tx, ran) = std::sync::mpsc::channel();
    let run = std::thread::spawn(move || {
        let got = outcomes(vec![prepared("test-spark", body)]);
        let _ = tx.send((got, TAIL_RELEASED.load(Ordering::SeqCst)));
    });
    let (got, released) = match ran.recv_timeout(RUN_BOUND) {
        Ok(ran) => {
            run.join().expect("the run's thread ends");
            ran
        }
        Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => match run.join() {
            Err(panic) => std::panic::resume_unwind(panic),
            Ok(()) => unreachable!("invariant: the run's thread sends before it ends"),
        },
        Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
            CALLER_RELEASED.store(true, Ordering::SeqCst);
            panic!("the run did not return within {RUN_BOUND:?}");
        }
    };
    assert_eq!(got, [(id("test-spark").to_string(), TestOutcome::Pass)]);
    // Let a tail the run did not wait for end before the next row starts.
    spin_until(|| TAIL_RELEASED.load(Ordering::SeqCst));
    released
}

// spec: design/int/test-runner.md §6.2 Execute — a test is called through the
// program driver, so a spark task the test leaves has ended, with its
// releases, before `run_one` returns (§10 run row 9).
#[test]
fn a_test_spark_tail_ends_before_the_run_returns() {
    assert!(
        tail_released_after_running(sparks_and_leaves_a_tail),
        "the spark task's release ran before the run returned"
    );
}

// spec: design/int/test-runner.md §6.2 Execute — control for row 9: a test
// that waits for its own tail reads the tail ended, so row 9 fails only on the
// order of events (§10 run row 10).
#[test]
fn a_test_that_awaits_its_spark_tail_reads_it_ended() {
    assert!(
        tail_released_after_running(sparks_and_awaits_its_tail),
        "the tail had ended when the test returned"
    );
}

// spec: repl/spec/16-test-discovery.md §16.2 Running Tests — an eligible test
// with no callable code is reported failed, never passed (§10 run row 5).
#[test]
fn test_without_code_is_reported_failed() {
    let got = outcomes(vec![PreparedTest {
        id: id("test-x"),
        call: None,
    }]);
    assert_eq!(
        got[0].1,
        TestOutcome::Fail {
            reason: UNAVAILABLE_REASON.to_string()
        }
    );
    let report = TestRunReport::new(
        vec![(id("test-x"), got[0].1.clone())],
        Vec::new(),
        Duration::ZERO,
    );
    assert_eq!(report.exit_code(), 1);
}

// spec: repl/spec/00-cli-invocation.md §0.2.2 Test Mode (`--test`) — exit 0 when
// nothing failed, including an empty run whose text is exactly
// `No tests found`; otherwise 1 (§10 run row 7).
#[test]
fn report_text_and_exit_code_come_from_the_same_outcomes() {
    let pass = |name: &str| (id(name), TestOutcome::Pass);
    let all_pass = TestRunReport::new(
        vec![pass("test-a"), pass("test-b")],
        Vec::new(),
        Duration::ZERO,
    );
    assert_eq!(all_pass.exit_code(), 0);
    let dots = ".".repeat(REPORT_NAME_WIDTH - "user/test-a".len());
    assert_eq!(
        all_pass.text(),
        format!("  user/test-a {dots} ok\n  user/test-b {dots} ok\n\n2 passed in 0.00ms")
    );

    let failed = TestRunReport::new(
        vec![
            pass("test-a"),
            (
                id("test-b"),
                TestOutcome::Fail {
                    reason: "boom".to_string(),
                },
            ),
        ],
        Vec::new(),
        Duration::ZERO,
    );
    assert_eq!(failed.exit_code(), 1);
    assert!(
        failed.text().ends_with("1 passed, 1 failed in 0.00ms"),
        "{}",
        failed.text()
    );

    let warning = Warning {
        kind: cranelisp_types::WarningKind::Other,
        message: "mistyped".to_string(),
        span: cranelisp_types::Span::SYNTHETIC,
    };
    let empty = TestRunReport::new(Vec::new(), vec![warning], Duration::ZERO);
    assert_eq!(empty.text(), "No tests found");
    assert_eq!(empty.exit_code(), 0);
    assert_eq!(empty.warnings().len(), 1, "warnings survive an empty run");
}
