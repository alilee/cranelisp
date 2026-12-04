use super::*;
use crate::alloc::alloc_with_rc;
use crate::handle::test_owned;
use std::sync::atomic::AtomicBool;
use std::time::{Duration, Instant};

// The typed entries as these tests drive them, on the raw cell word. A cell
// stays alive for each call because the test holds its reference.
fn ivar_create(thunk: i64) -> i64 {
    super::ivar_create(test_owned(thunk)).into_raw()
}

fn ivar_spark(ivar: i64) -> i64 {
    // SAFETY: the test holds a reference to the cell.
    super::ivar_spark(unsafe { Borrowed::from_abi(&ivar) })
}

fn ivar_force(ivar: i64) -> i64 {
    // SAFETY: the test holds a reference to the cell.
    super::ivar_force(unsafe { Borrowed::from_abi(&ivar) })
}

fn spark_budget_try_reserve(n: i64) -> i64 {
    super::spark_budget_try_reserve(n as usize) as i64
}

/// Build a minimal closure that returns a constant value.
/// Layout: [header(16) | code_ptr(8) | drop_glue_ptr(8) | capture(8)]
fn make_const_thunk(value: i64) -> i64 {
    extern "C" fn const_fn(env_ptr: i64) -> i64 {
        // Load captured value from offset 32 (CAPTURES_START)
        unsafe { *((env_ptr as isize + 32) as *const i64) }
    }

    let base = alloc_with_rc(24); // code_ptr + drop_glue + 1 capture = 24
    unsafe {
        // code_ptr at offset 16
        *((base as isize + 16) as *mut i64) = const_fn as *const () as i64;
        // drop_glue_ptr at offset 24 (0 = no heap captures)
        *((base as isize + 24) as *mut i64) = 0;
        // capture: the constant value at offset 32
        *((base as isize + 32) as *mut i64) = value;
    }
    base as i64
}

// spec: 12-runtime §12.4.3 — IVar create sets initial state to PENDING
#[test]
fn test_ivar_create() {
    let thunk = make_const_thunk(42);
    let ivar = ivar_create(thunk);

    unsafe {
        let state = *((ivar as isize + STATE_OFFSET) as *const i64);
        assert_eq!(state, PENDING);
        let stored_thunk = *((ivar as isize + THUNK_OFFSET) as *const i64);
        assert_eq!(stored_thunk, thunk);

        // Alloc size should be 40 (16 header + 24 payload).
        let alloc_size = *(ivar as *const i64);
        assert_eq!(alloc_size, 40);
        // RC should be 1
        let rc = *((ivar as isize + RC_OFFSET) as *const i64);
        assert_eq!(rc, 1);
    }

    // Clean up
    unsafe { dealloc(ivar as *mut u8) };
    unsafe { dealloc(thunk as *mut u8) };
}

// spec: 12-runtime §12.4.3 — IVar force evaluates thunk and returns result
#[test]
fn test_ivar_force_evaluates_thunk() {
    let thunk = make_const_thunk(99);
    let ivar = ivar_create(thunk);

    let result = ivar_force(ivar);
    assert_eq!(result, 99);

    // State should be RESOLVED
    unsafe {
        let state = *((ivar as isize + STATE_OFFSET) as *const i64);
        assert_eq!(state, RESOLVED);
    }

    // Force again — should return cached value
    let result2 = ivar_force(ivar);
    assert_eq!(result2, 99);

    // Clean up — thunk was already freed by ivar_force (B2 fix).
    unsafe { dealloc(ivar as *mut u8) };
}

// spec: 12-runtime §12.4.3 — IVar spark submits to thread pool and force works
#[test]
fn test_ivar_spark_and_force() {
    let thunk = make_const_thunk(77);
    let ivar = ivar_create(thunk);

    ivar_spark(ivar);

    // Force from main thread — either evaluates or waits for spark task
    let result = ivar_force(ivar);
    assert_eq!(result, 77);

    // Dec our reference (spark task also decs)
    let old_rc = unsafe {
        let rc_ptr = (ivar as isize + RC_OFFSET) as *const AtomicI64;
        (*rc_ptr).fetch_sub(1, Ordering::SeqCst)
    };
    if old_rc == 1 {
        std::sync::atomic::fence(Ordering::Acquire);
        unsafe { dealloc(ivar as *mut u8) };
    }
    // Note: if old_rc > 1, the spark task will free it
    // Thunk was already freed by ivar_force (B2 fix).
}

// spec: 12-runtime §12.4.3 — Multiple IVars can be sparked and forced concurrently
#[test]
fn test_multiple_ivars() {
    let values = vec![10, 20, 30, 40, 50];
    let mut ivars = Vec::new();
    let mut thunks = Vec::new();

    for &v in &values {
        let thunk = make_const_thunk(v);
        let ivar = ivar_create(thunk);
        ivar_spark(ivar);
        ivars.push(ivar);
        thunks.push(thunk);
    }

    // Force all — results should match
    for (i, &ivar) in ivars.iter().enumerate() {
        let result = ivar_force(ivar);
        assert_eq!(result, values[i]);
    }

    // Cleanup
    for &ivar in &ivars {
        let old_rc = unsafe {
            let rc_ptr = (ivar as isize + RC_OFFSET) as *const AtomicI64;
            (*rc_ptr).fetch_sub(1, Ordering::SeqCst)
        };
        if old_rc == 1 {
            std::sync::atomic::fence(Ordering::Acquire);
            unsafe { dealloc(ivar as *mut u8) };
        }
    }
    // Thunks were already freed by ivar_force (B2 fix).
}

use crate::test_child::{self, selected};

fn child(name: &str) -> String {
    test_child::child_path(module_path!(), name)
}

/// Build a zero-arg thunk that enters the terminator.
fn make_faulting_thunk() -> i64 {
    extern "C" fn boom_fn(_env_ptr: i64) -> i64 {
        crate::panic::terminate(crate::panic::Fault::RuntimeDefect("ivar boom"))
    }
    let base = alloc_with_rc(16); // code_ptr + drop_glue, no captures
    unsafe {
        *((base as isize + 16) as *mut i64) = boom_fn as *const () as i64;
        *((base as isize + 24) as *mut i64) = 0; // no drop glue
    }
    base as i64
}

#[test]
fn child_forces_a_faulting_thunk() {
    if !selected("child_forces_a_faulting_thunk") {
        return;
    }
    let _ = ivar_force(ivar_create(make_faulting_thunk()));
    eprintln!("RESUMED-AFTER-FAULT");
}

// spec: design/intrinsics/process-lifecycle.md §1.2 — a fault in a thunk ends
// the process from the thread that runs the thunk; the forcing caller never
// receives a value.
#[test]
fn ivar_force_of_a_faulting_thunk_ends_the_process() {
    let end = test_child::run(&child("child_forces_a_faulting_thunk"), &[]);
    end.assert_ended_by_defect("ivar boom");
    assert!(!end.stderr.contains("RESUMED"), "{}", end.stderr);
}

// spec: 12-runtime §12.4.3 — ivar_dealloc frees the cell.
#[test]
#[cfg(debug_assertions)]
fn test_ivar_dealloc_clean_frees_cell() {
    let thunk = make_const_thunk(7);
    let ivar = ivar_create(thunk);
    let _ = ivar_force(ivar); // thunk freed here

    ivar_dealloc(ivar);
    assert!(
        !crate::alloc::is_live(ivar as usize),
        "ivar_dealloc must free the cell"
    );
}

// spec: 12-runtime §12.4.3 — a resolved cell carries the thunk's value.
#[test]
fn test_ivar_force_clean_thunk_resolves_to_its_value() {
    let thunk = make_const_thunk(123);
    let ivar = ivar_create(thunk);

    let result = ivar_force(ivar);
    assert_eq!(result, 123);
    unsafe { dealloc(ivar as *mut u8) };
}

// ---------------------------------------------------------------------------
// Spark budget — the create-gate reservation primitive (lenient-eval.md §3.6,
// S92). The budget is a `cranelisp-intrinsics`-internal mechanism: a
// module-static `IN_FLIGHT_SPARKS` (AtomicIsize), a `SPARK_BUDGET` cap, the
// `spark_budget_try_reserve` reservation primitive (called by the backend
// create-gate BEFORE any IVar allocation), and the `SparkTask` RAII release
// (one permit per completing spark) — all reachable here via `use super::*`.
//
// As of S92 the spawn-vs-direct decision is taken by the backend gate, NOT in
// `ivar_spark` (which always spawns). The gate reserves `n` permits up front;
// each of the `n` spawned sparks releases one on completion. These tests exercise
// the primitive + release accounting directly (no session, no codegen). They
// mutate a process global, so they rely on nextest's process-per-test isolation
// (the project's mandated runner); each restores the counter to its observed
// baseline as cargo-test-fallback hygiene.
// ---------------------------------------------------------------------------

/// Spin until `pred()` holds or `timeout` elapses; returns whether it held.
fn spin_until(mut pred: impl FnMut() -> bool, timeout: Duration) -> bool {
    let start = Instant::now();
    while start.elapsed() < timeout {
        if pred() {
            return true;
        }
        std::hint::spin_loop();
    }
    pred()
}

// spec: 12-runtime §12.4.3 — `try_reserve` grants a batch that fits under the
// cap, denies one that does not, and is atomic (all-or-nothing) for n>1: a batch
// that overflows the cap by even 1 commits NOTHING (no partial reservation). The
// arithmetic is driven off the live `SPARK_BUDGET` cap so it is independent of
// the LazyLock's actual value (default 4×threads ≥ 4 in a fresh process).
#[test]
fn spark_budget_try_reserve_grants_denies_and_is_atomic() {
    let cap = *SPARK_BUDGET as isize;
    assert!(
        cap >= 2,
        "test precondition: default cap (4×threads) is ≥ 2 in a fresh process"
    );
    let base = IN_FLIGHT_SPARKS.load(Ordering::SeqCst);

    // Grant under cap: reserve(1) commits exactly 1 permit.
    IN_FLIGHT_SPARKS.store(0, Ordering::SeqCst);
    assert_eq!(spark_budget_try_reserve(1), 1, "1 permit fits under cap");
    assert_eq!(
        IN_FLIGHT_SPARKS.load(Ordering::SeqCst),
        1,
        "a grant commits exactly n permits"
    );

    // Deny at cap: a full counter rejects reserve(1) and leaves it unchanged.
    IN_FLIGHT_SPARKS.store(cap, Ordering::SeqCst);
    assert_eq!(spark_budget_try_reserve(1), 0, "no room at the cap");
    assert_eq!(
        IN_FLIGHT_SPARKS.load(Ordering::SeqCst),
        cap,
        "a rejected reservation must not mutate the counter"
    );

    // Atomic batch (n>1): leave exactly 1 slot, request 2 ⇒ reject wholesale,
    // counter unchanged (no partial commit of the 1 that would have fit).
    IN_FLIGHT_SPARKS.store(cap - 1, Ordering::SeqCst);
    assert_eq!(
        spark_budget_try_reserve(2),
        0,
        "a batch overflowing the cap by 1 is rejected all-or-nothing"
    );
    assert_eq!(
        IN_FLIGHT_SPARKS.load(Ordering::SeqCst),
        cap - 1,
        "a rejected n>1 batch commits nothing (no partial reservation)"
    );

    // Exact fit: request exactly the remaining 1 ⇒ grant, counter reaches cap.
    assert_eq!(spark_budget_try_reserve(1), 1, "an exact-fit batch grants");
    assert_eq!(
        IN_FLIGHT_SPARKS.load(Ordering::SeqCst),
        cap,
        "an exact-fit grant commits the whole batch"
    );

    IN_FLIGHT_SPARKS.store(base, Ordering::SeqCst);
}

// spec: 12-runtime §12.4.3 — MANDATORY: the `SparkTask` release runs on a
// Rust unwind, so a spawned closure that panics releases its permit and leaves
// `IN_FLIGHT_SPARKS` back at its baseline. A leaked permit would drift the cap
// toward permanent-direct (silent serial degradation no other test catches). A
// real sparked thunk cannot be made to Rust-unwind safely (the thunk is
// `extern "C"` — unwinding out of it aborts the process), so this pins the actual
// mechanism — the guard + counter — under a simulated closure unwind via
// `catch_unwind`, which is exactly the path the spawn closure takes on an
// internal panic.
#[test]
fn spark_budget_panicking_spawned_thunk_counter_returns_to_baseline() {
    let base = IN_FLIGHT_SPARKS.load(Ordering::SeqCst);
    // Simulate the gate reservation (+1) the spawned task holds via its guard.
    IN_FLIGHT_SPARKS.fetch_add(1, Ordering::SeqCst);
    let outcome = std::panic::catch_unwind(|| {
        let _task = SparkTask::begin();
        panic!("simulated unwind inside the spawned rayon closure");
    });
    assert!(outcome.is_err(), "the simulated closure must have unwound");
    assert_eq!(
        IN_FLIGHT_SPARKS.load(Ordering::SeqCst),
        base,
        "SparkTask::drop must release the permit on the unwind path"
    );
    assert_eq!(
        LIVE_SPARK_TASKS.load(Ordering::SeqCst),
        0,
        "an unwound task is no longer live"
    );
}

// spec: 12-runtime §12.4.3 — release-on-completion: the gate reserves a permit;
// `ivar_spark` (always-spawn) holds it while the task is in flight and does NOT
// itself touch the counter; the spawned worker's `SparkTask` drop releases
// exactly that permit on completion ⇒ reserve(1) + 1 spawn + 1 completion nets
// zero against the counter.
#[test]
fn spark_budget_reserve_then_spawn_releases_net_zero() {
    // A gated thunk: the rayon worker spins inside the thunk until we release it,
    // so we can observe the counter while the task is genuinely in flight.
    static GATE: AtomicBool = AtomicBool::new(false);
    GATE.store(false, Ordering::SeqCst);
    extern "C" fn gated_fn(_env_ptr: i64) -> i64 {
        while !GATE.load(Ordering::SeqCst) {
            std::hint::spin_loop();
        }
        55
    }
    let base = IN_FLIGHT_SPARKS.load(Ordering::SeqCst);

    // The create-gate's reservation (what the backend emits before allocating).
    assert_eq!(spark_budget_try_reserve(1), 1, "1 permit fits under cap");
    assert_eq!(
        IN_FLIGHT_SPARKS.load(Ordering::SeqCst),
        base + 1,
        "the gate reservation raises the counter by 1"
    );

    let thunk = {
        let b = alloc_with_rc(16); // code_ptr + drop_glue, no captures
        unsafe {
            *((b as isize + 16) as *mut i64) = gated_fn as *const () as i64;
            *((b as isize + 24) as *mut i64) = 0;
        }
        b as i64
    };
    let ivar = ivar_create(thunk);

    ivar_spark(ivar);
    // `ivar_spark` always spawns and does NOT reserve (the gate already did), so
    // the counter is still the gate's base+1 while the worker is in flight.
    assert_eq!(
        IN_FLIGHT_SPARKS.load(Ordering::SeqCst),
        base + 1,
        "ivar_spark must not reserve (the create-gate owns reservation)"
    );

    // Release the gate; the worker finishes, RC-decs, and the guard releases.
    GATE.store(true, Ordering::SeqCst);
    assert!(
        spin_until(
            || IN_FLIGHT_SPARKS.load(Ordering::SeqCst) == base,
            Duration::from_secs(5),
        ),
        "SparkTask::drop must release the permit on completion (net zero)"
    );

    // Cleanup: the worker already dec'd its reference; force + dec ours.
    let result = ivar_force(ivar);
    assert_eq!(result, 55);
    let old_rc = unsafe {
        let rc_ptr = (ivar as isize + RC_OFFSET) as *const AtomicI64;
        (*rc_ptr).fetch_sub(1, Ordering::SeqCst)
    };
    if old_rc == 1 {
        std::sync::atomic::fence(Ordering::Acquire);
        unsafe { dealloc(ivar as *mut u8) };
    }
}

// spec: 12-runtime §12.4.3 — CRANELISP_SPARK_BUDGET=0 ⇒ cap 0 ⇒ `cur + n > 0`
// for all n ≥ 1 ⇒ `try_reserve` rejects every batch (every gate site takes the
// direct arm, no allocation). Relies on nextest process-per-test isolation: the
// env var is set before `SPARK_BUDGET` is first read in THIS fresh process.
#[test]
fn spark_budget_zero_try_reserve_always_rejects() {
    // SAFETY: single-threaded at this point in the test, before any reserve reads
    // the LazyLock; nextest isolates each test in its own process.
    unsafe { std::env::set_var("CRANELISP_SPARK_BUDGET", "0") };
    assert_eq!(
        *SPARK_BUDGET, 0,
        "CRANELISP_SPARK_BUDGET=0 must parse to cap 0 (fresh process precondition)"
    );

    let base = IN_FLIGHT_SPARKS.load(Ordering::SeqCst);
    for n in [1, 2, 5, 100] {
        assert_eq!(
            spark_budget_try_reserve(n),
            0,
            "budget=0 must reject reserve({n})"
        );
    }
    assert_eq!(
        IN_FLIGHT_SPARKS.load(Ordering::SeqCst),
        base,
        "rejected reservations commit nothing"
    );
}

// ---------------------------------------------------------------------------
// Saturation-shaped spark gate (`design/backend/lenient-eval.md` §3.6.1). The gate reuses
// the create-gate reservation machinery verbatim — the only change is the CAP
// policy: `CRANELISP_SATURATION_GATE=1` (with no explicit budget) tightens the
// cap from the default 4×threads static budget to exactly the worker count, so a
// batch is granted (⇒ sparked) only while a worker is free right now and the
// overflow runs INLINE via the create-gate's direct arm. Both the cap policy
// (`effective_spark_cap`) and the grant decision (`budget_grants`) are pure and
// exercised directly here, independent of env/LazyLock (Principle 5).
// ---------------------------------------------------------------------------

// spec: design/backend/lenient-eval.md §3.6 — the saturation gate caps concurrent
// sparks at the worker count (spark iff spare capacity), while an explicit budget
// override still wins and the default stays the 4× static budget (byte-identical
// off).
#[test]
fn saturation_gate_effective_cap_policy() {
    // Gate OFF, M-dynamic default (core_mult = 2): the S104 Wave-2 default is
    // 2× the worker count (~2/core utilization cap, §2.8.3).
    assert_eq!(
        effective_spark_cap(None, false, 2, 1),
        2,
        "off ⇒ 2×threads (k=2)"
    );
    assert_eq!(
        effective_spark_cap(None, false, 2, 8),
        16,
        "off ⇒ 2×threads (k=2)"
    );

    // Gate ON (no explicit budget): cap at exactly the worker count — the
    // saturation policy (spark iff a worker is free; inline the overflow).
    // The saturation gate takes precedence over the M-dynamic multiplier.
    assert_eq!(
        effective_spark_cap(None, true, 2, 1),
        1,
        "saturation ⇒ 1×threads"
    );
    assert_eq!(
        effective_spark_cap(None, true, 2, 8),
        8,
        "saturation ⇒ 1×threads"
    );

    // An explicit `CRANELISP_SPARK_BUDGET` override always wins, gate or not —
    // including the `=0` always-reject cap.
    assert_eq!(
        effective_spark_cap(Some(3), true, 2, 8),
        3,
        "explicit override wins over gate"
    );
    assert_eq!(
        effective_spark_cap(Some(3), false, 2, 8),
        3,
        "explicit override wins by default"
    );
    assert_eq!(
        effective_spark_cap(Some(0), true, 2, 8),
        0,
        "explicit 0 wins (always-reject)"
    );
}

// spec: design/backend/lenient-eval.md §3.6 — the grant decision is the
// saturation test: grant (spark) iff the batch fits under the cap; else reject so
// the caller inlines the overflow on the current thread. All-or-nothing for n>1.
#[test]
fn saturation_gate_budget_grants_iff_spare_capacity() {
    // With the saturation cap == worker-count, model a 4-worker pool (cap=4).
    let cap = 4;
    // Spare capacity: fewer sparks in flight than workers ⇒ grant (spark).
    assert!(budget_grants(0, 1, cap), "empty pool ⇒ spark");
    assert!(
        budget_grants(3, 1, cap),
        "1 free worker ⇒ spark the last slot"
    );
    // Saturated: a full pool rejects ⇒ the caller inlines the branch.
    assert!(
        !budget_grants(4, 1, cap),
        "saturated pool ⇒ inline (no spark)"
    );
    assert!(!budget_grants(5, 1, cap), "over-saturated ⇒ inline");
    // All-or-nothing for a batch: 1 free slot cannot admit a 2-spark batch.
    assert!(
        !budget_grants(3, 2, cap),
        "batch overflowing by 1 ⇒ inline wholesale"
    );
    assert!(budget_grants(2, 2, cap), "an exact-fit batch ⇒ spark");
}

// spec: design/backend/lenient-eval.md §3.6 — end-to-end env wiring:
// `CRANELISP_SATURATION_GATE=1` (with no explicit budget) makes the process-global
// `SPARK_BUDGET` cap resolve to exactly `rayon::current_num_threads()`. Relies on
// nextest process-per-test isolation: the env var is set before `SPARK_BUDGET` is
// first read in THIS fresh process.
#[test]
fn saturation_gate_env_caps_spark_budget_at_worker_count() {
    // SAFETY: single-threaded at this point in the test, before any reserve reads
    // the LazyLock; nextest isolates each test in its own process.
    unsafe { std::env::set_var("CRANELISP_SATURATION_GATE", "1") };
    assert_eq!(
        *SPARK_BUDGET,
        rayon::current_num_threads(),
        "CRANELISP_SATURATION_GATE=1 must cap the spark budget at the worker count \
         (fresh process precondition; no explicit CRANELISP_SPARK_BUDGET)"
    );
    // Sanity: with the cap == worker count, a full pool rejects (inline overflow).
    let cap = *SPARK_BUDGET as isize;
    IN_FLIGHT_SPARKS.store(cap, Ordering::SeqCst);
    assert_eq!(
        spark_budget_try_reserve(1),
        0,
        "at saturation (in_flight == workers) the gate rejects ⇒ inline"
    );
    IN_FLIGHT_SPARKS.store(0, Ordering::SeqCst);
}

// ---------------------------------------------------------------------------
// M-dynamic — the utilization axis (S104 Wave 2, Stage 3; lenient-eval.md
// §2.8.3/§2.8.4, gate G1). M-dynamic is a *re-parameterization* of the existing
// create-gate cap toward `~2 × ncores`, default-on — NOT a new counter. The cap
// default multiplier becomes `SPARK_CORE_MULT` (default `k = 2`), env-overridable
// via `CRANELISP_SPARK_CORE_MULT=k` (the ~2/core tunable knob AND the M-dynamic
// on/off selector: k=4 recovers the pre-Wave-2 `4×` default ⇒ M-dynamic off;
// k=0 ⇒ fully serial). These tests exercise the re-parameterized cap policy
// (`effective_spark_cap`), the cap-boundary spark/inline decision, and the
// hierarchical-decline property (a spark dispatched into a busy pool inlines its
// nested candidates) directly on the pure policy + the live counter, independent
// of codegen. Both `effective_spark_cap` and `budget_grants` are pure (Principle
// 5). The env-wiring tests rely on nextest's process-per-test isolation.
// ---------------------------------------------------------------------------

// spec: design/backend/lenient-eval.md §2.8.3 — M-dynamic re-parameterizes the
// cap to `k × threads`, default `k = 2` (~2/core). The knob sweeps k∈{0,1,2,4}:
// k=2 is the shipped default, k=1 == the saturation cap, k=4 recovers the
// pre-Wave-2 `4×` budget (M-dynamic off), k=0 yields cap 0 (always-reject).
#[test]
fn mdynamic_effective_cap_core_mult_sweep() {
    // Default k=2 across pool widths (~2/core).
    assert_eq!(effective_spark_cap(None, false, 2, 1), 2, "k=2 ⇒ 2×threads");
    assert_eq!(effective_spark_cap(None, false, 2, 4), 8, "k=2 ⇒ 2×threads");
    assert_eq!(
        effective_spark_cap(None, false, 2, 8),
        16,
        "k=2 ⇒ 2×threads"
    );

    // k=1 == the saturation cap (tightest collapse).
    assert_eq!(effective_spark_cap(None, false, 1, 8), 8, "k=1 ⇒ 1×threads");
    // k=4 recovers the pre-Wave-2 static budget (M-dynamic effectively OFF).
    assert_eq!(
        effective_spark_cap(None, false, 4, 8),
        32,
        "k=4 ⇒ pre-Wave-2 4×threads"
    );
    // k=0 ⇒ cap 0 ⇒ always-reject ⇒ fully serial (== CRANELISP_SPARK_BUDGET=0).
    assert_eq!(
        effective_spark_cap(None, false, 0, 8),
        0,
        "k=0 ⇒ cap 0 (fully serial)"
    );

    // Precedence is unchanged: an explicit budget still wins over the multiplier,
    // and the saturation gate still wins over the multiplier default.
    assert_eq!(
        effective_spark_cap(Some(5), false, 2, 8),
        5,
        "explicit budget wins over k"
    );
    assert_eq!(
        effective_spark_cap(None, true, 2, 8),
        8,
        "saturation gate wins over k"
    );
}

// spec: design/backend/lenient-eval.md §2.8.3/§2.8.6 — the M-dynamic cap-boundary:
// a candidate site SPARKS while in-flight sparks are under the ~2/core cap and
// INLINES (direct arm, no IVar emission) once the pool is saturated at the cap.
// Modeled at a 4-core pool with the default k=2 ⇒ cap = 8 (~2/core), driven off
// the pure grant decision so it is independent of the host thread count.
#[test]
fn mdynamic_cap_boundary_sparks_under_inlines_at_cap() {
    let ncores = 4;
    let cap = effective_spark_cap(None, false, 2, ncores) as isize; // 2×4 = 8
    assert_eq!(cap, 8, "k=2 on a 4-core pool ⇒ ~2/core cap of 8");

    // Under the cap ⇒ spark.
    assert!(budget_grants(0, 1, cap), "empty pool ⇒ spark");
    assert!(
        budget_grants(cap - 1, 1, cap),
        "one slot free ⇒ spark the last strand"
    );
    // At / over the cap ⇒ inline (the ~2/core collapse: deeper sites take the
    // direct arm and run their subtree serially, allocation-free).
    assert!(!budget_grants(cap, 1, cap), "saturated at ~2/core ⇒ inline");
    assert!(!budget_grants(cap + 3, 1, cap), "over-saturated ⇒ inline");
    // All-or-nothing for a batch of nested candidates.
    assert!(
        !budget_grants(cap - 1, 2, cap),
        "a 2-batch overflowing by 1 ⇒ inline wholesale"
    );
    assert!(budget_grants(cap - 2, 2, cap), "an exact-fit batch ⇒ spark");
}

// spec: design/backend/lenient-eval.md §2.8.4 — hierarchical decline (the
// connective invariant): a spark dispatched into a BUSY pool inlines its nested
// candidates. Once ~cap strands are in flight (`IN_FLIGHT_SPARKS ≥ cap`), a
// strand's nested spark site's `try_reserve` returns 0 on a single load ⇒ it
// takes the direct arm and runs its subtree serially — no further sparking
// inside the serialized subtree. As a permit frees, a bounded frontier is
// re-admitted. Driven off the live `SPARK_BUDGET` cap so it holds at any host
// thread count.
#[test]
fn mdynamic_hierarchical_decline_busy_pool_inlines_nested() {
    let cap = *SPARK_BUDGET as isize;
    assert!(
        cap >= 2,
        "default cap (k=2 × threads) is ≥ 2 in a fresh process"
    );
    let base = IN_FLIGHT_SPARKS.load(Ordering::SeqCst);

    // Pool saturated at the ~2/core cap: a strand's nested candidate INLINES.
    IN_FLIGHT_SPARKS.store(cap, Ordering::SeqCst);
    assert_eq!(
        spark_budget_try_reserve(1),
        0,
        "busy pool (in_flight == cap) ⇒ nested candidate inlines (hierarchical decline)"
    );
    // A wider nested batch also inlines wholesale.
    assert_eq!(
        spark_budget_try_reserve(2),
        0,
        "busy pool ⇒ nested 2-batch inlines wholesale"
    );
    assert_eq!(
        IN_FLIGHT_SPARKS.load(Ordering::SeqCst),
        cap,
        "declined nested reservations commit nothing (allocation-free direct arm)"
    );

    // A completing strand releases one permit (SparkTask drop): a bounded
    // frontier is re-admitted — the next nested candidate sparks again.
    IN_FLIGHT_SPARKS.store(cap - 1, Ordering::SeqCst);
    assert_eq!(
        spark_budget_try_reserve(1),
        1,
        "one permit freed ⇒ re-admit a bounded frontier (nested candidate sparks)"
    );
    assert_eq!(
        IN_FLIGHT_SPARKS.load(Ordering::SeqCst),
        cap,
        "the re-admitted spark commits exactly one permit back to the cap"
    );

    IN_FLIGHT_SPARKS.store(base, Ordering::SeqCst);
}

// spec: design/backend/lenient-eval.md §2.8.3 — end-to-end env wiring:
// `CRANELISP_SPARK_CORE_MULT=1` re-parameterizes the process-global `SPARK_BUDGET`
// cap to `1 × rayon::current_num_threads()` (the tightest ~1/core collapse).
// Relies on nextest process-per-test isolation: the env var is set before
// `SPARK_BUDGET` is first read in THIS fresh process.
#[test]
fn mdynamic_core_mult_1_caps_spark_budget_at_one_per_core() {
    // SAFETY: single-threaded at this point, before any reserve reads the
    // LazyLock; nextest isolates each test in its own process.
    unsafe { std::env::set_var("CRANELISP_SPARK_CORE_MULT", "1") };
    assert_eq!(
        *SPARK_BUDGET,
        rayon::current_num_threads(),
        "CRANELISP_SPARK_CORE_MULT=1 must cap the budget at 1×threads (fresh process)"
    );
}

// spec: design/backend/lenient-eval.md §2.8.3 — the M-dynamic on/off selector:
// `CRANELISP_SPARK_CORE_MULT=4` recovers the pre-Wave-2 `4×threads` default (i.e.
// M-dynamic effectively OFF — the `mstatic-only` measurement config). Relies on
// nextest process-per-test isolation.
#[test]
fn mdynamic_core_mult_4_recovers_prewave2_budget() {
    // SAFETY: single-threaded at this point, before any reserve reads the
    // LazyLock; nextest isolates each test in its own process.
    unsafe { std::env::set_var("CRANELISP_SPARK_CORE_MULT", "4") };
    assert_eq!(
        *SPARK_BUDGET,
        4 * rayon::current_num_threads(),
        "CRANELISP_SPARK_CORE_MULT=4 recovers the pre-Wave-2 4×threads budget \
         (M-dynamic off; fresh process)"
    );
}

// ---------------------------------------------------------------------------
// Structural hierarchical decline — depth-allowance form (S104 Wave 2b→2e, gate
// G3; lenient-eval.md §2.8.4). A thread-local spark-nesting DEPTH counter
// (`SPARK_DEPTH`) tracks the logical nesting depth of the spark body the current
// thread is executing (top call = 0; `+1` per level, incremented around the thunk
// call in `ivar_force`'s claim arm and propagated across the spawn boundary by
// `ivar_spark`'s base-restore). A nested create-gate site inlines
// (`spark_budget_try_reserve` returns 0) only when `SPARK_DEPTH >= SPARK_MAX_DEPTH`;
// below the threshold it MAY spark (subject to the concurrent cap). So the top
// `MAX_DEPTH` levels of the spark tree fan out (up to `2^MAX_DEPTH` strands — a
// balanced coarse tree fills the cores) and everything below inlines (a deep
// recursion collapses to `O(2^MAX_DEPTH)` spawns). `MAX_DEPTH = 1` reproduces the
// Wave-2c boolean collapse; `MAX_DEPTH = 0` inlines everything.
// `CRANELISP_HIER_DECLINE=0` disables the depth check entirely (emergent-cap
// fallback). The counter is a per-thread `Cell`, so each test thread sees its own
// — clean isolation under nextest AND cargo test.
// ---------------------------------------------------------------------------

// spec: design/backend/lenient-eval.md §2.8.4 — the depth cutoff forces the inline
// arm: with spare capacity (so ONLY the depth can decline), `try_reserve` grants
// while `SPARK_DEPTH < MAX_DEPTH` and returns 0 (commits nothing) once
// `SPARK_DEPTH >= MAX_DEPTH`. Driven relative to the process-default MAX_DEPTH
// (machine-dependent) via the depth guard so the test is core-count-agnostic.
#[test]
fn hier_decline_depth_cutoff_forces_inline_at_or_above_max_depth() {
    assert!(
        *HIER_DECLINE_ON,
        "hierarchical decline defaults to on in a fresh process"
    );
    let max = *SPARK_MAX_DEPTH;
    assert!(max >= 1, "the default allowance is clamped to >= 1");

    let base = IN_FLIGHT_SPARKS.load(Ordering::SeqCst);
    // Spare capacity, so the DEPTH is the only thing that can force inline.
    IN_FLIGHT_SPARKS.store(0, Ordering::SeqCst);
    assert_eq!(
        SPARK_DEPTH.with(|c| c.get()),
        0,
        "depth starts at 0 on this thread"
    );

    // Depth 0 < MAX (>= 1) + spare capacity ⇒ grant (a top-level site sparks).
    assert_eq!(
        spark_budget_try_reserve(1),
        1,
        "depth 0 < MAX ⇒ spark under cap"
    );
    IN_FLIGHT_SPARKS.store(0, Ordering::SeqCst); // undo the committed permit

    // Just below the threshold (depth == MAX - 1) still grants.
    {
        let _g = SparkDepthGuard::enter_base(max - 1);
        assert_eq!(
            spark_budget_try_reserve(1),
            1,
            "depth MAX-1 < MAX ⇒ still sparks under the cap"
        );
        IN_FLIGHT_SPARKS.store(0, Ordering::SeqCst);
    }

    // At the threshold (depth == MAX) ⇒ inline regardless of spare capacity.
    {
        let _g = SparkDepthGuard::enter_base(max);
        assert_eq!(
            SPARK_DEPTH.with(|c| c.get()),
            max,
            "guard set the depth to MAX"
        );
        assert_eq!(
            spark_budget_try_reserve(1),
            0,
            "depth >= MAX ⇒ nested site inlines (depth allowance spent)"
        );
        assert_eq!(
            spark_budget_try_reserve(4),
            0,
            "a nested batch inlines wholesale regardless of the counter"
        );
        assert_eq!(
            IN_FLIGHT_SPARKS.load(Ordering::SeqCst),
            0,
            "declined nested reservations commit nothing (allocation-free arm)"
        );
    }
    // Above the threshold ⇒ still inline.
    {
        let _g = SparkDepthGuard::enter_base(max + 5);
        assert_eq!(spark_budget_try_reserve(1), 0, "depth > MAX ⇒ inline");
    }
    // Depth restored to 0 on guard drop ⇒ top-level sites spark again.
    assert_eq!(
        SPARK_DEPTH.with(|c| c.get()),
        0,
        "depth restored on scope exit"
    );
    assert_eq!(
        spark_budget_try_reserve(1),
        1,
        "restored depth 0 ⇒ spark again"
    );

    IN_FLIGHT_SPARKS.store(base, Ordering::SeqCst);
}

// spec: design/backend/lenient-eval.md §2.8.4 — the `SparkDepthGuard` increments
// the depth on entry (`enter` = +1; `enter_base` restores a captured base) and
// restores the previous depth on exit, INCLUDING on a Rust unwind out of the
// bracketed body (the thunk-panic path). Save/restore keeps a nested bracket from
// corrupting an outer strand's depth.
#[test]
fn spark_depth_guard_increments_and_restores_including_nesting_and_unwind() {
    assert_eq!(SPARK_DEPTH.with(|c| c.get()), 0, "depth 0 at start");

    // Normal scope: +1 inside, restored after.
    {
        let _g = SparkDepthGuard::enter();
        assert_eq!(
            SPARK_DEPTH.with(|c| c.get()),
            1,
            "enter() descends one level"
        );
    }
    assert_eq!(SPARK_DEPTH.with(|c| c.get()), 0, "restored on normal exit");

    // Nested enter()s stack: 0 → 1 → 2, and each drop restores the level below.
    {
        let _outer = SparkDepthGuard::enter();
        assert_eq!(SPARK_DEPTH.with(|c| c.get()), 1, "outer at depth 1");
        {
            let _inner = SparkDepthGuard::enter();
            assert_eq!(SPARK_DEPTH.with(|c| c.get()), 2, "inner at depth 2");
        }
        assert_eq!(
            SPARK_DEPTH.with(|c| c.get()),
            1,
            "inner drop restores the outer strand's depth, not 0"
        );
    }
    assert_eq!(SPARK_DEPTH.with(|c| c.get()), 0, "outer drop restores 0");

    // enter_base restores a captured parent depth (the stolen-child propagation
    // path), and a claim-arm +1 on top of it lands at parent + 1.
    {
        let _base = SparkDepthGuard::enter_base(5);
        assert_eq!(
            SPARK_DEPTH.with(|c| c.get()),
            5,
            "enter_base sets the captured base"
        );
        {
            let _claim = SparkDepthGuard::enter();
            assert_eq!(
                SPARK_DEPTH.with(|c| c.get()),
                6,
                "claim-arm +1 lands a stolen child at parent + 1"
            );
        }
        assert_eq!(
            SPARK_DEPTH.with(|c| c.get()),
            5,
            "claim drop restores the base"
        );
    }
    assert_eq!(SPARK_DEPTH.with(|c| c.get()), 0, "base drop restores 0");

    // Unwind: the depth must be restored even if the bracketed body panics — the
    // exact path a thunk that raises a Rust panic takes through the guard's Drop.
    let outcome = std::panic::catch_unwind(|| {
        let _g = SparkDepthGuard::enter();
        assert_eq!(
            SPARK_DEPTH.with(|c| c.get()),
            1,
            "descended before the panic"
        );
        panic!("simulated thunk unwind inside the spark body");
    });
    assert!(outcome.is_err(), "the bracketed body must have unwound");
    assert_eq!(
        SPARK_DEPTH.with(|c| c.get()),
        0,
        "SparkDepthGuard::drop must restore the depth on the unwind path"
    );
}

// spec: design/backend/lenient-eval.md §2.8.4 — the default depth allowance is
// `floor(log2(threads))` (clamped to >= 1): a conservative fan-out kept under the
// concurrent cap so a deep recursion still collapses. Pure formula test.
#[test]
fn default_spark_max_depth_is_floor_log2_clamped() {
    assert_eq!(default_spark_max_depth(0), 1, "degenerate 0 clamps to 1");
    assert_eq!(default_spark_max_depth(1), 1, "single core ⇒ 1");
    assert_eq!(default_spark_max_depth(2), 1, "floor(log2 2) = 1");
    assert_eq!(default_spark_max_depth(3), 1, "floor(log2 3) = 1");
    assert_eq!(default_spark_max_depth(4), 2, "floor(log2 4) = 2");
    assert_eq!(default_spark_max_depth(7), 2, "floor(log2 7) = 2");
    assert_eq!(default_spark_max_depth(8), 3, "floor(log2 8) = 3");
    assert_eq!(
        default_spark_max_depth(10),
        3,
        "floor(log2 10) = 3 (the 10-core host)"
    );
    assert_eq!(default_spark_max_depth(16), 4, "floor(log2 16) = 4");
    assert_eq!(default_spark_max_depth(1024), 10, "floor(log2 1024) = 10");
}

// spec: design/backend/lenient-eval.md §2.8.4 — the end-to-end depth property
// through a real spark, WORKER path (S104 Wave 2e): a granted spark dispatched
// from the main thread (depth 0) runs on a rayon worker at `SPARK_DEPTH == 1`
// (`ivar_spark`'s base-restore of the captured parent depth 0, then the claim-arm
// +1 in `ivar_force`). This is the whole propagation mechanism observed through
// the production seam (`ivar_spark` → worker → `ivar_force` claim arm).
#[test]
fn hier_decline_worker_spark_runs_at_parent_plus_one_depth() {
    static OBSERVED_DEPTH: AtomicI64 = AtomicI64::new(-1);
    extern "C" fn observe_fn(_env: i64) -> i64 {
        // Executing inside the spark body on the worker: record our depth.
        OBSERVED_DEPTH.store(SPARK_DEPTH.with(|c| c.get()) as i64, Ordering::SeqCst);
        7
    }
    let base = IN_FLIGHT_SPARKS.load(Ordering::SeqCst);
    // Model the one in-flight permit reserved for THIS spark (the worker's
    // SparkTask drop pairs with it).
    IN_FLIGHT_SPARKS.store(1, Ordering::SeqCst);
    // The main test thread sparks from depth 0.
    assert_eq!(
        SPARK_DEPTH.with(|c| c.get()),
        0,
        "main thread sparks from depth 0"
    );

    let thunk = {
        let b = alloc_with_rc(16); // code_ptr + drop_glue, no captures
        unsafe {
            *((b as isize + 16) as *mut i64) = observe_fn as *const () as i64;
            *((b as isize + 24) as *mut i64) = 0;
        }
        b as i64
    };
    let ivar = ivar_create(thunk);

    // Dispatch onto a rayon worker — the base-restore path. Do NOT call
    // `ivar_force` on this thread (that would race the worker for the CAS and could
    // run the thunk here at the main depth); spin-wait on the published state.
    ivar_spark(ivar);
    let state_ptr = unsafe { &*((ivar as isize + STATE_OFFSET) as *const AtomicI64) };
    let mut spins = 0u64;
    while state_ptr.load(Ordering::SeqCst) != RESOLVED {
        std::hint::spin_loop();
        spins += 1;
        assert!(spins < 5_000_000_000, "worker never resolved the spark");
    }

    assert_eq!(
        unsafe { *((ivar as isize + 24) as *const i64) },
        7,
        "worker computed the thunk result"
    );
    assert_eq!(
        OBSERVED_DEPTH.load(Ordering::SeqCst),
        1,
        "a spark dispatched from depth 0 runs on the worker at depth 1 (parent + 1)"
    );

    // `ivar_spark` inc'd RC to 2 for the worker. The worker publishes RESOLVED
    // inside `ivar_force` BEFORE its own `fetch_sub`, so the worker may still hold
    // its reference here. Release ours; whichever side takes the RC to 0 frees the
    // cell. (The thunk was freed inside the worker's `ivar_force`.)
    let old_rc = unsafe {
        let rc_ptr = (ivar as isize + RC_OFFSET) as *const AtomicI64;
        (*rc_ptr).fetch_sub(1, Ordering::SeqCst)
    };
    if old_rc == 1 {
        std::sync::atomic::fence(Ordering::Acquire);
        unsafe { dealloc(ivar as *mut u8) };
    }
    IN_FLIGHT_SPARKS.store(base, Ordering::SeqCst);
}

// spec: design/backend/lenient-eval.md §2.8.4 — the SYMMETRIC increment (S104
// Wave 2e, replacing the Wave-2c worker-only NEGATION): an inline claim-compute on
// ANY thread — including the main thread at a barrier — increments the depth
// around the thunk, so a thunk claim-computed inline at depth `d` runs at `d + 1`.
// Unlike the Wave-2c boolean (which deliberately did NOT flag the main arm), the
// depth allowance lets the main spine keep sparking for MAX_DEPTH levels before it
// inlines, so the both-paths collapse-to-2-cores hazard does not recur. Here the
// thunk observes its own depth while claim-computed on this thread.
#[test]
fn hier_decline_main_thread_claim_increments_depth() {
    static OBSERVED_DEPTH: AtomicI64 = AtomicI64::new(-1);
    extern "C" fn observe_fn(_env: i64) -> i64 {
        OBSERVED_DEPTH.store(SPARK_DEPTH.with(|c| c.get()) as i64, Ordering::SeqCst);
        7
    }
    let base = IN_FLIGHT_SPARKS.load(Ordering::SeqCst);
    IN_FLIGHT_SPARKS.store(0, Ordering::SeqCst);
    assert_eq!(
        SPARK_DEPTH.with(|c| c.get()),
        0,
        "depth starts at 0 on this thread"
    );

    let thunk = {
        let b = alloc_with_rc(16);
        unsafe {
            *((b as isize + 16) as *mut i64) = observe_fn as *const () as i64;
            *((b as isize + 24) as *mut i64) = 0;
        }
        b as i64
    };
    let ivar = ivar_create(thunk);

    // Inline claim on THIS thread from depth 0: `ivar_force` wins the CAS and runs
    // the thunk under the claim-arm depth guard, so the thunk sees depth 1.
    let result = ivar_force(ivar);
    assert_eq!(result, 7);
    assert_eq!(
        OBSERVED_DEPTH.load(Ordering::SeqCst),
        1,
        "an inline claim-compute from depth 0 runs the thunk at depth 1 (symmetric increment)"
    );
    // Depth is restored to 0 after the claim arm exits.
    assert_eq!(
        SPARK_DEPTH.with(|c| c.get()),
        0,
        "depth restored after the claim arm"
    );

    // Thunk was freed by ivar_force; free the cell.
    unsafe { dealloc(ivar as *mut u8) };
    IN_FLIGHT_SPARKS.store(base, Ordering::SeqCst);
}

// ---------------------------------------------------------------------------
// IVar-force wait backoff (S104 Wave 2d, `IVAR_SPIN`). The EVALUATING-wait arm
// of `ivar_force` (a thread that lost the claim CAS) uses a bounded
// spin→yield→sleep backoff that yields the core so N idle waiters do not starve
// the 1 running claimant. These tests pin the WAIT-side correctness: a value
// forced while another thread is mid-EVALUATING resolves to the right value (no
// deadlock, no lost wakeup), and a claimant's panic ends the process while a
// joiner waits. The wait changes; the RESOLVED handshake does not — so these
// assert the protocol is preserved across the new wait.
// ---------------------------------------------------------------------------

/// Build a zero-arg thunk that spins on a shared gate before returning `value`,
/// so a second thread is guaranteed to enter the EVALUATING-wait arm (and thus
/// the backoff) while this claimant is still computing.
fn make_gated_const_thunk(gate: &'static AtomicBool, value: i64) -> i64 {
    // Two captures: the gate pointer and the value.
    extern "C" fn gated_fn(env_ptr: i64) -> i64 {
        let gate_ptr = unsafe { *((env_ptr as isize + 32) as *const i64) } as *const AtomicBool;
        let value = unsafe { *((env_ptr as isize + 40) as *const i64) };
        // Spin until released — keeps the IVar EVALUATING so the joiner waits.
        while !unsafe { (*gate_ptr).load(Ordering::SeqCst) } {
            std::hint::spin_loop();
        }
        value
    }
    let base = alloc_with_rc(32); // code_ptr + drop_glue + 2 captures
    unsafe {
        *((base as isize + 16) as *mut i64) = gated_fn as *const () as i64;
        *((base as isize + 24) as *mut i64) = 0; // no drop glue
        *((base as isize + 32) as *mut i64) = gate as *const AtomicBool as i64;
        *((base as isize + 40) as *mut i64) = value;
    }
    base as i64
}

// spec: 12-runtime §12.4.3 — a value forced on a second thread while the
// claimant is mid-EVALUATING resolves (through the backoff wait) to the correct
// value: no deadlock, no lost wakeup. The claimant is gated so the joiner is
// guaranteed to enter the wait arm and exercise the spin→yield→sleep backoff.
#[test]
fn ivar_force_backoff_wait_resolves_to_claimant_value() {
    static GATE: AtomicBool = AtomicBool::new(false);
    GATE.store(false, Ordering::SeqCst);

    let thunk = make_gated_const_thunk(&GATE, 4242);
    let ivar = ivar_create(thunk);

    // Claimant thread: wins the CAS, spins in the gated thunk until released.
    let claimant = std::thread::spawn(move || ivar_force(ivar));

    // Ensure the claimant has claimed (EVALUATING) before we join.
    let state_ptr = unsafe { &*((ivar as isize + STATE_OFFSET) as *const AtomicI64) };
    assert!(
        spin_until(
            || state_ptr.load(Ordering::SeqCst) == EVALUATING,
            Duration::from_secs(5),
        ),
        "claimant must reach EVALUATING"
    );

    // Joiner thread: lost the CAS, must WAIT via the backoff. Give it a real head
    // start into the wait arm (past the spin burst into yield/sleep) before we
    // release the claimant — this is exactly the F3 shape (waiter parked while
    // the straggler runs).
    let joiner = std::thread::spawn(move || ivar_force(ivar));
    std::thread::sleep(Duration::from_millis(20));

    // Release the claimant; both forces must return the claimant's value.
    GATE.store(true, Ordering::SeqCst);
    let claimant_val = claimant.join().expect("claimant thread panicked");
    let joiner_val = joiner.join().expect("joiner thread panicked");
    assert_eq!(claimant_val, 4242, "claimant computes the value");
    assert_eq!(
        joiner_val, 4242,
        "the backoff waiter must resolve to the same value (no lost wakeup)"
    );

    // Two forces each held the cell (rc=1 at create); force does not touch rc,
    // so the single create-time reference is still ours — free the cell + thunk
    // was freed by the claimant's force.
    unsafe { dealloc(ivar as *mut u8) };
}

#[test]
fn child_claimant_faults_while_a_joiner_waits() {
    if !selected("child_claimant_faults_while_a_joiner_waits") {
        return;
    }
    static GATE: AtomicBool = AtomicBool::new(false);

    // A gated faulting thunk: spin on the gate, then enter the terminator.
    extern "C" fn gated_boom_fn(_env_ptr: i64) -> i64 {
        while !GATE.load(Ordering::SeqCst) {
            std::hint::spin_loop();
        }
        crate::panic::terminate(crate::panic::Fault::RuntimeDefect("backoff boom"))
    }
    let thunk = {
        let b = alloc_with_rc(16);
        unsafe {
            *((b as isize + 16) as *mut i64) = gated_boom_fn as *const () as i64;
            *((b as isize + 24) as *mut i64) = 0;
        }
        b as i64
    };
    let ivar = ivar_create(thunk);
    let claimant = std::thread::spawn(move || ivar_force(ivar));

    let state_ptr = unsafe { &*((ivar as isize + STATE_OFFSET) as *const AtomicI64) };
    assert!(
        spin_until(
            || state_ptr.load(Ordering::SeqCst) == EVALUATING,
            Duration::from_secs(5),
        ),
        "claimant must reach EVALUATING"
    );
    let joiner = std::thread::spawn(move || ivar_force(ivar));
    std::thread::sleep(Duration::from_millis(20)); // drive the joiner into backoff

    GATE.store(true, Ordering::SeqCst);
    let _ = claimant.join();
    let _ = joiner.join();
    eprintln!("RESUMED-AFTER-FAULT");
}

// spec: design/intrinsics/process-lifecycle.md §1.2 — a fault on the
// claimant's thread ends the process while another thread waits on the same
// cell; neither caller resumes.
#[test]
fn claimant_fault_ends_the_process_while_a_joiner_waits() {
    let end = test_child::run(&child("child_claimant_faults_while_a_joiner_waits"), &[]);
    end.assert_ended_by_defect("backoff boom");
    assert!(!end.stderr.contains("RESUMED"), "{}", end.stderr);
}

// ---------------------------------------------------------------------------
// The strict trace extent (design/intrinsics/trace-runtime.md §2; M-1038)
// ---------------------------------------------------------------------------

// spec: spec/04-expressions.md §4.12.2 — no spark is admitted on the thread
// that records a trace, and nothing is reserved; a thread that does not record,
// with budget available, keeps its parallelism.
#[test]
fn spark_admission_declines_on_the_recording_thread_only() {
    let _role = crate::trace::RecordingRole::acquire();
    let before = IN_FLIGHT_SPARKS.load(Ordering::SeqCst);
    assert_eq!(
        spark_budget_try_reserve(1),
        0,
        "the recording thread is declined"
    );
    assert_eq!(
        IN_FLIGHT_SPARKS.load(Ordering::SeqCst),
        before,
        "nothing reserved"
    );
    let granted = std::thread::spawn(|| spark_budget_try_reserve(1))
        .join()
        .expect("non-recording thread");
    assert_eq!(granted, 1, "a thread that does not record is granted");
    IN_FLIGHT_SPARKS.fetch_sub(1, Ordering::SeqCst);
}

#[test]
fn child_declines_one_spark_while_recording() {
    if !selected("child_declines_one_spark_while_recording") {
        return;
    }
    let _role = crate::trace::RecordingRole::acquire();
    assert_eq!(spark_budget_try_reserve(1), 0);
}

// spec: design/intrinsics/trace-runtime.md §2 — with spark statistics on, a
// trace decline advances the appended `trace_declines` field and not
// `serial_continues`.
#[test]
fn trace_decline_is_counted_apart_from_budget_declines() {
    let end = test_child::run(
        &child("child_declines_one_spark_while_recording"),
        &[("CRANELISP_SPARK_STATS", "1")],
    );
    assert_eq!(end.code, Some(0), "{}", end.stderr);
    let line = end
        .stderr
        .lines()
        .find(|l| l.starts_with("[SPARK_STATS]"))
        .unwrap_or_else(|| panic!("no statistics line:\n{}", end.stderr));
    assert!(line.contains(" serial_continues=0 "), "{line}");
    assert!(line.ends_with(" trace_declines=1"), "{line}");
}

// ---------------------------------------------------------------------------
// The driver returns quiescent (design/intrinsics/process-lifecycle.md §3.6)
// ---------------------------------------------------------------------------

/// The quiescence cells' shared state. Each cell runs in its own child process.
static TAIL_CLAIMED: AtomicBool = AtomicBool::new(false);
static TAIL_RELEASED: AtomicBool = AtomicBool::new(false);
static CALLER_RELEASED: AtomicBool = AtomicBool::new(false);
static TAIL_DEALLOCS_BEFORE: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

/// The thunk's and the cell's blocks.
const TAIL_BLOCKS: usize = 2;

/// A cell over a thunk whose code marks the claim and whose drop glue holds the
/// spark task's tail open for about 200 ms before marking the release.
///
/// The drop glue runs after the worker publishes the value, so it may wait for
/// the caller's release without blocking `ivar_force`. Waiting keeps the
/// worker's cell reference the last one however long the caller is descheduled;
/// the delay after it is the tail an early driver return would miss.
fn make_slow_release_cell() -> i64 {
    extern "C" fn code(_env: i64) -> i64 {
        TAIL_CLAIMED.store(true, Ordering::SeqCst);
        5
    }
    extern "C" fn slow_drop_glue(_env: i64) -> i64 {
        assert!(
            spin_until(
                || CALLER_RELEASED.load(Ordering::SeqCst),
                Duration::from_secs(5)
            ),
            "the caller releases its reference"
        );
        std::thread::sleep(Duration::from_millis(200));
        TAIL_RELEASED.store(true, Ordering::SeqCst);
        0
    }
    let thunk = alloc_with_rc(16);
    unsafe {
        *((thunk as isize + 16) as *mut i64) = code as *const () as i64;
        *((thunk as isize + 24) as *mut i64) = slow_drop_glue as *const () as i64;
    }
    ivar_create(thunk as i64)
}

fn tail_deallocs() -> usize {
    crate::alloc::dealloc_count() - TAIL_DEALLOCS_BEFORE.load(Ordering::SeqCst)
}

/// `main`'s common part: spark the cell, let a worker claim it, force it and
/// release the caller's reference. The worker owns the tail.
fn spark_claim_force_release() {
    TAIL_DEALLOCS_BEFORE.store(crate::alloc::dealloc_count(), Ordering::SeqCst);
    let ivar = make_slow_release_cell();
    assert_eq!(spark_budget_try_reserve(1), 1, "one permit for the spark");
    ivar_spark(ivar);
    assert!(
        spin_until(
            || TAIL_CLAIMED.load(Ordering::SeqCst),
            Duration::from_secs(5)
        ),
        "the worker claims the cell"
    );
    assert_eq!(ivar_force(ivar), 5);
    let old_rc = unsafe {
        (*((ivar as isize + RC_OFFSET) as *const AtomicI64)).fetch_sub(1, Ordering::SeqCst)
    };
    assert!(old_rc > 1, "the spark task still holds the cell");
    CALLER_RELEASED.store(true, Ordering::SeqCst);
}

extern "C" fn main_leaving_a_spark_tail() -> i64 {
    spark_claim_force_release();
    0
}

extern "C" fn main_awaiting_the_spark_tail() -> i64 {
    spark_claim_force_release();
    assert!(
        spin_until(|| tail_deallocs() == TAIL_BLOCKS, Duration::from_secs(5)),
        "the tail frees both blocks"
    );
    0
}

fn assert_tail_settled() {
    assert!(
        TAIL_RELEASED.load(Ordering::SeqCst),
        "the thunk's release ran"
    );
    assert_eq!(
        tail_deallocs(),
        TAIL_BLOCKS,
        "the thunk and the cell are freed"
    );
}

#[test]
fn child_driver_returns_after_the_spark_tail() {
    if !selected("child_driver_returns_after_the_spark_tail") {
        return;
    }
    crate::panic::cranelisp_run_program(main_leaving_a_spark_tail as *const u8, false);
    assert_tail_settled();
}

#[test]
fn child_main_awaits_the_spark_tail() {
    if !selected("child_main_awaits_the_spark_tail") {
        return;
    }
    crate::panic::cranelisp_run_program(main_awaiting_the_spark_tail as *const u8, false);
    assert_tail_settled();
}

// spec: design/intrinsics/process-lifecycle.md §3 — the program driver returns
// only when no spark task is live: a worker still releasing a sparked cell's
// thunk and cell when `main` returns has finished both frees by the return.
#[test]
fn driver_returns_only_after_a_live_spark_task_ends() {
    let end = test_child::run(&child("child_driver_returns_after_the_spark_tail"), &[]);
    assert_eq!(end.code, Some(0), "{}", end.stderr);
}

// spec: design/intrinsics/process-lifecycle.md §3.6 — control: when `main`
// itself waits for the tail, the same observations hold, so the subject fails
// only on the order of events.
#[test]
fn driver_observations_hold_when_main_awaits_the_tail() {
    let end = test_child::run(&child("child_main_awaits_the_spark_tail"), &[]);
    assert_eq!(end.code, Some(0), "{}", end.stderr);
}

// spec: design/intrinsics/process-lifecycle.md §3.3 — with no live spark task
// the wait returns at once.
#[test]
fn quiescence_wait_returns_at_once_with_no_live_task() {
    assert_eq!(LIVE_SPARK_TASKS.load(Ordering::SeqCst), 0);
    let start = Instant::now();
    await_no_live_spark_tasks();
    assert!(start.elapsed() < Duration::from_millis(50));
}

// spec: design/intrinsics/process-lifecycle.md §3.2, §3.3 — a live task held on
// one thread holds the wait open on another; ending the task releases it.
#[test]
fn a_live_spark_task_holds_the_quiescence_wait_open() {
    IN_FLIGHT_SPARKS.fetch_add(1, Ordering::SeqCst); // the permit the task releases
    let task = SparkTask::begin();
    let returned = std::sync::Arc::new(AtomicBool::new(false));
    let waiter = {
        let returned = returned.clone();
        std::thread::spawn(move || {
            await_no_live_spark_tasks();
            returned.store(true, Ordering::SeqCst);
        })
    };
    std::thread::sleep(Duration::from_millis(100));
    assert!(!returned.load(Ordering::SeqCst), "the wait is held open");
    drop(task);
    waiter.join().expect("waiter");
    assert!(returned.load(Ordering::SeqCst));
    assert_eq!(LIVE_SPARK_TASKS.load(Ordering::SeqCst), 0);
}

// spec: design/intrinsics/process-lifecycle.md §3.2 — a spark is counted live
// from before its spawn until its closure has released the cell.
#[test]
fn a_spark_is_live_until_its_cell_release() {
    static GATE: AtomicBool = AtomicBool::new(false);
    extern "C" fn gated_fn(_env: i64) -> i64 {
        while !GATE.load(Ordering::SeqCst) {
            std::hint::spin_loop();
        }
        3
    }
    // A slow release, so a count that fell before it is seen as a short free.
    extern "C" fn slow_drop_glue(_env: i64) -> i64 {
        std::thread::sleep(Duration::from_millis(50));
        0
    }
    let thunk = alloc_with_rc(16);
    unsafe {
        *((thunk as isize + 16) as *mut i64) = gated_fn as *const () as i64;
        *((thunk as isize + 24) as *mut i64) = slow_drop_glue as *const () as i64;
    }
    let ivar = ivar_create(thunk as i64);
    assert_eq!(spark_budget_try_reserve(1), 1);
    ivar_spark(ivar);
    assert_eq!(
        LIVE_SPARK_TASKS.load(Ordering::SeqCst),
        1,
        "counted at the spawn"
    );
    // The caller releases its reference first, so the task's release is the last.
    let deallocs = crate::alloc::dealloc_count();
    unsafe { (*((ivar as isize + RC_OFFSET) as *const AtomicI64)).fetch_sub(1, Ordering::SeqCst) };
    GATE.store(true, Ordering::SeqCst);
    await_no_live_spark_tasks();
    assert_eq!(
        crate::alloc::dealloc_count() - deallocs,
        2,
        "the thunk and the cell are freed before the count falls"
    );
}
