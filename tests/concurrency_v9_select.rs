//! Empty-select cancellation and unarmed-suspend evidence.
#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::{CrError, Cranelisp};
use std::time::Duration;

/// The `poll-pool` fixture platform (Chunk-A; `concurrency_fanout.rs`).
const POLL_PLATFORM: &str = "poll-pool";
/// `poll-no-interest` — the §8.3 unarmed-suspend fixture leaf (a poll-shape effect
/// that returns `Pending` with NOTHING armed: no fd in `fd_waiters`, no timer, no
/// bridge, no supervisor, no parked permit). It does NOT exist on HEAD ⇒ a clean
/// runtime-RED (the binary errors at load — an absent effect, NOT a compile break,
/// since e2e shells out to the binary). Named WITHOUT an "armed"/"deadlock" substring so the absent-leaf load
/// error cannot false-match the deadlock-diagnostic assertion below.
const POLL_UNARMED: &str = "poll-no-interest";

// spec: design/intrinsics/reactor.md §8 — a one-shot `--run` program that suspends `Pending`
// with NOTHING armed MUST abort PROMPTLY (well under the old 30s `MAX_TOTAL_BLOCK`
// cap) with the deadlock diagnostic — the armed-ness detector trips the instant the
// stuck state is structurally present, not 30s later. The `.timeout(5s)` proves
// "promptly" (a 30s-cap abort would exceed it; a true hang would Timeout).
//
// FIXME(/sprint S97 W3) — gap G-D (5.2 is gap-contingent): an unarmed-`Pending`
// program is NOT expressible from ordinary user source (no user leaf returns Pending
// without arming a readiness source). Design §8.3 describes the unarmed future as a
// `/dev` FIXTURE FUTURE. This e2e therefore references a `/dev`-owed `poll-pool`
// fixture leaf `poll-unarmed` (the §8.3 immediate-trip fixture surfaced as a poll-
// shape leaf) — /dev (int) Wave 3 must ADD `poll-unarmed` to `platforms/poll-pool/`
// + `tests/scripts/build-link-prereqs.sh`. If that leaf is not provided, 5.2 reduces
// to the §8.3 `/dev` intrinsics immediate-trip UNIT and /qa keeps only the positive
// 5.1 (`concurrency_fanout_web::idle_armed_server_survives_then_serves`). On HEAD the
// leaf is absent ⇒ this is RED (load error, no deadlock diagnostic).
#[test]
fn unarmed_oneshot_suspend_trips_promptly_neg() {
    let prog = format!(
        "(platform {plat})\n\
         (import [platform.{plat} [{unarmed}]])\n\
         (import [primitives [bind pure]])\n\
         (defn main [] (bind ({unarmed} 0 1 0) (fn [_] (primitives/pure 7))))\n",
        plat = POLL_PLATFORM,
        unarmed = POLL_UNARMED,
    );
    let res = Cranelisp::new()
        .use_workspace_platforms()
        .file("user.cl", &prog)
        .run("user.cl")
        .timeout(Duration::from_secs(5))
        .try_output();
    let out = match res {
        Ok(o) => o,
        Err(CrError::Timeout(d)) => panic!(
            "an unarmed one-shot suspend must trip the deadlock detector PROMPTLY \
             (reactor.md §8), not hang; the run did not complete within {d:?} — looks like \
             the armed-ness detector is not tripping (or the fixture leaf parks armed)"
        ),
        Err(e) => panic!("unarmed_oneshot_suspend_trips_promptly_neg: harness error: {e}"),
    };
    assert_ne!(
        out.status.code(),
        Some(0),
        "an unarmed suspend must ABORT (non-zero exit), not complete\nstdout:\n{}\nstderr:\n{}",
        out.stdout,
        out.stderr
    );
    let lc = format!("{}{}", out.stdout, out.stderr).to_lowercase();
    assert!(
        lc.contains("deadlock") || lc.contains("no armed interest") || lc.contains("suspended"),
        "an unarmed suspend must abort with the DEADLOCK diagnostic ('reactor suspended \
         with no armed interest …', reactor.md §8.2); RED on HEAD (the `poll-no-interest` \
         fixture leaf is absent — see the gap-G-D FIXME above).\ncombined:\n{lc}"
    );
}

// spec: spec/10-io.md §10.12.8 — C-SELECT-EMPTY cancellable never at Int.
#[test]
fn s126_empty_select_int_run() {
    let cr=Cranelisp::new().user(r#"(import [primitives [*]])
(defn main [] (bind (select [(select :(Vec (IO Int)) []) (bind (sleep 200) (fn [_] (pure 7)))]) (fn [x] (pure (if (eq-i64 x 7) 7 91)))))
"#).timeout(Duration::from_secs(5));
    let out = cr.run("user.cl").output();
    assert_eq!(
        out.status.code(),
        Some(7),
        "run: {}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/10-io.md §10.12.8 — C-SELECT-EMPTY cancellable never at String.
#[test]
fn s126_empty_select_string_run() {
    let cr=Cranelisp::new().user(r#"(import [primitives [*]])
(defn main [] (bind (select [(select :(Vec (IO String)) []) (bind (sleep 200) (fn [_] (pure "winner")))]) (fn [x] (pure (if (str-eq x "winner") 7 91)))))
"#).timeout(Duration::from_secs(5));
    let out = cr.run("user.cl").output();
    assert_eq!(
        out.status.code(),
        Some(7),
        "run: {}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/10-io.md §10.12.8 — C-SELECT-EMPTY cancellable never at Int.
#[test]
fn s126_empty_select_int_link() {
    let cr=Cranelisp::new().user(r#"(import [primitives [*]])
(defn main [] (bind (select [(select :(Vec (IO Int)) []) (bind (sleep 200) (fn [_] (pure 7)))]) (fn [x] (pure (if (eq-i64 x 7) 7 91)))))
"#).timeout(Duration::from_secs(5));
    let out = cr.link_then_run("user.cl").output();
    assert_eq!(
        out.status.code(),
        Some(7),
        "link: {}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/10-io.md §10.12.8 — C-SELECT-EMPTY cancellable never at String.
#[test]
fn s126_empty_select_string_link() {
    let cr=Cranelisp::new().user(r#"(import [primitives [*]])
(defn main [] (bind (select [(select :(Vec (IO String)) []) (bind (sleep 200) (fn [_] (pure "winner")))]) (fn [x] (pure (if (str-eq x "winner") 7 91)))))
"#).timeout(Duration::from_secs(5));
    let out = cr.link_then_run("user.cl").output();
    assert_eq!(
        out.status.code(),
        Some(7),
        "link: {}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/10-io.md §10.12.8 — C-SELECT-EMPTY cancellable never at Int.
#[test]
fn s126_empty_select_int_repl() {
    let cr=Cranelisp::new().user(r#"(import [primitives [*]])
(defn main [] (bind (select [(select :(Vec (IO Int)) []) (bind (sleep 200) (fn [_] (pure 7)))]) (fn [x] (pure (if (eq-i64 x 7) 7 91)))))
"#).timeout(Duration::from_secs(5));
    let out = cr.stdin("(main)\n").output();
    out.assert_ok()
        .assert_stdout_contains(":primitives/Int 7\n");
}

// spec: spec/10-io.md §10.12.8 — C-SELECT-EMPTY cancellable never at String.
#[test]
fn s126_empty_select_string_repl() {
    let cr=Cranelisp::new().user(r#"(import [primitives [*]])
(defn main [] (bind (select [(select :(Vec (IO String)) []) (bind (sleep 200) (fn [_] (pure "winner")))]) (fn [x] (pure (if (str-eq x "winner") 7 91)))))
"#).timeout(Duration::from_secs(5));
    let out = cr.stdin("(main)\n").output();
    out.assert_ok()
        .assert_stdout_contains(":primitives/Int 7\n");
}
