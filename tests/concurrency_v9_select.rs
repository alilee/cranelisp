//! Empty-select cancellation and unarmed-suspend evidence.
#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::{CrError, Cranelisp};
use std::time::Duration;

/// The `poll-pool` fixture platform (Chunk-A; `concurrency_fanout.rs`).
const POLL_PLATFORM: &str = "poll-pool";
/// A poll-shape fixture that returns Pending with no readiness source.
const POLL_UNARMED: &str = "poll-no-interest";

// spec: design/intrinsics/reactor.md §8 — an unarmed Pending trips within the 5 s child limit.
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
        .env_remove("CRANELISP_DRIVE_MODE")
        .env_remove("CRANELISP_REACTOR_BACKSTOP_MS")
        .use_workspace_platforms()
        .file("user.cl", &prog)
        .run("user.cl")
        .timeout(Duration::from_secs(5))
        .try_output();
    let out = match res {
        Ok(o) => o,
        Err(CrError::Timeout(d)) => panic!(
            "an unarmed suspend must trip the deadlock detector PROMPTLY \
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
         with no armed interest …', reactor.md §8.2).\ncombined:\n{lc}"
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

// spec: spec/10-io.md §10.12.8; design/intrinsics/reactor.md §8 — LW1, no default IO deadline in any mode.
// defect: class=check-domain-overreach locus=cranelisp-intrinsics::reactor::block_on_reactor found=S130 owner=/dev
#[test]
fn s130_lw1_long_wait_has_no_default_limit() {
    use helpers::e2e::PreludeVariant;
    // The retired oneshot selector must not restore a default deadline. All four
    // waits run together; each owns a separate project and a 45 s child limit.
    let children: Vec<_> = ["run", "link", "repl", "retired oneshot control"]
        .into_iter()
        .map(|mode| {
            std::thread::spawn(move || {
                let body =
                    "(primitives/bind (primitives/sleep 31000) (fn [_] (primitives/pure 7)))";
                let mut cr = Cranelisp::new()
                    .with_prelude(PreludeVariant::None)
                    .env_remove("CRANELISP_DRIVE_MODE")
                    .env_remove("CRANELISP_REACTOR_BACKSTOP_MS")
                    .timeout(Duration::from_secs(45));
                if mode == "retired oneshot control" {
                    cr = cr.env("CRANELISP_DRIVE_MODE", "oneshot");
                }
                let out = match mode {
                    "repl" => cr.stdin(&format!("{body}\n8\n/quit\n")).output(),
                    "link" => cr
                        .user(&format!("(defn main [] {body})\n"))
                        .link_then_run("user.cl")
                        .output(),
                    _ => cr
                        .user(&format!("(defn main [] {body})\n"))
                        .run("user.cl")
                        .output(),
                };
                let text = format!("{}{}", out.stdout, out.stderr);
                eprintln!("LW1 {mode}: status={}\n{text}", out.status);
                let valid = if mode == "repl" {
                    out.status.success()
                        && text.contains(":primitives/Int 7\n")
                        && text.contains(":primitives/Int 8\n")
                        && text.find(":primitives/Int 7\n") < text.find(":primitives/Int 8\n")
                } else {
                    out.status.code() == Some(7)
                };
                if valid && !text.contains("backstop") {
                    None
                } else {
                    Some(format!(
                        "{mode}: expected completed wait with 7 and no backstop, status={}\n{text}",
                        out.status
                    ))
                }
            })
        })
        .collect();
    let failures: Vec<_> = children
        .into_iter()
        .filter_map(|child| child.join().expect("wait child thread"))
        .collect();
    assert!(failures.is_empty(), "{failures:#?}");
}
