//! DQ-2 condition 30: a code turn waits for a declared child's macro work.

mod helpers;

use helpers::e2e::{Cranelisp, repl_output_lines};
use std::time::Duration;

const P: &str = r#"
(import [primitives [*]])
(import [work [compute]])
(mod c)
(defn x [] 41)
(defmacro m [] (macros/SexpInt (compute)))
"#;

// Macro clauses cannot call ordinary definitions in their own module.
// The serial heap-work prefix keeps the clause active before its sparks start;
// otherwise DQ-1 can drain already-live sparks before the first snapshot.
const WORK: &str = r#"
(import [primitives [*]])
(defn work [n acc]
  (if (le-i64 n 0) (loop-work 150000 acc) (work-next (sub-i64 n 1) acc)))
(defn work-next [n acc]
  (if (le-i64 n 0) (loop-work 150000 acc) (work (sub-i64 n 1) acc)))
(defn loop-work [n acc]
  (if (le-i64 n 0) acc
    (loop-work (sub-i64 n 1) (add-i64 acc (str-len (str-concat "a" "b"))))))
(defn compute-seeded [seed]
  (let [a (work 3 seed) b (work 3 seed)] (add-i64 a b)))
(defn compute [] (compute-seeded (loop-work 100000 0)))
"#;

fn child_load_session(child: &str, expected: &str) {
    let out = Cranelisp::new()
        .file("p.cl", P)
        .file("work.cl", WORK)
        .file("p/c.cl", child)
        .timeout(Duration::from_secs(20))
        .stdin("(p/x)\n/mem\n/sh sleep 3\n/mem\n(p.c/y)\n/quit\n")
        .output()
        .assert_ok()
        .assert_stderr_empty()
        .assert_stdout_does_not_contain("Error:");
    let lines = repl_output_lines(&out.stdout);
    let values: Vec<_> = lines.iter().filter(|line| line.starts_with(':')).collect();
    assert_eq!(
        values,
        [":primitives/Int 41", expected],
        "reachability: {}",
        out.stdout
    );
    let live: Vec<_> = lines
        .iter()
        .filter(|line| line.starts_with("; live:"))
        .collect();
    let counts: Vec<_> = lines
        .iter()
        .filter(|line| line.starts_with("; allocs:"))
        .collect();
    assert_eq!(live.len(), 2, "{}", out.stdout);
    assert_eq!(counts.len(), 2, "{}", out.stdout);
    eprintln!("snapshots: {live:?} {counts:?}");
    assert_eq!(
        (live[0], counts[0]),
        (live[1], counts[1]),
        "condition 30: the first snapshot must already be settled\n{}",
        out.stdout
    );
}

// spec: spec/09-macros.md §9.3; repl/spec/03-slash-commands.md §3.7;
// design/int/int.md §7.1 — condition 30a, no load in flight at execution.
// The repaired scheduler gate is now named wait_execution_ready.
// defect: class=shared-state-write-race locus=src/scheduler.rs::wait_cached_loads_settled found=S126 owner=/dev fixed=S126/fe06faba
#[test]
fn s126_declared_child_macro_mem_is_settled_before_code_turn_returns() {
    child_load_session(
        "(import [super [m]])\n(defn y [] (m))\n",
        ":primitives/Int 1000000",
    );
}

// spec: repl/spec/03-slash-commands.md §3.7; design/int/int.md §7.1 —
// condition 30b, idle commands do not move a settled snapshot's counters.
#[test]
fn s126_declared_child_without_macro_mem_does_not_move_while_idle() {
    child_load_session("(defn y [] 7)\n", ":primitives/Int 7");
}
