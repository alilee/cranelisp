//! R-SUBSTR: a Unicode substring call must leave the process able to finish.

mod helpers;

use helpers::e2e::{CrOutput, Cranelisp, PreludeVariant};

fn substring_output(n: i32, mode: &str) -> CrOutput {
    let compiler = Cranelisp::new().with_prelude(PreludeVariant::None);
    if mode == "repl" {
        return compiler
            .repl()
            .stdin(&format!("(primitives/substring \"é\" 0 {n})\n7\n"))
            .output();
    }
    let compiler = compiler.user(&format!(
        "(defn main [] (let [r (primitives/substring \"é\" 0 {n})] (primitives/pure 7)))\n"
    ));
    match mode {
        "run" => compiler.run("user.cl").output(),
        "link" => compiler.link_then_run("user.cl").output(),
        _ => unreachable!(),
    }
}

fn assert_substring_completes(n: i32, mode: &str) {
    let out = substring_output(n, mode);
    let no_signal = out.status.code().is_some();
    let no_host_panic = !out.stderr.contains("panicked at");
    let result_delivered = if mode == "repl" {
        out.status.success() && out.stdout.contains(":primitives/Int 7\n")
    } else {
        out.status.code() == Some(7)
    };
    assert!(
        no_signal && no_host_panic && result_delivered,
        "{mode}, end={n}: no_signal={no_signal}, no_host_panic={no_host_panic}, \
         result_delivered={result_delivered}; status={}\nstdout:\n{}\nstderr:\n{}",
        out.status,
        out.stdout,
        out.stderr
    );
}

// The former byte-indexed host slice aborted inside a multibyte character.
// spec: spec/12-runtime.md §12.7 — primitives must not crash the process.
// defect: class=host-abort-in-primitive locus=crates/cranelisp-primitives/src/string.rs::str_substring found=S126 owner=/dev fixed=S126/57ce244a
#[test]
fn s126_substring_unicode_run_does_not_abort() {
    assert_substring_completes(1, "run");
}

// spec: spec/12-runtime.md §12.7 — primitives must not crash the process.
// defect: class=host-abort-in-primitive locus=crates/cranelisp-primitives/src/string.rs::str_substring found=S126 owner=/dev fixed=S126/57ce244a
#[test]
fn s126_substring_unicode_link_does_not_abort() {
    assert_substring_completes(1, "link");
}

// spec: spec/12-runtime.md §12.7 — a primitive call leaves the REPL usable.
// defect: class=host-abort-in-primitive locus=crates/cranelisp-primitives/src/string.rs::str_substring found=S126 owner=/dev fixed=S126/57ce244a
#[test]
fn s126_substring_unicode_repl_delivers_later_result() {
    assert_substring_completes(1, "repl");
}

// spec: spec/12-runtime.md §12.7 — control whose length runs past the end.
#[test]
fn s126_substring_unicode_run_boundary_control() {
    assert_substring_completes(2, "run");
}

// spec: spec/12-runtime.md §12.7 — control whose length runs past the end.
#[test]
fn s126_substring_unicode_link_boundary_control() {
    assert_substring_completes(2, "link");
}

// spec: spec/12-runtime.md §12.7 — control whose length runs past the end.
#[test]
fn s126_substring_unicode_repl_boundary_control() {
    assert_substring_completes(2, "repl");
}
