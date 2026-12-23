use super::e2e::{CrOutput, Cranelisp, PreludeVariant, Stage::*};

fn bare() -> Cranelisp {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .expects_exit_without_reading_stdin()
        .timeout(std::time::Duration::from_secs(20))
}
fn text(o: &CrOutput) -> String {
    format!("{}{}", o.stdout, o.stderr)
}
fn value(t: &str, n: i32) -> bool {
    ::regex::Regex::new(&format!(r"(?m)(?:^|> ):primitives/Int {n}\r?$"))
        .unwrap()
        .is_match(t)
}
fn clean(t: &str) -> bool {
    !["error", "Cannot evaluate", "panicked", "unknown command"]
        .iter()
        .any(|w| t.contains(w))
}
fn check(label: &str, ok: bool, o: &CrOutput) {
    eprintln!("{} {label}\n{}", if ok { "GREEN" } else { "RED" }, text(o));
    assert!(ok && o.status.success(), "{label}: {}", text(o));
}
const X: &str = "(import [y [yy]])\n(defn g [a] (yy))\n";
const Y: &str = "(defn yy [] 2)\n";
const CYCLIC_Y: &str = "(import [x [g]])\n(defn yy [] 2)\n";
const ENTRY: &str = "(import [x [g]])\n(defn k [] (g 4))\n(defn main [] (primitives/pure (k)))\n";

fn cy1(entry: &str, restart: bool) {
    let mut cr = bare().file("x.cl", X).file("y.cl", Y);
    cr = match entry {
        "null" => cr.user("(import [x []])\n"),
        "unrelated" => cr.user("(defn q [] 1)\n"),
        _ => cr,
    };
    let out = cr.staged_output(&[
        Line("(x/g 4)"),
        Write("y.cl", CYCLIC_Y.as_bytes()),
        Line("/sh true"),
        Line("777"),
        Write("y.cl", Y.as_bytes()),
        Line("/sh true"),
        Line("(x/g 4)"),
    ]);
    let (_, after) = out
        .stdout
        .split_once(":primitives/Int 2")
        .expect("CY1 setup must answer 2");
    if restart {
        let next = out
            .run_again()
            .file("y.cl", CYCLIC_Y)
            .stdin("777\n/quit\n")
            .output();
        check(
            &format!("CY1 {entry} restart does not load the unreachable cycle"),
            clean(&text(&next)) && value(&next.stdout, 777),
            &next,
        );
        return;
    }
    let before_mend = after.split("[updated: y.cl]").next().unwrap_or(after);
    check(
        &format!("CY1 {entry} one cycle-member report, lock, mend"),
        before_mend.matches("circular dependency detected").count() == 1
            && (before_mend.contains("[errors: y.cl]")
                || (entry == "none" && before_mend.contains("[errors: x.cl]")))
            && before_mend.contains("Cannot evaluate")
            && !value(before_mend, 777)
            && after
                .rsplit_once("[updated: y.cl]")
                .is_some_and(|(_, t)| value(t, 2) && !t.contains("Cannot evaluate")),
        &out,
    );
}

fn cy2(depth: usize, mode: &str, cached: bool) {
    let mut cr = bare().file("x.cl", X).file("y.cl", Y);
    let entry = if depth == 1 {
        ENTRY
    } else {
        cr = cr.file("bridge.cl", "(import [x [g]])\n(defn h [] (g 4))\n");
        "(import [bridge [h]])\n(defn k [] (h))\n(defn main [] (primitives/pure (k)))\n"
    };
    cr = cr.user(entry);
    if cached {
        let warm = cr.stdin("(k)\n/quit\n").output();
        check(
            "CY2 cache setup",
            clean(&text(&warm)) && value(&warm.stdout, 2),
            &warm,
        );
        cr = warm.run_again().env("CRANELISP_MODULE_TRACE", "1");
    }
    let out = if mode == "save" {
        cr.staged_output(&[
            Line("(k)"),
            Write("y.cl", CYCLIC_Y.as_bytes()),
            Line("/sh true"),
            Line("777"),
        ])
    } else {
        cr = cr.file("y.cl", CYCLIC_Y);
        match mode {
            "run" => cr.run("user.cl").output(),
            "link" => cr.link("user.cl").output(),
            _ => cr.stdin("777\n/quit\n").output(),
        }
    };
    let t = text(&out);
    let diagnostics = t
        .lines()
        .filter(|l| l.contains("error") || l.contains("cycle") || l.contains("Cannot evaluate"))
        .collect::<Vec<_>>()
        .join("\n");
    let located =
        ::regex::Regex::new(r"(?:x\.cl:\d+:\d+|module error in [^\n]*x\.cl: at \d+\.\.\d+)")
            .unwrap()
            .is_match(&t);
    let mut ok = diagnostics.contains("circular dependency detected")
        && !diagnostics.contains("user.cl")
        && located;
    if mode == "run" || mode == "link" {
        ok &= out.status.code() == Some(1);
        eprintln!(
            "{} CY2 depth={depth} {mode} cached={cached}\n{t}",
            if ok { "GREEN" } else { "RED" }
        );
        assert!(ok, "CY2: {t}");
    } else {
        let lock = "Cannot evaluate: the session is locked while these files have errors:\n  x.cl — is on the cycle x -> y -> x, which cannot compile; save x.cl or y.cl so that the cycle is gone";
        check(
            &format!("CY2 depth={depth} {mode} cached={cached} full lock text"),
            ok && t.contains("[errors: x.cl]") && t.contains(lock) && !value(&t, 777),
            &out,
        );
    }
}

fn cy3(size: usize, member: &str, startup: bool, file: bool, cached: bool) {
    let y = if size == 2 {
        Y
    } else {
        "(import [z [zz]])\n(defn yy [] (zz))\n"
    };
    let mut cr = bare()
        .file("x.cl", X)
        .file("y.cl", y)
        .file("z.cl", "(defn zz [] 2)\n");
    if file {
        cr = cr.user(ENTRY);
    }
    if cached {
        let warm = cr
            .stdin(if file {
                "(k)\n/quit\n"
            } else {
                "(x/g 4)\n/quit\n"
            })
            .output();
        check(
            "CY3 cache setup",
            clean(&text(&warm)) && value(&warm.stdout, 2),
            &warm,
        );
        cr = warm.run_again().env("CRANELISP_MODULE_TRACE", "1");
    }
    let closing = if size == 2 { "y.cl" } else { "z.cl" };
    let closed = if size == 2 {
        CYCLIC_Y
    } else {
        "(import [x [g]])\n(defn zz [] 2)\n"
    };
    let fixed = match member {
        "x" => "(defn g [a] 2)\n",
        "y" => Y,
        _ => "(defn zz [] 2)\n",
    };
    let path = format!("{member}.cl");
    let call = if file { "(k)" } else { "(x/g 4)" };
    let mut stages = vec![];
    if startup {
        cr = cr.file(closing, closed);
        if !file {
            cr = cr.cli_flag("x.cl");
        }
    } else {
        stages.extend([
            Line(call),
            Write(closing, closed.as_bytes()),
            Line("/sh true"),
        ]);
    }
    stages.extend([
        Line("777"),
        Write(&path, fixed.as_bytes()),
        Line("/sh true"),
        Line(call),
    ]);
    let out = cr.staged_output(&stages);
    let t = text(&out);
    let (before, after) = t
        .rsplit_once(&format!("[updated: {path}]"))
        .unwrap_or((&t, ""));
    check(
        &format!(
            "CY3 size={size} mend={member} startup={startup} file={file} cached={cached} lock setup"
        ),
        before.contains("circular dependency detected")
            && before.contains("Cannot evaluate")
            && !value(before, 777),
        &out,
    );
    check(
        &format!(
            "CY3 size={size} mend={member} startup={startup} file={file} cached={cached} release and answer"
        ),
        value(after, 2) && !after.contains("Cannot evaluate"),
        &out,
    );
}

fn rl5(kind: &str, restore: bool) {
    let own = kind == "own-save";
    let startup = kind.starts_with("startup");
    let control = kind == "control";
    let initial = "(import [m [h]])\n(defn k [] (h))\n";
    let failed = "(import [m [h new]])\n(defn k [] (new))\n";
    let cr = bare()
        .file(
            "m.cl",
            if startup {
                "(defn h []"
            } else {
                "(defn h [] 1)\n"
            },
        )
        .user(initial);
    let mut stages = vec![];
    if !startup {
        stages.push(Line("(k)"));
        stages.push(Observe(rl5_hold_source));
        if own {
            stages.extend([Write("user.cl", failed.as_bytes()), Line("/sh true")]);
        } else {
            stages.extend([Write("m.cl", b"(defn h []"), Line("/sh true")]);
        }
    }
    if kind == "startup-again" {
        stages.extend([Write("m.cl", b"(defn h [] 1 "), Line("/sh true")]);
    }
    stages.push(Line("777"));
    if !control {
        stages.push(Remove("user.cl"));
        stages.push(Line("/sh true"));
        if !startup {
            stages.push(Observe(rl5_replaced_whole_source));
        }
    }
    stages.extend([
        Write("m.cl", b"(defn h [] 1)\n(defn new [] 1)\n"),
        Line("/sh true"),
        Line("(k)"),
    ]);
    if restore && !control {
        stages.extend([
            Write(
                "user.cl",
                if own {
                    failed.as_bytes()
                } else {
                    initial.as_bytes()
                },
            ),
            Line("/sh true"),
            Line("(k)"),
        ]);
    }
    let out = cr.staged_output(&stages);
    let t = text(&out);
    assert!(
        t.contains("Cannot evaluate") && !value(&t, 777),
        "RL5 must reach its initial lock: {t}"
    );
    let prompts = ::regex::Regex::new(r"\d+\+\d+ms; \S+> ").unwrap();
    let after = prompts
        .split(&out.stdout)
        .filter(|t| !t.trim().is_empty())
        .last()
        .unwrap_or("");

    check(
        &format!("RL5 {kind} restore={restore}"),
        if startup && !restore {
            after.contains("undefined variable: k")
                && !after.contains("Cannot evaluate")
                && t.matches("user.cl is missing and never compiled; nothing was kept")
                    .count()
                    == 1
        } else {
            value(after, 1) && !after.contains("Cannot evaluate")
        },
        &out,
    );
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY1: one report and lock on a saved cycle, clean unreachable restart.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy1_null_save() {
    cy1("null", false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY1: one report and lock on a saved cycle, clean unreachable restart.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy1_null_restart_control() {
    cy1("null", true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY1: one report and lock on a saved cycle, clean unreachable restart.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy1_unrelated_save() {
    cy1("unrelated", false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY1: one report and lock on a saved cycle, clean unreachable restart.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy1_unrelated_restart_control() {
    cy1("unrelated", true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY1: one report and lock on a saved cycle, clean unreachable restart.
#[test]
fn s130_cy1_none_save() {
    cy1("none", false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY1: one report and lock on a saved cycle, clean unreachable restart.
#[test]
fn s130_cy1_none_restart_control() {
    cy1("none", true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth1_save_fresh() {
    cy2(1, "save", false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth1_save_cached() {
    cy2(1, "save", true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth1_start_fresh() {
    cy2(1, "start", false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth1_start_cached() {
    cy2(1, "start", true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth1_run_fresh() {
    cy2(1, "run", false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth1_run_cached() {
    cy2(1, "run", true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth1_link_fresh() {
    cy2(1, "link", false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth1_link_cached() {
    cy2(1, "link", true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth2_save_fresh() {
    cy2(2, "save", false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth2_save_cached() {
    cy2(2, "save", true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth2_start_fresh() {
    cy2(2, "start", false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth2_start_cached() {
    cy2(2, "start", true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth2_run_fresh() {
    cy2(2, "run", false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth2_run_cached() {
    cy2(2, "run", true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth2_link_fresh() {
    cy2(2, "link", false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY2: cycle member owns report, position and remedy.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy2_depth2_link_cached() {
    cy2(2, "link", true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_x_save_no_file_fresh() {
    cy3(2, "x", false, false, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_x_save_no_file_cached() {
    cy3(2, "x", false, false, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_x_save_file_fresh() {
    cy3(2, "x", false, true, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_x_save_file_cached() {
    cy3(2, "x", false, true, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_x_start_no_file_fresh() {
    cy3(2, "x", true, false, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_x_start_no_file_cached() {
    cy3(2, "x", true, false, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_x_start_file_fresh() {
    cy3(2, "x", true, true, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_x_start_file_cached() {
    cy3(2, "x", true, true, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_y_save_no_file_fresh() {
    cy3(2, "y", false, false, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_y_save_no_file_cached() {
    cy3(2, "y", false, false, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_y_save_file_fresh() {
    cy3(2, "y", false, true, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_y_save_file_cached() {
    cy3(2, "y", false, true, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_y_start_no_file_fresh() {
    cy3(2, "y", true, false, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_y_start_no_file_cached() {
    cy3(2, "y", true, false, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_y_start_file_fresh() {
    cy3(2, "y", true, true, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_2_mend_y_start_file_cached() {
    cy3(2, "y", true, true, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_x_save_no_file_fresh() {
    cy3(3, "x", false, false, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_x_save_no_file_cached() {
    cy3(3, "x", false, false, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_x_save_file_fresh() {
    cy3(3, "x", false, true, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_x_save_file_cached() {
    cy3(3, "x", false, true, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_x_start_no_file_fresh() {
    cy3(3, "x", true, false, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_x_start_no_file_cached() {
    cy3(3, "x", true, false, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_x_start_file_fresh() {
    cy3(3, "x", true, true, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_x_start_file_cached() {
    cy3(3, "x", true, true, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_y_save_no_file_fresh() {
    cy3(3, "y", false, false, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_y_save_no_file_cached() {
    cy3(3, "y", false, false, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_y_save_file_fresh() {
    cy3(3, "y", false, true, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_y_save_file_cached() {
    cy3(3, "y", false, true, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_y_start_no_file_fresh() {
    cy3(3, "y", true, false, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_y_start_no_file_cached() {
    cy3(3, "y", true, false, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_y_start_file_fresh() {
    cy3(3, "y", true, true, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_y_start_file_cached() {
    cy3(3, "y", true, true, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_z_save_no_file_fresh() {
    cy3(3, "z", false, false, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_z_save_no_file_cached() {
    cy3(3, "z", false, false, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_z_save_file_fresh() {
    cy3(3, "z", false, true, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_z_save_file_cached() {
    cy3(3, "z", false, true, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_z_start_no_file_fresh() {
    cy3(3, "z", true, false, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_z_start_no_file_cached() {
    cy3(3, "z", true, false, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_z_start_file_fresh() {
    cy3(3, "z", true, true, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — CY3: mending any member releases a two- or three-member cycle.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_cy3_3_mend_z_start_file_cached() {
    cy3(3, "z", true, true, true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — RL5: the next turn replaces a deleted file from the whole retained text, including while locked.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_rl5_waiting_mended() {
    rl5("waiting", false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — RL5: the next turn replaces a deleted file from the whole retained text, including while locked.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_rl5_waiting_restored() {
    rl5("waiting", true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — RL5: the next turn replaces a deleted file from the whole retained text, including while locked.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_rl5_own_save_mended() {
    rl5("own-save", false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — RL5: the next turn replaces a deleted file from the whole retained text, including while locked.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_rl5_own_save_restored() {
    rl5("own-save", true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — RL5: the next turn replaces a deleted file from the whole retained text, including while locked.
#[test]
fn s130_rl5_startup_mended() {
    rl5("startup", false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — RL5: the next turn replaces a deleted file from the whole retained text, including while locked.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_rl5_startup_restored() {
    rl5("startup", true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — RL5: the next turn replaces a deleted file from the whole retained text, including while locked.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_rl5_control_mended() {
    rl5("control", false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9; spec/08-modules.md §8.10.2 — RL5: the next turn replaces a deleted file from the whole retained text, including while locked.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_rl5_control_restored() {
    rl5("control", true);
}

fn cycle_control(kind: &str, mode: &str) {
    let mut cr = bare();
    let entry = match kind {
        "diamond" => {
            cr = cr
                .file("leaf.cl", "(defn v [] 1)\n")
                .file("a.cl", "(import [leaf [v]])\n(defn a [] (v))\n")
                .file("b.cl", "(import [leaf [v]])\n(defn b [] (v))\n");
            "(import [a [a] b [b]])\n(defn k [] (primitives/add-i64 (a) (b)))\n(defn main [] (primitives/pure (k)))\n"
        }
        "self" => {
            cr = cr.file("x.cl", "(import [x [g]])\n(defn g [] 2)\n");
            "(import [x [g]])\n(defn k [] (g))\n(defn main [] (primitives/pure (k)))\n"
        }
        "entry-member" => {
            cr = cr.file("x.cl", "(import [user [k]])\n(defn g [] 2)\n");
            "(import [x [g]])\n(defn k [] (g))\n(defn main [] (primitives/pure (k)))\n"
        }
        _ => {
            cr = cr.file("x.cl", X).file("y.cl", Y);
            ENTRY
        }
    };
    cr = cr.user(entry);
    let out = match mode {
        "run" => cr.run("user.cl").output(),
        "link" => cr.link_then_run("user.cl").output(),
        _ => cr.stdin("(k)\n/quit\n").output(),
    };
    let t = text(&out);
    let cycle = kind == "self" || kind == "entry-member";
    let ok = if cycle {
        t.contains("circular dependency detected")
            && t.contains(if kind == "self" { "x -> x" } else { "user" })
            && if mode == "start" {
                t.contains("Cannot evaluate")
            } else {
                out.status.code() == Some(1)
            }
    } else {
        clean(&t)
            && if mode == "start" {
                value(&t, 2)
            } else {
                out.status.code() == Some(2)
            }
    };
    eprintln!(
        "{} cycle control {kind} {mode}\n{t}",
        if ok { "GREEN" } else { "RED" }
    );
    assert!(ok, "cycle control {kind} {mode}: {t}");
}

// spec: spec/08-modules.md §8.10.2; repl/spec/14-file-watching.md §14.5 — cycle control: acyclic, run.
#[test]
fn s130_cycle_control_acyclic_run() {
    cycle_control("acyclic", "run");
}

// spec: spec/08-modules.md §8.10.2; repl/spec/14-file-watching.md §14.5 — cycle control: acyclic, link.
#[test]
fn s130_cycle_control_acyclic_link() {
    cycle_control("acyclic", "link");
}

// spec: spec/08-modules.md §8.10.2; repl/spec/14-file-watching.md §14.5 — cycle control: acyclic, start.
#[test]
fn s130_cycle_control_acyclic_start() {
    cycle_control("acyclic", "start");
}

// spec: spec/08-modules.md §8.10.2; repl/spec/14-file-watching.md §14.5 — cycle control: diamond, run.
#[test]
fn s130_cycle_control_diamond_run() {
    cycle_control("diamond", "run");
}

// spec: spec/08-modules.md §8.10.2; repl/spec/14-file-watching.md §14.5 — cycle control: diamond, link.
#[test]
fn s130_cycle_control_diamond_link() {
    cycle_control("diamond", "link");
}

// spec: spec/08-modules.md §8.10.2; repl/spec/14-file-watching.md §14.5 — cycle control: diamond, start.
#[test]
fn s130_cycle_control_diamond_start() {
    cycle_control("diamond", "start");
}

// spec: spec/08-modules.md §8.10.2; repl/spec/14-file-watching.md §14.5 — cycle control: self, run.
#[test]
fn s130_cycle_control_self_run() {
    cycle_control("self", "run");
}

// spec: spec/08-modules.md §8.10.2; repl/spec/14-file-watching.md §14.5 — cycle control: self, link.
#[test]
fn s130_cycle_control_self_link() {
    cycle_control("self", "link");
}

// spec: spec/08-modules.md §8.10.2; repl/spec/14-file-watching.md §14.5 — cycle control: self, start.
#[test]
fn s130_cycle_control_self_start() {
    cycle_control("self", "start");
}

// spec: spec/08-modules.md §8.10.2; repl/spec/14-file-watching.md §14.5 — cycle control: entry-member, run.
#[test]
fn s130_cycle_control_entry_member_run() {
    cycle_control("entry-member", "run");
}

// spec: spec/08-modules.md §8.10.2; repl/spec/14-file-watching.md §14.5 — cycle control: entry-member, link.
#[test]
fn s130_cycle_control_entry_member_link() {
    cycle_control("entry-member", "link");
}

// spec: spec/08-modules.md §8.10.2; repl/spec/14-file-watching.md §14.5 — cycle control: entry-member, start.
#[test]
fn s130_cycle_control_entry_member_start() {
    cycle_control("entry-member", "start");
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9 — RL5: a never-compiled missing entry opens empty with one notice.
#[test]
fn s130_rl5_second_startup_opens_empty_with_notice() {
    rl5("startup-again", false);
}

fn rl5_hold_source(root: &std::path::Path) -> Result<(), String> {
    std::fs::copy(root.join("user.cl"), root.join("rl5-held.cl"))
        .map(|_| ())
        .map_err(|e| e.to_string())
}
fn rl5_replaced_whole_source(root: &std::path::Path) -> Result<(), String> {
    let held = std::fs::read(root.join("rl5-held.cl")).map_err(|e| e.to_string())?;
    let replaced = std::fs::read(root.join("user.cl"))
        .map_err(|e| format!("RL5 file was not replaced after the next turn: {e}"))?;
    if held == replaced {
        Ok(())
    } else {
        Err(format!(
            "RL5 next turn must replace the complete retained text: held={held:?}, replaced={replaced:?}"
        ))
    }
}
