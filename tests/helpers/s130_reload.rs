use super::e2e::{Cranelisp, PreludeVariant, Stage::*};
fn bare() -> Cranelisp {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .timeout(std::time::Duration::from_secs(20))
}
fn good(o: &super::e2e::CrOutput, n: i32) -> bool {
    o.status.success()
        && o.stdout.contains(&format!(":primitives/Int {n}"))
        && !format!("{}{}", o.stdout, o.stderr)
            .to_lowercase()
            .contains("error")
}
fn rl3(file: bool) {
    let cr = if file {
        bare().user("; retained note\n(defn old [] 8)\n")
    } else {
        bare()
    };
    let o = cr
        .file("m.cl", "(defn h [] 1)\n")
        .stdin("(mod ii (defn c [] 9))\n(import [m [h]])\n(defn k [] 7)\n(k)\n/quit\n")
        .output();
    assert!(good(&o, 7), "setup: {}{}", o.stdout, o.stderr);
    let saved = if o.tmp_exists("user.cl") {
        o.read_tmp("user.cl")
    } else {
        String::new()
    };
    assert!(
        saved.contains("(mod ii")
            && saved.contains("(defn k [] 7)")
            && (!file || saved.contains("; retained note")),
        "RL3 file={file}: {saved:?}\n{}{}",
        o.stdout,
        o.stderr
    );
    let reloaded = o.run_again().staged_output(&[
        Line("(k)"),
        Write("m.cl", b"(defn h [] 2)\n"),
        LineUntilOutput("/sh true", "[updated: m.cl]"),
        Line("(k)"),
    ]);
    assert!(
        good(&reloaded, 7)
            && reloaded
                .stdout
                .rsplit_once("[updated: m.cl]")
                .is_some_and(|(_, t)| t.contains(":primitives/Int 7")),
        "reload: {}{}",
        reloaded.stdout,
        reloaded.stderr
    );
    let next = reloaded
        .run_again()
        .stdin("(k)\n(user.ii/c)\n/quit\n")
        .output();
    assert!(
        good(&next, 7) && good(&next, 9),
        "restart: {}{}",
        next.stdout,
        next.stderr
    );
}
// spec: repl/spec/15-session-persistence.md §15.1; spec/08-modules.md §8.2.2 — RL3: inline module without a parent file saves its declaration and later definitions.
// defect: class=partial-record-update locus=src/save.rs found=S130 owner=/dev
#[test]
fn s130_rl3_inline_mod_without_file_saves_and_restarts() {
    rl3(false);
}
// spec: repl/spec/15-session-persistence.md §15.1 — RL3: inline module with a parent file preserves text and later definitions.
// defect: class=partial-record-update locus=src/save.rs found=S130 owner=/dev
#[test]
fn s130_rl3_inline_mod_with_file_saves_and_restarts() {
    rl3(true);
}

const HOLDER: &str = "(import [m [h]])\n(deftype Token MkToken)\n(deftrait T (v [self] primitives/Int))\n(impl T Token (defn v [x] 5))\n(defmacro seven [] (macros/SexpInt 7))\n(defn k [] (primitives/add-i64 (h) 1))\n";
fn rl4(cached: bool, prompt: bool, enter: bool, incompatible: bool) {
    let mut cr = bare().file("m.cl", "(defn h [] 1)\n");
    let name = if prompt { "user.cl" } else { "holder.cl" };
    cr = cr.file(name, HOLDER);
    if cached {
        let first = cr
            .stdin(if prompt {
                "(k)\n/quit\n"
            } else {
                "(holder/k)\n/quit\n"
            })
            .output();
        assert!(
            good(&first, 2),
            "cache setup: {}{}",
            first.stdout,
            first.stderr
        );
        cr = first.run_again().env("CRANELISP_MODULE_TRACE", "1");
    }
    let load = if prompt { "(k)" } else { "(holder/k)" };
    let call = if prompt || enter { "(k)" } else { "(holder/k)" };
    let mut stages = vec![Line(load), Remove(name)];
    if enter {
        stages.push(Line("/mod holder"));
    } else {
        stages.extend([
            Write(
                "m.cl",
                if incompatible {
                    b"(defn h [] \"s\")\n".as_slice()
                } else {
                    b"(defn h [] 2)\n".as_slice()
                },
            ),
            LineUntilOutput("/sh true", "[updated: m.cl]"),
        ]);
    }
    stages.push(Line(call));
    if incompatible {
        stages.extend([
            Write("m.cl", b"(defn h [] 1)\n"),
            LineUntilOutput("/sh true", "[updated: m.cl]"),
            Line(call),
        ]);
    } else {
        if !prompt && !enter {
            stages.push(Line("/mod holder"));
        }
        stages.extend([
            Line("(v MkToken)"),
            Line("(seven)"),
            Line("(defn next [] 8)"),
        ]);
    }
    let o = cr.staged_output(&stages);
    if cached {
        let module = if prompt { "m" } else { "holder" };
        assert!(
            o.stderr
                .contains(&format!("cache hit (.meta valid) for {module}")),
            "not cached: {}",
            o.stderr
        );
        if prompt {
            assert!(
                !o.stderr.contains("cache hit (.meta valid) for user"),
                "the entry must compile from its file: {}",
                o.stderr
            );
        }
    }
    if incompatible {
        assert!(
            o.stdout.contains("Cannot evaluate")
                && o.status.success()
                && o.stdout
                    .rsplit_once("[updated: m.cl]")
                    .is_some_and(|(_, t)| t.contains(":primitives/Int 2")),
            "RL4 incompatible: {}{}",
            o.stdout,
            o.stderr
        );
    } else {
        assert!(
            good(&o, if enter { 2 } else { 3 }) && good(&o, 5) && good(&o, 7),
            "RL4 cached={cached} prompt={prompt} enter={enter}: {}{}",
            o.stdout,
            o.stderr
        );
        let saved = o.read_tmp(name);
        for word in [
            "deftype Token",
            "deftrait T",
            "impl T Token",
            "defmacro seven",
            "defn k",
            "defn next",
        ] {
            assert!(saved.contains(word), "lost {word}: {saved}");
        }
    }
}
// spec: repl/spec/14-file-watching.md §14.9 — RL4: deleted prompt file retains live definitions through reload.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_rl4_deleted_prompt_file_rebuilds_and_saves_whole() {
    rl4(false, true, false, false);
}
// spec: repl/spec/14-file-watching.md §14.9 — RL4: deleted dependent file retains every definition, fresh.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_rl4_deleted_dependent_fresh() {
    rl4(false, false, false, false);
}
// spec: repl/spec/14-file-watching.md §14.9 — RL4: deleted dependent file retains every definition, cached.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_rl4_deleted_dependent_cached() {
    rl4(true, false, false, false);
}
// spec: repl/spec/14-file-watching.md §14.9; repl/spec/03-slash-commands.md §3.9 — RL4: entering cached module with deleted file keeps its definitions.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_rl4_mod_cached_deleted_module() {
    rl4(true, false, true, false);
}
// spec: repl/spec/14-file-watching.md §14.5, §14.9 — RL4: incompatible kept definition locks, then recovers.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_rl4_deleted_file_incompatible_definition_recovers() {
    rl4(false, true, false, true);
}
// spec: repl/spec/14-file-watching.md §14.9 — RL4: deleted cached prompt file retains every definition.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_rl4_deleted_prompt_cached() {
    rl4(true, true, false, false);
}
// spec: repl/spec/14-file-watching.md §14.5, §14.9 — RL4: incompatible cached dependent locks, then recovers.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_rl4_deleted_cached_incompatible_recovers() {
    rl4(true, false, false, true);
}
// spec: repl/spec/14-file-watching.md §14.5, §14.9 — RL4: incompatible fresh dependent locks, then recovers.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_rl4_deleted_fresh_incompatible_recovers() {
    rl4(false, false, false, true);
}
