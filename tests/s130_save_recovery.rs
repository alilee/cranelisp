#![cfg(unix)]
mod helpers;

use helpers::e2e::{CrOutput, Cranelisp, PreludeVariant, Stage, Stage::*};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

const ENTRY: &str = "(import [m [h]])\n";
const GOOD: &str = "(defn h [] 1)\n";
const BAD: &str = "(defn h [] (missing))\n";

fn bare(workers: usize) -> Cranelisp {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .cli_flag("--priority-workers")
        .cli_flag(&workers.to_string())
        .timeout(Duration::from_secs(20))
}
fn text(o: &CrOutput) -> String {
    format!("{}{}", o.stdout, o.stderr)
}
fn value(t: &str, n: i32) -> bool {
    regex::Regex::new(&format!(r"(?m)(?:^|> ):primitives/Int {n}\r?$"))
        .unwrap()
        .is_match(t)
}
fn read_only(root: &Path) -> Result<(), String> {
    std::fs::set_permissions(root, std::fs::Permissions::from_mode(0o500))
        .map_err(|e| e.to_string())
}
fn writable(root: &Path) -> Result<(), String> {
    std::fs::set_permissions(root, std::fs::Permissions::from_mode(0o700))
        .map_err(|e| e.to_string())
}
struct Permissions(PathBuf, std::fs::Permissions);
impl Permissions {
    fn remember(root: PathBuf) -> Self {
        let mode = std::fs::metadata(&root).unwrap().permissions();
        Self(root, mode)
    }
}
impl Drop for Permissions {
    fn drop(&mut self) {
        if self.0.exists() {
            std::fs::set_permissions(&self.0, self.1.clone()).unwrap();
        }
    }
}

#[derive(Default)]
struct Evidence(Vec<String>);
impl Evidence {
    fn check(&mut self, label: &str, ok: bool, detail: &str) {
        eprintln!("{} {label}", if ok { "GREEN" } else { "RED" });
        if !ok {
            self.0.push(format!("{label}: {detail}"));
        }
    }
    fn finish(self) {
        assert!(self.0.is_empty(), "{}", self.0.join("\n\n"));
    }
}

fn v1(saves: usize, kind: &str, intervening: &str) {
    let mut evidence = Evidence::default();
    for workers in [1, 4] {
        let started = Instant::now();
        let (form, expression, parent_form) = match kind {
            "import" => ("(import [n [owed]])", "(owed)", "(import [n [owed]])"),
            "mod" => ("(mod jj (defn owed [] 7))", "(user.jj/owed)", "(mod jj)"),
            _ => ("(defn owed [] 7)", "(owed)", "(defn owed [] 7)"),
        };
        let cr = bare(workers)
            .user(ENTRY)
            .file("m.cl", GOOD)
            .file("n.cl", "(defn owed [] 7)\n")
            .file("user/seed.cl", "");
        let _permissions = Permissions::remember(cr.tmpdir_path());
        let mut stages = Vec::new();
        if saves >= 1 {
            stages.push(Line("(defn saved [] 5)"));
        }
        if saves >= 2 {
            stages.push(Line("(defn second [] 6)"));
        }
        stages.extend([Observe(read_only), Line(form)]);
        let parent = format!("{ENTRY}(defn editor [] 9)\n");
        match intervening {
            "dependency" => stages.extend([
                Write("m.cl", BAD.as_bytes()),
                LineUntilOutput("/sh true", "[errors: m.cl]"),
                Line("818181"),
                Observe(writable),
                Line("919191"),
                Write("m.cl", GOOD.as_bytes()),
                LineUntilOutput("/sh true", "[updated: m.cl]"),
            ]),
            "parent" => stages.extend([
                Write("user.cl", parent.as_bytes()),
                LineUntilOutput("/sh true", "[updated: user.cl]"),
                Observe(writable),
                Line("919191"),
            ]),
            _ => stages.extend([Observe(writable), Line("919191")]),
        }
        stages.push(Line(expression));
        if intervening == "parent" {
            stages.push(Line("(editor)"));
        }
        if saves >= 1 && intervening != "parent" {
            stages.push(Line("(saved)"));
        }
        if saves >= 2 && intervening != "parent" {
            stages.push(Line("(second)"));
        }
        let mut out = cr.staged_output(&stages);
        let transcript = text(&out);
        assert!(
            out.status.success()
                && transcript.contains("Error: failed to save")
                && transcript.contains("Permission denied"),
            "V1 must accept the form and fail its write: {transcript}"
        );
        if intervening == "dependency" {
            assert!(
                transcript.contains("Cannot evaluate")
                    && !value(&transcript, 818181)
                    && !value(&transcript, 919191),
                "V1 lock setup: {transcript}"
            );
        }
        let label = format!("V1 saves={saves} {kind} {intervening} workers={workers}");
        let saved = out.read_tmp("user.cl");
        // A user save may displace the debt, but only with §15.1's explicit warning.
        let unsaved = if kind == "definition" {
            "the definition is not saved"
        } else {
            "the declaration is not saved"
        };
        let warned = intervening == "parent"
            && saved == parent
            && transcript.contains(unsaved)
            && transcript.contains(
                "until saved, a reload from an existing backing file or a restart loses it.",
            )
            && value(&transcript, 9);
        let present = saved.contains(parent_form) && value(&transcript, 7);
        evidence.check(
            &format!("{label}: live and saved or explicit displacement"),
            present || warned,
            &format!("{transcript}\nfile={saved:?}"),
        );
        if saves >= 1 && intervening != "parent" {
            evidence.check(
                &format!("{label}: earlier save"),
                value(&transcript, 5) && saved.contains("(defn saved [] 5)"),
                &transcript,
            );
        }
        if saves >= 2 && intervening != "parent" {
            evidence.check(
                &format!("{label}: second save"),
                value(&transcript, 6) && saved.contains("(defn second [] 6)"),
                &transcript,
            );
        }
        for cold in [false, true] {
            let mut cr = out.run_again();
            if cold {
                cr = cr.cli_flag("--no-cache");
            }
            out = cr
                .stdin(&format!(
                    "{expression}\n{}\n/quit\n",
                    if warned { "(editor)" } else { "1" }
                ))
                .output();
            evidence.check(
                &format!("{label}: restart cold={cold}"),
                out.status.success()
                    && ((value(&out.stdout, 7) && out.read_tmp("user.cl").contains(parent_form))
                        || (warned && value(&out.stdout, 9) && out.read_tmp("user.cl") == parent)),
                &text(&out),
            );
        }
        eprintln!("TIMING {label}: {:.3}s", started.elapsed().as_secs_f64());
    }
    evidence.finish();
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1's reported program.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_program_intermediate_save_survives_dependency_failure() {
    v1(1, "definition", "dependency");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2 — V1's control without a failing dependency.
#[test]
fn v1_control_intermediate_save_without_dependency_failure() {
    v1(1, "definition", "none");
}

fn v2(deleted: bool, imported: bool, reimport: bool) {
    let mut evidence = Evidence::default();
    for workers in [1, 4] {
        let started = Instant::now();
        let cr = bare(workers).user(ENTRY).file("m.cl", "(defn h []\n");
        let mut stages: Vec<Stage<'_>> = vec![Line("818181")];
        if deleted {
            stages.push(Observe(delete_dependency));
        }
        let parent = if imported {
            "(import [m [h]])\n(defn own [] 3)\n"
        } else {
            "(defn own [] 3)\n"
        };
        stages.push(Write("user.cl", parent.as_bytes()));
        stages.push(if imported {
            Line("/sh true")
        } else {
            LineUntilOutput("/sh true", "[updated: user.cl]")
        });
        stages.push(Line("(own)"));
        if reimport {
            stages.extend([
                Write("user.cl", b"(import [m [h]])\n(defn own [] 3)\n"),
                LineUntilOutput("/sh true", "[errors: user.cl]"),
                Line("919191"),
            ]);
        }
        let out = cr.staged_output(&stages);
        let transcript = text(&out);
        assert!(
            transcript.contains("Cannot evaluate") && !value(&transcript, 818181),
            "V2 startup must be locked: {transcript}"
        );
        let after = if imported {
            transcript.as_str()
        } else {
            transcript.split_once("[updated: user.cl]").unwrap().1
        };
        let released = after.split("[errors: user.cl]").next().unwrap();
        let final_lock = after.rsplit_once("Cannot evaluate:").map(|(_, lock)| lock);
        let label = format!(
            "V2 deleted={deleted} imported={imported} reimport={reimport} workers={workers}"
        );
        evidence.check(
            &label,
            out.status.success()
                && if imported {
                    !value(after, 3)
                        && final_lock.is_some_and(|lock| {
                            lock.contains("m.cl") && lock.to_lowercase().contains("missing")
                        })
                } else if !deleted {
                    !value(after, 3)
                        && after.contains("Cannot evaluate")
                        && after.contains("m.cl")
                        && !after.to_lowercase().contains("missing")
                } else {
                    value(released, 3)
                        && !released.contains("Cannot evaluate")
                        && (!reimport
                            || (after.contains("Cannot evaluate") && !value(after, 919191)))
                },
            &transcript,
        );
        evidence.check(
            &format!("{label}: dependency bytes"),
            if deleted {
                !out.tmp_exists("m.cl")
            } else {
                out.read_tmp("m.cl") == "(defn h []\n"
            },
            &transcript,
        );
        eprintln!("TIMING {label}: {:.3}s", started.elapsed().as_secs_f64());
    }
    evidence.finish();
}

fn delete_dependency(root: &Path) -> Result<(), String> {
    assert!(root.is_absolute());
    std::fs::remove_file(root.join("m.cl")).map_err(|e| e.to_string())
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9 — V2: an unreachable deleted startup failure releases the lock.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v2_program_deleted_dependency_no_longer_imported() {
    v2(true, false, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9 — a still imported missing dependency keeps the lock and names the missing file.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v2_deleted_dependency_still_imported() {
    v2(true, true, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9 — a broken dependency still present retains its lock and bytes after the import is removed.
#[test]
fn v2_broken_dependency_no_longer_imported() {
    v2(false, false, false);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9 — putting back the import of a missing dependency locks again.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v2_deleted_dependency_import_removed_then_restored() {
    v2(true, false, true);
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 0 prior saves, owed definition, intervening dependency save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_0_saves_definition_dependency() {
    v1(0, "definition", "dependency");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 0 prior saves, owed definition, intervening parent save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_0_saves_definition_parent() {
    v1(0, "definition", "parent");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 0 prior saves, owed import, intervening dependency save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_0_saves_import_dependency() {
    v1(0, "import", "dependency");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 0 prior saves, owed import, intervening parent save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_0_saves_import_parent() {
    v1(0, "import", "parent");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 0 prior saves, owed mod, intervening dependency save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_0_saves_mod_dependency() {
    v1(0, "mod", "dependency");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 0 prior saves, owed mod, intervening parent save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_0_saves_mod_parent() {
    v1(0, "mod", "parent");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 1 prior saves, owed definition, intervening dependency save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_1_saves_definition_dependency() {
    v1(1, "definition", "dependency");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 1 prior saves, owed definition, intervening parent save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_1_saves_definition_parent() {
    v1(1, "definition", "parent");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 1 prior saves, owed import, intervening dependency save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_1_saves_import_dependency() {
    v1(1, "import", "dependency");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 1 prior saves, owed import, intervening parent save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_1_saves_import_parent() {
    v1(1, "import", "parent");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 1 prior saves, owed mod, intervening dependency save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_1_saves_mod_dependency() {
    v1(1, "mod", "dependency");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 1 prior saves, owed mod, intervening parent save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_1_saves_mod_parent() {
    v1(1, "mod", "parent");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 2 prior saves, owed definition, intervening dependency save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_2_saves_definition_dependency() {
    v1(2, "definition", "dependency");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 2 prior saves, owed definition, intervening parent save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_2_saves_definition_parent() {
    v1(2, "definition", "parent");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 2 prior saves, owed import, intervening dependency save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_2_saves_import_dependency() {
    v1(2, "import", "dependency");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 2 prior saves, owed import, intervening parent save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_2_saves_import_parent() {
    v1(2, "import", "parent");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 2 prior saves, owed mod, intervening dependency save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_2_saves_mod_dependency() {
    v1(2, "mod", "dependency");
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.2; repl/spec/14-file-watching.md §14.2 — V1 table: 2 prior saves, owed mod, intervening parent save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v1_table_2_saves_mod_parent() {
    v1(2, "mod", "parent");
}

const WATCH_SETTLE: Duration = Duration::from_millis(400);
const MISSING_PARENT: &str = "(import [m [h]])\n(defn k [] (h))\n";
const MADE: &[u8] = b"(defn h [] 2)\n";

fn response(out: &CrOutput, index: usize) -> &str {
    regex::Regex::new(r"\d+\+\d+ms; \S+> ")
        .unwrap()
        .split(&out.stdout)
        .nth(index + 1)
        .unwrap_or("")
}

fn recovered(
    e: &mut Evidence,
    label: &str,
    out: CrOutput,
    expression: &str,
    turn: usize,
    workers: usize,
) {
    let t = text(&out);
    e.check(
        &format!("{label}: live release"),
        out.status.success()
            && value(response(&out, turn), 2)
            && !response(&out, turn).contains("Cannot evaluate"),
        &t,
    );
    let cached = out
        .run_again()
        .cli_flag("--priority-workers")
        .cli_flag(&workers.to_string())
        .stdin(&format!("{expression}\n/quit\n"))
        .output();
    let t = text(&cached);
    e.check(
        &format!("{label}: cache-enabled restart"),
        cached.status.success()
            && value(&t, 2)
            && !t.contains("Cannot evaluate")
            && !t.contains("[errors:"),
        &t,
    );
    let fresh = cached
        .run_again()
        .cli_flag("--priority-workers")
        .cli_flag(&workers.to_string())
        .cli_flag("--no-cache")
        .stdin(&format!("{expression}\n/quit\n"))
        .output();
    let t = text(&fresh);
    e.check(
        &format!("{label}: no-cache restart"),
        fresh.status.success()
            && value(&t, 2)
            && !t.contains("Cannot evaluate")
            && !t.contains("[errors:"),
        &t,
    );
}

fn v3(parent_saved_again: bool) {
    let mut e = Evidence::default();
    for workers in [1, 4] {
        let started = Instant::now();
        let mut stages = vec![
            Write("user.cl", MISSING_PARENT.as_bytes()),
            Wait(WATCH_SETTLE),
            Line("/sh true"),
            Line("818181"),
            Write("m.cl", MADE),
            Wait(WATCH_SETTLE),
            Line("/sh true"),
        ];
        let changed = format!("; saved again\n{MISSING_PARENT}");
        if parent_saved_again {
            stages.extend([
                Write("user.cl", changed.as_bytes()),
                Wait(WATCH_SETTLE),
                Line("/sh true"),
            ]);
        }
        stages.push(Line("(k)"));
        let out = bare(workers)
            .user("(defn old [] 1)\n")
            .staged_output(&stages);
        assert!(
            response(&out, 1).contains("Cannot evaluate") && !value(response(&out, 1), 818181),
            "V3 must first lock on the saved missing import: {}",
            text(&out)
        );
        e.check(
            "V3 parent bytes",
            out.read_tmp("user.cl")
                == if parent_saved_again {
                    &changed
                } else {
                    MISSING_PARENT
                },
            &text(&out),
        );
        recovered(
            &mut e,
            &format!("V3 parent-resaved={parent_saved_again} workers={workers}"),
            out,
            "(k)",
            if parent_saved_again { 4 } else { 3 },
            workers,
        );
        eprintln!(
            "TIMING V3 parent-resaved={parent_saved_again} workers={workers}: {:.3}s",
            started.elapsed().as_secs_f64()
        );
    }
    e.finish();
}

// spec: repl/spec/14-file-watching.md §14.1, §14.2, §14.5 — V3: making the requested missing module releases its unchanged parent.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v3_missing_import_appears_releases_with_both_restarts() {
    v3(false);
}

// spec: repl/spec/14-file-watching.md §14.2, §14.5 — V3 control: saving the parent with changed text retries its import.
#[test]
fn v3_parent_saved_again_control_with_both_restarts() {
    v3(true);
}

// spec: repl/spec/14-file-watching.md §14.1, §14.2, §14.5 — W1: every asker is retried when their shared missing module appears.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn w1_missing_file_retries_both_requesters() {
    let mut e = Evidence::default();
    for workers in [1, 4] {
        let out = bare(workers)
            .user("(import [a [aa]])\n(import [b [bb]])\n(defn k [] (aa))\n")
            .file("a.cl", "(defn aa [] 1)\n")
            .file("b.cl", "(defn bb [] 1)\n")
            .staged_output(&[
                Line("(k)"),
                Write("a.cl", b"(import [m [h]])\n(defn aa [] (h))\n"),
                Wait(WATCH_SETTLE),
                Line("/sh true"),
                Line("818181"),
                Write("b.cl", b"(import [m [h]])\n(defn bb [] (h))\n"),
                Wait(WATCH_SETTLE),
                Line("/sh true"),
                Line("919191"),
                Write("m.cl", MADE),
                Wait(WATCH_SETTLE),
                Line("/sh true"),
                Line("(bb)"),
                Line("(k)"),
            ]);
        assert!(
            value(response(&out, 0), 1)
                && response(&out, 2).contains("Cannot evaluate")
                && response(&out, 4).contains("Cannot evaluate"),
            "W1 setup: {}",
            text(&out)
        );
        e.check(
            "W1 second requester answers",
            value(response(&out, 6), 2),
            &text(&out),
        );
        recovered(
            &mut e,
            &format!("W1 workers={workers}"),
            out,
            "(k)",
            7,
            workers,
        );
    }
    e.finish();
}

fn missing_request(parent: &str, library: bool, mod_command: bool) {
    let mut e = Evidence::default();
    for workers in [1, 4] {
        let mut cr = bare(workers).user("(defn old [] 1)\n");
        let target = if library { "lib/m.cl" } else { "m.cl" };
        if library {
            cr = cr
                .file("Cranelisp.toml", "lib-dirs = [\"lib\"]\n")
                .file("lib/seed.cl", "(defn s [] 1)\n")
                .user("(import [seed [s]])\n");
        }
        let mut stages = if mod_command {
            cr = cr.file("a.cl", parent);
            vec![Line("/mod a")]
        } else {
            vec![
                Write("user.cl", parent.as_bytes()),
                Wait(WATCH_SETTLE),
                Line("/sh true"),
            ]
        };
        stages.extend([
            Line("818181"),
            Write(target, MADE),
            Wait(WATCH_SETTLE),
            Line("/sh true"),
            Line(if mod_command { "(a/k)" } else { "(k)" }),
        ]);
        let out = cr.staged_output(&stages);
        assert!(
            response(&out, 1).contains("Cannot evaluate"),
            "missing-request setup: {}",
            text(&out)
        );
        if !mod_command {
            e.check(
                "requester bytes unchanged",
                out.read_tmp("user.cl") == parent,
                &text(&out),
            );
        }
        recovered(
            &mut e,
            &format!("missing-request library={library} mod={mod_command} workers={workers}"),
            out,
            if mod_command { "/mod a\n(k)" } else { "(k)" },
            3,
            workers,
        );
    }
    e.finish();
}

// spec: repl/spec/14-file-watching.md §14.1, §14.5; spec/08-modules.md §8.4.4 — W2: a qualified use through a mount requests its target.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn w2_missing_mount_target_appears() {
    missing_request("(export [(m mm) []])\n(defn k [] (mm/h))\n", false, false);
}

// spec: repl/spec/14-file-watching.md §14.1, §14.5 — W2: a qualified reference without an import requests its module.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn w2_missing_qualified_target_appears() {
    missing_request("(defn k [] (m/h))\n", false, false);
}

// spec: repl/spec/14-file-watching.md §14.1, §14.5 — W3: appearance in an already watched configured library releases the asker.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn w3_missing_target_appears_in_watched_library() {
    missing_request(
        "(import [seed [s]])\n(import [m [h]])\n(defn k [] (h))\n",
        true,
        false,
    );
}

// spec: repl/spec/14-file-watching.md §14.1, §14.5 — W4: failed /mod retains the request for the missing dependency.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn w4_failed_mod_missing_target_appears() {
    missing_request(MISSING_PARENT, false, true);
}

// spec: repl/spec/14-file-watching.md §14.1; spec/08-modules.md §8.4.4 — a mount alone loads and requests nothing.
#[test]
fn w2_mount_alone_neg_no_lock_or_appearance_reload() {
    let mut e = Evidence::default();
    for workers in [1, 4] {
        let out = bare(workers)
            .user("(export [(m mm) []])\n(defn k [] 2)\n")
            .staged_output(&[
                Line("(k)"),
                Write("m.cl", MADE),
                Wait(WATCH_SETTLE),
                Line("/sh true"),
                Line("(k)"),
            ]);
        let t = text(&out);
        e.check(
            "mount alone asks for nothing",
            value(response(&out, 0), 2)
                && !t.contains("[updated:")
                && !t.contains("[errors:")
                && !t.contains("Cannot evaluate"),
            &t,
        );
        recovered(
            &mut e,
            &format!("mount-alone workers={workers}"),
            out,
            "(k)",
            2,
            workers,
        );
    }
    e.finish();
}

// spec: repl/spec/14-file-watching.md §14.1, §14.5 — W5: a superseded missing request must not retry an unrelated current failure.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn w5_obsolete_request_neg_no_retry() {
    let mut e = Evidence::default();
    for workers in [1, 4] {
        let out = bare(workers).user("(defn old [] 1)\n").staged_output(&[
            Write("user.cl", b"(import [m [h]])\n"),
            Wait(WATCH_SETTLE),
            Line("/sh true"),
            Line("818181"),
            Write("user.cl", b"(import [n [h]])\n"),
            Wait(WATCH_SETTLE),
            Line("/sh true"),
            Line("919191"),
            Line("/sh printf 'OBSOLETE_BEGIN\\n'"),
            Write("m.cl", MADE),
            Wait(WATCH_SETTLE),
            Line("/sh true"),
            Line("717171"),
            Line("/sh printf 'OBSOLETE_END\\n'"),
            Write("n.cl", MADE),
            Wait(WATCH_SETTLE),
            Line("/sh true"),
            Line("(h)"),
        ]);
        let t = text(&out);
        assert!(
            response(&out, 1).contains("Cannot evaluate")
                && response(&out, 3).contains("Cannot evaluate"),
            "W5 setup: {t}"
        );
        let between = t
            .split_once("OBSOLETE_BEGIN\n")
            .unwrap()
            .1
            .split_once("OBSOLETE_END\n")
            .unwrap()
            .0;
        e.check(
            "W5 obsolete appearance stays silent and locked on n",
            !between.contains("[errors:")
                && !between.contains("[updated:")
                && between.contains("Cannot evaluate")
                && between.contains("n.cl")
                && !value(between, 717171),
            &t,
        );
        recovered(
            &mut e,
            &format!("W5 workers={workers}"),
            out,
            "(h)",
            9,
            workers,
        );
    }
    e.finish();
}

// spec: repl/spec/14-file-watching.md §14.5 — W6: the missing-file remedy truthfully identifies each requesting form.
// defect: class=module-state locus=src/repl/mod.rs found=S130 owner=/dev
#[test]
fn w6_missing_request_lock_words_match_each_form() {
    let mut e = Evidence::default();
    for workers in [1, 4] {
        for (parent, cause, remedy, path) in [
            (MISSING_PARENT, "imports", "remove the import", "m.cl"),
            (
                "(export [m [h]])\n(defn k [] 2)\n",
                "exports",
                "remove the export",
                "m.cl",
            ),
            (
                "(export [(m mm) []])\n(defn k [] (mm/h))\n",
                "refers to m, whose file m.cl is missing; make it, or remove the reference",
                "remove the reference",
                "m.cl",
            ),
            (
                "(import [a []])\n(defn k [] (m/h))\n",
                "refers to m, whose file m.cl is missing; make it, or remove the reference",
                "remove the reference",
                "m.cl",
            ),
            ("(mod m)\n", "declares", "remove the declaration", "m.cl"),
            (
                "(defn k [] (m/h))\n",
                "refers to",
                "remove the reference",
                "m.cl",
            ),
        ] {
            let mut cr = bare(workers).user("(defn old [] 1)\n");
            if parent.starts_with("(import [a []])") {
                cr = cr.file("a.cl", "(export [(m mm) []])\n");
            }
            let mut out = cr.staged_output(&[
                Write("user.cl", parent.as_bytes()),
                Wait(WATCH_SETTLE),
                Line("/sh true"),
                Line("818181"),
            ]);
            for mode in ["live", "cached", "no-cache"] {
                if mode != "live" {
                    let mut next = out
                        .run_again()
                        .cli_flag("--priority-workers")
                        .cli_flag(&workers.to_string());
                    if mode == "no-cache" {
                        next = next.cli_flag("--no-cache");
                    }
                    out = next.stdin("818181\n/quit\n").output();
                }
                let t = text(&out);
                let lock = t
                    .rsplit_once("Cannot evaluate:")
                    .map(|(_, t)| t)
                    .unwrap_or("");
                e.check(
                    &format!("W6 {cause} {mode} workers={workers}"),
                    out.status.success()
                        && lock.contains(cause)
                        && lock.contains(remedy)
                        && lock.contains(path)
                        && lock.contains("missing")
                        && !value(&t, 818181)
                        && (cause == "imports" || !lock.contains("remove the import")),
                    &t,
                );
                e.check(
                    "W6 failed save preserved",
                    out.read_tmp("user.cl") == parent,
                    &t,
                );
            }
        }
    }
    e.finish();
}

fn library_cycle(library: bool) {
    let mut e = Evidence::default();
    for workers in [1, 4] {
        let mut cr = bare(workers).user("(import [x [g]])\n(defn k [] (g 4))\n");
        let (x, y) = if library {
            cr = cr.file("Cranelisp.toml", "lib-dirs = [\"lib\"]\n");
            ("lib/x.cl", "lib/y.cl")
        } else {
            ("x.cl", "y.cl")
        };
        let out = cr
            .file(x, "(import [y [yy]])\n(defn g [a] (yy))\n")
            .file(y, "(import [x [g]])\n(defn yy [] 2)\n")
            .staged_output(&[
                Line("818181"),
                Write(y, b"(defn yy [] 2)\n"),
                Wait(WATCH_SETTLE),
                Line("/sh true"),
                Line("(k)"),
            ]);
        assert!(
            response(&out, 0).contains("Cannot evaluate")
                && text(&out).contains("circular dependency detected"),
            "cycle must start locked: {}",
            text(&out)
        );
        recovered(
            &mut e,
            &format!("cycle library={library} workers={workers}"),
            out,
            "(k)",
            2,
            workers,
        );
    }
    e.finish();
}

// spec: spec/08-modules.md §8.10.2; repl/spec/14-file-watching.md §14.5 — CY3: mending a never-loaded configured-library cycle member releases the lock.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn cy3_library_never_loaded_member_save_releases() {
    library_cycle(true);
}

// spec: spec/08-modules.md §8.10.2; repl/spec/14-file-watching.md §14.5 — CY3 project-local twin of the library-member recovery.
#[test]
fn cy3_project_local_member_save_control() {
    library_cycle(false);
}

fn v4_child_at_parent_save(make_child: bool) {
    let mut e = Evidence::default();
    for workers in [1, 4] {
        let started = Instant::now();
        let parent = "(import [sub [h]])\n(defn k [] (h))\n";
        let saved = format!("; parent saved\n{parent}");
        let cr = bare(workers)
            .user(parent)
            .file("sub.cl", "(mod c)\n(defn h [] 2)\n")
            .file("sub/seed.cl", "");
        let mut stages = vec![Line("818181")];
        if make_child {
            stages.extend([Write("sub/c.cl", MADE), Wait(WATCH_SETTLE), Line("919191")]);
        }
        stages.extend([
            Write("user.cl", saved.as_bytes()),
            Wait(WATCH_SETTLE),
            Line("1"),
            Line("(k)"),
        ]);
        let out = cr.staged_output(&stages);
        let t = text(&out);
        assert!(
            response(&out, 0).contains("Cannot evaluate")
                && response(&out, 0)
                    .contains("sub.cl — declares `(mod c)`, whose file c.cl is missing")
                && !value(response(&out, 0), 818181),
            "V4 startup: {t}"
        );
        if make_child {
            e.check(
                "V4 child folder unwatched before parent save",
                response(&out, 1).contains("Cannot evaluate")
                    && !value(response(&out, 1), 919191)
                    && !response(&out, 1).contains("[updated:")
                    && !response(&out, 1).contains("[errors:"),
                &t,
            );
        }
        e.check(
            "V4 saved parent bytes",
            out.read_tmp("user.cl") == saved,
            &t,
        );
        let turn = if make_child { 3 } else { 2 };
        if make_child {
            recovered(
                &mut e,
                &format!("V4d workers={workers}"),
                out,
                "(k)",
                turn,
                workers,
            );
        } else {
            let lock = response(&out, turn);
            e.check(
                "V4 missing child stays locked",
                out.status.success()
                    && lock.contains("Cannot evaluate")
                    && lock.contains("c.cl")
                    && lock.contains("missing")
                    && !value(lock, 2),
                &t,
            );
        }
        eprintln!(
            "TIMING V4 child-made={make_child} workers={workers}: {:.3}s",
            started.elapsed().as_secs_f64()
        );
    }
    e.finish();
}

// spec: repl/spec/14-file-watching.md §14.2, §14.5 — V4d: saving the parent retries a startup failure whose declared child now exists in an unwatched folder; both restarts.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn v4_startup_failed_dependency_parent_save_releases_with_both_restarts() {
    v4_child_at_parent_save(true);
}

// spec: repl/spec/14-file-watching.md §14.5, §14.9 — V4 control: saving the parent while its dependency's child is missing keeps the lock and names the child file.
#[test]
fn v4_missing_child_neg_parent_save_stays_locked() {
    v4_child_at_parent_save(false);
}

// spec: spec/08-modules.md §8.4.4; repl/spec/14-file-watching.md §14.1, §14.5 — X1: a reference through another module's mount names and retries the actual missing target; both restarts.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn x1_foreign_mount_target_appears_releases_with_both_restarts() {
    let mut e = Evidence::default();
    for workers in [1, 4] {
        let started = Instant::now();
        let parent = "(defn k [] (a.mm/h))\n";
        let out = bare(workers)
            .user("(defn old [] 1)\n")
            .file("a.cl", "(export [(m mm) []])\n")
            .staged_output(&[
                Write("user.cl", parent.as_bytes()),
                Wait(WATCH_SETTLE),
                Line("/sh true"),
                Line("818181"),
                Write("m.cl", MADE),
                Wait(WATCH_SETTLE),
                Line("/sh true"),
                Line("(k)"),
            ]);
        let t = text(&out);
        let lock = response(&out, 1);
        assert!(
            lock.contains("Cannot evaluate") && !value(lock, 818181),
            "X1 setup: {t}"
        );
        e.check(
            "X1 reference words and actual target",
            lock.contains(
                "refers to m, whose file m.cl is missing; make it, or remove the reference",
            ) && !lock.contains("mm.cl")
                && !lock.contains("remove the mount"),
            &t,
        );
        e.check("X1 no parent resave", out.read_tmp("user.cl") == parent, &t);
        recovered(
            &mut e,
            &format!("X1 workers={workers}"),
            out,
            "(k)",
            3,
            workers,
        );
        eprintln!(
            "TIMING X1 workers={workers}: {:.3}s",
            started.elapsed().as_secs_f64()
        );
    }
    e.finish();
}

// spec: repl/spec/14-file-watching.md §14.1, §14.5 — X2: a parse failure discards the old text's requests; neither the formerly requested nor an unrelated file retries it.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn x2_parse_failure_neg_obsolete_request_no_retry() {
    let mut e = Evidence::default();
    for workers in [1, 4] {
        let started = Instant::now();
        let out = bare(workers).user("(defn old [] 1)\n").staged_output(&[
            Write("user.cl", MISSING_PARENT.as_bytes()),
            Wait(WATCH_SETTLE),
            Line("/sh true"),
            Line("818181"),
            Write("user.cl", b"("),
            Wait(WATCH_SETTLE),
            Line("/sh true"),
            Line("919191"),
            Write("n.cl", MADE),
            Wait(WATCH_SETTLE),
            Line("/sh true"),
            Write("m.cl", MADE),
            Wait(WATCH_SETTLE),
            Line("/sh true"),
            Line("717171"),
        ]);
        let t = text(&out);
        assert!(
            response(&out, 1).contains("Cannot evaluate")
                && response(&out, 2).contains("[errors: user.cl]")
                && response(&out, 2).contains("parse error")
                && response(&out, 3).contains("Cannot evaluate"),
            "X2 setup: {t}"
        );
        for (turn, file) in [(4, "n.cl"), (5, "m.cl")] {
            let after = response(&out, turn);
            e.check(
                &format!("X2 {file} no retry workers={workers}"),
                !after.contains("[errors:")
                    && !after.contains("[updated:")
                    && !after.contains("Error:"),
                &t,
            );
        }
        e.check(
            "X2 parse failure remains and bytes preserved",
            out.status.success()
                && out.read_tmp("user.cl") == "("
                && response(&out, 6).contains("Cannot evaluate")
                && !value(response(&out, 6), 717171),
            &t,
        );
        eprintln!(
            "TIMING X2 workers={workers}: {:.3}s",
            started.elapsed().as_secs_f64()
        );
    }
    e.finish();
}

// spec: repl/spec/14-file-watching.md §14.1, §14.5 — X3: successive missing files move the lock to the next request and finally release; both restarts.
#[test]
fn x3_two_missing_modules_arrive_in_order_releases_with_both_restarts() {
    let mut e = Evidence::default();
    for workers in [1, 4] {
        let started = Instant::now();
        let parent = "(import [m [h]])\n(import [n [j]])\n(defn k [] (j))\n";
        let out = bare(workers).user("(defn old [] 1)\n").staged_output(&[
            Write("user.cl", parent.as_bytes()),
            Wait(WATCH_SETTLE),
            Line("/sh true"),
            Line("818181"),
            Write("m.cl", MADE),
            Wait(WATCH_SETTLE),
            Line("/sh true"),
            Line("919191"),
            Write("n.cl", b"(defn j [] 2)\n"),
            Wait(WATCH_SETTLE),
            Line("/sh true"),
            Line("(k)"),
        ]);
        let t = text(&out);
        let first = response(&out, 1);
        e.check(
            "X3 first missing file",
            first.contains("Cannot evaluate")
                && first.contains("m.cl")
                && first.contains("missing")
                && !value(first, 818181),
            &t,
        );
        let second = response(&out, 3);
        e.check(
            "X3 lock moves to next missing file",
            second.contains("Cannot evaluate")
                && second.contains("n.cl")
                && second.contains("missing")
                && !second.contains("m.cl")
                && !value(second, 919191),
            &t,
        );
        e.check("X3 no parent resave", out.read_tmp("user.cl") == parent, &t);
        recovered(
            &mut e,
            &format!("X3 workers={workers}"),
            out,
            "(k)",
            5,
            workers,
        );
        eprintln!(
            "TIMING X3 workers={workers}: {:.3}s",
            started.elapsed().as_secs_f64()
        );
    }
    e.finish();
}
