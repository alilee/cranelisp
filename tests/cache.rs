// cache.rs — Module cache e2e tests (Sprint 64 Wave 2 Batch 1)
//
// Carries forward the language-behaviour assertions from the legacy
// `tests/cache.rs` (~55 tests, 2073 LOC) and merges in the
// `tests/cache_seed.rs` Wave-1 isolation seed. Rust-internal assertions
// (direct `cranelisp_backend::cache::*` API construction, `SymbolTable`
// inspection through `cache::load_meta`, manifest field tampering) are
// quarantined to `tests/legacy/cache.rs` for harvest into
// `cranelisp-backend` unit tests via FIXME 0120.
//
// Discipline:
//   - Each test runs the `cranelisp` binary as a subprocess via the
//     `Cranelisp` builder; cache state is observed through `tmp_exists`,
//     `read_tmp`, exit code, and the `run_again()` cache-hit pattern.
//   - All tests use a fresh `tempfile::TempDir` by construction (the
//     harness's per-builder cwd) — no checked-in path is ever touched.
//   - The binary exit code carries `main`'s i64 return value; cache-hit
//     vs. fresh-build parity is asserted on both exit code AND tmpdir
//     state (manifest/.meta.json/.o presence + mtime preservation on
//     unchanged modules).

#[path = "helpers/mod.rs"]
mod helpers;

use std::fs;
use std::time::{Duration, SystemTime};

use helpers::e2e::{CrOutput, Cranelisp, Stage};

// spec: design/int/int.md §7.6.5; §7.6.3 — C-IMPORTER-BEFORE-REGEN (condition 33)
// defect: class=artifact-underkey locus=src/cache/dependency_record.rs::ModuleSources::current_key found=S126 owner=/dev fixed=S126/fe06faba
#[test]
fn s126_importer_cached_before_byte_identical_regeneration_keeps_call_valid() {
    for regenerate in [false, true] {
        let leg = if regenerate { "subject" } else { "control" };
        let first = Cranelisp::new()
            .file("m.cl", "(defn a [] 10)\n(defn f [] 20)\n")
            .file("w.cl", "")
            .file("q.cl", "(import [m [f]])\n(defn qf [] (f))\n")
            .file(
                "p.cl",
                "(import [q [qf]])\n(defn main [] (primitives/pure (qf)))\n",
            )
            .cli_flag("m.cl")
            .stdin("(defn f [] \"s\")\n(defn f [] 20)\n/quit\n")
            .output()
            .assert_ok();
        // The first start after a prompt write rebuilds slots from the file.
        // This case observes importer relocation after that start, not slot stability across it.
        let first = first.run_again().run("p.cl").output().assert_exit(20);
        let before = first.read_tmp("m.cl");
        let second = first
            .run_again()
            .env("CRANELISP_MODULE_TRACE", "1")
            .cli_flag("m.cl")
            .stdin(if regenerate {
                "/mod w\n(import [q [qf]])\n(qf)\n/mod m\n(defn f [] 20)\n/quit\n"
            } else {
                "/mod w\n(import [q [qf]])\n(qf)\n/quit\n"
            })
            .output()
            .assert_ok()
            .assert_stdout_contains(":primitives/Int 20");
        assert!(
            trace_hit(&second, "q"),
            "{leg}: importer must be a named cache hit: {}",
            second.stderr
        );
        assert_eq!(second.read_tmp("m.cl"), before, "{leg}: identical bytes");
        assert!(
            second.tmp_exists(".cranelisp-cache/q.meta.json"),
            "{leg}: importer must have metadata: {}",
            second.stderr
        );
        let cached = second
            .run_again()
            .env("CRANELISP_MODULE_TRACE", "1")
            .run("p.cl")
            .output();
        if !regenerate {
            assert!(
                trace_hit(&cached, "q") && trace_hit(&cached, "m"),
                "control must restore both modules: {}",
                cached.stderr
            );
        }
        // Check the oracle before asserting the cached result so a red retains both legs.
        let status = cached.status;
        let diag = format!("stdout:\n{}\nstderr:\n{}", cached.stdout, cached.stderr);
        let uncached = cached
            .run_again()
            .run("p.cl")
            .cli_flag("--no-cache")
            .output()
            .assert_exit(20);
        eprintln!(
            "condition 33 {leg}: uncached={}, cached={status}\n{diag}",
            uncached.status
        );
        assert_eq!(
            status.code(),
            Some(20),
            "condition 33 {leg}: expected exit 20, got {status}\n{diag}"
        );
    }
}

// spec: design/int/int.md §7.6; design/int/index-worker-isolation.md §3.3 — REPRO-1083.
// defect: class=partial-record-update locus=src/session_v4/index_worker.rs::write_index_meta found=S124 owner=/dev fixed=S124/f2317af0
// ACT-1083: an index pass formerly rekeyed a stale importer while its old object remained.
#[test]
fn cache_index_over_stale_importer_preserves_calls_across_modes() {
    cache_index_importer_calls(true, true);
}

// spec: design/int/int.md §7.6; design/int/index-worker-isolation.md §3.3 — REPRO-1083, omit only the index session.
#[test]
fn cache_index_stale_importer_no_session_control() {
    cache_index_importer_calls(false, true);
}

// spec: design/int/int.md §7.6; design/int/index-worker-isolation.md §3.3 — REPRO-1083, edit without moving slots.
#[test]
fn cache_index_stale_importer_same_order_control() {
    cache_index_importer_calls(true, false);
}

// spec: AGENTS.md §Assurance — the index wait must repeat on absent output and stop on observed output.
#[test]
fn cache_index_wait_repeats_until_observed_output_control() {
    use helpers::e2e::Stage;

    let out = Cranelisp::new()
        .file("attempts", "")
        .staged_output(&[Stage::LineUntilOutput(
            "/sh echo turn >> attempts; if [ $(wc -l < attempts) -eq 3 ]; then echo index-ready; fi",
            "index-ready",
        )])
        .assert_ok()
        .assert_stdout_contains("index-ready");
    assert_eq!(
        out.read_tmp("attempts"),
        "turn\nturn\nturn\n",
        "the wait must continue across two absent results and stop at the third result"
    );
}

fn cache_index_importer_calls(index_session: bool, move_slots: bool) {
    use helpers::e2e::Stage;

    let cold = Cranelisp::new()
        .user("(defn f [] 41)\n(defn h [] 7)\n")
        .file("lib.cl", "(import [user [f]])\n(defn g [] (f))\n")
        .file(
            "app.cl",
            "(import [primitives [pure]])\n(import [lib [g]])\n(defn main [] (primitives/pure (g)))\n",
        )
        .run("app.cl")
        .output()
        .assert_exit(41)
        .assert_stderr_empty();
    assert!(
        cold.tmp_exists(".cranelisp-cache/lib.o"),
        "premise: cold run must cache lib.o"
    );
    let edited = cold.run_again().user(if move_slots {
        "(defn h [] 7)\n(defn f [] 41)\n"
    } else {
        "(defn f [] 41)\n(defn h [] 8)\n"
    });
    let builder = if index_session {
        let indexed = edited
            .repl()
            .staged_output(&[Stage::LineUntilOutput("/search g", "(import [lib [g]])")])
            .assert_ok()
            .assert_stdout_contains("(import [lib [g]])");
        eprintln!("REPRO-1083 index premise: g listed in lib");
        indexed.run_again()
    } else {
        edited
    };
    let cached = builder.run("app.cl").output();
    let mut failures = Vec::new();
    check_cache_edit_leg(&cached, "REPRO-1083 cached --run", 41, &[""], &mut failures);
    let linked = cached.run_again().link_then_run("app.cl").output();
    if linked.linked_execution_elapsed.is_none() {
        failures.push(format!("REPRO-1083 link failed: {}", linked.stderr));
    }
    check_cache_edit_leg(
        &linked,
        "REPRO-1083 linked executable",
        41,
        &[""],
        &mut failures,
    );
    let repl = linked.run_again().repl().stdin("/mod app\n(g)\n").output();
    check_cache_edit_leg(
        &repl,
        "REPRO-1083 REPL",
        0,
        &[":primitives/Int 41"],
        &mut failures,
    );
    assert!(failures.is_empty(), "REPRO-1083:\n{}", failures.join("\n"));
}

// spec: design/int/int.md §7.6; design/int/session-transaction.md §7.1;
// repl/spec/00-cli-invocation.md §0.6 — K-6 in tests/plan/s123-evidence-delta.md §3.7.
// defect: class=artifact-underkey locus=src/cache/dependency_record.rs::DependencyRecord found=S123 owner=/dev fixed=S124/3c4c0f7b
// ACT-1052: a reverted dependency formerly left importer calls using its intervening ABI.
#[test]
fn cache_restored_text_after_abi_change_preserves_importer_calls_across_modes() {
    cache_edit_and_revert_importer_calls("(defn f [] \"s\")", "primitives/String");
}

// spec: design/int/int.md §7.6; design/int/session-transaction.md §7.1;
// repl/spec/00-cli-invocation.md §0.6 — K-6 sibling control, ABI-preserving edit.
#[test]
fn cache_restored_text_after_abi_preserving_edit_preserves_importer_calls_across_modes() {
    cache_edit_and_revert_importer_calls("(defn f [] 42)", "primitives/Int");
}

fn cache_edit_and_revert_importer_calls(edit: &str, edited_type: &str) {
    const USER: &str = "(defn f [] 41)\n";
    let cold = Cranelisp::new()
        .user(USER)
        .file("lib.cl", "(import [user [f]])\n(defn g [] (f))\n")
        .file(
            "app.cl",
            "(import [primitives [pure]])\n(import [lib [g]])\n(defn main [] (primitives/pure (g)))\n",
        )
        .run("app.cl")
        .output();
    let mut failures = Vec::new();
    check_cache_edit_leg(&cold, "1: cold --run", 41, &[""], &mut failures);
    assert!(
        failures.is_empty(),
        "fixture error: {}",
        failures.join("\n")
    );
    assert!(
        cold.tmp_exists(".cranelisp-cache/lib.o"),
        "fixture error: leg 1 did not write lib.o; stderr:\n{}",
        cold.stderr
    );

    let edited = cold
        .run_again()
        .repl()
        .stdin(&format!("{edit}\n(defn f [] 41)\n"))
        .output();
    check_cache_edit_leg(
        &edited,
        "2: REPL edit and revert",
        0,
        &[
            &format!("(Fn [] {edited_type}) user/f"),
            "(Fn [] primitives/Int) user/f",
        ],
        &mut failures,
    );
    assert!(
        failures.is_empty(),
        "fixture error: {}",
        failures.join("\n")
    );
    assert_eq!(
        fs::read(edited.tmpdir.join("user.cl")).expect("read reverted user.cl"),
        USER.as_bytes(),
        "fixture error: leg 2 must restore byte-identical user.cl; stderr:\n{}",
        edited.stderr
    );

    let uncached = edited
        .run_again()
        .run("app.cl")
        .cli_flag("--no-cache")
        .output();
    check_cache_edit_leg(&uncached, "3: --no-cache --run", 41, &[""], &mut failures);
    assert!(
        failures.is_empty(),
        "fixture error: {}",
        failures.join("\n")
    );

    // Regenerated user.cl misses (§7.6.5); importer calls must use its recompiled layout.
    let cached = uncached.run_again().run("app.cl").output();
    check_cache_edit_leg(&cached, "4: cached --run", 41, &[""], &mut failures);

    let linked = cached.run_again().link_then_run("app.cl").output();
    if linked.linked_execution_elapsed.is_none() {
        failures.push(format!("5: --link failed; stderr:\n{}", linked.stderr));
    }
    check_cache_edit_leg(&linked, "5: linked executable", 41, &[""], &mut failures);

    let repl = linked.run_again().repl().stdin("/mod app\n(g)\n").output();
    check_cache_edit_leg(
        &repl,
        "6: REPL /mod app then (g)",
        0,
        &[":primitives/Int 41"],
        &mut failures,
    );
    assert!(failures.is_empty(), "K-6:\n{}", failures.join("\n"));
}

fn check_cache_edit_leg(
    out: &helpers::e2e::CrOutput,
    leg: &str,
    exit: i32,
    expected_stdout: &[&str],
    failures: &mut Vec<String>,
) {
    eprintln!(
        "K-6 {leg}: status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    if out.status.code() != Some(exit) {
        failures.push(format!(
            "{leg}: expected exit {exit}, got {:?}; stderr:\n{}",
            out.status, out.stderr
        ));
    }
    let mut remaining_stdout = out.stdout.as_str();
    for expected in expected_stdout {
        let matches = if expected.is_empty() {
            out.stdout.is_empty()
        } else if let Some(at) = remaining_stdout.find(expected) {
            remaining_stdout = &remaining_stdout[at + expected.len()..];
            true
        } else {
            false
        };
        if !matches {
            failures.push(format!(
                "{leg}: expected stdout {expected:?}; stdout:\n{}\nstderr:\n{}",
                out.stdout, out.stderr
            ));
        }
    }
}

// spec: design/int/session-transaction.md §7.5, §8.2 — restarting an unchanged
// cached entry consumes no GOT capacity; repl/spec/00-cli-invocation.md §0.6.
// defect: class=wrong-reject locus=src/session_v4/lifecycle.rs::retire_bodies_the_recompile_restages found=S123 owner=/dev fixed=S123/91acf712
// Repeated cached launches retired the same generic instances and exhausted GOT slots.
// The locus seam was deleted; read src/session_v4/lifecycle.rs::release_bodies_the_recompile_restages today.
#[test]
fn cached_restarts_keep_generic_instance_slot_capacity_across_modes() {
    // Depends on GOT_TABLE_SIZE = 1,024: k = 300 lies in 256..=340, so
    // 2(k + 1) slots fit, but retiring k identities + pure on every launch
    // exhausted capacity by the third cache-enabled launch before the fix.
    // Smaller per-launch leaks belong to the allocated lifecycle unit row,
    // not this e2e sizing bound.
    let mut source = String::from("(import [primitives [pure add-i64]])\n");
    for i in 0..300 {
        source.push_str(&format!(
            "(defn id{i} [x] x)\n(defn use{i} [] (id{i} {i}))\n"
        ));
    }
    source.push_str("(defn main [] (primitives/pure (add-i64 (use0) (use7))))\n");

    let uncached = Cranelisp::new()
        .user(&source)
        .run("user.cl")
        .cli_flag("--no-cache")
        .output();
    assert_slot_capacity_leg(&uncached, "--no-cache control", 7, "");
    assert!(
        !uncached.tmp_exists(".cranelisp-cache"),
        "fixture error: --no-cache created a cache; stderr:\n{}",
        uncached.stderr
    );

    let cold = uncached.run_again().run("user.cl").output();
    assert_slot_capacity_leg(&cold, "launch 1: cold --run", 7, "");
    assert!(
        cold.tmp_exists(".cranelisp-cache/user.meta.json")
            && cold.tmp_exists(".cranelisp-cache/user.o"),
        "fixture error: cold launch did not write the cache; stderr:\n{}",
        cold.stderr
    );

    let warm = cold.run_again().run("user.cl").output();
    assert_slot_capacity_leg(&warm, "launch 2: cached --run", 7, "");

    let linked = warm.run_again().link_then_run("user.cl").output();
    assert!(
        linked.linked_execution_elapsed.is_some(),
        "launch 3: cached --link must succeed and execute its artifact; stdout:\n{}\nstderr:\n{}",
        linked.stdout,
        linked.stderr
    );
    assert_slot_capacity_leg(&linked, "launch 3: cached --link executable", 7, "");

    let repl = linked.run_again().repl().stdin("(use7)\n/quit\n").output();
    assert_slot_capacity_leg(&repl, "launch 4: cached REPL", 0, ":primitives/Int 7");

    let final_run = repl.run_again().run("user.cl").output();
    assert_slot_capacity_leg(&final_run, "launch 5: cached --run", 7, "");
}

fn assert_slot_capacity_leg(
    out: &helpers::e2e::CrOutput,
    leg: &str,
    exit: i32,
    expected_stdout: &str,
) {
    eprintln!(
        "R-5 {leg}: status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert_eq!(
        out.status.code(),
        Some(exit),
        "R-5 {leg}; stderr:\n{}",
        out.stderr
    );
    if expected_stdout.is_empty() {
        assert_eq!(out.stdout, "", "R-5 {leg}; stderr:\n{}", out.stderr);
    } else {
        assert!(
            out.stdout.contains(expected_stdout),
            "R-5 {leg}: missing {expected_stdout:?}; stdout:\n{}\nstderr:\n{}",
            out.stdout,
            out.stderr
        );
    }
}

// spec: spec/03-types.md §3.6.3 — cached generic definitions preserve distinct
// result-context specializations at independent Int and String uses.
#[test]
fn cache_result_only_returned_closure_specializations_agree_uncached_cold_and_warm() {
    let files = [
        ("util.cl", "(defn g [] (fn [y] 100))\n"),
        (
            "main.cl",
            "(import [primitives [pure add-i64]])\n\
             (import [util [g]])\n\
             (defn main [] (primitives/pure (add-i64 ((g) 5) ((g) \"heap\"))))\n",
        ),
    ];
    let uncached = project(&files)
        .run("main.cl")
        .cli_flag("--no-cache")
        .env("CRANELISP_MODULE_TRACE", "1")
        .output()
        .assert_exit(200);
    assert!(
        !uncached.stderr.contains("cache hit"),
        "{}",
        uncached.stderr
    );
    let cold = project(&files)
        .run("main.cl")
        .env("CRANELISP_MODULE_TRACE", "1")
        .output()
        .assert_exit(200);
    assert!(!cold.stderr.contains("cache hit"), "{}", cold.stderr);
    assert_eq!(uncached.stdout, cold.stdout);
    let warm = cold
        .run_again()
        .run("main.cl")
        .env("CRANELISP_MODULE_TRACE", "1")
        .output()
        .assert_exit(200);
    assert_eq!(uncached.stdout, warm.stdout);
    assert!(
        warm.stderr.contains("cache hit (.meta valid) for util"),
        "warm execution must restore the generic's module from cache:\n{}",
        warm.stderr
    );
}

// spec: spec/12-runtime.md §12.5 + design/backend/module-caching.md §4 — a
// generic self-call with a nested function parameter agrees across cold JIT,
// a real warm object-cache load, and linking from that cached project state.
#[test]
fn cache_generic_self_call_agrees_cold_warm_and_linked() {
    let files = [
        (
            "util.cl",
            "(import [primitives [Int add-i64 eq-i64 sub-i64]])\n\
             (defn repeat-fn [f :Int n x]\n\
               (if (eq-i64 n 0) x (repeat-fn f (sub-i64 n 1) (f x))))\n\
             (defn repeat-five [] (repeat-fn (fn [x] (add-i64 x 1)) 5 0))\n",
        ),
        (
            "main.cl",
            "(import [primitives [pure]])\n\
             (import [util [repeat-five]])\n\
             (defn main [] (primitives/pure (repeat-five)))\n",
        ),
    ];
    let cold = project(&files)
        .run("main.cl")
        .env("CRANELISP_MODULE_TRACE", "1")
        .output()
        .assert_exit(5);
    assert!(!cold.stderr.contains("cache hit"), "{}", cold.stderr);
    assert!(
        cold.tmp_exists(".cranelisp-cache/util.o"),
        "the concrete util wrapper must emit the generic self-call specialization into util.o"
    );
    let util_object = cold.tmpdir.join(".cranelisp-cache/util.o");
    let cold_object = fs::read(&util_object).expect("read cold util.o");
    let cold_object_mtime = mtime(&cold, ".cranelisp-cache/util.o");

    let warm = cold
        .run_again()
        .run("main.cl")
        .env("CRANELISP_MODULE_TRACE", "1")
        .output()
        .assert_exit(5);
    assert!(
        warm.stderr.contains("cache hit (.meta valid) for util"),
        "warm JIT execution must load the generic self-call's object from cache:\n{}",
        warm.stderr
    );
    assert_eq!(
        fs::read(&util_object).expect("read warm util.o"),
        cold_object,
        "warm JIT execution must reuse the exact util.o bytes"
    );
    assert_eq!(
        mtime(&warm, ".cranelisp-cache/util.o"),
        cold_object_mtime,
        "warm JIT execution must not rewrite util.o"
    );

    let linked = warm
        .run_again()
        .link_then_run("main.cl")
        .env("CRANELISP_MODULE_TRACE", "1")
        .output()
        .assert_exit(5);
    assert!(
        linked.stderr.contains("cache hit (.meta valid) for util"),
        "linking from the warm project must reuse the generic self-call's cached object:\n{}",
        linked.stderr
    );
    assert_eq!(
        fs::read(&util_object).expect("read util.o after linking"),
        cold_object,
        "linking from the warm project must reuse the exact util.o bytes"
    );
    assert_eq!(
        mtime(&linked, ".cranelisp-cache/util.o"),
        cold_object_mtime,
        "linking from the warm project must not rewrite util.o"
    );
}

const PRE_SIGNATURE_IDENTITY_SCHEMA: u32 = 28;

// spec: design/arch/s122-overload-reorder-publication.md §"Verification
// boundary" — schema-28 sidecar/object pairs use the retired executable-key
// identity. The current schema must reject them with the current compiler
// fingerprint, rebuild the pair, and then serve the rebuilt pair on a warm run.
// The current schema is read from the cold run's stamp, so later bumps keep it.
#[test]
fn schema28_identity_cache_refused_rebuilt_and_reused_warm() {
    let cold = project(&[("main.cl", SCHEMA_MAIN), ("util.cl", SCHEMA_UTIL)])
        .run("main.cl")
        .env("CRANELISP_MODULE_TRACE", "1")
        .output()
        .assert_exit(42);
    let cache_dir = cold.tmpdir.join(".cranelisp-cache");
    let manifest_path = cache_dir.join("manifest.json");
    let meta_path = cache_dir.join("util.meta.json");
    let object_path = cache_dir.join("util.o");
    let manifest = fs::read_to_string(&manifest_path).expect("read manifest.json");
    let meta = fs::read_to_string(&meta_path).expect("read util.meta.json");
    let current_schema = extract_manifest_format_version(&manifest)
        .expect("manifest must carry the current cache format version");
    assert!(
        current_schema > PRE_SIGNATURE_IDENTITY_SCHEMA,
        "the current cache format {current_schema} must postdate the identity migration"
    );
    assert_eq!(
        extract_schema_version(&meta),
        Some(current_schema),
        "the sidecar must stamp the manifest's current schema"
    );
    let compiler_fingerprint = extract_json_string_field(&manifest, "compiler_mtime")
        .expect("manifest must carry the current compiler fingerprint")
        .to_string();
    let build_id =
        extract_build_id(&meta).expect("sidecar must carry the current compiler build identifier");
    assert!(
        object_path.is_file(),
        "util.o must exist beside its sidecar"
    );
    let old_object_mtime = mtime(&cold, ".cranelisp-cache/util.o");

    let stale_manifest = set_json_u32(
        &manifest,
        "\"cache_format_version\":",
        PRE_SIGNATURE_IDENTITY_SCHEMA,
    );
    let stale_meta = set_json_u32(&meta, "\"schema_version\":", PRE_SIGNATURE_IDENTITY_SCHEMA);
    assert_eq!(
        extract_json_string_field(&stale_manifest, "compiler_mtime"),
        Some(compiler_fingerprint.as_str()),
        "the stale-version fixture must retain the current compiler fingerprint"
    );
    assert_eq!(
        extract_build_id(&stale_meta).as_deref(),
        Some(build_id.as_str()),
        "the stale-version fixture must retain the current compiler build identifier"
    );
    fs::write(&manifest_path, stale_manifest).expect("write schema-28 manifest");
    fs::write(&meta_path, stale_meta).expect("write schema-28 util sidecar");
    nap_for_mtime();

    let rebuilt = cold
        .run_again()
        .run("main.cl")
        .env("CRANELISP_MODULE_TRACE", "1")
        .output()
        .assert_exit(42);
    assert!(
        !rebuilt.stderr.contains("cache hit") && !trace_hit(&rebuilt, "main"),
        "schema 28 must be refused before its table/object can be installed:\n{}",
        rebuilt.stderr
    );
    let rebuilt_manifest = fs::read_to_string(&manifest_path).expect("read rebuilt manifest.json");
    let rebuilt_meta = fs::read_to_string(&meta_path).expect("read rebuilt util.meta.json");
    assert_eq!(
        extract_manifest_format_version(&rebuilt_manifest),
        Some(current_schema)
    );
    assert_eq!(extract_schema_version(&rebuilt_meta), Some(current_schema));
    assert_eq!(
        extract_json_string_field(&rebuilt_manifest, "compiler_mtime"),
        Some(compiler_fingerprint.as_str())
    );
    assert_eq!(extract_build_id(&rebuilt_meta), Some(build_id));
    let rebuilt_object_mtime = mtime(&rebuilt, ".cranelisp-cache/util.o");
    assert_ne!(
        rebuilt_object_mtime, old_object_mtime,
        "schema-28 refusal must rebuild util.o instead of installing the paired object"
    );

    let warm = rebuilt
        .run_again()
        .run("main.cl")
        .env("CRANELISP_MODULE_TRACE", "1")
        .output()
        .assert_exit(42);
    assert!(
        warm.stderr.contains("cache hit (.meta valid) for util"),
        "the rebuilt current pair must be reusable on the next warm run:\n{}",
        warm.stderr
    );
    assert_eq!(
        mtime(&warm, ".cranelisp-cache/util.o"),
        rebuilt_object_mtime,
        "a current warm hit must retain the rebuilt object"
    );
}

// spec: repl/spec/18-redefinition.md §18.1 — cold and warm reconstruction
// preserve the callable behaviour.
// defect: class=wrong-reject locus=src/session_v4.rs found=S121 owner=/dev
#[test]
fn cache_restored_sum_field_projection_keeps_ownership_abi() {
    let source = "(import [primitives [Int pure]])\n\
                  (deftype Customer (Addr [:Int a]))\n\
                  (defn r-cust [c] (match c [(Customer.Addr a) a]))\n\
                  (defn main [] (primitives/pure (r-cust (Customer.Addr 40))))\n";
    let uncached = Cranelisp::new()
        .run("main.cl")
        .file("main.cl", source)
        .cli_flag("--no-cache")
        .env("CRANELISP_MODULE_TRACE", "1")
        .output()
        .assert_exit(40);
    assert!(!trace_hit(&uncached, "main"), "{}", uncached.stderr);
    let cold = Cranelisp::new()
        .run("main.cl")
        .file("main.cl", source)
        .env("CRANELISP_MODULE_TRACE", "1")
        .output()
        .assert_exit(40);
    assert!(!trace_hit(&cold, "main"), "{}", cold.stderr);
    let warm = cold
        .run_again()
        .file(
            "driver.cl",
            "(import [main []])\n(defn main [] (main/main))\n",
        )
        .run("driver.cl")
        .env("CRANELISP_MODULE_TRACE", "1")
        .output()
        .assert_exit(40);
    assert!(
        trace_hit(&warm, "main"),
        "warm execution must restore the sum projection's module from cache:\n{}",
        warm.stderr
    );
}

// =============================================================================
// Helpers
// =============================================================================

/// Build a per-test program: drop one or more files into the cwd. Each entry is
/// `(rel_path, contents)`. Returns the builder ready for `.run("main.cl")`
/// (or whichever entry the test wants).
fn project(files: &[(&str, &str)]) -> Cranelisp {
    let mut c = Cranelisp::new();
    for (path, contents) in files {
        c = c.file(path, contents);
    }
    c
}

/// Read the mtime of a path under the test tmpdir.
fn mtime(out: &helpers::e2e::CrOutput, rel: &str) -> SystemTime {
    let full = out.tmpdir.join(rel);
    fs::metadata(&full)
        .unwrap_or_else(|e| panic!("mtime: stat {} failed: {e}", full.display()))
        .modified()
        .unwrap_or_else(|e| panic!("mtime: modified {} failed: {e}", full.display()))
}

/// Sleep just long enough that subsequent file rewrites would bump mtime.
fn nap_for_mtime() {
    std::thread::sleep(Duration::from_millis(50));
}

// =============================================================================
// Cache directory layout — Phase 1 §2 seed (merged from cache_seed.rs)
// =============================================================================

/// spec: design/backend/module-caching.md §10 (Edge Cases — Prelude caching) —
/// cache lives under project_root's `.cranelisp-cache/` (= the per-test TempDir).
#[test]
fn cache_lives_under_project_root() {
    let out = Cranelisp::new()
        .run("user.cl")
        .with_prelude(helpers::e2e::PreludeVariant::PrimitivesOnly)
        .user("(defn main [] (primitives/pure 0))")
        .output()
        .assert_ok();

    assert!(
        out.tmp_exists(".cranelisp-cache"),
        "cache must materialise under project_root (= TempDir); got tmpdir={}, stdout={:?}",
        out.tmpdir.display(),
        out.stdout
    );
}

// =============================================================================
// Single-file sanity & artefact emission
// =============================================================================

// spec: design/backend/module-caching.md §5 — single-file compile with caching works
#[test]
fn cache_single_file_sanity() {
    project(&[(
        "main.cl",
        "(import [primitives [pure]])\n(defn main [] (primitives/pure 42))",
    )])
    .run("main.cl")
    .output()
    .assert_exit(42);
}

// spec: design/backend/module-caching.md §5 — .o file generated after cached compile
#[test]
fn cache_object_file_loadable() {
    let out = project(&[(
        "main.cl",
        "(import [primitives [add-i64 pure]])\n(defn double [x] (add-i64 x x))\n(defn main [] (primitives/pure (double 21)))",
    )])
    .run("main.cl")
    .output()
    .assert_exit(42);

    assert!(out.tmp_exists(".cranelisp-cache/main.meta.json"));
    assert!(out.tmp_exists(".cranelisp-cache/main.o"));
    assert!(out.tmp_exists(".cranelisp-cache/manifest.json"));
    let obj_size = fs::metadata(out.tmpdir.join(".cranelisp-cache/main.o"))
        .unwrap()
        .len();
    assert!(
        obj_size > 0,
        ".o file should be non-empty (got {obj_size} bytes)"
    );
}

// =============================================================================
// Cache-hit equivalence
// =============================================================================

// spec: design/backend/module-caching.md §8 — cached module equals fresh compile
#[test]
fn cache_load_fresh_compile_equivalence() {
    let fresh = project(&[(
        "main.cl",
        "(import [primitives [add-i64 pure]])\n(defn double [x] (add-i64 x x))\n(defn main [] (primitives/pure (double 21)))",
    )])
    .run("main.cl")
    .output()
    .assert_exit(42);

    fresh.run_again().run("main.cl").output().assert_exit(42);
}

// spec: design/backend/module-caching.md §8 + spec/09-macros.md §9.12.1 — an
// imported macro behaves identically on cold compilation and warm cache load.
#[test]
fn cache_load_imports_macros_traits_installed() {
    let fresh = project(&[
        (
            "main.cl",
            "(import [ops [increment]])\n\
             (import [primitives [pure]])\n\
             (defn main [] (primitives/pure (increment 9)))",
        ),
        (
            "ops.cl",
            "(import [primitives [add-i64]])\n\
             (defmacro increment [x] `(add-i64 ~x 1))",
        ),
    ])
    .run("main.cl")
    .output()
    .assert_exit(10);

    fresh.run_again().run("main.cl").output().assert_exit(10);
}

// spec: spec/07-traits.md §7.3 + spec/08-modules.md §8.5 +
// design/backend/module-caching.md §8 — a sibling module's impl remains
// available after cache restoration. Qualified and imported-bare trait
// references are equivalent controls: the cache must preserve both.
// defect: class=enumeration-miss locus=src/process_form/cache_restore.rs::cross-module-impl-enrollment found=S117 owner=/dev
#[test]
fn cache_restores_sibling_written_trait_impls_for_dispatch() {
    fn program(qualified: bool) -> Cranelisp {
        let impl_head = if qualified { "main.lib/Show" } else { "Show" };
        let impl_import = if qualified {
            ""
        } else {
            "(import [main.lib [Show]])\n"
        };
        project(&[
            (
                "main/lib.cl",
                "(deftrait Show (show [self] primitives/Int))\n",
            ),
            (
                "main/impls.cl",
                &format!(
                    "(import [primitives [Int]])\n\
                     {impl_import}\
                     (deftype W [:Int n])\n\
                     (impl {impl_head} W\n\
                       (defn show [w] (match w [(W n) n])))\n"
                ),
            ),
            (
                "main.cl",
                "(mod lib)\n\
                 (mod impls)\n\
                 (import [primitives [pure]])\n\
                 (import [main.lib [show]])\n\
                 (import [main.impls [W]])\n\
                 (defn main [] (primitives/pure (show (W 7))))\n",
            ),
        ])
    }

    let qualified_fresh = program(true).run("main.cl").output().assert_exit(7);
    let qualified_warm = qualified_fresh.run_again().run("main.cl").output();

    let bare_fresh = program(false).run("main.cl").output().assert_exit(7);
    let bare_warm = bare_fresh.run_again().run("main.cl").output();

    let failures = [("qualified", qualified_warm), ("bare/imported", bare_warm)]
        .into_iter()
        .filter(|(_, out)| out.status.code() != Some(7))
        .map(|(label, out)| {
            format!(
                "[{label}] exit={:?}\nstdout:\n{}\nstderr:\n{}",
                out.status.code(),
                out.stdout,
                out.stderr
            )
        })
        .collect::<Vec<_>>();
    assert!(
        failures.is_empty(),
        "cache-restored sibling impls MUST remain dispatchable for both trait-reference spellings:\n{}",
        failures.join("\n")
    );
}

// spec: design/backend/module-caching.md §8 — pipeline cache hit second compile
#[test]
fn cache_pipeline_hit_second_compile() {
    let first = project(&[(
        "main.cl",
        "(import [primitives [pure]])\n(defn val [] 77)\n(defn main [] (primitives/pure (val)))",
    )])
    .run("main.cl")
    .output()
    .assert_exit(77);

    assert!(first.tmp_exists(".cranelisp-cache/main.meta.json"));

    first.run_again().run("main.cl").output().assert_exit(77);
}

// spec: design/backend/module-caching.md §8 — pipeline cache miss on source change
#[test]
fn cache_pipeline_miss_on_source_change() {
    let first = project(&[(
        "main.cl",
        "(import [primitives [pure]])\n(defn val [] 100)\n(defn main [] (primitives/pure (val)))",
    )])
    .run("main.cl")
    .output()
    .assert_exit(100);

    let second = first.run_again().file(
        "main.cl",
        "(import [primitives [pure]])\n(defn val [] 123)\n(defn main [] (primitives/pure (val)))",
    );

    second.run("main.cl").output().assert_exit(123);
}

// spec: design/backend/module-caching.md §3 — pipeline transitive invalidation cascade
// (e2e shape: dep change cascades through the pipeline; observable as the
// dependent producing the new value rather than a stale-cache value.)
#[test]
fn cache_invalidation_transitive_pipeline() {
    let first = project(&[(
        "main.cl",
        "(import [primitives [pure]])\n(defn base [] 10)\n(defn main [] (primitives/pure (base)))",
    )])
    .run("main.cl")
    .output()
    .assert_exit(10);

    first
        .run_again()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(defn base [] 20)\n(defn main [] (primitives/pure (base)))",
        )
        .run("main.cl")
        .output()
        .assert_exit(20);
}

// =============================================================================
// Multi-module cache integration
// =============================================================================

// spec: design/backend/module-caching.md §8 — multi-module cache hit with cross-module call
#[test]
fn cache_multi_module_hit_cross_module_call() {
    let fresh = project(&[
        (
            "main.cl",
            "(import [primitives [pure]])\n(import [util [helper]])\n(defn main [] (primitives/pure (helper 21)))",
        ),
        (
            "util.cl",
            "(import [primitives [add-i64]])\n(defn helper [x] (add-i64 x x))",
        ),
    ])
    .run("main.cl")
    .output()
    .assert_exit(42);

    assert!(fresh.tmp_exists(".cranelisp-cache/manifest.json"));
    assert!(fresh.tmp_exists(".cranelisp-cache/util.meta.json"));
    assert!(fresh.tmp_exists(".cranelisp-cache/util.o"));

    fresh.run_again().run("main.cl").output().assert_exit(42);
}

// spec: design/backend/module-caching.md §8 — multi-module cache hit with transitive imports
//
// Regression guard for `--run main.cl` over a project whose entry module
// carries `(mod ...)` declarations: the `--run` driver discovers the entry's
// `(mod ...)` declarations before checking for `main`, then serves the whole
// graph from the disk cache on the second run.
#[test]
fn cache_multi_module_transitive_imports() {
    let fresh = project(&[
        (
            "main.cl",
            "(import [primitives [pure]])\n(mod mid)\n(import [main.mid [relay]])\n(defn main [] (primitives/pure (relay)))",
        ),
        (
            "main/mid.cl",
            "(mod leaf)\n(import [main.mid.leaf [base-val]])\n(defn relay [] (base-val))",
        ),
        ("main/mid/leaf.cl", "(defn base-val [] 77)"),
    ])
    .run("main.cl")
    .output()
    .assert_exit(77);

    assert!(
        fresh.tmp_exists(".cranelisp-cache/main"),
        "submodule cache directory should exist for main/"
    );

    fresh.run_again().run("main.cl").output().assert_exit(77);
}

// spec: spec/08-modules.md §8.2.3/§8.2.5 + design/backend/module-caching.md §8
// — a declared private child is loaded on both the fresh and cache-hit paths.
// defect: class=enumeration-miss locus=src/process_form/cache_restore.rs::declared-submodule-enrollment found=S117 owner=/dev
#[test]
fn cache_restored_parent_enrols_private_test_child() {
    let fresh = project(&[
        (
            "m.cl",
            "(import [primitives [Int]])\n\
             (mod- test)\n\
             (defn probe [] :Int 42)\n",
        ),
        (
            "m/test.cl",
            "(import [primitives [*]])\n\
             (defn test-cache-child [] :(Option String)\n\
               (if true None (Some \"never\")))\n",
        ),
    ])
    .repl()
    .stdin("(import [m [probe]])\n/run-tests m.test\n")
    .output()
    .assert_ok()
    .assert_stdout_contains("1 passed");

    fresh
        .run_again()
        .repl()
        .stdin("(import [m [probe]])\n/run-tests m.test\n")
        .output()
        .assert_ok()
        .assert_stdout_contains("1 passed");
}

// spec: design/backend/module-caching.md §6 — multi-module cache invalidation on dep change
#[test]
fn cache_multi_module_invalidation_dependency_change() {
    let first = project(&[
        (
            "main.cl",
            "(import [primitives [pure]])\n(import [util [helper]])\n(defn main [] (primitives/pure (helper 10)))",
        ),
        (
            "util.cl",
            "(import [primitives [add-i64]])\n(defn helper [x] (add-i64 x 1))",
        ),
    ])
    .run("main.cl")
    .output()
    .assert_exit(11);

    first
        .run_again()
        .file(
            "util.cl",
            "(import [primitives [add-i64]])\n(defn helper [x] (add-i64 x x))",
        )
        .run("main.cl")
        .output()
        .assert_exit(20);
}

// spec: design/backend/module-caching.md §6 — unchanged dep stays cached (mtime preserved)
#[test]
fn cache_multi_module_unchanged_dep_stays_cached() {
    let first = project(&[
        (
            "main.cl",
            "(import [primitives [pure]])\n(import [util [helper]])\n(defn main [] (primitives/pure (helper 5)))",
        ),
        (
            "util.cl",
            "(import [primitives [add-i64]])\n(defn helper [x] (add-i64 x x))",
        ),
    ])
    .run("main.cl")
    .output()
    .assert_exit(10);

    let mtime1 = mtime(&first, ".cranelisp-cache/util.meta.json");
    nap_for_mtime();

    let second = first
        .run_again()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(import [util [helper]])\n(defn main [] (primitives/pure (helper 7)))",
        )
        .run("main.cl")
        .output()
        .assert_exit(14);

    let mtime2 = mtime(&second, ".cranelisp-cache/util.meta.json");
    assert_eq!(
        mtime1, mtime2,
        "util's .meta.json must NOT be rewritten when util's source is unchanged"
    );
}

// spec: design/backend/module-caching.md §8 — multi-module with multiple imports from one dep
#[test]
fn cache_multi_module_multiple_imports() {
    let fresh = project(&[
        (
            "main.cl",
            "(import [primitives [pure]])\n(import [util [add-one double]])\n(defn main [] (primitives/pure (add-one (double 10))))",
        ),
        (
            "util.cl",
            "(import [primitives [add-i64]])\n\
             (defn add-one [x] (add-i64 x 1))\n\
             (defn double [x] (add-i64 x x))",
        ),
    ])
    .run("main.cl")
    .output()
    .assert_exit(21);

    fresh.run_again().run("main.cl").output().assert_exit(21);
}

// spec: design/backend/module-caching.md §8 — main imports from two independent modules
#[test]
fn cache_multi_module_two_deps() {
    let fresh = project(&[
        (
            "main.cl",
            "(import [primitives [pure]])\n\
             (import [math [square]])\n\
             (import [constants [base-val]])\n\
             (defn main [] (primitives/pure (square (base-val))))",
        ),
        (
            "math.cl",
            "(import [primitives [mul-i64]])\n(defn square [x] (mul-i64 x x))",
        ),
        ("constants.cl", "(defn base-val [] 7)"),
    ])
    .run("main.cl")
    .output()
    .assert_exit(49);

    assert!(fresh.tmp_exists(".cranelisp-cache/math.meta.json"));
    assert!(fresh.tmp_exists(".cranelisp-cache/constants.meta.json"));

    let second = fresh.run_again().run("main.cl").output().assert_exit(49);

    // Change one dep; the other stays cached and main re-runs with new value.
    second
        .run_again()
        .file("constants.cl", "(defn base-val [] 3)")
        .run("main.cl")
        .output()
        .assert_exit(9);
}

// =============================================================================
// Prelude caching
// =============================================================================

// spec: design/backend/module-caching.md §10 — prelude cached on first build
#[test]
fn cache_prelude_modules_cached() {
    let first = project(&[
        (
            "main.cl",
            "(import [primitives [pure]])\n(defn main [] (primitives/pure 42))",
        ),
        ("prelude.cl", "(defn id [x] x)"),
    ])
    .run("main.cl")
    .output()
    .assert_exit(42);

    assert!(first.tmp_exists(".cranelisp-cache/prelude.meta.json"));

    let mtime1 = mtime(&first, ".cranelisp-cache/prelude.meta.json");
    nap_for_mtime();

    let second = first.run_again().run("main.cl").output().assert_exit(42);

    let mtime2 = mtime(&second, ".cranelisp-cache/prelude.meta.json");
    assert_eq!(
        mtime1, mtime2,
        "prelude .meta.json must not be rewritten on cache hit"
    );
}

// spec: design/backend/module-caching.md §10 — prelude change invalidates user module
#[test]
fn cache_prelude_change_invalidates_user_module() {
    let first = project(&[
        (
            "main.cl",
            "(import [primitives [pure]])\n(defn main [] (primitives/pure 42))",
        ),
        ("prelude.cl", "(defn id [x] x)"),
    ])
    .run("main.cl")
    .output()
    .assert_exit(42);

    first
        .run_again()
        .file("prelude.cl", "(defn id [x] x)\n(defn const [x y] x)")
        .run("main.cl")
        .output()
        .assert_exit(42);
}

// spec: design/backend/module-caching.md §8 — multi-module with prelude works
#[test]
fn cache_multi_module_with_prelude() {
    let fresh = project(&[
        (
            "main.cl",
            "(import [primitives [pure]])\n(import [util [helper]])\n(defn main [] (primitives/pure (helper 5)))",
        ),
        (
            "util.cl",
            "(import [primitives [add-i64]])\n(defn helper [x] (add-i64 x x))",
        ),
        ("prelude.cl", "(defn id [x] x)"),
    ])
    .run("main.cl")
    .output()
    .assert_exit(10);

    fresh.run_again().run("main.cl").output().assert_exit(10);
}

// =============================================================================
// REPL restart / --link cache reuse
// =============================================================================

// spec: design/backend/module-caching.md §10 — REPL restart cache hit (helper.meta.json mtime preserved)
#[test]
fn cache_repl_restart_cache_hit() {
    let first = project(&[
        (
            "main.cl",
            "(import [primitives [pure]])\n(import [helper [add-one]])\n(defn main [] (primitives/pure (add-one 41)))",
        ),
        (
            "helper.cl",
            "(import [primitives [add-i64]])\n(defn add-one [x] (add-i64 x 1))",
        ),
    ])
    .run("main.cl")
    .output()
    .assert_exit(42);

    assert!(first.tmp_exists(".cranelisp-cache/helper.meta.json"));
    let m1 = mtime(&first, ".cranelisp-cache/helper.meta.json");
    nap_for_mtime();

    let second = first.run_again().run("main.cl").output().assert_exit(42);

    let m2 = mtime(&second, ".cranelisp-cache/helper.meta.json");
    assert_eq!(
        m1, m2,
        "helper .meta.json must not be rewritten on REPL-restart cache hit"
    );
}

// spec: design/backend/module-caching.md §10 — incremental monomorphisation (cached dep usable)
#[test]
fn cache_repl_incremental_monomorphisation() {
    let first = project(&[
        (
            "main.cl",
            "(import [primitives [pure]])\n(import [math [double]])\n(defn main [] (primitives/pure (double 21)))",
        ),
        (
            "math.cl",
            "(import [primitives [add-i64]])\n(defn double [x] (add-i64 x x))",
        ),
    ])
    .run("main.cl")
    .output()
    .assert_exit(42);

    first
        .run_again()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(import [math [double]])\n(defn main [] (primitives/pure (double 10)))",
        )
        .run("main.cl")
        .output()
        .assert_exit(20);
}

// spec: design/backend/module-caching.md §11 — quick-build links cached .o files (mtime preserved)
#[test]
fn cache_quick_build_links_cached_objects() {
    let first = project(&[
        (
            "main.cl",
            "(import [primitives [pure]])\n(import [helper [double]])\n(defn main [] (primitives/pure (double 21)))",
        ),
        (
            "helper.cl",
            "(import [primitives [add-i64]])\n(defn double [x] (add-i64 x x))",
        ),
    ])
    .run("main.cl")
    .output()
    .assert_exit(42);

    assert!(first.tmp_exists(".cranelisp-cache/helper.o"));
    let helper_obj_size = fs::metadata(first.tmpdir.join(".cranelisp-cache/helper.o"))
        .unwrap()
        .len();
    assert!(helper_obj_size > 0);

    let m1 = mtime(&first, ".cranelisp-cache/helper.o");
    nap_for_mtime();

    let second = first.run_again().run("main.cl").output().assert_exit(42);

    let m2 = mtime(&second, ".cranelisp-cache/helper.o");
    assert_eq!(m1, m2, "helper.o must not be rewritten on cache hit");
}

// spec: design/backend/module-caching.md §11 — cold-start (no cache present) produces correct result
#[test]
fn cache_quick_build_fallback_on_missing_cache() {
    let out = project(&[
        (
            "main.cl",
            "(import [primitives [pure]])\n(import [helper [triple]])\n(defn main [] (primitives/pure (triple 14)))",
        ),
        (
            "helper.cl",
            "(import [primitives [add-i64]])\n(defn triple [x] (add-i64 x (add-i64 x x)))",
        ),
    ])
    .run("main.cl")
    .output()
    .assert_exit(42);

    assert!(out.tmp_exists(".cranelisp-cache/manifest.json"));
    assert!(out.tmp_exists(".cranelisp-cache/helper.meta.json"));
}

// =============================================================================
// Round-trip observable equivalence (G.11 — runtime parity only; structural
// SymbolTable inspection is internal-API, quarantined.)
// =============================================================================

// spec: design/backend/module-caching.md §14 — single-module round-trip
#[test]
fn cache_round_trip_single_module_observable_equivalence() {
    let fresh = project(&[(
        "main.cl",
        "(import [primitives [pure]])\n(defn main [] (primitives/pure 99))",
    )])
    .run("main.cl")
    .output()
    .assert_exit(99);

    assert!(fresh.tmp_exists(".cranelisp-cache/main.meta.json"));

    fresh.run_again().run("main.cl").output().assert_exit(99);
}

// spec: design/backend/module-caching.md §14 — multi-module round-trip with cross-module call
#[test]
fn cache_round_trip_multi_module_observable_equivalence() {
    let fresh = project(&[
        (
            "main.cl",
            "(import [primitives [pure]])\n(import [util [helper]])\n(defn main [] (primitives/pure (helper 21)))",
        ),
        (
            "util.cl",
            "(import [primitives [add-i64]])\n(defn helper [x] (add-i64 x x))",
        ),
    ])
    .run("main.cl")
    .output()
    .assert_exit(42);

    assert!(fresh.tmp_exists(".cranelisp-cache/util.meta.json"));

    fresh.run_again().run("main.cl").output().assert_exit(42);
}

// spec: design/backend/module-caching.md §3 — cache invalidation on dep change is observable
#[test]
fn cache_invalidation_on_dep_change_e2e() {
    let first = project(&[
        (
            "main.cl",
            "(import [primitives [pure]])\n(import [dep [val]])\n(defn main [] (primitives/pure (val)))",
        ),
        ("dep.cl", "(defn val [] 11)"),
    ])
    .run("main.cl")
    .output()
    .assert_exit(11);

    assert!(first.tmp_exists(".cranelisp-cache/dep.meta.json"));

    first
        .run_again()
        .file("dep.cl", "(defn val [] 22)")
        .run("main.cl")
        .output()
        .assert_exit(22);
}

// =============================================================================
// REPL-mode cache integration — Wave 6 batch 2 Part A carry-forward
//
// Per the Wave 6 batch 2 audit: the existing
// `cache_repl_restart_cache_hit` and `cache_repl_incremental_monomorphisation`
// cover the *batch-mode* (`--run`) cache restart flow. The legacy
// `tests/sprint23.rs::cache_repl_*` cluster covers the *interactive REPL
// session* (stdin-driven) cache write/load/reset surface — a distinct
// angle preserved per Wave 5.5/5.6 multi-angle rule. `cache_writer_survives_reset`
// is the sole `/reset`-+-cache test in the codebase.
//
// SPRINT 78 NOTE — the three TestStandard-prelude tests below
// (`cache_repl_writes_manifest_on_prelude_load`,
//  `cache_repl_second_session_loads_prelude_from_cache`,
//  `cache_repl_writer_survives_slash_reset`) now PASS. They use the QA-owned
// `PreludeVariant::TestStandard` fixture
// (`tests/fixtures/preludes/test-standard.cl`), which loads NO real workspace
// stdlib, so there was never anything to decouple. They had been RED at the
// FIRST session on a genuine TRAIT-OPERATOR codegen defect: `(+ N M)` against a
// prelude that declares `Num`/`impl Num Int` raised `undefined function: +`
// ("codegen failed for /"). That SAME defect was the trait-operator prelude
// fallback gap tracked as FIXME 0315, RESOLVED in S78 — it had also red-ed ~12
// tests in `tests/spec_07_traits.rs` (`operator_plus_int`, `operator_plus_float`,
// `trait_impl_body_uses_operator`, `constrained_polymorphism_int_then_float`,
// …), which carried the minimal repro. The cache trio were downstream
// casualties: the empty-prelude / plain-fn cache siblings
// (`cache_repl_empty_prelude_session_2_evaluates_literal`,
//  `cache_repl_minimal_plain_fn_prelude_restored_on_session_2`) always PASSED,
// proving the cache-hit machinery was fine and the failure was the prelude's
// operator dispatch, not the cache. (Earlier mis-attribution to the stdlib glob
// collision, FIXME 0312, was incorrect — the real cause was the trait-operator
// fallback, FIXME 0315.)
// =============================================================================

// spec: design/int/repl-lifecycle.md §4.1 — Cache Write After Module Compilation.
//       repl/spec.md §14.7 — Interaction with Object Cache.
//   When the REPL compiles prelude modules at startup (here the
//   TestStandard fixture prelude), `.cranelisp-cache/manifest.json`
//   is materialised in the project_root (= per-test TempDir).
//
// (carry: legacy/sprint23.rs::cache_repl_writes_on_import)
#[test]
fn cache_repl_writes_manifest_on_prelude_load() {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(helpers::e2e::PreludeVariant::TestStandard)
        .stdin("(+ 1 2)\n/quit\n")
        .output();

    assert!(
        out.stdout.contains("3"),
        "prelude operator should evaluate: stdout={:?}",
        out.stdout
    );
    assert!(
        out.tmp_exists(".cranelisp-cache/manifest.json"),
        "cache manifest should exist after REPL startup with prelude; tmpdir={}",
        out.tmpdir.display()
    );
}

// spec: design/int/repl-lifecycle.md §4.2 — Cache Load on Startup/Reset.
//       repl/spec.md §14.7 — Interaction with Object Cache.
//   Two REPL sessions in the same project root: first populates cache,
//   second loads prelude from cache. Both produce identical results.
//
//   Note: legacy header documents Sprint 59 Workstream A resolution —
//   the cache-hit arm of `inject_prelude_if_needed` now calls
//   `register_imports` on the user-module check state with an
//   `ImportNames::Glob` spec for `prelude`, matching the fresh-compile
//   arm. This test guards that resolution.
//
// (carry: legacy/sprint23.rs::cache_repl_loads_on_startup)
#[test]
fn cache_repl_second_session_loads_prelude_from_cache() {
    let first = Cranelisp::new()
        .repl()
        .with_prelude(helpers::e2e::PreludeVariant::TestStandard)
        .stdin("(+ 40 2)\n/quit\n")
        .output();

    assert!(
        first.stdout.contains("42"),
        "first session should evaluate via prelude: stdout={:?}",
        first.stdout
    );
    assert!(
        first.tmp_exists(".cranelisp-cache/manifest.json"),
        "cache must materialise after first session"
    );

    // Second session — same TempDir, prelude from cache.
    let second = first
        .run_again()
        .repl()
        .with_prelude(helpers::e2e::PreludeVariant::TestStandard)
        .stdin("(+ 40 2)\n/quit\n")
        .output();

    assert!(
        second.stdout.contains("42"),
        "second session (cache loaded) should also produce 42: stdout={:?}",
        second.stdout
    );
}

// spec: design/int/repl-lifecycle.md §2.3 — Prelude Reload After Reset.
//       design/int/repl-lifecycle.md §4.2 — Cache Load on Startup/Reset.
//   After `/reset`, the prelude reload still produces working state and
//   the cache survives across the reset. This is the ONLY `/reset`+cache
//   integration test in the suite.
//
// (carry: legacy/sprint23.rs::cache_writer_survives_reset)
#[test]
fn cache_repl_writer_survives_slash_reset() {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(helpers::e2e::PreludeVariant::TestStandard)
        .stdin("(+ 3 4)\n/reset\n(+ 5 6)\n/quit\n")
        .output();

    assert!(
        out.stdout.contains("7"),
        "before /reset, (+ 3 4) should produce 7: stdout={:?}",
        out.stdout
    );
    assert!(
        out.stdout.contains("11"),
        "after /reset, (+ 5 6) should produce 11 (prelude reloaded): stdout={:?}",
        out.stdout
    );
    assert!(
        out.tmp_exists(".cranelisp-cache/manifest.json"),
        "cache manifest must survive /reset"
    );
}

// =============================================================================
// Sprint 59 Workstream A — cache-hit prelude-restoration regression guards.
//
// Sibling tests to `cache_repl_second_session_loads_prelude_from_cache` (which
// uses TestStandard prelude — operators + traits + ADTs). These two reductions
// partition the discrimination axis the original Sprint 59 bug investigation
// needed:
//
//   - Plain prelude (single defn, no operators / traits / impls): if session 2
//     fails to call it, the bug is universal across binding shapes.
//   - Empty prelude (no symbols at all): exercises only the cache-hit
//     module-load pathway. If session 2 fails on a literal, the bug is at the
//     module level, not the symbol-rebinding level.
//
// Carried from `tests/legacy/sprint59_cache_repro.rs` per the Sprint 64 Wave 6
// batch 3 audit. Headed by FIXME 0145.
// =============================================================================

// spec: design/int/repl-lifecycle.md §4.2 — Cache Load on Startup/Reset.
//       repl/spec.md §15.2 — session-persistence cache-hit symbol restoration.
//   Reduction A: smallest possible prelude — single plain `(defn f [] 42)`.
//   No traits, no impls, no operators. If session 2 cannot call `f`,
//   cache-hit prelude restoration is broken for EVERY binding type — not
//   just operator/trait machinery.
//
// A cache-restored prelude establishes the same fallback as a fresh one:
//   design/int/int.md §6.5.
//
// (carry: legacy/sprint59_cache_repro.rs::s59_cache_hit_plain_prelude_fn_not_restored)
#[test]
fn cache_repl_minimal_plain_fn_prelude_restored_on_session_2() {
    // Drop a single-defn prelude under a per-test lib dir; route CRANELISP_LIB
    // there so the binary auto-discovers it.
    let first = Cranelisp::new()
        .repl()
        .file("lib/prelude.cl", "(defn f [] 42)\n")
        .lib_dir("lib")
        .stdin("(f)\n/quit\n")
        .output();

    assert!(
        first.stdout.contains("42"),
        "session 1 should print 42 (fresh compile): stdout={:?}",
        first.stdout
    );
    assert!(
        first.tmp_exists(".cranelisp-cache/manifest.json"),
        "session 1 should populate cache manifest for a prelude with at least one export"
    );

    // Session 2 — same TempDir, prelude resolves via cache hit.
    let second = first
        .run_again()
        .repl()
        .lib_dir("lib")
        .stdin("(f)\n/quit\n")
        .output();

    assert!(
        second.stdout.contains("42"),
        "session 2 (cache hit) should also print 42; stdout={:?} stderr={:?}",
        second.stdout,
        second.stderr
    );
}

// spec: design/int/repl-lifecycle.md §4.2 — Cache Load on Startup/Reset.
//       repl/spec.md §15.2 — empty-prelude pathway (negative control).
//   Reduction B: empty prelude — no bindings to rebind. Exercises only the
//   cache-hit module-load pathway. If this fails, the bug is at the
//   module-load level (not symbol rebinding). Negative-control rung.
//
// REGRESSION-GUARD: Sprint 59 Workstream A — discriminator probe.
//
// (carry: legacy/sprint59_cache_repro.rs::s59_cache_hit_empty_prelude_basic_eval_works)
#[test]
fn cache_repl_empty_prelude_session_2_evaluates_literal() {
    let first = Cranelisp::new()
        .repl()
        .file("lib/prelude.cl", ";; empty\n")
        .lib_dir("lib")
        .stdin("42\n/quit\n")
        .output();

    assert!(
        first.stdout.contains("42"),
        "session 1 should print 42: stdout={:?}",
        first.stdout
    );

    // Session 2 — same TempDir, empty prelude reloaded from cache.
    let second = first
        .run_again()
        .repl()
        .lib_dir("lib")
        .stdin("42\n/quit\n")
        .output();

    assert!(
        second.stdout.contains("42"),
        "session 2 with empty prelude should also print 42; stdout={:?} stderr={:?}",
        second.stdout,
        second.stderr
    );
}

// =============================================================================
// Sprint 60 Workstream C — `.meta.json` build_id field
// =============================================================================
//
// Three regression guards covering the user-surface invariant of the
// build-id cache invalidation extension. Unit-tier coverage for the
// serialise/deserialise path lives in
// `crates/cranelisp-backend/src/cache/serialize.rs`
// (`build_id_round_trip_succeeds`, `stale_build_id_produces_build_id_mismatch`,
// `missing_build_id_field_routes_cache_stale`); these e2e tests prove
// the user-surface invariant fires through the binary subprocess.
// Carry from the Sprint 64 Wave 6 batch 4 audit.

/// Trivial single-file program used by the build_id tests below. `main`
/// returns 0 (spec §12.6) so `assert_ok()` is the right assertion.
const BUILD_ID_SRC: &str = "(import [primitives [add-i64 pure]])\n(defn double [x] (add-i64 x x))\n(defn main [] (primitives/pure (double 0)))";

/// Extract the `build_id` string from the raw `.meta.json` text. Returns
/// `None` if the field is absent. Narrow parser — looks for
/// `"build_id":"..."` as a top-level field; avoids a serde_json dep.
fn extract_build_id(meta_text: &str) -> Option<String> {
    let needle = "\"build_id\":";
    let idx = meta_text.find(needle)?;
    let after = &meta_text[idx + needle.len()..];
    let after = after.trim_start();
    let after = after.strip_prefix('"')?;
    let end = after.find('"')?;
    Some(after[..end].to_string())
}

/// Rewrite the `build_id` field's value in raw JSON text. Panics if the
/// field is absent — caller must ensure presence first.
fn set_build_id(meta_text: &str, new_value: &str) -> String {
    let needle = "\"build_id\":";
    let idx = meta_text
        .find(needle)
        .expect("meta text must contain build_id field for set_build_id");
    let before = &meta_text[..idx + needle.len()];
    let after = &meta_text[idx + needle.len()..];
    let after_trim = after.trim_start();
    assert!(
        after_trim.starts_with('"'),
        "build_id value must be a JSON string; got: {after:.60}…"
    );
    let val_start = after.len() - after_trim.len() + 1;
    let rest = &after[val_start..];
    let end = rest
        .find('"')
        .expect("unterminated build_id value in meta.json");
    let suffix = &rest[end..]; // starts with closing `"`
    format!("{before}\"{new_value}{suffix}")
}

/// Remove the `build_id` field (and trailing comma if present) for the
/// pre-Sprint-60 shape simulation.
fn remove_build_id(meta_text: &str) -> String {
    let needle = "\"build_id\":";
    let idx = meta_text
        .find(needle)
        .expect("meta text must contain build_id field for remove_build_id");
    let after = &meta_text[idx + needle.len()..];
    let after_trim_offset = after.len() - after.trim_start().len();
    let val = &after[after_trim_offset + 1..]; // skip opening quote
    let end_quote = val
        .find('"')
        .expect("unterminated build_id value in meta.json");
    let mut end_idx = idx + needle.len() + after_trim_offset + 1 + end_quote + 1;
    let tail = &meta_text[end_idx..];
    if tail.trim_start().starts_with(',') {
        let ws = tail.len() - tail.trim_start().len();
        end_idx += ws + 1 /* the comma */;
        let after_comma = &meta_text[end_idx..];
        let ws2 = after_comma.len() - after_comma.trim_start().len();
        end_idx += ws2;
    }
    format!("{}{}", &meta_text[..idx], &meta_text[end_idx..])
}

// spec: design/backend/module-caching.md §4 — Serialization Format.
//   First compile populates `.meta.json` with a non-empty build_id, and
//   schema_version remains co-present (additive, not substitutive — Sprint
//   60 Architecture Review Condition 3).
//
// REGRESSION-GUARD: Sprint 60 Workstream C — write-side e2e wrapper
//   around unit `build_id_round_trip_succeeds` in
//   crates/cranelisp-backend/src/cache/serialize.rs.
//
// (carry: legacy/sprint60_cache_build_marker.rs::cache_meta_carries_build_id_after_first_compile)
#[test]
fn cache_meta_carries_build_id_after_first_compile() {
    let out = Cranelisp::new()
        .run("main.cl")
        .file("main.cl", BUILD_ID_SRC)
        .output()
        .assert_ok();

    let meta_path = out.tmpdir.join(".cranelisp-cache").join("main.meta.json");
    assert!(
        meta_path.exists(),
        "main.meta.json must be written under .cranelisp-cache/"
    );
    let text = fs::read_to_string(&meta_path).expect("read main.meta.json");
    let build_id = extract_build_id(&text)
        .unwrap_or_else(|| panic!("meta.json must carry a build_id field; got:\n{text}"));
    assert!(
        !build_id.is_empty(),
        "build_id must be non-empty; meta=\n{text}"
    );
    // Negative guard: schema_version must remain alongside build_id.
    // Additive (Sprint 60 Architecture Review Condition 3), not substitutive.
    assert!(
        text.contains("\"schema_version\":"),
        "schema_version must remain alongside build_id; meta=\n{text}"
    );
}

// spec: design/backend/module-caching.md §6 — Cache Invalidation Strategy.
//   Tampering with build_id forces a fresh build on the next compile:
//   second compile MUST succeed, and meta.build_id MUST be re-stamped to
//   the original (proving the cache miss + re-emit path ran rather than
//   silently honouring the stale meta).
//
// REGRESSION-GUARD: Sprint 60 Workstream C — invalidation-side e2e
//   wrapper around unit `stale_build_id_produces_build_id_mismatch`.
//
// (carry: legacy/sprint60_cache_build_marker.rs::cache_meta_with_stale_build_id_triggers_recompile)
#[test]
fn cache_meta_with_stale_build_id_triggers_recompile() {
    let first = Cranelisp::new()
        .run("main.cl")
        .file("main.cl", BUILD_ID_SRC)
        .output()
        .assert_ok();

    let meta_path = first.tmpdir.join(".cranelisp-cache").join("main.meta.json");
    let original_text = fs::read_to_string(&meta_path).expect("read main.meta.json");
    let original_build_id = extract_build_id(&original_text).expect("first compile wrote build_id");

    // Patch meta.build_id to a synthetic stale value.
    let patched_text = set_build_id(&original_text, "0.0.0+stale-synthetic");
    assert_eq!(
        extract_build_id(&patched_text).as_deref(),
        Some("0.0.0+stale-synthetic"),
        "patch must land before second compile"
    );
    fs::write(&meta_path, &patched_text).expect("write patched meta");

    // Second compile in the same TempDir — cache must miss and re-emit.
    let second = first.run_again().run("main.cl").output().assert_ok();

    let after_path = second
        .tmpdir
        .join(".cranelisp-cache")
        .join("main.meta.json");
    let after_text = fs::read_to_string(&after_path).expect("read meta after rebuild");
    let rewritten_build_id = extract_build_id(&after_text).expect("rebuild must restore build_id");
    // Negative: the stale sentinel MUST NOT survive — its survival would
    // mean the cache honoured the patched meta (i.e. invalidation didn't fire).
    assert_ne!(
        rewritten_build_id, "0.0.0+stale-synthetic",
        "stale build_id survived — cache did not invalidate on build_id mismatch"
    );
    assert_eq!(
        rewritten_build_id, original_build_id,
        "rebuild must stamp the current build_id (same as first compile)"
    );
}

// spec: design/backend/module-caching.md §6 — pre-Sprint-60 `.meta.json`
//   shape (no `build_id` field at all) MUST be treated as stale. Simulated
//   by removing the field from a freshly-written meta.
//
// REGRESSION-GUARD: Sprint 60 Workstream C — schema-evolution e2e wrapper
//   around unit `missing_build_id_field_routes_cache_stale`.
//
// (carry: legacy/sprint60_cache_build_marker.rs::cache_meta_without_build_id_field_triggers_recompile)
#[test]
fn cache_meta_without_build_id_field_triggers_recompile() {
    let first = Cranelisp::new()
        .run("main.cl")
        .file("main.cl", BUILD_ID_SRC)
        .output()
        .assert_ok();

    let meta_path = first.tmpdir.join(".cranelisp-cache").join("main.meta.json");
    let original_text = fs::read_to_string(&meta_path).expect("read main.meta.json");
    let original_build_id = extract_build_id(&original_text).expect("first compile wrote build_id");

    // Strip the build_id field entirely — pre-Sprint-60 cache shape.
    let patched_text = remove_build_id(&original_text);
    fs::write(&meta_path, &patched_text).expect("write patched meta");
    let verify = fs::read_to_string(&meta_path).expect("re-read patched meta");
    assert!(
        extract_build_id(&verify).is_none(),
        "patched meta must have no build_id field; got:\n{verify}"
    );

    // Second compile — cache must miss and rebuild.
    let second = first.run_again().run("main.cl").output().assert_ok();

    let after_path = second
        .tmpdir
        .join(".cranelisp-cache")
        .join("main.meta.json");
    let after_text = fs::read_to_string(&after_path).expect("read meta after rebuild");
    let restored = extract_build_id(&after_text).expect("rebuild must restore build_id");
    assert_eq!(
        restored, original_build_id,
        "rebuild must stamp the current build_id on pre-Sprint-60-shape caches"
    );
}

// =============================================================================
// L-B3(1)–(3) — CRANELISP_NO_OWNERSHIP cache-manifest key (S101 stage M)
// =============================================================================
//
// S101 Phase-5 stage 1 QA-first RED set (`tests/plan/s100-ownership-verification.md`
// §3.1 L-B3 / §6.1). The `CRANELISP_NO_OWNERSHIP` analysis-off toggle ships at
// stage M with its cache-manifest global key (`/arch` S101 Phase-2 ruling,
// `sprints/SPRINT.md` §Architecture review): flipping the toggle must
// invalidate the module cache WHOLESALE — mixed-ownership-ABI caches must be
// unrepresentable (`design/backend/ownership-codegen.md` §2.3). RED at draft
// (the env var was a no-op); RESOLVED S101 Wave 3 — the toggle + manifest key
// + `read_manifest` other-polarity-as-absent landed; both tests GREEN.
// Wave-5 amendment: every session pins its polarity EXPLICITLY (env_remove
// for OFF) so the tests hold under the L-B2(i) ambient-polarity lane.
//
// Observability: dep-module cache hits emit `module-trace: cache hit …` on
// stderr under CRANELISP_MODULE_TRACE=1 (tests/AGENTS.md §Diagnostic Logging);
// recompilation is additionally pinned via the dep's `.o` mtime.

const LB3_MAIN: &str = "(import [primitives [pure]])\n(import [util [helper]])\n(defn main [] (primitives/pure (helper 21)))";
const LB3_UTIL: &str = "(import [primitives [add-i64]])\n(defn helper [x] (add-i64 x x))";

// spec: design/backend/ownership-codegen.md §2.3 — flipping the ownership
// toggle invalidates the cache wholesale: every module recompiles (zero cache
// hits — no stale `.o` of the other polarity is ever consumed) and output is
// identical. RED on HEAD (env var unknown ⇒ full cache hits on the flip run).
#[test]
fn cache_ownership_toggle_flip_invalidates_wholesale_no_stale_objects() {
    // Polarity-META test: every session pins its polarity EXPLICITLY
    // (`env_remove` for OFF — the toggle is presence-gated) so the flip legs
    // hold under the L-B2(i) lane, which runs the whole suite with
    // CRANELISP_NO_OWNERSHIP=1 in the ambient env (found at S101 Wave 5).
    let first = project(&[("main.cl", LB3_MAIN), ("util.cl", LB3_UTIL)])
        .env_remove("CRANELISP_NO_OWNERSHIP")
        .run("main.cl")
        .output()
        .assert_exit(42);
    let o_mtime1 = mtime(&first, ".cranelisp-cache/util.o");
    nap_for_mtime();

    let flipped = first
        .run_again()
        .env("CRANELISP_NO_OWNERSHIP", "1")
        .env("CRANELISP_MODULE_TRACE", "1")
        .run("main.cl")
        .output()
        .assert_exit(42); // identical observable output under the other polarity
    assert!(
        !flipped.stderr.contains("cache hit"),
        "toggle flip must invalidate wholesale — no module may cache-hit \
         (mixed-ABI caches unrepresentable); stderr:\n{}",
        flipped.stderr
    );
    let o_mtime2 = mtime(&flipped, ".cranelisp-cache/util.o");
    assert_ne!(
        o_mtime1, o_mtime2,
        "the dep's .o must be recompiled (rewritten) on the flipped run, \
         not served stale"
    );
}

// spec: design/backend/ownership-codegen.md §2.3 — round-trip: flipping back
// invalidates wholesale again (the key is part of the manifest, both
// directions), and a re-run at the SAME polarity serves full cache hits (the
// key is stable — guards against an always-miss implementation). RED on HEAD
// (the flip legs observe cache hits today).
#[test]
fn cache_ownership_toggle_round_trip_and_same_polarity_stability() {
    // Polarity-META test: every session pins its polarity EXPLICITLY (see the
    // sibling test's note — ambient-env robustness for the L-B2(i) lane).
    // Leg 1: populate at default polarity.
    let first = project(&[("main.cl", LB3_MAIN), ("util.cl", LB3_UTIL)])
        .env_remove("CRANELISP_NO_OWNERSHIP")
        .run("main.cl")
        .output()
        .assert_exit(42);

    // Leg 2: flip on ⇒ wholesale.
    let on = first
        .run_again()
        .env("CRANELISP_NO_OWNERSHIP", "1")
        .env("CRANELISP_MODULE_TRACE", "1")
        .run("main.cl")
        .output()
        .assert_exit(42);
    assert!(
        !on.stderr.contains("cache hit"),
        "flip ON must recompile wholesale; stderr:\n{}",
        on.stderr
    );

    // Leg 3: flip back off ⇒ wholesale again (round-trip), output identical.
    let off = on
        .run_again()
        .env_remove("CRANELISP_NO_OWNERSHIP")
        .env("CRANELISP_MODULE_TRACE", "1")
        .run("main.cl")
        .output()
        .assert_exit(42);
    assert!(
        !off.stderr.contains("cache hit"),
        "flip back OFF must recompile wholesale again; stderr:\n{}",
        off.stderr
    );

    // Leg 4: same polarity re-run ⇒ full cache hits (key stability — this leg
    // is green-at-draft by itself; the test is RED on the flip legs above).
    let stable = off
        .run_again()
        .env_remove("CRANELISP_NO_OWNERSHIP")
        .env("CRANELISP_MODULE_TRACE", "1")
        .run("main.cl")
        .output()
        .assert_exit(42);
    assert!(
        stable.stderr.contains("cache hit"),
        "same-polarity re-run must serve cache hits (the manifest key must be \
         stable, not always-miss); stderr:\n{}",
        stable.stderr
    );
}

// =============================================================================
// L-B3(4) — the CACHE_SCHEMA_VERSION 14→15 wholesale-invalidation lane
// (S103 increment-II; qa plan `tests/plan/s103-test-plan.md` §1.2 / §4).
// =============================================================================
//
// R5's value-flattening is a representation change: a post-R5 `.o` stores
// one-word single-ctor payloads BY VALUE where a pre-R5 `.o` boxed them, so a
// pre-R5 object is silently incompatible and MUST NOT be consumed after R5
// lands. Decision-34 handles this by bumping `CACHE_SCHEMA_VERSION`
// (`crates/cranelisp-backend/src/cache/mod.rs`) — the live value is **14**
// (verified at Phase-3), and R5 bumps it to **15** in the Wave-3 change-set. A
// cache stamped with the pre-R5 schema then routes through
// `CacheStale::SchemaMismatch` (cache-miss → recompute).
//
// Both tests below are RED at draft (schema is still 14) and flip GREEN with
// the bump.

const SCHEMA_MAIN: &str = "(import [primitives [pure]])\n(import [util [helper]])\n(defn main [] (primitives/pure (helper 21)))";
const SCHEMA_UTIL: &str = "(import [primitives [add-i64]])\n(defn helper [x] (add-i64 x x))";

/// The schema version the pre-R5 `.o` carries — the value R5's bump must reject.
/// (= the live `CACHE_SCHEMA_VERSION` at S103 Phase-3.)
const PRE_R5_SCHEMA: u32 = 14;

/// Extract the integer `schema_version` field from raw `.meta.json` text.
/// Narrow parser (avoids a serde_json dep), mirroring `extract_build_id`.
fn extract_schema_version(meta_text: &str) -> Option<u32> {
    let needle = "\"schema_version\":";
    let idx = meta_text.find(needle)?;
    let after = meta_text[idx + needle.len()..].trim_start();
    let end = after.find(|c: char| !c.is_ascii_digit())?;
    after[..end].parse().ok()
}

/// Rewrite an integer JSON field's value in raw text. Panics if the field is
/// absent. `needle` is the field key including the trailing colon
/// (e.g. `"\"cache_format_version\":"`).
fn set_json_u32(text: &str, needle: &str, new_value: u32) -> String {
    let idx = text
        .find(needle)
        .unwrap_or_else(|| panic!("text must contain field {needle}"));
    let before = &text[..idx + needle.len()];
    let after = &text[idx + needle.len()..];
    let ws = after.len() - after.trim_start().len();
    let digits = &after.trim_start();
    let end = digits
        .find(|c: char| !c.is_ascii_digit())
        .expect("field value must be terminated");
    let suffix = &after[ws + end..];
    format!("{before}{}{new_value}{suffix}", &after[..ws])
}

/// Extract the manifest's global `cache_format_version` invalidation key.
fn extract_manifest_format_version(manifest_text: &str) -> Option<u32> {
    let needle = "\"cache_format_version\":";
    let idx = manifest_text.find(needle)?;
    let after = manifest_text[idx + needle.len()..].trim_start();
    let end = after.find(|c: char| !c.is_ascii_digit())?;
    after[..end].parse().ok()
}

fn extract_json_string_field<'a>(text: &'a str, field: &str) -> Option<&'a str> {
    let needle = format!("\"{field}\":");
    let after = text.get(text.find(&needle)? + needle.len()..)?.trim_start();
    let value = after.strip_prefix('"')?;
    Some(&value[..value.find('"')?])
}

// spec: design/backend/module-caching.md §4 — the schema version R5's
// representation change stamps MUST advance past the pre-R5 value (14→15), so
// no pre-R5 `.o` is schema-compatible. RED at draft (still 14); flips when R5
// bumps CACHE_SCHEMA_VERSION.
#[test]
fn cache_schema_version_bumped_for_r5_representation_change() {
    let out = project(&[("main.cl", SCHEMA_MAIN), ("util.cl", SCHEMA_UTIL)])
        .run("main.cl")
        .output()
        .assert_exit(42);
    let meta_path = out.tmpdir.join(".cranelisp-cache").join("util.meta.json");
    let text = fs::read_to_string(&meta_path).expect("read util.meta.json");
    let stamped = extract_schema_version(&text)
        .unwrap_or_else(|| panic!("meta.json must carry an integer schema_version; got:\n{text}"));
    assert!(
        stamped >= PRE_R5_SCHEMA + 1,
        "R5's value-flattening is a representation change and MUST bump \
         CACHE_SCHEMA_VERSION past the pre-R5 value {PRE_R5_SCHEMA} (Decision 34); \
         stamped schema_version={stamped}. RED until the Wave-3 R5 bump lands."
    );
}

// spec: design/backend/ownership-codegen.md §7.4 — a cache written before R5's
// representation change is wholesale-invalidated after R5 lands: every module
// recompiles (cache miss) rather than serving incompatible boxed-payload
// objects. The wholesale-invalidation gate is `check_manifest`
// (`crates/cranelisp-backend/src/cache/manifest.rs:150`), which keys on the
// MANIFEST's global `cache_format_version` (== `CACHE_SCHEMA_VERSION`), NOT the
// per-module `.meta.json schema_version` (that is a belt-and-suspenders
// secondary guard checked later in `deserialise_meta`, after the "cache hit"
// trace has already printed — FIXME 0527). So a faithful pre-R5-cache
// simulation patches the manifest key, which is what a pre-bump binary would
// have stamped. Uses a dep module (`util`) as the observable cache-hit surface
// (a single top-level module always rewrites its own `.o`; mirrors the L-B3
// legs above). GREEN once R5 has bumped the live schema past PRE_R5_SCHEMA: the
// patched-to-14 manifest then mismatches the live 15 and every module recomputes.
#[test]
fn cache_pre_r5_schema_object_invalidated_wholesale() {
    let first = project(&[("main.cl", SCHEMA_MAIN), ("util.cl", SCHEMA_UTIL)])
        .run("main.cl")
        .output()
        .assert_exit(42);
    // Patch the MANIFEST's global format key to the pre-R5 value — simulate a
    // cache written by a pre-bump binary (which stamps the manifest AND every
    // .meta.json with the old schema together; the manifest key is the gate).
    let manifest_path = first.tmpdir.join(".cranelisp-cache").join("manifest.json");
    let original = fs::read_to_string(&manifest_path).expect("read manifest.json");
    let patched = set_json_u32(&original, "\"cache_format_version\":", PRE_R5_SCHEMA);
    fs::write(&manifest_path, &patched).expect("write patched manifest");
    assert_eq!(
        extract_manifest_format_version(&fs::read_to_string(&manifest_path).unwrap()),
        Some(PRE_R5_SCHEMA),
        "patched manifest must carry the pre-R5 format version"
    );
    nap_for_mtime();
    let m1 = mtime(&first, ".cranelisp-cache/util.o");

    let second = first
        .run_again()
        .env("CRANELISP_MODULE_TRACE", "1")
        .run("main.cl")
        .output()
        .assert_exit(42);
    assert!(
        !second.stderr.contains("cache hit"),
        "a pre-R5 ({PRE_R5_SCHEMA}) manifest MUST be wholesale-invalidated once R5 \
         bumps the live schema — util must recompute, not cache-hit; stderr:\n{}",
        second.stderr
    );
    let m2 = mtime(&second, ".cranelisp-cache/util.o");
    assert_ne!(
        m1, m2,
        "util.o must be recompiled (rewritten) after a pre-R5 manifest-format \
         mismatch, not served stale"
    );
}

// =============================================================================
// Sprint 109 — DC-9 (dotted-ctor warm-cache round-trip) + AL-8 warm-cache leg
// (FQ auto-load from cache). See the [historical QA allocation](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md), S109 A/D.
// =============================================================================

// spec: design/arch/dotted-ctor-canonical-keys.md §2 — a
// dotted-ctor program resolves identically cold and warm: the canonical-key /
// `type_ctor_names` mapping round-trips through `.meta.json` so the warm run
// resolves the dotted constructor exactly as the cold run does. RED today (the
// dotted value-position constructor path does not resolve yet); after the
// registration change this is a permanent cold≡warm round-trip guard.
// defect: class=enumeration-miss locus=crates/cranelisp-typecheck/src/checker.rs::resolve_dotted_field_accessor found=S108 owner=/dev
#[test]
fn dotted_ctor_resolves_from_warm_cache() {
    let src = "(import [primitives [pure Int add-i64]])\n\
               (deftype (Maybe a) Nil (Some [:a v]))\n\
               (deftype (Option a) Nil (Some [:a v]))\n\
               (defn main [] (primitives/pure\n\
                 (add-i64 (match (Maybe.Some 7) [(Maybe.Some x) x Maybe.Nil 0])\n\
                          (match (Option.Some 3) [(Option.Some x) x Option.Nil 0]))))\n";
    // Cold run — builds the cache (RED until dotted ctors resolve); then the
    // warm run served from the `.meta.json` cache gives the identical result.
    project(&[("main.cl", src)])
        .run("main.cl")
        .output()
        .assert_exit(10)
        .run_again()
        .run("main.cl")
        .output()
        .assert_exit(10);
}

// spec: spec/08-modules.md §8.5.4 edge 8 — an auto-loaded module's resolution
// MAY be satisfied from the warm cache: a FQ reference resolves identically on a
// cold run (auto-load + compile) and a warm run (cache hit). GREEN — the
// cache-hit leg of AL-8 idempotence.
#[test]
fn fq_ref_resolves_from_warm_cache() {
    let files = &[
        (
            "mathx.cl",
            "(import [primitives [Int mul-i64]])\n(defn square [:Int x] :Int (mul-i64 x x))\n",
        ),
        (
            "main.cl",
            "(import [primitives [pure]])\n(defn main [] (primitives/pure (mathx/square 5)))\n",
        ),
    ];
    // Cold: auto-load + compile; then the warm run (same TempDir) is a cache hit.
    project(files)
        .run("main.cl")
        .output()
        .assert_exit(25)
        .run_again()
        .run("main.cl")
        .output()
        .assert_exit(25);
}

// =============================================================================
// Sprint 109 W1.2 — DC-14: CACHE_SCHEMA_VERSION 17→18 (arch §10.2/§10.8).
// `MonoMatchArm.resolved_ctor` serializes into the cached codegen_view; a pre-18
// meta lacks it (serde default `None`) and would hard-error at the backend, so a
// pre-18 `.meta.json` MUST be rejected wholesale (recompiled), never silently
// read; a warm schema-18 rerun of the DC-12 differing-layout twin stays green.
// [Historical QA allocation](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md),
// S109 D.3 DC-14. RED today — this rides the §10
// sidecar-transport change-set (the DC-12 twin itself is the Blocker), and the
// 17→18 bump lands with it; the pre-18-specific reject fully materialises once
// /dev bumps the binary to schema 18.
// =============================================================================

// spec: design/backend/module-caching.md §14.2 — schema 17→18 bump: warm
// cache of the DC-12 differing-layout twin stays green + a pre-current-schema
// meta is rejected wholesale (recompiled to the correct result).
#[test]
fn pre_schema_18_cache_rejected_and_warm_18_green() {
    // The DC-12 differing-layout twin (order A) — a single entry file.
    let twin = "(import [primitives [pure add-i64 Int]])\n\
                (deftype (Maybe a) None (Some [:a v]))\n\
                (deftype Opt2 (Some [:Int a :Int b]) None2)\n\
                (defn main [] (primitives/pure\n\
                  (add-i64 (match (Maybe.Some 5) [(Some x) x None 0])\n\
                           (match (Opt2.Some 10 20) [(Some x y) (add-i64 x y) None2 0]))))\n";
    // Cold compile (RED today — the wrong-ctor Blocker); then the WARM cache hit
    // MUST give the same correct result 35.
    let warm = project(&[("main.cl", twin)])
        .run("main.cl")
        .output()
        .assert_exit(35)
        .run_again()
        .run("main.cl")
        .output()
        .assert_exit(35);

    // Pre-(current-schema) meta is rejected WHOLESALE: patch schema_version to a
    // stale sentinel, rerun — the cache MUST reject it and recompile to the
    // correct result (never silently read a stale/None-armed codegen view).
    let meta_path = warm.tmpdir.join(".cranelisp-cache").join("main.meta.json");
    let text = fs::read_to_string(&meta_path).expect("meta exists after successful compile");
    let stale = regex::Regex::new(r#""schema_version"\s*:\s*\d+"#)
        .unwrap()
        .replace(&text, "\"schema_version\":1")
        .into_owned();
    assert!(
        stale.contains("\"schema_version\":1"),
        "the schema_version patch must land; meta:\n{text}"
    );
    fs::write(&meta_path, &stale).expect("write stale-schema meta");
    warm.run_again().run("main.cl").output().assert_exit(35);
}

// =============================================================================
// Sprint 112 (0628/I-C wave) — AG-1 leg-(a) stale-cache cell (plan §4; /arch
// FIXME 0644 addition). A schema-20 `.meta.json` from the OLD compiler can carry
// B-2-era multi-sig overload state — `register_mangled_variants` force-installed
// a bogus `Concrete{got_slot}` entry over a `Var` param (a `$Var` mangle) for a
// wrong-accept shape like `lf2` (`([:a p] p)`, ACCEPTED by the old compiler in
// all modes). Under the settled §5.1.2 model no `$Var` concrete entry survives
// (§11.3(B)); a schema-20 cache-hit typecheck bypass on an unchanged source file
// would otherwise resurrect it — the CS-2/P25 cache-trust class A4 names. The
// 20→21 bump (leg (a) carries it, plan §7.4) MUST refuse such a cache WHOLESALE.
//
// Stage-1 state: RED at HEAD (schema IS 20, so a schema-20 meta is honoured — a
// cache hit, no refusal). GREEN once leg (a) bumps `CACHE_SCHEMA_VERSION` 20→21:
// the patched schema-20 meta then mismatches and the module recompiles (its
// schema_version is re-stamped away from 20).
// =============================================================================

// spec: design/backend/module-caching.md §14.7 — a pre-current-schema
// `.meta.json` is refused WHOLESALE (recompiled), never partially deserialized.
// A cached `$Var`-Concrete multi-sig module (schema-20 era) cannot resurrect via
// a cache-hit typecheck bypass under schema 21.
#[test]
fn stale_schema20_multi_sig_var_concrete_cache_refused_wholesale_neg() {
    // A B-2-era wrong-accept shape (the `lf2` leaf-poly clause /arch 0644 names)
    // whose schema-20 cache carries the bogus `$Var` overload state. Compiles at
    // HEAD (wrong-accept) and post-leg-(a) (legitimate poly) alike; `(lf2 42)` =
    // 42 ⇒ exit 42.
    let src = "(import [primitives [pure]])\n\
               (defn lf2 ([:a p] p))\n\
               (defn main [] (primitives/pure (lf2 42)))\n";
    let warm = project(&[("main.cl", src)])
        .run("main.cl")
        .output()
        .assert_exit(42);

    // Doctor the meta to the PRE-BUMP schema (20) — simulating the old-compiler
    // cache. Under the 20→21 bump this MUST be refused wholesale.
    let meta_path = warm.tmpdir.join(".cranelisp-cache").join("main.meta.json");
    let text = fs::read_to_string(&meta_path).expect("meta exists after successful compile");
    let stale = set_json_u32(&text, "\"schema_version\":", 20);
    fs::write(&meta_path, &stale).expect("write schema-20 meta");

    let rerun = warm
        .run_again()
        .run("main.cl")
        .output()
        // Correctness preserved: whether via honoured hit (HEAD) or recompile
        // (post-bump), the result is still 42.
        .assert_exit(42);

    // The load-bearing REFUSAL facet: a schema-20 cache MUST be refused wholesale
    // — the module recompiles and its schema_version is re-stamped to the
    // current (bumped) value, NOT left at the honoured stale 20. RED at HEAD
    // (schema IS 20 ⇒ the patched meta is a cache HIT ⇒ stays 20); GREEN once
    // leg (a) bumps 20→21.
    let after_path = rerun.tmpdir.join(".cranelisp-cache").join("main.meta.json");
    let after_text = fs::read_to_string(&after_path).expect("meta after rerun");
    let after_schema = extract_schema_version(&after_text)
        .unwrap_or_else(|| panic!("meta must carry schema_version:\n{after_text}"));
    assert_ne!(
        after_schema, 20,
        "a schema-20 cache carrying the `$Var`-Concrete multi-sig wrong-accept \
         state MUST be refused WHOLESALE and recompiled (schema re-stamped away \
         from 20), NOT honoured via a cache-hit typecheck bypass (the CS-2/P25 \
         class; §11.3(B) 'no $Var concrete entry survives'). schema stayed {after_schema}."
    );
}

// =============================================================================
// Dependency change under an unchanged, cache-restored intermediate importer
//
// Shape `main → a → b`, two runs in one project. The second run edits only
// `b`, so the only reason not to serve `a` from cache is its dependency on `b`
// (design/backend/module-caching.md §3, secondary key). The CLI target `main`
// is always compiled fresh, so `a` is the importer under test. The oracle is
// the edited sources compiled without cache use: `--run --no-cache` in the same
// project, and a cold `--link` in a fresh project because `--link` refuses
// `--no-cache`. Each cell first shows that the unchanged `a` really is restored
// from cache, so agreement is not agreement through the fresh path.
// =============================================================================

const DEP_CHANGE_MAIN: &str = "(import [primitives [pure]])\n\
                               (import [a [g]])\n\
                               (defn main [] (primitives/pure (g)))\n";

/// Signature leg: `f`'s parameter changes from Int to String, so `a`'s
/// unchanged call `(f 5)` becomes ill-typed.
const DEP_CHANGE_SIG_A: &str = "(import [primitives [add-i64]])\n\
                                (import [b [f]])\n\
                                (defn g [] (add-i64 (f 5) 100))\n";
const DEP_CHANGE_SIG_B_BEFORE: &str = "(import [primitives [Int add-i64]])\n\
                                       (defn f [:Int x] :Int (add-i64 x 1))\n";
const DEP_CHANGE_SIG_B_AFTER: &str = "(import [primitives [Int String]])\n\
                                      (defn f [:String s] :Int 7)\n";

/// Layout leg: a compatible edit inserts a concrete `e` ahead of the called
/// `f`. The return values tell `f` (11) from `e` (99).
const DEP_CHANGE_LAYOUT_A: &str = "(import [b [f]])\n(defn g [] (f))\n";
const DEP_CHANGE_LAYOUT_B_BEFORE: &str = "(defn f [] 11)\n";
const DEP_CHANGE_LAYOUT_B_AFTER: &str = "(defn e [] 99)\n(defn f [] 11)\n";

#[derive(Clone, Copy)]
enum DepChangeMode {
    Run,
    Link,
}

impl DepChangeMode {
    fn select(self, c: Cranelisp) -> Cranelisp {
        let c = c.env("CRANELISP_MODULE_TRACE", "1");
        match self {
            DepChangeMode::Run => c.run("main.cl"),
            DepChangeMode::Link => c.link_then_run("main.cl"),
        }
    }
}

struct Observed {
    exit: Option<i32>,
    stdout: String,
    stderr: String,
}

impl Observed {
    fn of(out: &helpers::e2e::CrOutput) -> Self {
        Observed {
            exit: out.status.code(),
            stdout: out.stdout.clone(),
            stderr: out.stderr.clone(),
        }
    }
}

/// Compiles `main → a → b`, restores it warm, edits `b`, and returns the
/// uncached oracle and the cached run for the edited sources.
fn dep_change_under_cached_importer(
    mode: DepChangeMode,
    a_src: &str,
    (b_before, before_exit): (&str, i32),
    b_after: &str,
) -> (Observed, Observed) {
    let files_before = [
        ("main.cl", DEP_CHANGE_MAIN),
        ("a.cl", a_src),
        ("b.cl", b_before),
    ];
    let cold = mode
        .select(project(&files_before))
        .output()
        .assert_exit(before_exit);
    let a_object = cold.tmpdir.join(".cranelisp-cache/a.o");
    let a_bytes = fs::read(&a_object).expect("the cold run writes a.o");

    let warm = mode
        .select(cold.run_again())
        .output()
        .assert_exit(before_exit);
    assert!(
        warm.stderr.contains("cache hit (.meta valid) for a"),
        "with nothing changed, `a` must be restored from cache:\n{}",
        warm.stderr
    );

    let edited = warm.run_again().file("b.cl", b_after);
    let (control, edited) = match mode {
        DepChangeMode::Run => {
            let control = edited.run("main.cl").cli_flag("--no-cache").output();
            (Observed::of(&control), control.run_again())
        }
        DepChangeMode::Link => {
            let files_after = [
                ("main.cl", DEP_CHANGE_MAIN),
                ("a.cl", a_src),
                ("b.cl", b_after),
            ];
            let control = mode.select(project(&files_after)).output();
            (Observed::of(&control), edited)
        }
    };
    assert_eq!(
        fs::read(&a_object).expect("a.o is still cached"),
        a_bytes,
        "the uncached control must leave the cached a.o untouched"
    );

    let cached = Observed::of(&mode.select(edited).output());
    (control, cached)
}

fn assert_cached_matches_uncached(control: &Observed, cached: &Observed) {
    assert!(
        cached.exit == control.exit && cached.stdout == control.stdout,
        "after `b` changed, the cached run must behave as the uncached run\n\
         uncached: exit={:?} stdout={:?}\ncached:   exit={:?} stdout={:?}\n\
         uncached stderr:\n{}\ncached stderr:\n{}",
        control.exit,
        control.stdout,
        cached.exit,
        cached.stdout,
        control.stderr,
        cached.stderr
    );
}

fn assert_uncached_rejects_int_argument(control: &Observed) {
    assert!(
        control.exit != Some(0) && control.exit != Some(107) && control.stderr.contains("String"),
        "the uncached compile must reject `a`'s Int argument to a String parameter:\n\
         exit={:?}\nstdout:\n{}\nstderr:\n{}",
        control.exit,
        control.stdout,
        control.stderr
    );
}

// spec: design/backend/module-caching.md §3 — Secondary key: transitive
// dependency hashes; §8 cache-load/fresh-compile equivalence under `--run`.
// defect: class=artifact-underkey locus=src/process_form/cache_restore.rs::cache_validity_check found=S122 owner=/dev fixed=S122/94486f24
#[test]
fn cache_dep_signature_change_under_cached_importer_matches_uncached_run() {
    let (control, cached) = dep_change_under_cached_importer(
        DepChangeMode::Run,
        DEP_CHANGE_SIG_A,
        (DEP_CHANGE_SIG_B_BEFORE, 106),
        DEP_CHANGE_SIG_B_AFTER,
    );
    assert_uncached_rejects_int_argument(&control);
    assert_cached_matches_uncached(&control, &cached);
}

// spec: design/backend/module-caching.md §3 — Secondary key: transitive
// dependency hashes; §11 quick build links cached objects.
// defect: class=artifact-underkey locus=src/process_form/cache_restore.rs::cache_validity_check found=S122 owner=/dev fixed=S122/94486f24
#[test]
fn cache_dep_signature_change_under_cached_importer_matches_uncached_link() {
    let (control, cached) = dep_change_under_cached_importer(
        DepChangeMode::Link,
        DEP_CHANGE_SIG_A,
        (DEP_CHANGE_SIG_B_BEFORE, 106),
        DEP_CHANGE_SIG_B_AFTER,
    );
    assert_uncached_rejects_int_argument(&control);
    assert_cached_matches_uncached(&control, &cached);
}

// spec: design/backend/module-caching.md §3 — Secondary key: transitive
// dependency hashes (GOT layout); §8 equivalence under `--run`.
// defect: class=artifact-underkey locus=src/process_form/cache_restore.rs::cache_validity_check found=S122 owner=/dev fixed=S122/94486f24
#[test]
fn cache_dep_layout_change_under_cached_importer_matches_uncached_run() {
    let (control, cached) = dep_change_under_cached_importer(
        DepChangeMode::Run,
        DEP_CHANGE_LAYOUT_A,
        (DEP_CHANGE_LAYOUT_B_BEFORE, 11),
        DEP_CHANGE_LAYOUT_B_AFTER,
    );
    assert_eq!(
        control.exit,
        Some(11),
        "uncached `a` calls `f`: {}",
        control.stderr
    );
    assert_cached_matches_uncached(&control, &cached);
}

// spec: design/backend/module-caching.md §3 — Secondary key: transitive
// dependency hashes (GOT layout); §11 quick build links cached objects.
// defect: class=artifact-underkey locus=src/process_form/cache_restore.rs::cache_validity_check found=S122 owner=/dev fixed=S122/94486f24
#[test]
fn cache_dep_layout_change_under_cached_importer_matches_uncached_link() {
    let (control, cached) = dep_change_under_cached_importer(
        DepChangeMode::Link,
        DEP_CHANGE_LAYOUT_A,
        (DEP_CHANGE_LAYOUT_B_BEFORE, 11),
        DEP_CHANGE_LAYOUT_B_AFTER,
    );
    assert_eq!(
        control.exit,
        Some(11),
        "uncached `a` calls `f`: {}",
        control.stderr
    );
    assert_cached_matches_uncached(&control, &cached);
}

// Shape `main → c → a → b`: `a` only re-exports `b`'s `f`, so a change to `b`
// reaches `c` only through `a`, whose own source never changes. A record of
// `c`'s direct imports alone (`{a}`) would restore `c` stale
// (design/int/int.md §7.6: the record is the transitive closure).
const CLOSURE_MAIN: &str = "(import [primitives [pure]])\n\
                            (import [c [g]])\n\
                            (defn main [] (primitives/pure (g)))\n";
const CLOSURE_C: &str = "(import [primitives [add-i64]])\n\
                         (import [a [f]])\n\
                         (defn g [] (add-i64 (f 5) 100))\n";
const CLOSURE_A: &str = "(export [b [f]])\n";

fn trace_hit(out: &helpers::e2e::CrOutput, module: &str) -> bool {
    let hit = format!("cache hit (.meta valid) for {module}");
    out.stderr.lines().any(|line| line.ends_with(&hit))
}

/// Compiles `main → c → a → b` cold, then either restores it warm with nothing
/// changed (`rebuild_c == false`) or edits only `c` so that `c` is rebuilt over
/// a restored `a`. Then edits `b` and returns the uncached oracle and the
/// cached run for the edited sources.
fn closure_change_under_cached_importer(rebuild_c: bool) -> (Observed, Observed) {
    let run = |c: Cranelisp| c.env("CRANELISP_MODULE_TRACE", "1").run("main.cl");
    let cold = run(project(&[
        ("main.cl", CLOSURE_MAIN),
        ("c.cl", CLOSURE_C),
        ("a.cl", CLOSURE_A),
        ("b.cl", DEP_CHANGE_SIG_B_BEFORE),
    ]))
    .output()
    .assert_exit(106);

    let second = if rebuild_c {
        // A trailing comment changes `c`'s source hash and nothing else.
        let touched_c = format!("{CLOSURE_C};; touched\n");
        let out = run(cold.run_again().file("c.cl", &touched_c))
            .output()
            .assert_exit(106);
        assert!(
            trace_hit(&out, "a") && !trace_hit(&out, "c"),
            "with only `c` edited, `a` must restore from cache and `c` must rebuild:\n{}",
            out.stderr
        );
        out
    } else {
        let out = run(cold.run_again()).output().assert_exit(106);
        assert!(
            trace_hit(&out, "a") && trace_hit(&out, "c"),
            "with nothing changed, `a` and `c` must both restore from cache:\n{}",
            out.stderr
        );
        out
    };
    let c_object = second.tmpdir.join(".cranelisp-cache/c.o");
    let c_bytes = fs::read(&c_object).expect("c.o is cached");

    let control = run(second.run_again().file("b.cl", DEP_CHANGE_SIG_B_AFTER))
        .cli_flag("--no-cache")
        .output();
    assert_eq!(
        fs::read(&c_object).expect("c.o is still cached"),
        c_bytes,
        "the uncached control must leave the cached c.o untouched"
    );
    let observed_control = Observed::of(&control);
    let cached = Observed::of(&run(control.run_again()).output());
    (observed_control, cached)
}

// spec: design/int/int.md §7.6 — Dependency record and validity (the record is
// the transitive closure; a re-export target is an edge).
// defect: class=artifact-underkey locus=src/process_form/cache_restore.rs::cache_validity_check found=S122 owner=/dev fixed=S122/94486f24
#[test]
fn cache_dep_change_through_unchanged_reexporter_matches_uncached_run() {
    let (control, cached) = closure_change_under_cached_importer(false);
    assert_uncached_rejects_int_argument(&control);
    assert_cached_matches_uncached(&control, &cached);
}

// spec: design/int/int.md §7.6 — Dependency record and validity (a restored
// member contributes its own validated record to a rebuilt importer's record).
// defect: class=artifact-underkey locus=src/process_form/cache_restore.rs::cache_validity_check found=S122 owner=/dev fixed=S122/94486f24
#[test]
fn cache_dep_change_after_importer_rebuilt_over_restored_reexporter_matches_uncached_run() {
    let (control, cached) = closure_change_under_cached_importer(true);
    assert_uncached_rejects_int_argument(&control);
    assert_cached_matches_uncached(&control, &cached);
}

/// Every file under the project's cache directory, keyed by relative path.
fn cache_snapshot(tmpdir: &std::path::Path) -> std::collections::BTreeMap<String, Vec<u8>> {
    fn walk(
        root: &std::path::Path,
        dir: &std::path::Path,
        out: &mut std::collections::BTreeMap<String, Vec<u8>>,
    ) {
        for entry in fs::read_dir(dir).expect("read cache dir") {
            let path = entry.expect("cache dir entry").path();
            if path.is_dir() {
                walk(root, &path, out);
            } else {
                let rel = path.strip_prefix(root).expect("under root");
                out.insert(rel.display().to_string(), fs::read(&path).expect("read"));
            }
        }
    }
    let root = tmpdir.join(".cranelisp-cache");
    let mut out = std::collections::BTreeMap::new();
    walk(&root, &root, &mut out);
    out
}

impl Observed {
    fn hit(&self, module: &str) -> bool {
        let hit = format!("cache hit (.meta valid) for {module}");
        self.stderr.lines().any(|line| line.ends_with(&hit))
    }
}

/// `--run main.cl` with the module trace and every `env` pair set.
fn run_main(c: Cranelisp, env: &[(&str, &str)]) -> Cranelisp {
    env.iter()
        .fold(c.env("CRANELISP_MODULE_TRACE", "1"), |c, (k, v)| {
            c.env(k, v)
        })
        .run("main.cl")
}

/// Runs `files` cold, then warm with nothing changed, asserting that the warm
/// run behaves as the cold one and that every module in `restored` is served
/// from cache. Returns the cold observation and the warm output.
fn warm_restore(
    files: &[(&str, &str)],
    before_exit: i32,
    restored: &[&str],
    env: &[(&str, &str)],
) -> (Observed, helpers::e2e::CrOutput) {
    let cold = run_main(project(files), env)
        .output()
        .assert_exit(before_exit);
    let cold_observed = Observed::of(&cold);
    let warm = run_main(cold.run_again(), env).output();
    assert!(
        warm.status.code() == Some(before_exit) && warm.stdout == cold_observed.stdout,
        "with nothing changed, the warm run must behave as the cold run\n\
         cold: exit={before_exit} stdout={:?}\nwarm: exit={:?} stdout={:?}\n\
         warm stderr:\n{}",
        cold_observed.stdout,
        warm.status.code(),
        warm.stdout,
        warm.stderr
    );
    for module in restored {
        assert!(
            trace_hit(&warm, module),
            "with nothing changed, `{module}` must be restored from cache:\n{}",
            warm.stderr
        );
    }
    (cold_observed, warm)
}

struct EditLegs {
    cold: Observed,
    warm: Observed,
    /// `--run --no-cache` on the edited sources.
    control: Observed,
    /// `--run` on the edited sources over the warm cache.
    cached: Observed,
}

/// [`warm_restore`], then replaces one file and runs the uncached oracle and
/// the cached `--run` for the edited sources.
fn edit_after_warm_restore(
    files: &[(&str, &str)],
    before_exit: i32,
    restored: &[&str],
    (edited_path, edited_src): (&str, &str),
    env: &[(&str, &str)],
) -> EditLegs {
    let (cold, warm) = warm_restore(files, before_exit, restored, env);
    let warm_observed = Observed::of(&warm);
    let cache_before = cache_snapshot(&warm.tmpdir);

    let control = run_main(warm.run_again().file(edited_path, edited_src), env)
        .cli_flag("--no-cache")
        .output();
    assert!(
        cache_snapshot(&control.tmpdir) == cache_before,
        "the uncached control must leave the cache untouched"
    );
    let observed_control = Observed::of(&control);
    let cached = Observed::of(&run_main(control.run_again(), env).output());
    EditLegs {
        cold,
        warm: warm_observed,
        control: observed_control,
        cached,
    }
}

// F1: `a` reaches `b` only through the qualified reference `b/f`, which
// spec/08-modules.md §8.5.4 admits without an import of `b`. The layout edit
// inserts `e` (99) ahead of the called `f` (11).
const FQ_ONLY_A: &str = "(defn g [] (b/f))\n";

/// Entry that loads `a` but not `b`, so only `a`'s restore can load `b`.
const FQ_ONLY_MAIN_WITHOUT_B: &str = "(import [primitives [pure]])\n\
                                      (import [a [g]])\n\
                                      (defn main [] (primitives/pure (g)))\n";

fn fq_only_dependency_change(main_src: &str, a_src: &str) -> (Observed, Observed) {
    let EditLegs {
        control, cached, ..
    } = edit_after_warm_restore(
        &[
            ("main.cl", main_src),
            ("a.cl", a_src),
            ("b.cl", DEP_CHANGE_LAYOUT_B_BEFORE),
        ],
        11,
        &["a"],
        ("b.cl", DEP_CHANGE_LAYOUT_B_AFTER),
        &[],
    );
    assert_eq!(
        control.exit,
        Some(11),
        "uncached `a` calls `f`: {}",
        control.stderr
    );
    (control, cached)
}

// spec: design/int/int.md §7.6 — Dependency record and validity (a dependency
// reached only through a qualified reference, spec/08-modules.md §8.5.4).
// The defect: `a`'s dependency record omitted `b`, so after the edit the
// restored `a` ran against the new `b` and exited 99 where uncached gave 11.
// defect: class=artifact-underkey locus=src/cache/dependency_record.rs::ModuleEdges found=S122 owner=/dev fixed=S122/bc675d86
#[test]
fn cache_fq_only_dependency_change_under_cached_importer_matches_uncached_run() {
    let (control, cached) = fq_only_dependency_change(
        "(import [primitives [pure]])\n\
         (import [a [g]])\n\
         (import [b [f]])\n\
         (defn main [] (primitives/pure (g)))\n",
        FQ_ONLY_A,
    );
    assert_cached_matches_uncached(&control, &cached);
}

// spec: design/int/int.md §7.6 — Dependency record and validity (a dependency
// reached only through a qualified reference, spec/08-modules.md §8.5.4, that
// no other module imports). Nothing but `a`'s qualified reference loads `b`,
// so the restored `a.o` is observed before any edit. The defect: the restore
// walk did not load `b`, so the unchanged warm run failed with
// `unresolved symbol: __cranelisp_got_b` where the cold run exited 11.
// defect: class=enumeration-miss locus=src/process_form/cache_restore.rs::try_cache_hit_load found=S122 owner=/dev fixed=S122/bc675d86
#[test]
fn cache_fq_only_dependency_change_not_imported_by_entry_matches_uncached_run() {
    let (control, cached) = fq_only_dependency_change(FQ_ONLY_MAIN_WITHOUT_B, FQ_ONLY_A);
    assert_cached_matches_uncached(&control, &cached);
}

// spec: design/int/int.md §7.6.1 — Callee-module edges (alias-only import target
// reached by a qualified call; spec/08-modules.md §8.3.6, §8.5.4)
// defect: class=wrong-reject locus=src/process_form/dependency.rs::handle_import found=S115 owner=/dev fixed=S122/bc675d86
// FIXME 0798: the cold leg once failed because a fresh compile registered no
// alias for an alias-only import. The cell guards the restore: `a`'s
// alias-only import is a null import, which the restore walk's import step
// skips, so only the callee walk loads `b` for the restored `a.o`. A warm
// `unresolved symbol: __cranelisp_got_b` means that skip reached callee modules.
#[test]
fn cache_alias_only_import_target_reached_by_qualified_call_restores_and_matches_uncached_run() {
    let (control, cached) = fq_only_dependency_change(
        FQ_ONLY_MAIN_WITHOUT_B,
        "(import [(b bb) []])\n(defn g [] (bb/f))\n",
    );
    assert_cached_matches_uncached(&control, &cached);
}

// Remaining qualified-reference kinds. In each subject `a` reaches the module
// under test only through a qualified reference that is not a call, so `a`'s
// callees cannot name that module. The module under test defines an unused
// `anchor` in both versions. The edge-supplied sibling differs from the subject
// only in `a` importing `anchor`, which gives `a` an ordinary edge; it runs
// first, and its agreement leaves the missing edge as the subject's only stale
// mechanism.

const EDGE_SUPPLIED_SIBLING: &str = "edge-supplied sibling";
const QUALIFIED_ONLY_SUBJECT: &str = "qualified-only subject";

/// Runs `check` over the edge-supplied sibling's legs, then over the
/// subject's. `files` holds `a.cl`; `module` is the module under test.
fn qualified_reference_change(
    module: &str,
    files: &[(&str, &str)],
    before_exit: i32,
    edit: (&str, &str),
    env: &[(&str, &str)],
    check: impl Fn(&str, &EditLegs),
) {
    let sibling_a = files
        .iter()
        .find(|(path, _)| *path == "a.cl")
        .map(|(_, src)| format!("(import [{module} [anchor]])\n{src}"))
        .expect("the fixture defines a.cl");
    let sibling: Vec<(&str, &str)> = files
        .iter()
        .map(|&(path, src)| {
            (
                path,
                if path == "a.cl" {
                    sibling_a.as_str()
                } else {
                    src
                },
            )
        })
        .collect();
    let restored = ["a"];
    check(
        EDGE_SUPPLIED_SIBLING,
        &edit_after_warm_restore(&sibling, before_exit, &restored, edit, env),
    );
    check(
        QUALIFIED_ONLY_SUBJECT,
        &edit_after_warm_restore(files, before_exit, &restored, edit, env),
    );
}

/// The uncached run on the edited sources exits `expected`, and the cached run
/// behaves as it does.
fn matches_uncached(expected: i32) -> impl Fn(&str, &EditLegs) {
    move |leg: &str, legs: &EditLegs| {
        edited_sources_match_uncached(leg, expected, &legs.control, &legs.cached)
    }
}

fn edited_sources_match_uncached(leg: &str, expected: i32, control: &Observed, cached: &Observed) {
    assert_eq!(
        control.exit,
        Some(expected),
        "{leg}: uncached oracle:\n{}",
        control.stderr
    );
    assert!(
        cached.exit == control.exit && cached.stdout == control.stdout,
        "{leg}: after the edit, the cached run must behave as the uncached run\n\
         uncached: exit={:?} stdout={:?}\ncached:   exit={:?} stdout={:?}\n\
         cached stderr:\n{}",
        control.exit,
        control.stdout,
        cached.exit,
        cached.stdout,
        cached.stderr
    );
}

// spec: design/int/int.md §7.6 — Dependency record and validity (first hop of a
// qualified re-export; spec/08-modules.md §8.5.4 edge 1)
// defect: class=artifact-underkey locus=src/cache/dependency_record.rs::ModuleEdges found=S122 owner=/dev fixed=S122/56e4d2e1
#[test]
fn cache_qualified_reexport_first_hop_change_matches_uncached_run() {
    // `r` re-exports `f` from `c` (11), then from `d` (99). `main` loads `c`
    // so that an `a.o` still bound to `c/f` links.
    let edited_sources_agree = matches_uncached(99);
    qualified_reference_change(
        "r",
        &[
            ("main.cl", REEXPORT_MAIN),
            ("a.cl", "(defn g [] (r/f))\n"),
            ("r.cl", REEXPORT_R_BEFORE),
            ("c.cl", "(defn f [] 11)\n"),
            ("d.cl", "(defn f [] 99)\n"),
        ],
        11,
        ("r.cl", REEXPORT_R_AFTER),
        &[],
        |leg, legs| {
            // A warm restore loads what the recorded lookups name, including
            // `r` without the sibling import (int §7.6.1 and §7.6.2).
            assert!(
                legs.warm.hit("r"),
                "{leg}: the warm run restores the recorded lookup of `r`:\n{}",
                legs.warm.stderr
            );
            edited_sources_agree(leg, legs);
        },
    );
}

// QR-1's fixture: `main` loads `c` so that an `a.o` still bound to `c/f` links.
const REEXPORT_MAIN: &str = "(import [primitives [pure]])\n\
                             (import [a [g]])\n\
                             (import [c [f]])\n\
                             (defn main [] (primitives/pure (g)))\n";
const REEXPORT_R_BEFORE: &str = "(export [c [f]])\n(defn anchor [] 0)\n";
const REEXPORT_R_AFTER: &str = "(export [d [f]])\n(defn anchor [] 0)\n";

// spec: design/int/int.md §7.6 — Dependency record and validity (a re-export
// chain behind a qualified reference; spec/08-modules.md §8.5.4 edge 1)
// defect: class=artifact-underkey locus=src/cache/dependency_record.rs::ModuleEdges found=S122 owner=/dev fixed=S122/56e4d2e1
#[test]
fn cache_qualified_reexport_chain_inner_hop_change_matches_uncached_run() {
    // `r1` re-exports `f` from `r2`, which re-exports it from `c` (11), then
    // from `d` (99). Only `r2` is edited, so `a`'s record must walk the
    // spelled hop `r1`'s own edges, not keep it as a leaf.
    qualified_reference_change(
        "r1",
        &[
            ("main.cl", REEXPORT_MAIN),
            ("a.cl", "(defn g [] (r1/f))\n"),
            ("r1.cl", "(export [r2 [f]])\n(defn anchor [] 0)\n"),
            ("r2.cl", "(export [c [f]])\n"),
            ("c.cl", "(defn f [] 11)\n"),
            ("d.cl", "(defn f [] 99)\n"),
        ],
        11,
        ("r2.cl", "(export [d [f]])\n"),
        &[],
        matches_uncached(99),
    );
}

/// A REPL session over a restored `a`: its stdin and what it must leave.
struct ReplTurn<'a> {
    input: &'a str,
    expectation: &'a str,
    /// Holds for the session output, given the cold run's `a.cl`.
    holds: fn(&helpers::e2e::CrOutput, &str) -> bool,
}

enum CacheAfterRepl {
    SettleRewrite,
    KeepWarmHit,
    EditImmediately,
}

/// QR-1's cold run and restored REPL turn, then the selected cache check,
/// an edit of `r`, an uncached oracle, and cached and warm runs.
fn repl_turn_in_restored_module_then_lookup_change(
    a_src: &str,
    turn: &ReplTurn,
    leg: &str,
    cache_after_repl: CacheAfterRepl,
) {
    let cold = run_main(
        project(&[
            ("main.cl", REEXPORT_MAIN),
            ("a.cl", a_src),
            ("r.cl", REEXPORT_R_BEFORE),
            ("c.cl", "(defn f [] 11)\n"),
            ("d.cl", "(defn f [] 99)\n"),
        ]),
        &[],
    )
    .output()
    .assert_exit(11);

    let cold_a = cold.read_tmp("a.cl");
    let session = cold
        .run_again()
        .env("CRANELISP_MODULE_TRACE", "1")
        .repl()
        .stdin(turn.input)
        .output();
    let session_report = format!(
        "REPL session: status={:?}\na.cl:\n{}\nstdout:\n{}\nstderr:\n{}",
        session.status,
        session.read_tmp("a.cl"),
        session.stdout,
        session.stderr
    );
    assert!(
        trace_hit(&session, "a") && (turn.holds)(&session, &cold_a),
        "the REPL session must restore `a` and {}\n{session_report}",
        turn.expectation,
    );

    let before_edit = if matches!(cache_after_repl, CacheAfterRepl::EditImmediately) {
        session
    } else {
        let settled = if matches!(cache_after_repl, CacheAfterRepl::SettleRewrite) {
            let regenerated = run_main(session.run_again(), &[]).output().assert_exit(11);
            assert!(
                !trace_hit(&regenerated, "a"),
                "the unchanged run after the REPL rewrite must not hit `a`\n\
                 stdout:\n{}\nstderr:\n{}\n{session_report}",
                regenerated.stdout,
                regenerated.stderr
            );
            regenerated
        } else {
            session
        };
        let unchanged = run_main(settled.run_again(), &[]).output();
        assert!(
            unchanged.status.code() == Some(11) && trace_hit(&unchanged, "a"),
            "the unchanged run after the REPL session must exit 11 and hit `a`\n\
             unchanged run: status={:?}\nstdout:\n{}\nstderr:\n{}\n{session_report}",
            unchanged.status,
            unchanged.stdout,
            unchanged.stderr
        );
        unchanged
    };

    let cache_before = cache_snapshot(&before_edit.tmpdir);
    let control = run_main(before_edit.run_again().file("r.cl", REEXPORT_R_AFTER), &[])
        .cli_flag("--no-cache")
        .output();
    assert!(
        cache_snapshot(&control.tmpdir) == cache_before,
        "the uncached control must leave the cache untouched"
    );
    let control_observed = Observed::of(&control);
    let cached = run_main(control.run_again(), &[]).output();
    edited_sources_match_uncached(leg, 99, &control_observed, &Observed::of(&cached));

    let unchanged = run_main(cached.run_again(), &[]).output().assert_exit(99);
    assert!(
        trace_hit(&unchanged, "a"),
        "an unchanged run after the rebuild must hit `a`, not miss for ever:\n{}",
        unchanged.stderr
    );
}

const DEFINE_H: ReplTurn = ReplTurn {
    input: "(import [a [g]])\n/mod a\n(defn h [] 5)\n/quit\n",
    expectation: "persist `h` into a.cl",
    holds: |session, _| session.read_tmp("a.cl").contains("(defn h"),
};

// spec: design/int/int.md §7.6 — Dependency record and validity (a REPL rewrite
// of a restored module; §7.6.2 lookup dependencies; §7.6.5 regeneration keys)
// defect: class=artifact-underkey locus=src/cache/dependency_record.rs::ModuleEdges found=S122 owner=/dev fixed=S122/56e4d2e1
#[test]
fn cache_repl_rewrite_of_restored_module_then_lookup_change_matches_uncached_run() {
    // The edge-supplied sibling settles the rewritten cache with a miss then
    // a hit. The qualified-only subject edits r immediately after the rewrite.
    repl_turn_in_restored_module_then_lookup_change(
        "(import [r [anchor]])\n(defn g [] (r/f))\n",
        &DEFINE_H,
        EDGE_SUPPLIED_SIBLING,
        CacheAfterRepl::SettleRewrite,
    );
    repl_turn_in_restored_module_then_lookup_change(
        "(defn g [] (r/f))\n",
        &DEFINE_H,
        QUALIFIED_ONLY_SUBJECT,
        CacheAfterRepl::EditImmediately,
    );
}

// spec: design/int/int.md §7.6 — Dependency record and validity (an expression
// turn and the quit-time persist of a restored module keep a sound warm hit,
// §7.6.2)
// defect: class=artifact-underkey locus=src/cache/dependency_record.rs::ModuleEdges found=S122 owner=/dev fixed=S122/56e4d2e1
#[test]
fn cache_repl_expression_turn_in_restored_module_keeps_warm_hit_and_matches_uncached_run() {
    // The session only evaluates `(g)` in `a`, so `a.cl` is unchanged, yet the
    // `/quit` persist rewrites `a`'s entry. The unchanged run after it must
    // hit `a`, and the run after editing `r` must not be served stale.
    repl_turn_in_restored_module_then_lookup_change(
        "(defn g [] (r/f))\n",
        &ReplTurn {
            input: "(import [a [g]])\n/mod a\n(g)\n/quit\n",
            expectation: "show 11 with a.cl unchanged",
            holds: |session, cold_a| {
                session.stdout.contains("Int 11") && session.read_tmp("a.cl") == cold_a
            },
        },
        "expression-turn subject",
        CacheAfterRepl::KeepWarmHit,
    );
}

/// Independent cold-then-REPL sessions in one run of each RR-1 cell.
const RR1_SESSIONS: usize = 20;

/// Runs `RR1_SESSIONS` cold-then-REPL sessions of the RR-1 fixture with `stdin`
/// and fails with a per-face count unless every session restores `a` and shows
/// 11. Face (i): stdout has `unresolved symbol`. Face (ii): killed by a signal
/// without it. A hang panics through the harness timeout.
fn rr1_sessions_show_11(stdin: &str) {
    use std::os::unix::process::ExitStatusExt;
    let mut failures = Vec::new();
    for _ in 0..RR1_SESSIONS {
        let cold = run_main(
            project(&[
                ("main.cl", REEXPORT_MAIN),
                ("a.cl", "(import [r [anchor]])\n(defn g [] (r/f))\n"),
                ("r.cl", REEXPORT_R_BEFORE),
                ("c.cl", "(defn f [] 11)\n"),
            ]),
            &[],
        )
        .output()
        .assert_exit(11);
        let session = cold
            .run_again()
            .env("CRANELISP_MODULE_TRACE", "1")
            .env("CRANELISP_SCHEDULER_TRACE", "1")
            .repl()
            .stdin(stdin)
            .output();
        let evaluated = session.status.success()
            && trace_hit(&session, "a")
            && session.stdout.contains("Int 11")
            && !session.stdout.contains("Error");
        if !evaluated {
            failures.push(session);
        }
    }
    let unresolved = failures
        .iter()
        .filter(|s| s.stdout.contains("unresolved symbol"))
        .count();
    let signalled = failures
        .iter()
        .filter(|s| !s.stdout.contains("unresolved symbol") && s.status.signal().is_some())
        .count();
    let other = failures.len() - unresolved - signalled;
    assert!(
        failures.is_empty(),
        "{} of {RR1_SESSIONS} REPL sessions over the restored `a` with stdin {stdin:?} \
         did not show 11: face (i) {unresolved} (`unresolved symbol`), face (ii) \
         {signalled} (signal, no `unresolved symbol`), other {other}; first:\n\
         status={:?}\nstdout:\n{}\nstderr:\n{}",
        failures.len(),
        failures[0].status,
        failures[0].stdout,
        failures[0].stderr
    );
}

// spec: repl/spec/14-file-watching.md §14.7 — Interaction with Object Cache;
// design/int/int.md §7.6.1 — Callee-module edges (a restored module that
// reaches `c` only through a callee behaves in the REPL as under `--run`)
// defect: class=shared-state-write-race locus=src/process_form/cache_restore.rs::try_cache_hit_load found=S122 owner=/dev fixed=S122/236aa44d
// RR-1. Face (i): the import printed `module 'a' failed: … unresolved symbol:
// __cranelisp_got_c`, then `(g)` died by SIGSEGV, because `a`'s object was
// loaded before `c` was registered. Face (ii): `(g)` died by SIGSEGV with no
// `unresolved symbol`, because the cache-hit import returned before the
// restored modules' in-memory loads completed. int §7.1 restores before
// loading and waits for cached loads before any REPL step runs code. Before
// that wait, face (ii) failed 3.75% of sessions alone and 6.0% under the whole
// binary, so a run of this cell was RED about half the time; the `c`-first
// sibling below carries detection.
#[test]
fn cache_repl_import_of_restored_module_reaching_callee_only_module_evaluates() {
    rr1_sessions_show_11("(import [a [g]])\n(g)\n/quit\n");
}

// spec: repl/spec/14-file-watching.md §14.7 — Interaction with Object Cache;
// design/int/int.md §7.1 — Cache-hit flow inside register_module (a REPL turn
// runs only after every restored module it can reach has loaded)
// defect: class=shared-state-write-race locus=src/process_form/dependency.rs::handle_import found=S122 owner=/dev fixed=S122/236aa44d
// RR-1 face (ii), `c`-first: the cache-hit import arm returned with `a`'s and
// `r`'s loads outstanding, and `(g)` ran into them. Before the readiness wait,
// 14.0% of sessions died by SIGSEGV alone and 10.3% under the whole binary, so
// a run was RED 20 of 20 times alone and 25 of 30 under load.
#[test]
fn cache_repl_import_of_callee_module_then_restored_caller_evaluates() {
    rr1_sessions_show_11("(import [c [f]])\n(import [a [g]])\n(g)\n/quit\n");
}

// spec: design/int/int.md §7.6 — Dependency record and validity (constructor
// tag in value and pattern position; spec/08-modules.md §8.5.4 edge 1)
// defect: class=artifact-underkey locus=src/cache/dependency_record.rs::ModuleEdges found=S122 owner=/dev fixed=S122/56e4d2e1
#[test]
fn cache_qualified_constructor_tag_change_matches_uncached_run() {
    // `b` swaps its nullary variants' order, and so their tags. The result is
    // `classify(mk-hi) + 10 × code(make)` = 22. A stale `a` shows which of its
    // positions is stale: 11 both, 12 the value `b/Hi`, 21 the patterns.
    let b = |variants: &str| {
        format!(
            "(deftype T {variants})\n\
             (defn mk-hi [] Hi)\n\
             (defn code [t] (match t [Lo 1 Hi 2]))\n\
             (defn anchor [] 0)\n"
        )
    };
    qualified_reference_change(
        "b",
        &[
            (
                "main.cl",
                "(import [primitives [pure add-i64 mul-i64]])\n\
                 (import [a [make classify]])\n\
                 (import [b [mk-hi code]])\n\
                 (defn main [] (primitives/pure (add-i64 (classify (mk-hi)) (mul-i64 10 (code (make))))))\n",
            ),
            (
                "a.cl",
                "(defn make [] b/Hi)\n\
                 (defn classify [t] (match t [b/Lo 1 b/Hi 2]))\n",
            ),
            ("b.cl", b("Lo Hi").as_str()),
        ],
        22,
        ("b.cl", b("Hi Lo").as_str()),
        &[],
        matches_uncached(22),
    );
}

// spec: design/int/int.md §7.6 — Dependency record and validity (dotted field
// accessor; spec/08-modules.md §8.5.4 edge 1)
// defect: class=artifact-underkey locus=src/cache/dependency_record.rs::ModuleEdges found=S122 owner=/dev fixed=S122/56e4d2e1
#[test]
fn cache_qualified_accessor_field_order_change_matches_uncached_run() {
    // `b` swaps `Box`'s scalar fields; `v` stays 11 and `w` 99.
    qualified_reference_change(
        "b",
        &[
            (
                "main.cl",
                "(import [primitives [pure]])\n\
                 (import [a [g]])\n\
                 (import [b [mk]])\n\
                 (defn main [] (primitives/pure (g (mk))))\n",
            ),
            ("a.cl", "(defn g [bx] (b/Box.v bx))\n"),
            (
                "b.cl",
                "(import [primitives [Int]])\n\
                 (deftype Box [:Int v :Int w])\n\
                 (defn mk [] (Box 11 99))\n\
                 (defn anchor [] 0)\n",
            ),
        ],
        11,
        (
            "b.cl",
            "(import [primitives [Int]])\n\
             (deftype Box [:Int w :Int v])\n\
             (defn mk [] (Box 99 11))\n\
             (defn anchor [] 0)\n",
        ),
        &[],
        matches_uncached(11),
    );
}

/// `(allocs, deallocs)` from the run's `[RC_STATS]` line.
fn alloc_pair(observed: &Observed) -> (u64, u64) {
    let line = observed
        .stderr
        .lines()
        .find(|line| line.starts_with("[RC_STATS]"))
        .unwrap_or_else(|| panic!("no [RC_STATS] line:\n{}", observed.stderr));
    let field = |name: &str| -> u64 {
        line.split_whitespace()
            .find_map(|kv| kv.strip_prefix(name)?.strip_prefix('='))
            .and_then(|v| v.parse().ok())
            .unwrap_or_else(|| panic!("no `{name}` in {line}"))
    };
    (field("allocs"), field("deallocs"))
}

// spec: design/int/int.md §7.6 — Dependency record and validity (type-only
// reference; `a` mints its own drop glue for `b/T`; spec/08-modules.md §8.5.4
// edge 1)
// defect: class=artifact-underkey locus=src/cache/dependency_record.rs::ModuleEdges found=S122 owner=/dev fixed=S122/56e4d2e1
#[test]
fn cache_qualified_type_only_field_change_matches_uncached_allocator_counts() {
    // `T`'s field changes from `Int` to a heap `String`. Both runs exit 7; the
    // observable is the allocation pair, compared between two runs that differ
    // only in cache use. `main` imports `b` ahead of `a` because, when this
    // cell was written, a type-only reference did not load `b`; see the
    // fresh-compile cell below.
    qualified_reference_change(
        "b",
        &[
            (
                "main.cl",
                "(import [primitives [pure]])\n\
                 (import [b [mk]])\n\
                 (import [a [g]])\n\
                 (defn main [] (primitives/pure (g (mk))))\n",
            ),
            (
                "a.cl",
                "(import [primitives [Int]])\n\
                 (deftype W [:b/T inner])\n\
                 (defn g [:b/T t] :Int (match (W t) [(W _) 7]))\n",
            ),
            (
                "b.cl",
                "(import [primitives [Int]])\n\
                 (deftype T [:Int n])\n\
                 (defn mk [] (T 7))\n\
                 (defn anchor [] 0)\n",
            ),
        ],
        7,
        (
            "b.cl",
            "(import [primitives [String str-concat]])\n\
             (deftype T [:String s])\n\
             (defn mk [] (T (str-concat \"ab\" \"cd\")))\n\
             (defn anchor [] 0)\n",
        ),
        &[("CRANELISP_RC_STATS", "1")],
        |leg, legs| {
            let cold = alloc_pair(&legs.cold);
            assert_eq!(
                alloc_pair(&legs.warm),
                cold,
                "{leg}: with nothing changed, the warm counts must equal the cold counts"
            );
            let control = alloc_pair(&legs.control);
            assert!(
                control.0 > cold.0,
                "{leg}: the edited `mk` must allocate its String: uncached {control:?}, before {cold:?}"
            );
            assert_eq!(legs.control.exit, Some(7), "{leg}: {}", legs.control.stderr);
            assert_eq!(
                legs.cached.exit, legs.control.exit,
                "{leg}: {}",
                legs.cached.stderr
            );
            assert_eq!(
                alloc_pair(&legs.cached),
                control,
                "{leg}: (allocs, deallocs) of the cached run must equal the uncached run's"
            );
        },
    );
}

// spec: spec/08-modules.md §8.5.4 edge 1 — a fully-qualified type name in an
// annotation loads its module, whatever loaded it before
// defect: class=wrong-reject locus=cranelisp-typecheck::fq-type-reference-resolution found=S122 owner=/dev fixed=S122/56e4d2e1
#[test]
fn fq_type_only_reference_loads_its_module_on_a_fresh_compile() {
    // Found arming the type-only cache cell, whose allocated shape (`main`
    // importing `a` before `b`) fails before any cache use. In each module
    // below `b` is named only in a type position; compiled fresh before the S122
    // correction, the program was rejected with "module `b` referenced by `b/T` is not loaded". Loading
    // `b` first (an earlier import, or a value reference such as `b/mk` in `a`)
    // made it compile.
    let b = "(import [primitives [Int]])\n(deftype T [:Int n])\n";
    let mut rejected = Vec::new();
    for (position, a) in [
        ("deftype field", "(deftype W [:b/T inner])\n(defn g [] 7)\n"),
        (
            "defn parameter annotation",
            "(import [primitives [Int]])\n(defn h [:b/T t] :Int 7)\n(defn g [] 7)\n",
        ),
    ] {
        let out = project(&[
            (
                "main.cl",
                "(import [primitives [pure]])\n(import [a [g]])\n(defn main [] (primitives/pure (g)))\n",
            ),
            ("a.cl", a),
            ("b.cl", b),
        ])
        .run("main.cl")
        .cli_flag("--no-cache")
        .output();
        if out.status.code() != Some(7) {
            rejected.push(format!(
                "{position}: exit={:?}\n{}",
                out.status.code(),
                out.stderr
            ));
        }
    }
    assert!(
        rejected.is_empty(),
        "`b/T` must load `b`:\n{}",
        rejected.join("\n")
    );
}

// spec: design/int/int.md §7.6 — Dependency record and validity (qualified
// macro head; spec/08-modules.md §8.5.4 edge 1; carried across a later
// dependency gap, §7.6.2)
// defect: class=artifact-underkey locus=src/cache/dependency_record.rs::ModuleEdges found=S122 owner=/dev fixed=S122/56e4d2e1
#[test]
fn cache_qualified_macro_head_expansion_change_matches_uncached_run() {
    // `k` is a later form whose reference to `e`, which nothing else loads,
    // gaps after `g`'s expansion, so `b` must survive the continuation. The
    // head stays in its own earlier form.
    qualified_reference_change(
        "b",
        &[
            (
                "main.cl",
                "(import [primitives [pure]])\n\
                 (import [a [g]])\n\
                 (defn main [] (primitives/pure (g)))\n",
            ),
            ("a.cl", "(defn g [] (b/m))\n(defn k [] (e/f))\n"),
            ("b.cl", "(defmacro m [] `11)\n(defn anchor [] 0)\n"),
            ("e.cl", "(defn f [] 0)\n"),
        ],
        11,
        ("b.cl", "(defmacro m [] `99)\n(defn anchor [] 0)\n"),
        &[],
        matches_uncached(99),
    );
}

// spec: design/int/int.md §7.6 — Dependency record and validity (qualified
// reference in a macro clause body, §7.6.2; spec/08-modules.md §8.5.4 edge 1)
// defect: class=artifact-underkey locus=src/cache/dependency_record.rs::ModuleEdges found=S122 owner=/dev fixed=S122/56e4d2e1
#[test]
fn cache_qualified_reference_in_macro_clause_body_change_matches_uncached_run() {
    // `m`'s clause body calls `r/f` at expansion time; `r` re-exports `f` from
    // `c` (syntax 11), then from `d` (99). Only the expanded literal reaches
    // `g`, so `a` names `r` nowhere but the clause body.
    let expands_to = |n: i32| format!("(import [macros [SexpInt]])\n(defn f [] (SexpInt {n}))\n");
    qualified_reference_change(
        "r",
        &[
            (
                "main.cl",
                "(import [primitives [pure]])\n\
                 (import [a [g]])\n\
                 (defn main [] (primitives/pure (g)))\n",
            ),
            ("a.cl", "(defmacro m [] (r/f))\n(defn g [] (m))\n"),
            ("r.cl", REEXPORT_R_BEFORE),
            ("c.cl", expands_to(11).as_str()),
            ("d.cl", expands_to(99).as_str()),
        ],
        11,
        ("r.cl", REEXPORT_R_AFTER),
        &[],
        matches_uncached(99),
    );
}

// LD-9: `a` is the qualified macro head `(b/m)`. `m` first expands to an empty
// `(begin)`, then to `(defn g [] 99)`, while `main` goes from ignoring `a` to
// calling `a/g`. `main` loads `a` through a glob import, which names no member.
const EMPTY_EXPANSION_MAIN_BEFORE: &str = "(import [primitives [pure]])\n\
                                           (import [a [*]])\n\
                                           (defn main [] (primitives/pure 7))\n";
const EMPTY_EXPANSION_MAIN_AFTER: &str = "(import [primitives [pure]])\n\
                                          (import [a [*]])\n\
                                          (defn main [] (primitives/pure (a/g)))\n";

/// Cold then warm with `m` expanding to `(begin)`, then the uncached oracle and
/// the cached run after the edit of `b` and `main`, compared as `leg`.
fn empty_expansion_then_definition(leg: &str, a_src: &str) {
    let (_, warm) = warm_restore(
        &[
            ("main.cl", EMPTY_EXPANSION_MAIN_BEFORE),
            ("a.cl", a_src),
            ("b.cl", "(defmacro m [] `(begin))\n"),
        ],
        7,
        &["a"],
        &[],
    );
    let cache_before = cache_snapshot(&warm.tmpdir);
    let control = run_main(
        warm.run_again()
            .file("main.cl", EMPTY_EXPANSION_MAIN_AFTER)
            .file("b.cl", "(defmacro m [] `(defn g [] 99))\n"),
        &[],
    )
    .cli_flag("--no-cache")
    .output();
    assert!(
        cache_snapshot(&control.tmpdir) == cache_before,
        "the uncached control must leave the cache untouched"
    );
    let control_observed = Observed::of(&control);
    let cached = run_main(control.run_again(), &[]).output();
    edited_sources_match_uncached(leg, 99, &control_observed, &Observed::of(&cached));
}

// spec: design/int/int.md §7.6 — Dependency record and validity (a qualified
// macro head whose expansion leaves the module nothing to publish;
// spec/08-modules.md §8.5.4 edge 1, §8.3.2)
// defect: class=artifact-underkey locus=src/worker.rs::prepare_cluster_commit_with_demands found=S122 owner=/dev fixed=S122/236aa44d
#[test]
fn cache_qualified_macro_head_with_empty_expansion_change_matches_uncached_run() {
    // The sibling's `anchor` gives `a` a checkable entry, so its cluster
    // publishes and records `b`; it runs first.
    empty_expansion_then_definition("anchored sibling", "(b/m)\n(defn anchor [] 1)\n");
    empty_expansion_then_definition("empty-expansion subject", "(b/m)\n");
}

// spec: design/int/int.md §7.6 — Dependency record and validity (constructor-only
// home that nothing else loads; spec/08-modules.md §8.5.4 edge 1)
#[test]
fn cache_qualified_constructor_only_home_restores_warm() {
    // Restoring `a` loads only its edges, and `a` names `d` only through the
    // constructor `d/K`. The warm run must still behave as the cold run.
    warm_restore(
        &[
            (
                "main.cl",
                "(import [primitives [pure]])\n\
                 (import [a [g]])\n\
                 (defn main [] (primitives/pure (g)))\n",
            ),
            ("a.cl", "(defn g [] (match (d/K 7) [(d/K n) n]))\n"),
            (
                "d.cl",
                "(import [primitives [Int]])\n(deftype K [:Int n])\n",
            ),
        ],
        7,
        &["a"],
        &[],
    );
}

// spec: design/int/int.md §7.6 — Dependency record and validity (qualified
// spellings that record no other module's source: a compiler-owned qualifier,
// the module's own qualifier and a declared child; spec/08-modules.md §8.5.4)
#[test]
fn cache_compiler_self_and_child_qualified_references_restore_warm() {
    // A recorded member that validation cannot resolve would make every run
    // miss `a`; only the warm hits can see that.
    warm_restore(
        &[
            (
                "main.cl",
                "(import [primitives [pure]])\n\
                 (import [a [g]])\n\
                 (defn main [] (primitives/pure (g)))\n",
            ),
            (
                "a.cl",
                "(mod util)\n\
                 (defn k [] 3)\n\
                 (defn g [] (primitives/add-i64 (a.util/two) (a/k)))\n",
            ),
            ("a/util.cl", "(defn two [] 2)\n"),
        ],
        5,
        &["a", "a.util"],
        &[],
    );
}

// DV3: a declared test child `lib.test` imports from `grp.asserts`, itself a
// declared child. Editing only `lib.test` re-typechecks it over a restored
// `grp.asserts`.
const DV3_MAIN: &str = "(import [primitives [pure]])\n\
                        (import [lib [v]])\n\
                        (defn main [] (primitives/pure (v)))\n";
const DV3_LIB: &str = "(mod- test)\n(defn v [] 7)\n";

fn fresh_test_child_over_restored_declared_child(lib_test: &str) {
    let touched = format!("{lib_test};; touched\n");
    let EditLegs {
        control, cached, ..
    } = edit_after_warm_restore(
        &[
            ("main.cl", DV3_MAIN),
            ("lib.cl", DV3_LIB),
            ("lib/test.cl", lib_test),
            ("grp.cl", "(mod asserts)\n"),
            ("grp/asserts.cl", "(defn one [] 1)\n"),
        ],
        7,
        &["grp.asserts", "lib.test"],
        ("lib/test.cl", &touched),
        &[],
    );
    assert_eq!(control.exit, Some(7), "uncached: {}", control.stderr);
    assert!(
        cached.hit("grp.asserts") && !cached.hit("lib.test"),
        "with only `lib.test` edited, `grp.asserts` must restore and `lib.test` rebuild:\n{}",
        cached.stderr
    );
    assert_cached_matches_uncached(&control, &cached);
}

// spec: design/int/int.md §7.6 — Dependency record and validity (a fresh
// module typechecked over a restored declared child, spec/08-modules.md §8.2.3).
#[test]
fn cache_fresh_test_child_over_restored_declared_child_matches_uncached_run() {
    fresh_test_child_over_restored_declared_child(
        "(import [grp.asserts [one]])\n(defn check [] (one))\n",
    );
}

// spec: design/int/int.md §7.6 — Dependency record and validity (as above, the
// child also importing its parent, spec/08-modules.md §8.3.8).
#[test]
fn cache_fresh_super_importing_test_child_over_restored_declared_child_matches_uncached_run() {
    fresh_test_child_over_restored_declared_child(
        "(import [super [v]])\n\
         (import [grp.asserts [one]])\n\
         (defn check [] (one))\n\
         (defn parent-value [] (v))\n",
    );
}

fn s124_restored_parent_child(mode: &str, remove_metadata: bool) {
    let mut failures = Vec::new();
    for attempt in 1..=3 {
        let cold = Cranelisp::new()
            .file("P.cl", "(import [primitives [Int]])\n(deftrait Tr (tr [self] Int))\n(mod c)\n")
            .file("P/c.cl", "(import [primitives [Int]])\n(import [super [Tr]])\n(impl Tr Int (defn tr [_] 7))\n")
            .file("app.cl", "(import [P [tr]])\n(defn main [] (primitives/pure (tr 1)))\n")
            .run("app.cl")
            .output()
            .assert_exit(7);
        let parent_meta = cold.read_tmp(".cranelisp-cache/P.meta.json");
        assert!(cold.tmp_exists(".cranelisp-cache/P/c.meta.json"));
        fs::remove_file(cold.tmpdir.join(".cranelisp-cache/P/c.o")).unwrap();
        if remove_metadata {
            fs::remove_file(cold.tmpdir.join(".cranelisp-cache/P/c.meta.json")).unwrap();
        }
        assert!(!cold.tmp_exists(".cranelisp-cache/P/c.o"));
        assert_eq!(
            cold.tmp_exists(".cranelisp-cache/P/c.meta.json"),
            !remove_metadata
        );
        // Force the consumer to rebuild while leaving the parent's source and cache intact.
        let builder = cold
            .run_again()
            .env("CRANELISP_MODULE_TRACE", "1")
            .env("CRANELISP_SCHEDULER_TRACE", "1")
            .file(
                "app.cl",
                "(import [P [tr]])\n(defn main [] (primitives/pure (tr 2)))\n",
            );
        assert_eq!(
            fs::read_to_string(builder.tmpdir_path().join(".cranelisp-cache/P.meta.json")).unwrap(),
            parent_meta
        );
        let out = match mode {
            "run" => builder.run("app.cl").output(),
            "link" => builder.link_then_run("app.cl").output(),
            "repl" => builder.repl().stdin("/mod app\n(tr 2)\n/quit\n").output(),
            _ => unreachable!(),
        };
        let parent_hit = trace_hit(&out, "P");
        assert!(
            parent_hit
                || out
                    .stderr
                    .lines()
                    .any(|line| line.ends_with("ModuleStateTypecheckedmodule=P")),
            "fixture attempt {attempt}: parent must restore or complete compilation (remove_metadata={remove_metadata}): {}",
            out.stderr
        );
        let correct = if mode == "repl" {
            out.status.success()
                && out.stdout.contains(":primitives/Int 7")
                && !out.stdout.contains("Error")
        } else {
            out.status.code() == Some(7)
                && (mode != "link" || out.linked_execution_elapsed.is_some())
        };
        eprintln!(
            "attempt {attempt} {mode} remove_metadata={remove_metadata}: status={}\nstdout:\n{}\nstderr:\n{}",
            out.status, out.stdout, out.stderr
        );
        if !correct {
            failures.push(format!(
                "attempt {attempt}: status={}\nstdout:\n{}\nstderr:\n{}",
                out.status, out.stdout, out.stderr
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "{mode}: a reader of P must see its rebuilt child's implementation and yield 7 ({} of 3 failed):\n{}",
        failures.len(),
        failures.join("\n")
    );
}

// spec: spec/08-modules.md §8.3.8; spec/07-traits.md §7.11.1; design/int/int.md §6.11 — restored parent completion includes declared children.
// defect: class=shared-state-write-race locus=src/process_form/cache_restore.rs::restored-parent-completion found=S124 owner=/dev fixed=S124/a205a29f
// A parent may restore without its child object (design/int/s130-src-defects.md §29 D1–D4).
// The completion race is guarded by src/scheduler/tests.rs's restored-parent rows
// and src/session_v4/index_worker.rs's burn-down pair (design/int/int.md §6.11).
#[test]
fn s124_restored_parent_child_object_removed_run() {
    s124_restored_parent_child("run", false);
}

// spec: spec/08-modules.md §8.3.8; spec/07-traits.md §7.11.1; design/int/int.md §6.11 — restored parent completion includes declared children.
#[test]
fn s124_restored_parent_child_both_files_removed_control_run() {
    s124_restored_parent_child("run", true);
}

// spec: spec/08-modules.md §8.3.8; spec/07-traits.md §7.11.1; design/int/int.md §6.11 — restored parent completion includes declared children.
// defect: class=shared-state-write-race locus=src/process_form/cache_restore.rs::restored-parent-completion found=S124 owner=/dev fixed=S124/a205a29f
// A parent may restore without its child object (design/int/s130-src-defects.md §29 D1–D4).
// The completion race is guarded by src/scheduler/tests.rs's restored-parent rows
// and src/session_v4/index_worker.rs's burn-down pair (design/int/int.md §6.11).
#[test]
fn s124_restored_parent_child_object_removed_link() {
    s124_restored_parent_child("link", false);
}

// spec: spec/08-modules.md §8.3.8; spec/07-traits.md §7.11.1; design/int/int.md §6.11 — restored parent completion includes declared children.
#[test]
fn s124_restored_parent_child_both_files_removed_control_link() {
    s124_restored_parent_child("link", true);
}

// spec: spec/08-modules.md §8.3.8; spec/07-traits.md §7.11.1; design/int/int.md §6.11 — restored parent completion includes declared children.
// defect: class=shared-state-write-race locus=src/process_form/cache_restore.rs::restored-parent-completion found=S124 owner=/dev fixed=S124/a205a29f
// A parent may restore without its child object (design/int/s130-src-defects.md §29 D1–D4).
// The completion race is guarded by src/scheduler/tests.rs's restored-parent rows
// and src/session_v4/index_worker.rs's burn-down pair (design/int/int.md §6.11).
#[test]
fn s124_restored_parent_child_object_removed_repl() {
    s124_restored_parent_child("repl", false);
}

// spec: spec/08-modules.md §8.3.8; spec/07-traits.md §7.11.1; design/int/int.md §6.11 — restored parent completion includes declared children.
#[test]
fn s124_restored_parent_child_both_files_removed_control_repl() {
    s124_restored_parent_child("repl", true);
}

fn s126_macro_warm_fixture(expansion: &str, inside_clause_module: bool) -> Cranelisp {
    let mut clause =
        "(import [macros [SexpInt]])\n(defmacro tm [] (SexpInt (p/f 1)))\n".to_string();
    if inside_clause_module {
        clause.push_str("(defn value [] (tm))\n");
    }
    Cranelisp::new()
        .with_prelude(helpers::e2e::PreludeVariant::None)
        .env("CRANELISP_MODULE_TRACE", "1")
        .env("CRANELISP_GOT_TRACE", "1")
        .file("p.cl", "(import [primitives [Int add-i64]])\n(defn f [:Int n] (add-i64 n 1))\n")
        .file("c.cl", &clause)
        .file(
            "app.cl",
            &format!("(import [c [tm]])\n(import [primitives [pure add-i64]])\n(defn main [] (pure (add-i64 40 {expansion})))\n"),
        )
}

fn s126_macro_warm(cr: Cranelisp, modules: &[&str]) {
    let cold = cr.run("app.cl").output().assert_exit(42);
    let warm = cold
        .run_again()
        .run("app.cl")
        .env("CRANELISP_MODULE_TRACE", "1")
        .env("CRANELISP_GOT_TRACE", "1")
        .output();
    for module in modules {
        assert!(
            warm.stderr
                .contains(&format!("cache hit (.meta valid) for {module}")),
            "warm launch must restore {module}: {}",
            warm.stderr
        );
    }
    assert_eq!(
        warm.status.code(),
        Some(42),
        "R-MACRO-WARM: warm expansion must exit 42; status={:?}\nstdout:\n{}\nstderr:\n{}",
        warm.status,
        warm.stdout,
        warm.stderr
    );
}

// spec: spec/09-macros.md §9; design/int/int.md §7.1 — Load before clause execution (R-MACRO-WARM)
// defect: class=null-got-slot locus=src/process_form/macro_resolution.rs::SymbolTableMacroResolver::recognize found=S126 owner=/dev fixed=S126/fe06faba
// Attribution: tests/plan/s126-evidence-delta.md §27.8.
// Cold and --no-cache are controls; the warm expansion must not fault.
#[test]
fn s126_macro_warm_cross_module_expansion() {
    let cold = s126_macro_warm_fixture("(tm)", false)
        .run("app.cl")
        .output()
        .assert_exit(42);
    let uncached = cold
        .run_again()
        .run("app.cl")
        .cli_flag("--no-cache")
        .output()
        .assert_exit(42);
    let warm = uncached
        .run_again()
        .run("app.cl")
        .env("CRANELISP_MODULE_TRACE", "1")
        .env("CRANELISP_GOT_TRACE", "1")
        .output();
    for module in ["c", "p"] {
        assert!(
            warm.stderr
                .contains(&format!("cache hit (.meta valid) for {module}")),
            "warm launch must restore {module}: {}",
            warm.stderr
        );
    }
    assert_eq!(
        warm.status.code(),
        Some(42),
        "R-MACRO-WARM: warm expansion must exit 42; status={:?}\nstdout:\n{}\nstderr:\n{}",
        warm.status,
        warm.stdout,
        warm.stderr
    );
}

// spec: spec/09-macros.md §9; design/int/int.md §7.1 — Load before clause execution (R-MACRO-WARM transitive twin)
// defect: class=null-got-slot locus=src/process_form/macro_resolution.rs::SymbolTableMacroResolver::recognize found=S126 owner=/dev fixed=S126/fe06faba
// Attribution: tests/plan/s126-evidence-delta.md §27.8.
#[test]
fn s126_macro_warm_transitive_cross_module_expansion() {
    let cold = s126_macro_warm_fixture("(tm)", false)
        .file(
            "q.cl",
            "(import [primitives [Int add-i64]])\n(defn g [:Int n] (add-i64 n 1))\n",
        )
        .file("p.cl", "(import [q [g]])\n(defn f [n] (g n))\n")
        .run("app.cl")
        .output()
        .assert_exit(42);
    let cold_status = cold.status;
    let uncached = cold
        .run_again()
        .run("app.cl")
        .cli_flag("--no-cache")
        .output()
        .assert_exit(42);
    eprintln!(
        "R-MACRO-WARM transitive controls: cold={cold_status}, --no-cache={}",
        uncached.status
    );
    let warm = uncached
        .run_again()
        .run("app.cl")
        .env("CRANELISP_MODULE_TRACE", "1")
        .env("CRANELISP_GOT_TRACE", "1")
        .output();
    for module in ["c", "p", "q"] {
        assert!(
            trace_hit(&warm, module),
            "warm launch must restore {module}: {}",
            warm.stderr
        );
    }
    assert_eq!(
        warm.status.code(),
        Some(42),
        "R-MACRO-WARM: warm transitive expansion must exit 42; status={:?}\nstdout:\n{}\nstderr:\n{}",
        warm.status,
        warm.stdout,
        warm.stderr
    );
}

// spec: spec/09-macros.md §9; design/int/int.md §7.1 — Load before clause execution (R-MACRO-WARM sibling 1)
// Importing tm without expanding it must survive a warm launch.
#[test]
fn s126_macro_warm_import_without_expansion_control() {
    s126_macro_warm(s126_macro_warm_fixture("2", false), &["c", "p"]);
}

// spec: spec/09-macros.md §9; design/int/int.md §7.1 — Load before clause execution (R-MACRO-WARM sibling 2)
// Expansion inside the clause's own module must survive a warm launch.
#[test]
fn s126_macro_warm_expansion_inside_clause_module_control() {
    s126_macro_warm(s126_macro_warm_fixture("(c/value)", true), &["c", "p"]);
}

fn s130_swap_fixture() -> Cranelisp {
    let cr = Cranelisp::new()
        .env("CRANELISP_NO_LENIENT", "1")
        .env("CRANELISP_MODULE_TRACE", "1")
        .file(
            "m.cl",
            "(import [platform.swap [one]])\n(defn go [] (one))\n",
        )
        .user("(platform swap)\n(import [m [go]])\n(defn main [] (go))\n");
    let dir = cr.tmpdir_path().join("platforms");
    fs::create_dir(&dir).unwrap();
    s130_copy_platform(&dir, "first");
    cr.env("CRANELISP_PLATFORM_PATH", dir.to_str().unwrap())
        .run("user.cl")
}
fn s130_copy_platform(dir: &std::path::Path, variant: &str) {
    // read-only on project_root: libraries are built once by nextest setup.
    let source = helpers::e2e::workspace_root().join(format!(
        "target/s130-swap-{variant}/debug/{}cranelisp_s130_swap{}",
        std::env::consts::DLL_PREFIX,
        std::env::consts::DLL_SUFFIX
    ));
    let dest = dir.join(format!(
        "{}cranelisp_swap{}",
        std::env::consts::DLL_PREFIX,
        std::env::consts::DLL_SUFFIX
    ));
    fs::copy(source, dest).unwrap();
}

// spec: design/arch/platform-interface.md §2.1 — warm and cold runs agree after platform interface changes
// defect: class=artifact-underkey locus=src/cache found=S128 owner=/dev
#[test]
fn rebuilt_platform_with_reordered_effects_rebuilds_its_importer_run() {
    let cold = s130_swap_fixture().output().assert_exit(1);
    let warm = s130_swap_again(cold).run("user.cl").output().assert_exit(1);
    s130_copy_platform(&warm.tmpdir.join("platforms"), "second");
    let changed = s130_swap_again(warm).run("user.cl").output();
    let changed_exit = changed.status.code();
    let trace = changed.stderr.clone();
    let uncached = s130_swap_again(changed)
        .cli_flag("--no-cache")
        .run("user.cl")
        .output()
        .assert_exit(1);
    assert_eq!(
        changed_exit,
        uncached.status.code(),
        "warm platform swap: {trace}"
    );
    assert!(!trace.contains("cache hit (.meta valid) for m"), "{trace}");
}

// spec: design/arch/platform-interface.md §2.1 — an identical platform interface preserves a cache hit
#[test]
fn rebuilt_platform_with_identical_interface_keeps_its_importer_cached() {
    let cold = s130_swap_fixture().output().assert_exit(1);
    let mut last = s130_swap_again(cold).run("user.cl").output().assert_exit(1);
    for _ in 0..2 {
        s130_copy_platform(&last.tmpdir.join("platforms"), "first");
        last = s130_swap_again(last).run("user.cl").output().assert_exit(1);
        assert!(
            last.stderr.contains("cache hit (.meta valid) for m"),
            "{}",
            last.stderr
        );
    }
}

// spec: design/int/int.md §7.6 — maintenance: restoring and writing metadata preserves the import record count
// defect: class=record-regrowth locus=src/session_v4 found=S130 owner=/dev
#[test]
fn entry_metadata_import_records_do_not_grow_across_warm_runs() {
    let mut last = Cranelisp::new()
        .env("CRANELISP_NO_LENIENT", "1")
        .file("m.cl", "(defn f [] 42)\n")
        .user("(import [m [f]])\n(defn main [] (primitives/pure (f)))\n")
        .run("user.cl")
        .output()
        .assert_exit(42);
    let count = |o: &helpers::e2e::CrOutput, module: &str| {
        let v: serde_json::Value =
            serde_json::from_str(&o.read_tmp(&format!(".cranelisp-cache/{module}.meta.json")))
                .unwrap();
        v["imports"]
            .as_array()
            .expect("metadata import records")
            .len()
    };
    let entry = count(&last, "user");
    let imported = count(&last, "m");
    let mut observed = vec![entry];
    let mut controls = vec![imported];
    for _ in 0..2 {
        last = last
            .run_again()
            .env("CRANELISP_NO_LENIENT", "1")
            .env("CRANELISP_NO_LENIENT", "1")
            .env("CRANELISP_MODULE_TRACE", "1")
            .run("user.cl")
            .output()
            .assert_exit(42);
        observed.push(count(&last, "user"));
        controls.push(count(&last, "m"));
    }
    assert_eq!(controls, vec![imported; 3], "imported module control");
    assert_eq!(observed, vec![entry; 3], "entry import records");
}

// spec: spec/08-modules.md §8.11.2.1
// defect: class=wrong-scope-lookup locus=src/ found=S130 owner=/dev
#[test]
fn s130_restored_module_reads_paths_from_the_top_level() {
    let mut failures = Vec::new();
    for control in [false, true] {
        let path = if control { "a.q.r" } else { "q.r" };
        let cr = Cranelisp::new()
            .env("CRANELISP_NO_LENIENT", "1")
            .env("CRANELISP_MODULE_TRACE", "1")
            .file("a.cl", &format!("(mod q)\n(defn value [] ({path}/h))\n"))
            .file("a/q.cl", "(mod r)\n")
            .file("a/q/r.cl", "(defn h [] 11)\n")
            .file("b.cl", "(import [a [value]])\n(defn f [] (value))\n")
            .user("(import [b [f]])\n(defn main [] (primitives/pure (f)))\n");
        let cr = if control {
            cr
        } else {
            cr.file("q.cl", "(mod r)\n")
                .file("q/r.cl", "(defn h [] 99)\n")
        };
        let mut last = cr.run("user.cl").output();
        for run in 0..3 {
            let expected = if control { 11 } else { 99 };
            if last.status.code() != Some(expected) {
                failures.push(format!(
                    "{path}, run {run}: {:?} {}{}",
                    last.status, last.stdout, last.stderr
                ));
            }
            if run > 0 {
                for m in ["a", "b"] {
                    if !last
                        .stderr
                        .contains(&format!("cache hit (.meta valid) for {m}"))
                    {
                        failures.push(format!("no {m} hit: {}", last.stderr));
                    }
                }
            }
            if run < 2 {
                if control && run == 1 {
                    fs::write(last.tmpdir.join("q.cl"), "(mod r)\n(defn fresh [] 99)\n").unwrap();
                }
                last = last
                    .run_again()
                    .env("CRANELISP_NO_LENIENT", "1")
                    .env("CRANELISP_NO_LENIENT", "1")
                    .env("CRANELISP_MODULE_TRACE", "1")
                    .run("user.cl")
                    .output();
            }
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

fn s130_swap_again(out: helpers::e2e::CrOutput) -> Cranelisp {
    let dir = out.tmpdir.join("platforms");
    out.run_again()
        .env("CRANELISP_NO_LENIENT", "1")
        .env("CRANELISP_MODULE_TRACE", "1")
        .env("CRANELISP_PLATFORM_PATH", dir.to_str().unwrap())
}

// spec: spec/09-macros.md §9.8; spec/08-modules.md §8.12.3
// defect: class=wrong-scope-lookup locus=src/ found=S130 owner=/dev
#[test]
fn s130_template_reference_keeps_its_module_in_a_cached_and_a_generic_caller() {
    let mut failures = Vec::new();
    for generic in [false, true] {
        let forms = if generic {
            "(defn call [x] (mk))\n(defn value [] (primitives/add-i64 (call 1) (call \"s\")))"
        } else {
            "(defn value [] (mk))"
        };
        let mut last = Cranelisp::new()
            .env("CRANELISP_NO_LENIENT", "1")
            .env("CRANELISP_MODULE_TRACE", "1")
            .file("h.cl", "(defn seven [] 7)\n")
            .file("o.cl", "(defn seven [] 3)\n")
            .file("m.cl", "(defmacro mk [] `(h/seven))\n")
            .file(
                "a.cl",
                &format!("(import [m [mk]])\n(import [(o h) []])\n{forms}\n"),
            )
            .file("b.cl", "(import [a [value]])\n(defn f [] (value))\n")
            .user("(import [b [f]])\n(defn main [] (primitives/pure (f)))\n")
            .run("user.cl")
            .output();
        for warm in [false, true] {
            if last.status.code() != Some(if generic { 14 } else { 7 })
                || (warm && !last.stderr.contains("cache hit (.meta valid) for a"))
            {
                failures.push(format!(
                    "generic={generic}, warm={warm}: {:?} {}{}",
                    last.status, last.stdout, last.stderr
                ));
            }
            if !warm {
                last = last
                    .run_again()
                    .env("CRANELISP_NO_LENIENT", "1")
                    .env("CRANELISP_NO_LENIENT", "1")
                    .env("CRANELISP_MODULE_TRACE", "1")
                    .run("user.cl")
                    .output();
            }
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

// spec: spec/08-modules.md §8.3.7
// defect: class=enumeration-miss locus=src/cache::manifest-settlement found=S130 owner=/dev
// Grade C, S130 evidence delta §11: a null import leaves the manifest waiting
// for a target that must never load. The importer chain is compiled cold forever.
#[test]
fn s130_null_import_chain_hits_cache_on_second_run() {
    let mut failures = Vec::new();
    for null_import in [false, true] {
        let cold = Cranelisp::new()
            .with_prelude(helpers::e2e::PreludeVariant::None)
            .env("CRANELISP_NO_LENIENT", "1")
            .env("CRANELISP_MODULE_TRACE", "1")
            .file("o.cl", "(defn unused [] 99)\n")
            .file(
                "a.cl",
                &format!(
                    "{}(defn value [] 7)\n",
                    if null_import { "(import [o []]) " } else { "" }
                ),
            )
            .file("b.cl", "(import [a [value]]) (defn f [] (value))\n")
            .user("(import [b [f]]) (defn main [] (primitives/pure (f)))\n")
            .run("user.cl")
            .output()
            .assert_exit(7);
        let warm = cold
            .run_again()
            .env("CRANELISP_NO_LENIENT", "1")
            .env("CRANELISP_MODULE_TRACE", "1")
            .run("user.cl")
            .output()
            .assert_exit(7);
        eprintln!("null_import={null_import}: {}", warm.stderr);
        for module in ["a", "b"] {
            if !trace_hit(&warm, module) {
                failures.push(format!(
                    "null_import={null_import}, no cache hit for {module}: {}",
                    warm.stderr
                ));
            }
        }
        assert!(
            !warm.tmp_exists(".cranelisp-cache/o.meta.json"),
            "null import loaded o: {}",
            warm.stderr
        );
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

// spec: repl/spec/00-cli-invocation.md §0.2.1.1; design/backend/per-module-got.md §5 — GS2, the entry object and main alias agree after symbol escaping.
#[test]
fn s130_gs2_underscored_entry_links_and_starts() {
    for entry in ["platform_x.cl", "plat_x.cl"] {
        Cranelisp::new()
            .file(entry, "(defn main [] (primitives/pure 19))\n")
            .link_then_run(entry)
            .output()
            .assert_exit(19);
    }
}

#[path = "helpers/s130.rs"]
mod s130_overlap_evidence;

fn s130_co1_start(cr: Cranelisp, mode: &str) -> helpers::e2e::CrOutput {
    match mode {
        "run" => cr.run("user.cl").output(),
        "link" => cr.link_then_run("user.cl").output(),
        _ => cr.stdin("(main)\n/quit\n").output(),
    }
}

// spec: spec/08-modules.md §8.5; spec/05-definitions.md §5.4 — CO1, every cached start repeats ordinary overload selection and overlap checks.
// defect: class=wrong-reject locus=src/session_v4/lifecycle.rs::release_declarations_the_recompile_records found=S130 owner=/dev
#[test]
fn s130_co1_imported_overloads_agree_at_every_cached_start() {
    use s130_overlap_evidence as e;
    let mut evidence = e::Evidence::default();
    for wildcard in [false, true] {
        for case in ["valid", "no-signature", "overlap", "single"] {
            for mode in ["repl", "run", "link"] {
                let imports = if wildcard {
                    "(import [a [*]])\n(import [b [*]])"
                } else {
                    "(import [a [x]])\n(import [b [x]])"
                };
                let imports = if case == "single" {
                    "(import [a [x]])"
                } else {
                    imports
                };
                let expr = match case {
                    "valid" => "(primitives/add-i64 (x 1) (x \"s\"))",
                    "no-signature" => "(x true)",
                    _ => "(x 1)",
                };
                let b = if case == "overlap" {
                    "(defn x [:primitives/Int p] 2)"
                } else {
                    "(defn x [:primitives/String p] 2)"
                };
                let cr = e::bare()
                    .file("a.cl", "(defn x [:primitives/Int p] 1)")
                    .file("b.cl", b)
                    .user(&format!(
                        "{imports}\n(defn main [] (primitives/pure {expr}))"
                    ));
                let mut o = s130_co1_start(cr, mode);
                for start in 0..4 {
                    if start > 0 {
                        o = s130_co1_start(o.run_again(), mode);
                    }
                    let ok = s130_co1_ok(&o, mode, case);
                    evidence.leg(
                        &format!("CO1 wildcard={wildcard} {case} {mode} start={start}"),
                        ok,
                        &o,
                    );
                }
            }
        }
    }
    evidence.finish();
}

// spec: spec/07-traits.md §7.3, §7.4; spec/08-modules.md §8.5 — CO1 owns TK1's unlike-result cached legs (QA delta §13.79).
// defect: class=wrong-reject locus=src/session_v4/lifecycle.rs::release_declarations_the_recompile_records found=S130 owner=/dev
#[test]
fn s130_co1_unlike_trait_results_restore_together() {
    use s130_overlap_evidence as e;
    let mut evidence = e::Evidence::default();
    for wildcard in [false, true] {
        for mode in ["run", "link", "repl"] {
            let imports = if wildcard {
                "(import [m [*]])\n(import [n [*]])"
            } else {
                "(import [m [ma] n [nb]])"
            };
            let cr=e::bare().file("a.cl","(deftrait Z (zz [self] primitives/Int))").file("b.cl","(deftrait Z (zz [self] primitives/String))")
                .file("m.cl","(import [a [Z zz]])\n(impl a/Z primitives/Int (defn zz [x] 7))\n(defn ma [] (a/zz 1))")
                .file("n.cl","(import [b [Z zz]])\n(impl b/Z primitives/Int (defn zz [x] \"s\"))\n(defn nb [] (b/zz 1))")
                .user(&format!("{imports}\n(defn main [] (primitives/pure (if (primitives/eq-i64 (ma) 7) (primitives/str-len (nb)) 99)))"));
            let mut o = s130_co1_start(cr, mode);
            for start in 0..4 {
                if start > 0 {
                    o = s130_co1_start(o.run_again(), mode);
                }
                evidence.leg(
                    &format!("CO1 TK1 unlike wildcard={wildcard} {mode} start={start}"),
                    e::clean(&e::text(&o))
                        && if mode == "repl" {
                            o.status.success() && e::value(&o.stdout, 1)
                        } else {
                            o.status.code() == Some(1)
                        },
                    &o,
                );
                evidence.leg(
                    &format!("CO1 TK1 cache wildcard={wildcard} {mode} start={start}"),
                    o.tmp_exists(".cranelisp-cache/m.meta.json")
                        && o.tmp_exists(".cranelisp-cache/n.meta.json")
                        && o.tmp_exists(".cranelisp-cache/m.o")
                        && o.tmp_exists(".cranelisp-cache/n.o"),
                    &o,
                );
            }
        }
    }
    evidence.finish();
}

fn s130_co1_ok(o: &helpers::e2e::CrOutput, mode: &str, case: &str) -> bool {
    use s130_overlap_evidence as e;
    let t = e::text(&o);
    match case {
        "valid" | "single" => {
            let n = if case == "single" { 1 } else { 3 };
            e::clean(&t)
                && if mode == "repl" {
                    o.status.success() && e::value(&o.stdout, n)
                } else {
                    o.status.code() == Some(n)
                }
        }
        _ => {
            t.to_lowercase().contains("error")
                && !t.to_lowercase().contains("internal")
                && if case == "overlap" {
                    t.contains("overlap")
                } else {
                    t.contains("no matching signature") || t.contains("no matching declaration")
                }
                && o.status.code() == Some(if mode == "repl" { 0 } else { 1 })
        }
    }
}

// spec: spec/08-modules.md §8.5; spec/05-definitions.md §5.4 — CO1's same overload and overlap checks with four workers.
// defect: class=wrong-reject locus=src/session_v4/lifecycle.rs::release_declarations_the_recompile_records found=S130 owner=/dev
#[test]
fn s130_co1_overloads_four_workers_sixty_fresh_twenty_cached() {
    use s130_overlap_evidence as e;
    let mut ev = e::Evidence::default();
    for wildcard in [false, true] {
        for case in ["valid", "no-signature", "overlap", "single"] {
            for mode in ["run", "link", "repl"] {
                let imports = if case == "single" {
                    "(import [a [x]])"
                } else if wildcard {
                    "(import [a [*]])\n(import [b [*]])"
                } else {
                    "(import [a [x]])\n(import [b [x]])"
                };
                let expr = match case {
                    "valid" => "(primitives/add-i64 (x 1) (x \"s\"))",
                    "no-signature" => "(x true)",
                    _ => "(x 1)",
                };
                e::four_worker_starts(
                    || {
                        e::bare()
                            .file("a.cl", "(defn x [:primitives/Int p] 1)")
                            .file(
                                "b.cl",
                                if case == "overlap" {
                                    "(defn x [:primitives/Int p] 2)"
                                } else {
                                    "(defn x [:primitives/String p] 2)"
                                },
                            )
                            .user(&format!(
                                "{imports}\n(defn main [] (primitives/pure {expr}))\n"
                            ))
                    },
                    |cr| s130_co1_start(cr, mode),
                    |i, cached, o| {
                        ev.leg(&format!("CO1 four wildcard={wildcard} {case} {mode} cached={cached} start={i}"),s130_co1_ok(o,mode,case),o)
                    },
                    true,
                );
            }
        }
    }
    ev.finish();
}

// spec: spec/07-traits.md §7.3, §7.4; spec/08-modules.md §8.5 — CO1's unlike trait results restored with four workers.
// defect: class=wrong-reject locus=src/session_v4/lifecycle.rs::release_declarations_the_recompile_records found=S130 owner=/dev
#[test]
fn s130_co1_unlike_results_four_workers_sixty_fresh_twenty_cached() {
    use s130_overlap_evidence as e;
    let mut ev = e::Evidence::default();
    for wildcard in [false, true] {
        for mode in ["run", "link", "repl"] {
            let imports = if wildcard {
                "(import [m [*]])\n(import [n [*]])"
            } else {
                "(import [m [ma] n [nb]])"
            };
            e::four_worker_starts(
                || {
                    e::bare().file("a.cl","(deftrait Z (zz [self] primitives/Int))")
            .file("b.cl","(deftrait Z (zz [self] primitives/String))")
            .file("m.cl","(import [a [Z zz]])\n(impl a/Z primitives/Int (defn zz [x] 7))\n(defn ma [] (a/zz 1))")
            .file("n.cl","(import [b [Z zz]])\n(impl b/Z primitives/Int (defn zz [x] \"s\"))\n(defn nb [] (b/zz 1))")
            .user(&format!("{imports}\n(defn main [] (primitives/pure (if (primitives/eq-i64 (ma) 7) (primitives/str-len (nb)) 99)))"))
                },
                |cr| s130_co1_start(cr, mode),
                |i, cached, o| {
                    ev.leg(
                        &format!(
                            "CO1 unlike four wildcard={wildcard} {mode} cached={cached} start={i}"
                        ),
                        e::clean(&e::text(o))
                            && o.status.code() == Some(if mode == "repl" { 0 } else { 1 })
                            && (mode != "repl" || e::value(&o.stdout, 1))
                            && ["m", "n"].iter().all(|m| {
                                o.tmp_exists(&format!(".cranelisp-cache/{m}.meta.json"))
                                    && o.tmp_exists(&format!(".cranelisp-cache/{m}.o"))
                            }),
                        o,
                    )
                },
                true,
            );
        }
    }
    ev.finish();
}

#[path = "helpers/s130_cache_starts.rs"]
mod s130_cache_starts;

// ---------------------------------------------------------------------------
// RH1 and RH2: a file changed and then put back to its earlier text answers as
// that text does, however the session or the run between them ended.
// QA: tests/plan/s130-evidence-delta.md §13.217 items 2, 6, 7 and 9.
// ---------------------------------------------------------------------------

const RH_THREE: &str = "(defn c [] 3)\n";
const RH_FOUR: &str = "(defn c [] 4)\n";

/// A project that `--run` has started once with `lib.cl` at 3. `lib.o` of that
/// start is kept as `seed.o`.
fn rh_seeded(main: &str) -> CrOutput {
    let seed = Cranelisp::new()
        .with_prelude(helpers::e2e::PreludeVariant::None)
        .file("lib.cl", RH_THREE)
        .user(&format!("(import [lib [c]])\n{main}\n"))
        .run("user.cl")
        .output()
        .assert_exit(3);
    fs::copy(
        seed.tmpdir.join(".cranelisp-cache/lib.o"),
        seed.tmpdir.join("seed.o"),
    )
    .expect("the first start publishes lib.o");
    seed
}

/// Waits for the object made from the changed `lib.cl`. Without it the stale
/// pair cannot arise, and a wrong compiler would answer rightly.
fn rh_new_object(root: &std::path::Path) -> Result<(), String> {
    let seed = fs::read(root.join("seed.o")).map_err(|e| e.to_string())?;
    let deadline = std::time::Instant::now() + Duration::from_secs(10);
    while std::time::Instant::now() < deadline {
        if fs::read(root.join(".cranelisp-cache/lib.o")).is_ok_and(|now| now != seed) {
            // The files that go with it follow at once.
            std::thread::sleep(Duration::from_millis(300));
            return Ok(());
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    Err("the changed lib.cl was not compiled into the cache".into())
}

/// Reports each start that does not answer `value`: two cached, one without the
/// cache, and one cached at the prompt.
fn rh_starts(label: &str, mut o: CrOutput, value: i32) -> Vec<String> {
    let mut wrong = Vec::new();
    for start in ["first cached", "second cached", "uncached"] {
        let mut cr = o.run_again();
        if start == "uncached" {
            cr = cr.cli_flag("--no-cache");
        }
        // A stale 4 makes the interrupted program's `main` loop.
        o = match cr
            .timeout(Duration::from_secs(10))
            .run("user.cl")
            .try_output()
        {
            Ok(o) => o,
            Err(e) => {
                wrong.push(format!("{label}, {start} run: {e}"));
                return wrong;
            }
        };
        if o.status.code() != Some(value) {
            wrong.push(format!("{label}, {start} run: {:?}", o.status));
        }
    }
    let o = o.run_again().stdin("(c)\n/quit\n").output();
    if !o.stdout.contains(&format!(":primitives/Int {value}\n")) {
        wrong.push(format!("{label}, prompt: {}", o.stdout));
    }
    wrong
}

const RH_MAIN: &str = "(defn main [] (primitives/pure (c)))";
const RH_SAVED: &[Stage] = &[
    Stage::Line("(c)"),
    Stage::Write("lib.cl", RH_FOUR.as_bytes()),
    Stage::Wait(Duration::from_millis(400)),
    Stage::Line(""),
    Stage::Line("(c)"),
    Stage::Observe(rh_new_object),
];
const RH_TYPED: &[Stage] = &[
    Stage::Line("(c)"),
    Stage::Line("/mod lib"),
    Stage::Line("(defn c [] 4)"),
    Stage::Line("/mod user"),
    Stage::Line("(c)"),
    Stage::Observe(rh_new_object),
];

/// Changes `lib.cl` to 4 in a session that `end` ends, then puts `left` there.
fn rh_session(change: &[Stage], end: Stage, left: &str) -> CrOutput {
    let stages: Vec<Stage> = change.iter().cloned().chain([end]).collect();
    let o = rh_seeded(RH_MAIN).run_again().staged_output(&stages);
    assert!(
        o.stdout.contains(":primitives/Int 3") && o.stdout.contains(":primitives/Int 4"),
        "the session answers 3 and then 4: {}",
        o.stdout
    );
    assert_eq!(o.read_tmp("lib.cl").trim(), RH_FOUR.trim());
    fs::write(o.tmpdir.join("lib.cl"), left).unwrap();
    o
}

// spec: repl/spec/00-cli-invocation.md §0.6; design/int/int.md §7.6.5 — RH1: a module saved during a session and put back to its earlier text answers as that text, with the cache as without.
// defect: class=artifact-underkey locus=src/session_v4/lifecycle.rs::rebuild_from_file found=S130 owner=/dev
#[test]
fn cache_file_saved_in_a_session_then_restored_matches_uncached() {
    let mut wrong = rh_starts(
        "saved by an editor",
        rh_session(RH_SAVED, Stage::Line("/quit"), RH_THREE),
        3,
    );
    wrong.extend(rh_starts(
        "typed control",
        rh_session(RH_TYPED, Stage::Line("/quit"), RH_THREE),
        3,
    ));
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Runs `main`, which loops while `(c)` is 4, and interrupts it.
#[cfg(unix)]
fn rh_interrupted_run() -> CrOutput {
    use std::os::unix::process::ExitStatusExt;
    let seed = rh_seeded(
        "(defn lp [n] (if (primitives/eq-i64 n 0) (lp 1) (lp n)))
(defn main [] (primitives/pure (if (primitives/eq-i64 (c) 4) (lp 1) (c))))",
    );
    let root = seed.tmpdir.clone();
    fs::write(root.join("lib.cl"), RH_FOUR).unwrap();
    let mut child = std::process::Command::new(helpers::e2e::binary_path())
        .args(["--run", "user.cl"])
        .current_dir(&root)
        .env("CRANELISP_LIB", root.join("lib"))
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .unwrap();
    let compiled = rh_new_object(&root);
    // Only `main` can keep the run alive once its modules are compiled.
    std::thread::sleep(Duration::from_millis(500));
    // SAFETY: the child is not reaped, so its id is still its own.
    unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGINT) };
    let deadline = std::time::Instant::now() + Duration::from_secs(5);
    let status = loop {
        match child.try_wait().unwrap() {
            Some(status) => break Some(status),
            None if std::time::Instant::now() >= deadline => break None,
            None => std::thread::sleep(Duration::from_millis(20)),
        }
    };
    if status.is_none() {
        let _ = child.kill();
        let _ = child.wait();
    }
    compiled.unwrap();
    assert_eq!(
        status.and_then(|s| s.signal()),
        Some(libc::SIGINT),
        "the interrupt ends the run while `main` runs: {status:?}"
    );
    fs::write(root.join("lib.cl"), RH_THREE).unwrap();
    seed
}

// spec: repl/spec/00-cli-invocation.md §0.6; repl/spec/14-file-watching.md §14.7; design/int/int.md §7.6.5 — RH2: the same when a signal ends the session, or a run whose `main` does not end.
// defect: class=artifact-underkey locus=src/cache.rs::commit_meta found=S130 owner=/dev
#[cfg(unix)]
#[test]
fn cache_file_changed_before_a_signal_matches_uncached() {
    let mut wrong = Vec::new();
    for (label, change, signal, left, value) in [
        ("saved, hangup", RH_SAVED, libc::SIGHUP, RH_THREE, 3),
        ("saved, kill", RH_SAVED, libc::SIGKILL, RH_THREE, 3),
        ("typed, hangup", RH_TYPED, libc::SIGHUP, RH_THREE, 3),
        (
            "saved, hangup, left control",
            RH_SAVED,
            libc::SIGHUP,
            RH_FOUR,
            4,
        ),
    ] {
        use std::os::unix::process::ExitStatusExt;
        let o = rh_session(change, Stage::Signal(signal), left);
        assert_eq!(o.status.signal(), Some(signal), "{label}");
        wrong.extend(rh_starts(label, o, value));
    }
    wrong.extend(rh_starts("run, interrupt", rh_interrupted_run(), 3));
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
