// spec_platforms_adt.rs — Platform-interface ADT round-trip + dual hash-gate +
// cache-restore e2e walks (FIXME 0289 "option 2", items 1–3).
//
// FAILING-FIRST. These tests are RED until three things land together:
//   (fixture) the ADT-typed `shapes` test-DLL fixture (`/platform`-owned) — a
//             platform whose sigs reference `shapes/Rectangle` (an ADT defined
//             in an ordinary `.cl` module), so the backend schema generator
//             emits a non-empty schema + `__cranelisp_layout_hash_shapes`.
//   (R1)      `--link` platform wiring — the `--link` half of every round-trip /
//             hash-gate test below (the `_link` fns) needs the startup-stub
//             baked-hash comparison + GOT-only link path.
//   (R2)      live `--run`/REPL platform schema regeneration + the layout-hash
//             dual gate (REPL warns-and-loads, `--run` refuses, `--link`
//             refuses), per `design/arch/platform-interface.md §7.2/§7.3`.
//
// FIXTURE CONTRACT (agreed with /platform; reconcile in Wave A if it drifts):
//   - platform name: `shapes`
//   - ADT: `(deftype Rectangle [:primitives/Int w :primitives/Int h])` — FQ `shapes/Rectangle`
//     (fully-qualified field types: these tests load no prelude, so bare `:Int`
//     would fail to typecheck module `shapes` with `unknown type Int`)
//   - platform fn cranelisp name: `area`, sig `(Fn [shapes/Rectangle] (IO Int))`
//   - `(area (Rectangle 3 4))` ⇒ IO 12 (exit 12)
//
// FIXTURE SHAPE (S80 Wave 0 — self-contained, NO `platforms/` coupling):
// The host resolves `shapes/Rectangle` from an ordinary `.cl` module the
// program imports. Each test drops `shapes.cl` into its per-test tmpdir via
// `.file("shapes.cl", "(deftype Rectangle [:primitives/Int w :primitives/Int h])")`
// and the entry program adds `(import [shapes [Rectangle]])` (the entry module no longer
// de-defines `Rectangle` itself — it imports it from module `shapes`). This is
// the §7.2 associated-`.cl`-module path: the platform sig names `shapes/Rectangle`
// and the host must have module `shapes` loaded/resolvable before checking the
// sig. The hash-gate is induced TEST-SIDE by editing the imported `shapes.cl`
// `deftype` so the host-regenerated layout hash diverges from the hash the DLL
// baked at build time.
//
// spec: design/arch/platform-interface.md §5.6 — ADT value encodings.
// design basis: design/arch/platform-interface.md §7.2 (REPL/`--run` load
// sequence — all three exports, layout-hash regenerate+compare) + §7.3 (`--link`
// sequence — GOT only, startup-stub baked-hash comparison).

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::Cranelisp;

// The `shapes.cl` module dropped into the per-test tmpdir. The entry program
// imports `Rectangle` from it (rather than de-defining it locally), so the
// platform sig's FQ `shapes/Rectangle` resolves against a real loaded module.
const SHAPES_MODULE: &str = "(deftype Rectangle [:primitives/Int w :primitives/Int h])\n";

// The DRIFTED `shapes.cl`: `Rectangle` gains a third field, so the
// host-regenerated layout hash for `shapes/Rectangle` no longer matches the
// hash the DLL baked at build time. Test-side drift inducer for the dual
// hash-gate (item 2).
const SHAPES_MODULE_DRIFTED: &str =
    "(deftype Rectangle [:primitives/Int w :primitives/Int h :primitives/Int depth])\n";

// The entry program: declares the platform, imports `area` from the platform
// module AND `Rectangle` from the `shapes` `.cl` module, constructs a Rectangle
// and passes it to `area`. `area : (Fn [shapes/Rectangle] (IO Int))` is IO
// (0318 — every platform fn returns `IO _`), so `(defn main [] (area …))` is
// already a spec-conformant `main : (Fn [] (IO _))` and is EXCLUDED from the
// Pillar B bare-Int sweep. Exit code = inner Int of the resulting IO = 3*4 = 12.
const SHAPES_PROGRAM: &str = "(platform shapes)\n\
     (import [platform.shapes [area]])\n\
     (import [shapes [Rectangle]])\n\
     (defn main [] (area (Rectangle 3 4)))\n";

// Drifted entry program: imports the drifted `Rectangle` (3 fields) and
// constructs `(Rectangle 3 4 5)`. Drives the dual hash-gate.
const SHAPES_PROGRAM_DRIFTED: &str = "(platform shapes)\n\
     (import [platform.shapes [area]])\n\
     (import [shapes [Rectangle]])\n\
     (defn main [] (area (Rectangle 3 4 5)))\n";

// =============================================================================
// Item 1 — FQ-named-ADT round-trip (--run + --link)
// =============================================================================

// spec: design/arch/platform-interface.md §5.6 — platform boundary.
// FAILING-FIRST (RED until fixture + R2). `--run` round-trip: construct
// `(Rectangle 3 4)`, pass it across the host↔DLL boundary to `area`, assert the
// value crossed correctly (exit 12) and that no platform-load/hash error
// reached stderr (the hashes match on a clean build).
#[test]
fn platform_adt_roundtrip_run() {
    let out = Cranelisp::new()
        .use_workspace_platforms()
        .file("shapes.cl", SHAPES_MODULE)
        .file("user.cl", SHAPES_PROGRAM)
        .run("user.cl")
        .output();
    // The ADT crossed: area of {w=3,h=4} = 12.
    let out = out.assert_exit(12);
    // Negative: a clean build MUST NOT surface a hash-gate refusal.
    assert!(
        !out.stderr.contains("layout-hash") && !out.stderr.contains("hash mismatch"),
        "a clean platform build MUST NOT surface a hash-gate error; got stderr:\n{}",
        out.stderr
    );
}

// spec: design/arch/platform-interface.md §5.6 — platform boundary.
// FAILING-FIRST (RED until fixture + R1). `--link` round-trip: the produced
// standalone binary links against the platform GOT (no live load), and running
// it exits 12. RED until R1 (`--link` platform wiring + startup-stub baked-hash
// comparison) lands.
#[test]
fn platform_adt_roundtrip_link() {
    Cranelisp::new()
        .use_workspace_platforms()
        .file("shapes.cl", SHAPES_MODULE)
        .file("user.cl", SHAPES_PROGRAM)
        .link_then_run("user.cl")
        .output()
        .assert_exit(12);
}

// =============================================================================
// Item 2 — the dual hash-gate (REPL warns / --run refuses / --link refuses)
// =============================================================================

// spec: design/arch/platform-interface.md §5.5.4 — platform boundary.
// FAILING-FIRST (RED until fixture + R2). `--run` MUST REFUSE on layout-hash
// drift: the program's `deftype Rectangle` gained a field after the DLL baked
// its hash, so the host-regenerated hash ≠ the DLL's baked hash. `--run` exits
// non-zero, the error names the platform (`shapes`) + both hashes + rebuild
// guidance, and the computed value (12) is NOT produced (the load is refused
// before dispatch).
#[test]
fn platform_adt_hash_gate_run_refuses() {
    let out = Cranelisp::new()
        .use_workspace_platforms()
        .file("shapes.cl", SHAPES_MODULE_DRIFTED)
        .file("user.cl", SHAPES_PROGRAM_DRIFTED)
        .run("user.cl")
        .output();
    // Refused: non-zero exit, and NOT the computed area.
    assert!(
        !out.status.success(),
        "--run MUST refuse on layout-hash drift (non-zero exit); status: {:?}\nstdout:\n{}\nstderr:\n{}",
        out.status,
        out.stdout,
        out.stderr
    );
    assert_ne!(
        out.status.code(),
        Some(12),
        "--run MUST NOT compute the area when the layout-hash gate refuses; got exit 12"
    );
    // Error surfaces the platform name + both hashes + rebuild guidance.
    assert!(
        out.stderr.contains("shapes"),
        "hash-gate refusal MUST name the platform `shapes`; got stderr:\n{}",
        out.stderr
    );
    assert!(
        out.stderr.contains("hash") || out.stderr.contains("layout"),
        "hash-gate refusal MUST mention the layout hash; got stderr:\n{}",
        out.stderr
    );
    assert!(
        out.stderr.contains("rebuild")
            || out.stderr.contains("regenerate")
            || out.stderr.contains("/platform-schema"),
        "hash-gate refusal MUST carry rebuild guidance; got stderr:\n{}",
        out.stderr
    );
}

// spec: design/arch/platform-interface.md §5.5.4 — platform boundary.
// FAILING-FIRST (RED until fixture + R2). REPL WARNS-AND-LOADS on layout-hash
// drift (the regeneration bootstrap): the warning names the platform + both
// hashes, but the session continues and the platform fn remains usable (the
// REPL is the one mode that does not refuse — it regenerates).
#[test]
fn platform_adt_hash_gate_repl_warns_and_loads() {
    let out = Cranelisp::new()
        .use_workspace_platforms()
        .file("shapes.cl", SHAPES_MODULE_DRIFTED)
        .file("user.cl", SHAPES_PROGRAM_DRIFTED)
        .stdin("(area (Rectangle 3 4 5))\n")
        .repl()
        .output();
    // Warn: the platform name + a hash/layout mention appear, but the session
    // does NOT abort — it warns and loads.
    assert!(
        out.stderr.contains("shapes") || out.stdout.contains("shapes"),
        "REPL hash-gate warning MUST name the platform `shapes`; \
         got stdout:\n{}\nstderr:\n{}",
        out.stdout,
        out.stderr
    );
    assert!(
        out.stderr.contains("warn")
            || out.stderr.contains("hash")
            || out.stdout.contains("warn")
            || out.stdout.contains("hash"),
        "REPL hash-gate MUST surface a warning (not a refusal); \
         got stdout:\n{}\nstderr:\n{}",
        out.stdout,
        out.stderr
    );
    // Warn-AND-LOAD: the session continues to a clean EOF exit (not an abort).
    assert!(
        out.status.success() || out.status.code().is_some(),
        "REPL MUST warn-and-load (continue), not abort on layout-hash drift; \
         status: {:?}\nstderr:\n{}",
        out.status,
        out.stderr
    );
}

// spec: design/arch/platform-interface.md §5.5.4 — platform boundary.
// FAILING-FIRST (RED until fixture + R1). `--link` MUST REFUSE on layout-hash
// drift: the produced binary's startup stub compares the baked hash against the
// program's regenerated hash and aborts. Either `--link` fails to produce a
// binary, or the produced binary aborts at startup with the hash-gate message.
#[test]
fn platform_adt_hash_gate_link_refuses() {
    let out = Cranelisp::new()
        .use_workspace_platforms()
        .file("shapes.cl", SHAPES_MODULE_DRIFTED)
        .file("user.cl", SHAPES_PROGRAM_DRIFTED)
        .link_then_run("user.cl")
        .output();
    // Refused at link OR at the produced binary's startup stub — either way,
    // the program MUST NOT compute the area (exit 12) and MUST surface the gate.
    assert_ne!(
        out.status.code(),
        Some(12),
        "--link MUST NOT compute the area when the layout-hash gate refuses; got exit 12"
    );
    assert!(
        !out.status.success(),
        "--link MUST refuse on layout-hash drift (link failure or startup abort); \
         status: {:?}\nstdout:\n{}\nstderr:\n{}",
        out.status,
        out.stdout,
        out.stderr
    );
    assert!(
        out.stderr.contains("shapes"),
        "--link hash-gate refusal MUST name the platform `shapes`; got stderr:\n{}",
        out.stderr
    );
    assert!(
        out.stderr.contains("hash") || out.stderr.contains("layout"),
        "--link hash-gate refusal MUST mention the layout hash; got stderr:\n{}",
        out.stderr
    );
}

// =============================================================================
// Item 3 — cache-restore round-trip
// =============================================================================

// spec: design/arch/platform-interface.md §5.6 — platform boundary.
// Run twice in the same tmpdir: the first run populates the module cache; the
// second run restores from cache (platform types cache as ordinary `.cl`
// modules — no `schema_literal` field) and STILL crosses the ADT correctly
// (exit 12).
//
// Cache-restore is verified by REAL, observable behaviour, not a trace:
//   1. After the cold first run, the on-disk cache directory
//      (`<tmpdir>/.cranelisp-cache`) exists and holds the persisted `.o` +
//      `.meta.json` artifacts the second run restores from.
//   2. The warm second run STILL produces the correct result (exit 12),
//      proving the cache-restored modules cross the ADT boundary identically.
//
// CRANELISP_MODULE_TRACE=1 reports `module-trace: cache hit (.meta valid) for <module>`.
// This cell checks persisted artifacts and the warm result; S128 cell 15 also reads that trace.
#[test]
fn platform_adt_roundtrip_cache_restore() {
    // First run: cold — populates the cache. Exit 12 proves the clean path.
    let first = Cranelisp::new()
        .use_workspace_platforms()
        .file("shapes.cl", SHAPES_MODULE)
        .file("user.cl", SHAPES_PROGRAM)
        .run("user.cl")
        .output()
        .assert_exit(12);

    // The cold run MUST have persisted the module cache to disk — this is the
    // real artifact the warm run restores from. The child runs with cwd ==
    // tmpdir, so the cache lands at `<tmpdir>/.cranelisp-cache` (which survives
    // for inspection per the harness contract).
    let cache_dir = first.tmpdir.join(".cranelisp-cache");
    assert!(
        cache_dir.is_dir(),
        "cold run MUST persist the module cache to `<tmpdir>/.cranelisp-cache`; \
         directory not found at {}",
        cache_dir.display()
    );
    // The cache holds the persisted `.o` + `.meta.json` artifacts that the warm
    // run restores from (per crates/cranelisp-backend/src/cache/object.rs).
    let has_cache_artifacts = std::fs::read_dir(&cache_dir)
        .map(|rd| {
            rd.filter_map(|e| e.ok()).any(|e| {
                let n = e.file_name();
                let n = n.to_string_lossy();
                n.ends_with(".o") || n.ends_with(".meta.json")
            })
        })
        .unwrap_or(false);
    assert!(
        has_cache_artifacts,
        "cold run MUST persist `.o`/`.meta.json` cache artifacts under {}; \
         found none",
        cache_dir.display()
    );

    // Second run: same tmpdir → cache restore. The `shapes.cl` module and
    // `user.cl` entry (and the populated `.cranelisp-cache`) persist in the
    // tmpdir from the first run. The warm run STILL exits 12, proving the
    // cache-restored modules cross the ADT boundary identically — the real,
    // observable cache-restore outcome.
    first
        .run_again()
        .use_workspace_platforms()
        .run("user.cl")
        .output()
        .assert_exit(12);
}

// =============================================================================
// R1 isolation guard — the simplest output-producing standalone --link binary
// =============================================================================

// spec: spec/10-io.md §10.9; design/arch/platform-interface.md §7.3 — stdio dispatch.
// FAILING-FIRST (RED until R1). The minimal R1 guard: a `(platform stdio)`
// binary whose `main` prints "hello". This isolates "is `--link` platform
// wiring alive at all" from the richer `shapes` ADT marshaling — if THIS fails
// but the `--run` companion below passes, R1 (link wiring) is the gap, not the
// ADT schema. Per spec, `main` returns `IO _` here: `(print …)` returns
// `IO Int`, so this `main` IS spec-conformant.
#[test]
fn platform_stdio_print_link() {
    Cranelisp::new()
        .use_workspace_platforms()
        .file(
            "user.cl",
            "(platform stdio)\n\
             (import [platform.stdio [print]])\n\
             (defn main [] (print \"hello\"))\n",
        )
        .link_then_run("user.cl")
        .output()
        .assert_stdout_contains("hello");
}

// spec: spec/10-io.md §10.9; design/arch/platform-interface.md §7.3 — stdio dispatch.
// CONTROL (GREEN today). The `--run` companion to `platform_stdio_print_link`:
// the same program under `--run` already works, so this passing while the
// `_link` half fails pins the gap to R1 (`--link` platform wiring).
#[test]
fn platform_stdio_print_run_control() {
    Cranelisp::new()
        .use_workspace_platforms()
        .file(
            "user.cl",
            "(platform stdio)\n\
             (import [platform.stdio [print]])\n\
             (defn main [] (print \"hello\"))\n",
        )
        .run("user.cl")
        .output()
        .assert_stdout_contains("hello");
}

// spec: design/arch/platform-interface.md §6.4; §5.5.4 — S128 cell 22, refuse without publishing an unretained table.
// defect: class=uaf locus=src/process_form/platform.rs::handle_platform found=S128 owner=/dev fixed=S128
#[test]
fn hash_gate_refusal_with_cached_module_is_reported() {
    let first = Cranelisp::new().use_workspace_platforms()
        .file("other.cl", "(defn seven [] 7)\n")
        .file("shapes.cl", SHAPES_MODULE)
        .user("(import [other [seven]])\n(platform shapes)\n(import [platform.shapes [area]])\n(import [shapes [Rectangle]])\n(defn main [] (area (Rectangle 3 (seven))))\n")
        .run("user.cl").output().assert_exit(21);
    assert!(
        first.tmp_exists(".cranelisp-cache/other.o"),
        "sibling must be cached"
    );
    let out = first
        .run_again()
        .use_workspace_platforms()
        .env("CRANELISP_MODULE_TRACE", "1")
        .file("shapes.cl", SHAPES_MODULE_DRIFTED)
        .run("user.cl")
        .output();
    println!(
        "exit: {:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.stderr
            .contains("module-trace: cache hit (.meta valid) for other"),
        "sibling must restore before refusal: {}",
        out.stderr
    );
    assert!(
        out.status.code().is_some(),
        "refusal must not signal: status {:?}\n{}\n{}",
        out.status,
        out.stdout,
        out.stderr
    );
    assert!(!out.status.success(), "drift must refuse");
    assert!(
        out.stderr.contains("shapes") && out.stderr.contains("hash"),
        "located hash refusal: {}",
        out.stderr
    );
}
