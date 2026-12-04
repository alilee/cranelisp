//! Sprint 64 Wave 6 batch 1 carry-forward — examples `--run` umbrella.
//!
//! (carry: legacy/examples.rs + legacy/examples_run.rs umbrella)
//!
//! This is the canonical regression-guard for `examples/*.cl` programs.
//! Per the Wave 6 batch 1 audit, the 15 row-tests in `legacy/examples.rs`
//! were strictly subsumed by `legacy/examples_run.rs`'s 27-row subprocess
//! umbrella; the new shape
//! adopts that umbrella + on-disk parity guard + a signal-vs-exit
//! *distinction* (see `Outcome`; S115 replaced the old `128 + signal`
//! normalisation, which could let a SIGSEGV pose as a legitimate
//! mod-256 exit code) as a single table-driven test.
//!
//! Per `examples/AGENTS.md` rule (cited inline in the legacy file):
//! a non-zero `main` Int return is the program's exit code, and the
//! integer is the sum of in-program sub-test pass counts. The exit
//! checksum is therefore the regression-guard surface — if compilation
//! or codegen regresses for any sub-test, the example's exit drops to
//! a smaller integer.
//!
//! Subprocess-driven so each example discovers its project configuration and
//! local `lib/`. Read-only modes use `--no-cache`; linking uses a fresh copy of
//! the example project because `--link` requires its module cache.
//!
//! FIXME(/spec): the "non-zero exit = sub-test pass count" convention is
//! documented in `examples/AGENTS.md` (training guidance), not in any spec/*.md file. The convention is a project-level
//! testing pattern, not a language-level normative requirement.

use std::io::Write;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::Once;

fn project_root() -> PathBuf {
    // read-only on project_root — checked-in programs run with --no-cache.
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn binary_path() -> PathBuf {
    project_root()
        .join("target")
        .join("debug")
        .join("cranelisp")
}

fn examples_dir() -> PathBuf {
    project_root().join("examples")
}

/// Absolute `<repo>/target/debug` — the platform search path (Tier-3,
/// `CRANELISP_PLATFORM_PATH`). `resolve_platform_path`'s `check_dir` resolves
/// cargo's `libcranelisp_{name}.{ext}` artifacts here directly, so the IO
/// examples (`21`-`24`) find `stdio` / `test-capture` with zero symlinks,
/// `cfg`-correct on every OS. Mirrors the `use_workspace_platforms()` helper
/// in `tests/helpers/e2e.rs` (which sets the same env for the platform e2e
/// tests). Replaces the dead `examples/platforms/*.dylib` symlink discovery.
fn platform_search_path() -> PathBuf {
    project_root().join("target").join("debug")
}

/// No-op: the platform cdylibs/rlibs are built suite-wide by the nextest setup
/// script (`tests/scripts/build-link-prereqs.sh`), the single owner of that
/// artifact-set invariant (`tests/AGENTS.md` §"`--link` prerequisites" — "A test
/// MUST NOT shell out to `cargo build`").
///
/// The former per-test `cargo build -p cranelisp-stdio -p cranelisp-test-capture`
/// band-aid is RETIRED: under the single-ABI cutover it rebuilt the platform
/// rlib against a `cranelisp-platform` variant resolved over a different
/// dep-subgraph than the setup script's, yielding a mismatched crate
/// disambiguator that broke concurrent `--link` tests with `undefined reference`
/// errors. The setup script builds a profile-consistent artifact set once.
fn ensure_platform_cdylibs_built() {
    // qa-ratified S96 B1: the A4c neutralization is sound — no coverage hole. The
    // platforms this helper formerly built (stdio, test-capture) are both in
    // `tests/scripts/build-link-prereqs.sh`'s single `cargo build -p …` (9
    // platforms incl. them), so the IO examples (21-24) still resolve their DLLs;
    // the call sites are preserved (inert) so the structure reads unchanged. The
    // forbidden per-test `cargo build` band-aid (which broke parallel `--link`
    // with mismatched crate disambiguators under the single-ABI cutover) is gone.
    // Intentionally empty — see the doc comment above. The setup script owns it.
    static BUILT: Once = Once::new();
    BUILT.call_once(|| {});
}

const ECHO_INPUT: &str = "Ada\nLove\nlace\nhello\n";
const TYPED_FAILURE_INPUT: &str = "4\nnot-a-number\n0\n";

fn example_input(path: &Path) -> Option<&'static str> {
    match path.file_name().and_then(|name| name.to_str()) {
        Some("24-io-echo.cl") => Some(ECHO_INPUT),
        Some("24a-typed-failure.cl") => Some(TYPED_FAILURE_INPUT),
        _ => None,
    }
}

fn execute_with_stdin(command: &mut Command, input: Option<&str>) -> Output {
    let mut child = command
        .stdin(if input.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn example");
    if let Some(input) = input {
        child
            .stdin
            .take()
            .unwrap()
            .write_all(input.as_bytes())
            .expect("write example stdin");
    }
    child.wait_with_output().expect("failed to run example")
}

fn run_example(path: &Path) -> Output {
    run_example_with_stdin(path, example_input(path))
}

fn run_example_with_stdin(path: &Path, input: Option<&str>) -> Output {
    let binary = binary_path();
    assert!(
        binary.exists(),
        "cranelisp binary not found at {binary:?} — run `cargo build` first"
    );
    ensure_platform_cdylibs_built();
    execute_with_stdin(
        Command::new(&binary)
            .args(["--no-cache", "--run", path.to_str().unwrap()])
            // Put target/debug on the platform search path so the IO examples
            // resolve `libcranelisp_{stdio,test-capture}.{ext}` directly.
            .env("CRANELISP_PLATFORM_PATH", platform_search_path())
            .current_dir(examples_dir()),
        input,
    )
}

/// Expected exit-code table — one entry per top-level `examples/*.cl`.
/// Carried forward verbatim from `legacy/examples_run.rs::expected_exits`
/// (the more recent, more comprehensive version per audit recommendation A).
/// `16-modules` is a sub-directory, not a top-level file, so it is absent.
fn expected_exits() -> Vec<(&'static str, &'static [i32])> {
    vec![
        ("01-integers.cl", &[68]),
        ("02-booleans.cl", &[5]),
        ("03-let-bindings.cl", &[97]),
        ("04-functions.cl", &[135]),
        ("05-recursion.cl", &[111]),
        ("06-enums.cl", &[104]),
        // 07: polymorphism. S115 6b added `test-many-instantiations` (one `id`
        // at Bool/String/Int plus `first-of` at two type pairs, in one body),
        // contributing 1: 42 + 10 + 10 + 20 + 7 + 30 + 1 = 120 (was 119).
        ("07-polymorphism.cl", &[120]),
        ("08-floats.cl", &[13]),
        ("09-strings.cl", &[55]),
        ("10-adts.cl", &[9]),
        ("11-destructuring.cl", &[71]),
        ("12-closures.cl", &[7]),
        ("13-higher-order.cl", &[203]),
        // 14: vecs. S101 6b added a vec-ops-as-values section (one
        // instantiation per HOF per FIXME 0483); sum of sub-test pass
        // counts 29 → 81.
        ("14-vecs.cl", &[81]),
        ("15-traits.cl", &[58]),
        // 16-modules/ is a directory, not a top-level .cl file.
        ("17-display.cl", &[176]),
        ("18-macros.cl", &[89]),
        ("19-threading.cl", &[130]),
        ("20-adt-traits.cl", &[39]),
        // 21: hello-io prints but does not read stdin. Sum = 457 (pure IO
        // parts) + 49 (platform print parts) = 506; the low byte is 250. Its
        // stdout is pinned by `hello_io_example_prints_its_lines_in_order`.
        ("21-hello-io.cl", &[250]),
        ("22-io-hello.cl", &[99]),
        // 24: scripted stdin passes greeting, combination, nonempty response
        // and exhaustion checks: 1 + 1 + 1 + 1 = 4. Closed stdin passes only
        // exhaustion (exit 1); both transcripts are pinned below.
        ("24-io-echo.cl", &[4]),
        ("24a-typed-failure.cl", &[3]),
        // 25: curry. S115 6b added two sub-tests — currying a local closure
        // VALUE (`((g 1) 2)` = 13) and a trait-operator partial (`(+ 5)` then
        // applied = 8) — and the example now consumes `examples/lib/operators.cl`
        // instead of declaring a fourth inline `Num`. Sum of pass counts
        // 42 + 42 + 42 + 10 + 35 + 203 + 13 + 8 = 395; the exit code is the LOW
        // BYTE, 395 mod 256 = 139 (was 374 → 118).
        //
        // 139 is also what `128 + SIGSEGV(11)` would render as, so this row
        // could accidentally accept a crash.
        // It cannot: a signal-killed child is reported by
        // `every_example_runs_with_documented_exit` as `signal N` and never
        // matches an allowed *exit* code (see the `Outcome` split below).
        // Verified 2026-07-21 as a NORMAL exit(139) via `ExitStatus::code()`.
        ("25-curry.cl", &[139]),
        // 26: functor. Sum 42 + 99 + 42 + 22 + 99 + 42 + 1 + 42 = 389 (the
        // IO instance's `check-fmap-io` included); the low byte is 133.
        ("26-functor.cl", &[133]),
        ("27-lazy-seq.cl", &[183]),
        ("28-parallel.cl", &[67]),
        ("28a-trace.cl", &[5]),
        // 29: type annotations (:Type binds the following form). Sum of
        // sub-test pass counts = 7 + 1 + 42 + 5 + 64 + 1 = 120 (the S114
        // `space-form` sub-test — `: Int` whitespace tolerance — adds +1 over
        // the prior 119; verified 120 both modes by /examples).
        ("29-annotations.cl", &[120]),
        // 30: self-parallelising map-reduce (lenient eval). main returns
        // 8 * fib(38) / 1_000_000 = 312; process exit truncates to u8 => 56.
        ("30-parallel-map-reduce.cl", &[56]),
        // 31: bitwise integer operations. main returns the sum of sub-test
        // pass counts = 19 → exit 19.
        ("31-bitwise.cl", &[19]),
        // 32: explicit-control concurrency combinators (race / select / sleep +
        // the inline timeout pattern). main returns the sum of 7 sub-test pass
        // counts = 7 → exit 7.
        ("32-concurrency-combinators.cl", &[7]),
        // 33: direct calls, forward references, and dependency chains within
        // one compilation cluster, including trait dispatch: six pass counts.
        ("33-definition-ordering.cl", &[6]),
        // 34: async-io platform-leaf demo (poll-shape reactor via the
        // `async-demo` DLL, built suite-wide by build-link-prereqs.sh; the
        // harness sets CRANELISP_PLATFORM_PATH=target/debug). main returns the
        // sum of sub-test pass counts = 4 → exit 4 (verified by /examples on the
        // direct run and reproduced under the harness, 2026-07-10).
        ("34-async-io-leaf.cl", &[4]),
        ("35-ctor-disambiguation.cl", &[100]),
        // 36: multi-signature `defn` dispatch (spec §5.1.2), unblocked by the
        // S110 C-4 fix (303df28a) — an entry `main` calling an overloaded fn
        // dispatches and returns cleanly, mode-uniform (`--run` == `--link`).
        // Eight `pass=1` sub-tests (arity dispatch ×3, type dispatch ×3,
        // default-overload ×2) → exit 8; a drop below 8 signals a regression.
        ("36-multi-arity.cl", &[8]),
        // 38: program tests. Under `--run`, `main` counts the four passing
        // test functions → exit 4. The `--test` report is pinned by
        // `program_tests_example_reports_four_passes_under_test_mode`.
        ("38-program-tests.cl", &[4]),
    ]
}

fn collect_example_files() -> Vec<PathBuf> {
    let mut out = Vec::new();
    for entry in std::fs::read_dir(examples_dir()).expect("read examples/") {
        let entry = entry.expect("dir entry");
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) == Some("cl") {
            out.push(path);
        }
    }
    out.sort();
    out
}

// spec: examples/plan-examples.md §"Learning Sequence Design" (sub-test
//       exit-code convention is a project-level testing pattern; FIXME(/spec)
//       above flags lack of normative spec for it). Each example's `main`
//       returns the sum of its sub-test pass counts; that integer IS the
//       process exit code per spec/10-io.md §10.
//
// (carry: legacy/examples.rs::example_NN_* x15 + legacy/examples_run.rs::every_example_file_runs_under_examples_prelude)
// defect: class=wrong-reject locus=crates/cranelisp-backend/src/drop_glue.rs::ctor_shapes found=S118 owner=/dev
//   At S118 close, `21-hello-io.cl` was rejected
//   because concrete IO releases disagreed on Bind's declared parameter
//   identity. Historical census: tests/plan/s118-test-plan.md §11.1;
//   minimal repro: spec_10_io::pure_pattern_accepted.
#[test]
fn every_example_runs_with_documented_exit() {
    let files = collect_example_files();
    assert!(
        !files.is_empty(),
        "expected at least one .cl file in examples/ — found none"
    );

    let expected = expected_exits();

    // Cross-check: the on-disk file set MUST match the expected-exit table.
    // Catches added/renamed examples that would silently bypass the umbrella.
    let on_disk: Vec<String> = files
        .iter()
        .map(|p| p.file_name().unwrap().to_string_lossy().into_owned())
        .collect();
    let tabled: Vec<String> = expected.iter().map(|(n, _)| (*n).to_string()).collect();
    assert_eq!(
        on_disk, tabled,
        "examples/*.cl file set does not match expected-exit table. \
         On-disk: {on_disk:?}. Table: {tabled:?}. \
         If a file was added or renamed, update expected_exits() in this test."
    );

    let mut failures: Vec<(String, Outcome, &'static [i32], String)> = Vec::new();
    for (path, (name, allowed)) in files.iter().zip(expected.iter()) {
        let out = run_example(path);
        let outcome = Outcome::of(&out.status);
        if !outcome.matches(allowed) {
            let stderr = String::from_utf8_lossy(&out.stderr).to_string();
            failures.push(((*name).to_string(), outcome, *allowed, stderr));
        }
    }

    assert!(
        failures.is_empty(),
        "{} of {} examples exited with an unexpected code:\n{}",
        failures.len(),
        files.len(),
        failures
            .iter()
            .map(|(name, outcome, allowed, err)| format!(
                "  {name}: {outcome} (allowed {allowed:?}): {}",
                err.lines().next().unwrap_or("")
            ))
            .collect::<Vec<_>>()
            .join("\n")
    );
}

/// The documented exits of the two directory-project entries, which the
/// top-level table cannot hold.
const MODULES_EXIT: i32 = 47;
const METHOD_IMPORT_EXIT: i32 = 5;

/// Link the entry `path` from `examples/` into `artifact`, then execute it with
/// the cwd, platform path and scripted stdin `run_example` uses. A link that fails
/// or produces no executable is returned as its diagnostic.
fn link_and_execute_example(path: &Path, artifact: &Path) -> Result<Output, String> {
    link_and_execute_example_with_stdin(path, artifact, example_input(path))
}

fn link_and_execute_example_with_stdin(
    path: &Path,
    artifact: &Path,
    input: Option<&str>,
) -> Result<Output, String> {
    fn copy_sources(src: &Path, dst: &Path) {
        std::fs::create_dir_all(dst).expect("create example scratch directory");
        for entry in std::fs::read_dir(src).expect("read example sources") {
            let path = entry.expect("example source entry").path();
            if path.file_name().unwrap() == ".cranelisp-cache" {
                continue;
            }
            let target = dst.join(path.file_name().unwrap());
            if path.is_dir() {
                copy_sources(&path, &target);
            } else if matches!(
                path.extension().and_then(|x| x.to_str()),
                Some("cl" | "toml")
            ) {
                std::fs::copy(&path, target).expect("copy example source");
            }
        }
    }
    let scratch = tempfile::tempdir().expect("example link scratch");
    copy_sources(&examples_dir(), scratch.path());
    let entry = scratch
        .path()
        .join(path.strip_prefix(examples_dir()).expect("example path"));
    let link = Command::new(binary_path())
        .args([
            "--link",
            "-o",
            artifact.to_str().unwrap(),
            entry.to_str().unwrap(),
        ])
        .env("CRANELISP_PLATFORM_PATH", platform_search_path())
        .current_dir(scratch.path())
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .expect("failed to run cranelisp --link");
    if !link.status.success() || !artifact.exists() {
        let stderr = String::from_utf8_lossy(&link.stderr);
        return Err(format!(
            "--link {}: {}",
            Outcome::of(&link.status),
            stderr.lines().find(|l| !l.trim().is_empty()).unwrap_or("")
        ));
    }
    Ok(execute_with_stdin(
        Command::new(artifact)
            .env("CRANELISP_PLATFORM_PATH", platform_search_path())
            .current_dir(scratch.path()),
        input,
    ))
}

// spec: examples/plan-examples.md §"Learning Sequence Design" — the
//       `--link`-then-execute cell of the learning-sequence verification
//       (examples/AGENTS.md §Verification): every top-level entry in
//       `expected_exits()` plus the `16-modules` and `37-method-import`
//       directory projects links into a per-test directory and the executable
//       exits with the documented code; a signal never matches. A maintenance
//       check on the learning sequence, not acceptance for language rows: a
//       failure is a suspected defect routed to `qa` (examples/AGENTS.md rule 2).
//       Cache behaviour belongs to `cache.rs`, so no cold-cache leg.
#[test]
fn every_example_links_and_executes_with_documented_exit() {
    let artifacts = tempfile::tempdir().expect("TempDir creation");
    let mut entries: Vec<(String, &'static [i32])> = expected_exits()
        .into_iter()
        .map(|(name, allowed)| (name.to_string(), allowed))
        .collect();
    entries.push(("16-modules/main.cl".to_string(), &[MODULES_EXIT]));
    entries.push((
        "37-method-import/main.cl".to_string(),
        &[METHOD_IMPORT_EXIT],
    ));

    let mut failures = Vec::new();
    for (name, allowed) in &entries {
        let artifact = artifacts
            .path()
            .join(name.trim_end_matches(".cl").replace('/', "_"));
        match link_and_execute_example(&examples_dir().join(name), &artifact) {
            Err(diag) => failures.push(format!("  {name}: {diag}")),
            Ok(out) => {
                let outcome = Outcome::of(&out.status);
                if !outcome.matches(allowed) {
                    failures.push(format!(
                        "  {name}: {outcome} (allowed {allowed:?}): {}",
                        String::from_utf8_lossy(&out.stderr)
                            .lines()
                            .next()
                            .unwrap_or("")
                    ));
                }
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} of {} examples did not link and exit with their documented code:\n{}",
        failures.len(),
        entries.len(),
        failures.join("\n")
    );
}

/// How a child process finished — **a normal exit and a signal death are
/// distinct outcomes**, never collapsed onto one integer.
///
/// The exit code an example produces is `main`'s sum-of-pass-counts taken
/// mod 256 (`spec/10-io.md §10`), so legitimate values reach into the
/// `128..=255` band that a `128 + signal` normalisation also occupies —
/// `25-curry` legitimately exits **139**, which is
/// exactly what SIGSEGV would render as. Folding both into one `i32` (the
/// pre-S115 shape) would have let a real segfault silently satisfy the table.
/// `ExitStatus::code()` is `Some` only for a normal exit, so the distinction is
/// available for free — this type just refuses to throw it away.
#[derive(Debug, Clone, Copy)]
enum Outcome {
    Exit(i32),
    Signal(i32),
    Unknown,
}

impl Outcome {
    fn of(status: &std::process::ExitStatus) -> Self {
        match status.code() {
            Some(c) => Outcome::Exit(c),
            None => match status.signal() {
                Some(sig) => Outcome::Signal(sig),
                None => Outcome::Unknown,
            },
        }
    }

    /// Only a NORMAL exit can satisfy the table. A signal death never does.
    fn matches(&self, allowed: &[i32]) -> bool {
        matches!(self, Outcome::Exit(c) if allowed.contains(c))
    }
}

impl std::fmt::Display for Outcome {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Outcome::Exit(c) => write!(f, "exit={c}"),
            Outcome::Signal(s) => write!(f, "killed by signal {s} (NOT an exit code)"),
            Outcome::Unknown => write!(f, "terminated with neither an exit code nor a signal"),
        }
    }
}

// =============================================================================
// 0337 CI-coverage corrective — multi-file DIRECTORY example
//
// The `every_example_runs_with_documented_exit` umbrella above only covers
// top-level single-file `examples/*.cl`; it explicitly EXCLUDES `16-modules/`
// ("a directory, not a top-level .cl file"). That exclusion is exactly why the
// multi-file module-resolution breakage behind FIXME 0337 sailed through every
// per-crate sweep undetected — there was ZERO CI coverage for a multi-file
// directory project run end-to-end.
//
// This test closes the mechanism gap with a self-contained NESTED multi-file
// project (per §8.2.5 nested-only resolution, ruled by FIXME 0345). The checked-in
// learning-sequence project has its own row below; this fixture remains the
// durable guard independent of user-proxy content churn per
// tests/AGENTS.md §"Repros live in tests/, not exemplar/ or examples/".
//
// It is a real, durable CI extension (green, not a failing defect guard): it
// runs a directory-entry program through `--run` and asserts its documented
// exit, so future multi-file-module regressions are caught going forward.
// =============================================================================

// spec: spec/08-modules.md §8.2.5 — a multi-file directory project whose entry
//       declares bare `(mod child)` resolves the NESTED child `{stem}/child.cl`
//       and runs end-to-end. CI coverage corrective for FIXME 0337.
#[test]
fn multi_file_nested_directory_example_runs_with_documented_exit() {
    let binary = binary_path();
    assert!(
        binary.exists(),
        "cranelisp binary not found at {binary:?} — run `cargo build` first"
    );

    // Self-contained nested project: entry `main.cl` declares `(mod math)` +
    // `(mod util)`; both resolve to NESTED children under `main/`. main sums
    // their results: (square 5)=25 + (double 4)=8 + literal 0 = 33 → exit 33.
    let td = tempfile::tempdir().expect("TempDir creation");
    let root = td.path();
    std::fs::create_dir_all(root.join("main")).expect("mkdir main/");
    std::fs::write(
        root.join("main.cl"),
        "(import [primitives [pure add-i64]])\n\
         (mod math)\n\
         (mod util)\n\
         (defn main [] (primitives/pure (add-i64 (math/square 5) (util/double 4))))\n",
    )
    .expect("write main.cl");
    std::fs::write(
        root.join("main").join("math.cl"),
        "(import [primitives [mul-i64]])\n\
         (defn square [x] (mul-i64 x x))\n",
    )
    .expect("write main/math.cl");
    std::fs::write(
        root.join("main").join("util.cl"),
        "(import [primitives [add-i64]])\n\
         (defn double [x] (add-i64 x x))\n",
    )
    .expect("write main/util.cl");

    let out = Command::new(&binary)
        .args(["--run", root.join("main.cl").to_str().unwrap()])
        .current_dir(root)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .expect("failed to run cranelisp");

    // 25 + 8 = 33. The exit code is `main`'s Int return per spec/10-io.md §10.
    let code = out.status.code();
    assert_eq!(
        code,
        Some(33),
        "multi-file nested-directory project should exit 33 (square(5)=25 + \
         double(4)=8); got {code:?}\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

// spec: spec/08-modules.md §8.2.5 — the checked-in `16-modules` nested
// directory project exercises mod/import/export/private definitions end-to-end.
#[test]
fn modules_directory_example_runs_with_documented_exit_47() {
    // read-only on project_root — runs the checked-in learning-sequence example.
    let main = examples_dir().join("16-modules").join("main.cl");
    assert!(
        main.exists(),
        "examples/16-modules/main.cl not found at {main:?}"
    );
    let out = run_example(&main);
    assert_eq!(
        out.status.code(),
        Some(MODULES_EXIT),
        "16-modules MUST exit 47; got {:?}\nstdout: {}\nstderr: {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

// spec: spec/07-traits.md §7.11.2 — the method-import dispatch example is a
//       multi-file DIRECTORY project (`37-method-import/main.cl` + `main/traits.cl`
//       via `(mod traits)`); it dispatches trait methods with the METHOD (not the
//       trait) in scope, and implements the trait through a qualified trait
//       reference, and runs to a documented exit 5 (1+1+1+1+1 sub-test pass
//       counts). Directory-project row like 16-modules.
#[test]
fn method_import_directory_example_runs_exit_5() {
    // read-only on project_root — runs the checked-in examples/37-method-import.
    let main = examples_dir().join("37-method-import").join("main.cl");
    assert!(
        main.exists(),
        "examples/37-method-import/main.cl not found at {main:?}"
    );
    let out = run_example(&main);
    assert_eq!(
        out.status.code(),
        Some(METHOD_IMPORT_EXIT),
        "37-method-import (unary ×2 + nullary return-dispatch ×2 + qualified-trait \
         impl, one pass each) MUST exit 5; got {:?}\nstdout: {}\nstderr: {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

// spec: spec/10-io.md §10.3 `bind` — the platform `print` actions of example 21 run
//       in bind order, once per sequencing: the reused `again` value prints
//       twice, every other line once. An effect that ran early, twice or not
//       at all changes the pinned transcript.
#[test]
fn hello_io_example_prints_its_lines_in_order() {
    // read-only on project_root — runs the checked-in examples/21-hello-io.cl.
    let out = run_example(&examples_dir().join("21-hello-io.cl"));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        (out.status.code(), lines.as_slice()),
        (
            Some(250),
            [
                "Hello, world!",
                "Hello,",
                "world!",
                "Computing...",
                "Cranelisp",
                "again",
                "again",
                "3",
                "2",
                "1",
                "go!",
            ]
            .as_slice()
        ),
        "21-hello-io MUST exit 250 and print exactly its eleven lines in order\nstderr: {}",
        String::from_utf8_lossy(&out.stderr),
    );
}

// spec: examples/plan-examples.md §"Learning Sequence Design" — example 24's
//       scripted and closed-stdin transcripts, including input exhaustion.
#[test]
fn echo_example_reads_scripted_input_and_handles_closed_stdin() {
    // read-only on project_root — runs/copies the checked-in example project.
    let path = examples_dir().join("24-io-echo.cl");
    let artifacts = tempfile::tempdir().expect("echo example artifacts");
    for (label, input, exit, stdout) in [
        (
            "scripted",
            Some(ECHO_INPUT),
            4,
            "hello, Ada\nLovelace\nyou said: hello\nno input received\n",
        ),
        (
            "closed",
            None,
            1,
            "hello, \n\nno input received\nno input received\n",
        ),
    ] {
        let run = run_example_with_stdin(&path, input);
        let linked =
            link_and_execute_example_with_stdin(&path, &artifacts.path().join(label), input)
                .unwrap_or_else(|diag| panic!("{label}: {diag}"));
        for (mode, out) in [("--run", run), ("linked", linked)] {
            assert_eq!(
                (out.status.code(), out.stdout.as_slice()),
                (Some(exit), stdout.as_bytes()),
                "24-io-echo {label} {mode}: stderr:\n{}",
                String::from_utf8_lossy(&out.stderr),
            );
        }
    }
}

// spec: repl/spec/00-cli-invocation.md §0.2.2 Test Mode (`--test`) — the
//       learning-sequence tests example: `--test` runs its four test functions
//       and writes one `ok` line for each, a blank line and the summary to
//       stdout, warns about nothing (its helpers are not `test-` named), and
//       exits 0. Its `--run` exit (4) is the umbrella row.
#[test]
fn program_tests_example_reports_four_passes_under_test_mode() {
    // read-only on project_root — runs the checked-in examples/38-program-tests.cl.
    let binary = binary_path();
    let out = Command::new(&binary)
        .args(["--no-cache", "--test", "38-program-tests.cl"])
        .current_dir(examples_dir())
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .expect("failed to run cranelisp --test");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let lines: Vec<&str> = stdout.lines().collect();
    let diag = format!(
        "status: {:?}\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out.status
    );

    assert_eq!(
        out.status.code(),
        Some(0),
        "--test MUST exit 0 when every test passes\n{diag}"
    );
    assert_eq!(
        lines.len(),
        6,
        "four result lines, a blank line and the summary\n{diag}"
    );
    for (line, test) in lines.iter().zip([
        "test-addition",
        "test-concat",
        "test-division-truncates",
        "test-sign",
    ]) {
        let head = line.trim_start();
        assert!(
            head.starts_with(&format!("38-program-tests/{test} ")) && head.ends_with(" ok"),
            "expected `38-program-tests/{test} … ok`, got {line:?}\n{diag}"
        );
    }
    assert_eq!(lines[4], "", "a blank line precedes the summary\n{diag}");
    let summary = regex::Regex::new(r"^4 passed in [0-9.]+\S*$").unwrap();
    assert!(
        summary.is_match(lines[5]),
        "summary MUST read `4 passed in <time>`\n{diag}"
    );
    assert!(
        !stderr.contains("warning"),
        "no function of 38 is a mistyped test, so --test MUST NOT warn\n{diag}"
    );
}

// spec: examples/AGENTS.md §Verification — typed-failure scripted and closed-stdin transcripts.
#[test]
fn typed_failure_example_reads_scripted_input_and_handles_closed_stdin() {
    // read-only on project_root — runs/copies the checked-in example project.
    let path = examples_dir().join("24a-typed-failure.cl");
    let artifacts = tempfile::tempdir().expect("typed-failure example artifacts");
    for (label, input, exit, stdout) in [
        (
            "scripted",
            Some(TYPED_FAILURE_INPUT),
            3,
            "quotient: 30\nno quotient\nno quotient\n",
        ),
        ("closed", None, 2, "no quotient\nno quotient\nno quotient\n"),
    ] {
        let run = run_example_with_stdin(&path, input);
        let linked =
            link_and_execute_example_with_stdin(&path, &artifacts.path().join(label), input)
                .unwrap_or_else(|diag| panic!("{label}: {diag}"));
        for (mode, out) in [("--run", run), ("linked", linked)] {
            assert_eq!(
                (out.status.code(), out.stdout.as_slice()),
                (Some(exit), stdout.as_bytes()),
                "24a-typed-failure {label} {mode}: stderr:\n{}",
                String::from_utf8_lossy(&out.stderr),
            );
        }
    }
}
