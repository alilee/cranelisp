// search.rs — Pillar 3 importable-symbol `/search` (Sprint 91, Thread A,
// centerpiece).
//
// `/search <query>` is a default-build (NON-agent-gated) REPL command over
// symbols REACHABLE BUT NOT YET IMPORTED on the lib search path ∪ project root,
// matched by name and/or type signature, exact OR partial. Served by a
// nice-worker background indexer (read-or-produce-`.meta`, eager-from-REPL-
// startup, REPL-only). Design of record: repl/spec.md §17.19,
// design/int/agent.md §25, design/arch/repl-embedded-agent.md §11,
// design/typecheck/signature-match.md.
//
// RED-first: `/search` does not exist yet (Wave 5 lands it). Today the command is
// unknown — these tests fail at runtime (no `/search` results, no index). The
// unit suites for `signature_matches_exact`/`_partial` are /dev-authored in
// `cranelisp-typecheck` (NOT here — a unit test referencing a not-yet-existing
// `fn` would break this binary's compilation).
//
// All e2e — subprocess only. Free-standing: PrimitivesOnly prelude; reachable
// modules built inline in the per-test tmpdir. The default-build framing applies:
// `/search` works WITHOUT the agent feature, so these run in the DEFAULT lane.

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::{Cranelisp, PreludeVariant, Stage};

/// A REPL session at a project root containing a reachable-but-unimported sibling
/// module `lib1.cl` (on a lib-dir) that exports a few functions of known shapes,
/// plus a root-level module. The session pipes `cmds` and captures output. The
/// indexer (REPL-only) arms at startup and burns down the reachable modules.
fn search_session(cmds: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        // A reachable-but-unimported module on a lib-dir.
        .file(
            "lib/mathx.cl",
            "(import [primitives [add-i64 eq-i64]])\n\
             (defn gcd2 [x y] (add-i64 x y))\n\
             (defn is-zero [x] (eq-i64 x 0))\n",
        )
        // A reachable-but-unimported module at the PROJECT ROOT.
        .file(
            "rootmod.cl",
            "(import [primitives [add-i64]])\n\
             (defn root-helper [x] (add-i64 x 1))\n",
        )
        .lib_dir("lib")
        .stdin(cmds)
        .output()
}

// ===========================================================================
// A.6 — `/search` query e2e: name + scheme, exact + partial, over lib ∪ root
// ===========================================================================

// spec: repl/spec.md §17.19.2 — a `/search <name>` exact match returns a result
// row with FOUR facets: symbol name + its `:Type` signature + originating module
// + the exact `(import …)` form.
#[test]
fn search_by_name_exact_returns_four_facets() {
    let out = search_session("/search gcd2\n");
    // The four facets render exactly as §17.19.2's own example shows. For a
    // function-typed symbol the `:Type` signature is the WHOLE `(Fn …)` form with
    // FQ leaf type names (`primitives/Int`) inside it — NOT a colon-per-leaf
    // (matching `/sig`/`/list` and the spec's `(Fn [primitives/Int primitives/Int]
    // primitives/Int)` example, which is `:Type`-prefixed as one unit, FQ names
    // appearing but not per-leaf-colon-prefixed).
    out.assert_stdout_contains_all(&[
        "gcd2",                                                // (1) symbol name
        "(Fn [primitives/Int primitives/Int] primitives/Int)", // (2) full `:Type` sig, FQ leaves
        "mathx",                                               // (3) originating module
        "(import [mathx [gcd2]])",                             // (4) the actionable import form
    ]);
}

// spec: repl/spec.md §17.19.1 — `/search <fragment>` partial = case-insensitive
// substring of the bare name. `/search zero` finds `is-zero`.
#[test]
fn search_by_name_partial_substring() {
    let out = search_session("/search zero\n");
    out.assert_stdout_contains("is-zero");
}

// spec: repl/spec.md §17.19.1 — `/search (Fn …)` exact scheme match returns the
// alpha-equivalent symbol(s). `gcd2`/`root-helper` have an Int-arrow shape;
// `(Fn [Int Int] Int)` exact-matches `gcd2`.
#[test]
fn search_by_scheme_exact() {
    let out = search_session("/search (Fn [primitives/Int primitives/Int] primitives/Int)\n");
    out.assert_stdout_contains("gcd2");
}

// spec: repl/spec.md §17.19.1 — `/search (T)` partial = structural-contains: the
// query type-shape appears as a sub-structure of a candidate's scheme.
// `/search primitives/Int` matches any scheme mentioning `Int` (gcd2, is-zero,
// root-helper all do).
#[test]
fn search_by_scheme_partial_contains() {
    let out = search_session("/search primitives/Int\n");
    out.assert_stdout_contains_all(&["gcd2", "is-zero"]);
}

// spec: repl/spec.md §17.19 — reachable scope is the lib search path ∪ the
// project root (R10). A symbol in a lib-dir module (gcd2) AND a symbol in a
// project-root module (root-helper) both surface.
#[test]
fn search_spans_lib_path_and_project_root() {
    let out = search_session("/search primitives/Int\n");
    out.assert_stdout_contains_all(&["gcd2", "root-helper"]);
}

// spec: repl/spec.md §17.19.1 — NEG: an empty/no-match query re-prompts with a
// short self-documenting "no importable symbols matched" note, NEVER an opaque
// error or a crash.
#[test]
fn search_neg_no_match_self_documenting_note() {
    let out = search_session("/search this-symbol-does-not-exist-anywhere\n");
    let lc = out.stdout.to_lowercase();
    assert!(
        lc.contains("no importable") || lc.contains("no match") || lc.contains("nothing"),
        "an empty/no-match `/search` MUST render a self-documenting no-match note \
         (§17.19.1), never an opaque error; stdout={}",
        out.stdout
    );
    // Must not crash.
    assert!(
        out.status.code().is_some(),
        "/search MUST NOT crash the REPL (§17.19.5); status={:?}",
        out.status
    );
}

// spec: repl/spec.md §17.19 — NEG: `/search` covers what is importable-but-not-
// yet-in-scope. A symbol ALREADY imported into the session is NOT re-offered as
// importable. After `(import [mathx [gcd2]])`, `/search gcd2` must not re-offer
// it with an `(import …)` form (it is resident, not reachable-but-unimported).
#[test]
fn search_neg_already_imported_not_relisted() {
    let out = search_session("(import [mathx [gcd2]])\n/search gcd2\n");
    out.assert_stdout_does_not_contain("(import [mathx [gcd2]])");
}

// ===========================================================================
// A.3 — three-branch indexer coverage (skip-claimed / read-`.meta`-no-typecheck
// / typecheck-and-record-rows-without-cache-writes)
// ===========================================================================

// spec: repl/spec/17a-agent-language-awareness.md §17.19 — source indexing
// records public rows without importing the module; design/int/index-worker-isolation.md
// §3.3 — absent or stale cache artefacts are left unchanged.
#[test]
fn search_branch_c_stale_meta_typechecks_without_cache_write() {
    let cold = search_session("/search gcd2\n");
    let cold = cold
        .assert_ok()
        .assert_stdout_contains("(import [mathx [gcd2]])")
        .assert_stdout_contains("(Fn [primitives/Int primitives/Int] primitives/Int)");
    assert!(!cold.tmp_exists(".cranelisp-cache/mathx.meta.json"));
    assert!(!cold.tmp_exists(".cranelisp-cache/mathx.o"));

    // An invalid old record forces source indexing and must survive byte-for-byte.
    let stale_meta = "stale index cache sentinel\n";
    let stale = cold
        .run_again()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .lib_dir("lib")
        .file(".cranelisp-cache/mathx.meta.json", stale_meta)
        .stdin("/search gcd2\n")
        .output();
    let stale = stale
        .assert_ok()
        .assert_stdout_contains("(import [mathx [gcd2]])")
        .assert_stdout_contains("(Fn [primitives/Int primitives/Int] primitives/Int)");
    assert_eq!(
        stale.read_tmp(".cranelisp-cache/mathx.meta.json"),
        stale_meta
    );
    assert!(!stale.tmp_exists(".cranelisp-cache/mathx.o"));
}

// spec: design/int/agent.md §25.1 — branch (c) NEG: the indexer writes a `.meta`
// for the indexed module but never an `.o` and never registers it. (Companion to
// the positive: this asserts the no-`.o` invariant in isolation as the negative
// of the codegen path.)
#[test]
fn search_branch_c_neg_no_object_file() {
    let out = search_session("/search root-helper\n");
    assert!(
        !out.tmp_exists(".cranelisp-cache/rootmod.o"),
        "an indexed reachable module MUST NOT produce a `.o` (design/int/agent.md \
         §25.1); the indexer reads-or-produces `.meta` only"
    );
}

// ===========================================================================
// A.4 — no-SharedState-residue keystone `_neg` (the observable consequence)
// ===========================================================================

// spec: design/int/agent.md §25.1 — the keystone +neg, observable form: after a
// burn-down indexing N reachable modules, NO indexed-but-unimported symbol leaks
// into the live session. A `/search`-discoverable symbol (gcd2) that was NOT
// `(import)`ed must NOT appear in `/list` (it is reachable, not resident). The
// SharedState four-map byte-unchanged invariant is the /dev unit-tier mirror;
// this is the user-visible floor.
#[test]
fn search_burndown_neg_no_sharedstate_residue() {
    // Arm the index (a /search burns down the reachable modules), then /list.
    let out = search_session("/search gcd2\n/list\n");
    // The indexed-but-unimported symbol must NOT have leaked into the session's
    // own `/list` (it is reachable via /search + import, not resident).
    // Find the /list output region (after the search) and assert gcd2 is not a
    // listed user/session symbol there. Conservative: gcd2 must not appear as a
    // bound user symbol — it only appears in the /search result region.
    assert!(
        out.status.code().is_some(),
        "the burn-down + /list MUST NOT crash; status={:?}",
        out.status
    );
    // The session has imported nothing, so `/list` must not present gcd2 as a
    // resident user-module function.
    let lc = out.stdout.to_lowercase();
    assert!(
        !lc.contains("user/gcd2"),
        "an indexed-but-unimported symbol MUST NOT leak into the live session as \
         a resident `user/` symbol (no SharedState residue, design §25.1); \
         stdout={}",
        out.stdout
    );
}

// spec: repl/spec.md §17.19 — a symbol FOUND by `/search` but NOT `/import`ed is
// absent from `/info` (reachable, not resident). `/info gcd2` on an unimported
// symbol must report it as not-in-scope, not as a live session binding.
#[test]
fn search_burndown_neg_indexed_symbol_not_in_session() {
    let out = search_session("/search gcd2\n/info gcd2\n");
    let lc = out.stdout.to_lowercase();
    // `/info` on a reachable-but-unimported name must not present it as a bound
    // session symbol (it would say unknown/not-in-scope, possibly suggesting the
    // import). The negative: it must NOT render gcd2 as a resident `user/gcd2`.
    assert!(
        !lc.contains("user/gcd2"),
        "a /search-discovered but unimported symbol MUST NOT be a live session \
         binding (reachable, not resident); stdout={}",
        out.stdout
    );
}

// ===========================================================================
// A.5 — CF.2 containment (the hard ship-gate)
// ===========================================================================

/// A search session whose reachable set includes a GENUINELY-unindexable module
/// (an unresolved-symbol module — it fails typecheck under every settled rule, so
/// no `.meta` is ever written for it) ALONGSIDE a well-formed module. The indexer
/// must skip the bad module gracefully and still index the good one.
///
/// UNWIND note (S112 W2.1, review I2): this helper previously used the 0432
/// `sum-to` shape (unannotated multi-clause self-call) as its "fails to
/// typecheck" module. Leg (a) — §5.1.2 back-flow — makes that shape COMPILE
/// (the delegating self-call pins its params), so a `.meta` gets written for it
/// and the CF.2 negatives that assert its absence are voided (and race the
/// background `.meta` write: the write now happens, and whether it lands before
/// the assertion is timing-dependent — the source of the observed 13-vs-14 RED
/// discrepancy). An UNRESOLVED-SYMBOL module can never typecheck under any
/// settled rule, so its `.meta` write never occurs — the negative is race-free
/// by construction (the event it asserts absent simply never happens).
fn search_session_with_unindexable(cmds: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        // Well-formed reachable module.
        .file(
            "lib/good.cl",
            "(import [primitives [add-i64]])\n\
             (defn good-fn [x] (add-i64 x 2))\n",
        )
        // Genuinely-unindexable reachable module: a reference to a symbol no rule
        // resolves → `undefined variable` at typecheck → CF.2 branch-(c) Err skip,
        // NO `.meta`, and the failure is permanent (never becomes valid).
        .file(
            "lib/bad.cl",
            "(import [primitives [add-i64]])\n\
             (defn bad-fn [x] (undefined-symbol-zzz x))\n",
        )
        .lib_dir("lib")
        .env("CRANELISP_MODULE_TRACE", "1")
        .stdin(cmds)
        .output()
}

// spec: repl/spec.md §17.19.5 — searching the library MUST NEVER crash the REPL.
// A genuinely-unindexable reachable module on the lib-path (unresolved-symbol —
// fails typecheck) is skipped per-module (CF.2 catch_unwind / branch-(c) Err
// skip), the REPL stays alive, and `/search` over the rest still returns results.
#[test]
fn search_cf2_unindexable_module_skipped_no_crash() {
    let out = search_session_with_unindexable("/search good-fn\n");
    // REPL stays alive (clean exit, not a signal-kill).
    assert!(
        out.status.code().is_some(),
        "an unindexable reachable module MUST NOT crash the REPL (§17.19.5, CF.2); \
         status={:?} stderr={}",
        out.status,
        out.stderr
    );
    // The good module is still indexed and searchable despite the bad sibling.
    out.assert_stdout_contains("good-fn");
}

// spec: repl/spec/17a-agent-language-awareness.md §17.19.5 — a failed source
// pass contributes no rows and does not prevent later searches; design/int/
// index-worker-isolation.md §3.3 — successful source indexing writes no cache.
#[test]
fn search_cf2_neg_no_killed_worker_no_meta() {
    let out = search_session_with_unindexable("/search good-fn\n/search good-fn\n/search bad-fn\n");
    let out = out
        .assert_ok()
        .assert_stdout_does_not_contain("(import [bad [bad-fn]])")
        .assert_stdout_does_not_contain("indexing")
        .assert_stdout_contains("no importable symbols matched")
        .assert_stderr_contains("index: could not index bad:");
    // Both settled queries must return an actionable row, not just an echoed name.
    assert_eq!(
        out.stdout.matches("(import [good [good-fn]])").count(),
        2,
        "both searches must return the good sibling's row: {}",
        out.stdout
    );
    for module in ["good", "bad"] {
        assert!(!out.tmp_exists(&format!(".cranelisp-cache/{module}.meta.json")));
        assert!(!out.tmp_exists(&format!(".cranelisp-cache/{module}.o")));
    }
}

// ===========================================================================
// A.7 — eager-from-startup trigger + partial results + foreground import
// ===========================================================================

// spec: design/int/agent.md §25.5 — the burn-down arms EAGERLY at REPL start-up
// (REPL mode), not on the first `/search`. A `/search` issued early may catch it
// mid-flight and serve partial results + an "indexing N modules…" note, but the
// index is NOT gated on the search. We assert the eager behaviour observably: a
// `/search` issued as the FIRST command still returns results (the index was
// armed at startup, not by this search). For a small fixture the burn-down
// completes fast, so the result set is present immediately.
#[test]
fn search_partial_results_during_indexing() {
    let out = search_session("/search gcd2\n");
    // The very first /search returns a result — the index was armed at startup
    // (eager-from-REPL-startup), not as a side effect of this command. (For a
    // larger tree the "indexing N modules…" partial-results note would appear;
    // here the small burn-down completes promptly.)
    out.assert_stdout_contains("gcd2");
}

// spec: repl/spec/17a-agent-language-awareness.md §17.19.3 — indexing arms at
// startup, before the first search; design/int/index-worker-isolation.md §3.3
// — the observable product is rows, not a cache write.
#[test]
fn search_burndown_arms_at_repl_startup_neg_not_on_first_search() {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file("early.cl", "(defn early-fn [x] x)\n")
        .staged_output(&[
            // The first prompt follows startup enumeration. A module created now
            // would be enumerated by an incorrect first-search-only arming path.
            Stage::Write("late.cl", b"(defn late-fn [x] x)\n"),
            Stage::Line("/search early-fn"),
            Stage::Line("/search late-fn"),
        ]);
    let out = out
        .assert_ok()
        .assert_stdout_contains("(import [early [early-fn]])")
        .assert_stdout_does_not_contain("(import [late [late-fn]])")
        .assert_stdout_contains("no importable symbols matched")
        .assert_stdout_does_not_contain("indexing");
    assert!(!out.tmp_exists(".cranelisp-cache/early.meta.json"));
    assert!(!out.tmp_exists(".cranelisp-cache/early.o"));
}

// spec: design/int/agent.md §25.5 — NEG (REPL-only invariant): a `--run`/`--link`
// invocation over a tree with reachable-but-unimported modules produces NO search
// index and NO index-driven `.meta` writes for those modules — the indexer never
// arms outside REPL mode. Here a `--run` driver imports only `mathx`; the
// reachable-but-unimported `unused.cl` must NOT be indexed (no `.meta` for it).
#[test]
fn search_neg_batch_mode_inert_no_index_no_meta_writes() {
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file(
            "lib/mathx.cl",
            "(import [primitives [add-i64]])\n(defn gcd2 [x y] (add-i64 x y))\n",
        )
        // Reachable-but-unimported in batch mode — the indexer must NOT touch it.
        .file(
            "lib/unused.cl",
            "(import [primitives [add-i64]])\n(defn never-indexed [x] (add-i64 x 9))\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (import [mathx [gcd2]])\n\
             (defn main [] (primitives/pure (gcd2 1 2)))",
        )
        .lib_dir("lib")
        .run("main")
        .output();
    assert_eq!(
        out.status.code(),
        Some(3),
        "the `--run` driver must exit 3 (gcd2 1 2); stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
    // The reachable-but-unimported module must NOT have an index-driven `.meta`
    // (batch mode never arms the indexer — REPL-only invariant §25.5).
    assert!(
        !out.tmp_exists(".cranelisp-cache/unused.meta.json"),
        "batch mode (`--run`) MUST NOT arm the indexer — a reachable-but-unimported \
         module MUST NOT get an index-driven `.meta` (REPL-only invariant, §25.5)"
    );
}

// spec: repl/spec/17a-agent-language-awareness.md §17.19 — search offers an
// import, and actual import remains the authority for compiled contents;
// design/int/index-worker-isolation.md §3.3 — indexing supplies no cache hit.
#[test]
fn search_index_to_import_compiles_without_index_cache() {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file(
            "lib/mathx.cl",
            "(import [primitives [add-i64]])\n(defn gcd2 [x y] (add-i64 x y))\n",
        )
        .lib_dir("lib")
        .stdin(
            "/search gcd2\n\
             /sh test ! -e .cranelisp-cache/mathx.meta.json && test ! -e .cranelisp-cache/mathx.o && echo INDEX-LEFT-NO-CACHE\n\
             (import [mathx [gcd2]])\n(gcd2 2 3)\n",
        )
        .output();
    let out = out.assert_ok().assert_stdout_contains_all(&[
        "(import [mathx [gcd2]])",
        "INDEX-LEFT-NO-CACHE",
        ":primitives/Int 5",
    ]);
    // These files appear only after the real import's foreground compilation.
    assert!(out.tmp_exists(".cranelisp-cache/mathx.meta.json"));
    assert!(out.tmp_exists(".cranelisp-cache/mathx.o"));
}

// spec: design/int/agent.md §25.1 — floor: clearing the in-memory indices + re-
// scanning `.meta` reproduces the same `/search` results (the indices are derived
// read-caches over `.meta`; no schema bump). Expressed e2e as cross-session
// reproducibility: a SECOND REPL session over the same tmpdir (with the `.meta`s
// already written by the first session) reproduces the same `/search` result.
#[test]
fn search_index_rebuild_from_meta_reproduces_results() {
    // First session: arm + index, writing the `.meta`s.
    let first = search_session("/search gcd2\n");
    assert!(
        first.status.code().is_some(),
        "first search session must not crash; status={:?}",
        first.status
    );
    // Second session over the SAME tmpdir: the index rebuilds from the written
    // `.meta`s and `/search gcd2` reproduces the same result.
    let second = first
        .run_again()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .lib_dir("lib")
        .stdin("/search gcd2\n")
        .output();
    second.assert_stdout_contains("gcd2");
}

// ===========================================================================
// A.9 — nice-worker flush / shutdown lifecycle guards (R18)
// ===========================================================================

// spec: design/int/agent.md §25.5 — NEG: a REPL session shut down while the eager
// burn-down may still be in flight leaves NO corrupt `.meta` (abandon-on-shutdown;
// `.meta` writes are atomic — a half-written module produces no `.meta`, never a
// truncated one). After an immediate-EOF session, any `.meta` present must parse
// as valid JSON (atomic write = whole-or-nothing).
#[test]
fn search_shutdown_mid_burndown_neg_no_corrupt_meta() {
    // Immediate EOF (empty stdin) — the session shuts down promptly; the eager
    // burn-down is abandoned between modules.
    let out = search_session("");
    assert!(
        out.status.code().is_some(),
        "shutdown during burn-down MUST be clean (no crash); status={:?}",
        out.status
    );
    // Any `.meta` that DID get written must be intact (valid JSON) — atomic write
    // means a half-written module leaves no `.meta`, never a truncated one.
    for name in ["mathx.meta.json", "rootmod.meta.json"] {
        let rel = format!(".cranelisp-cache/{name}");
        if out.tmp_exists(&rel) {
            let body = out.read_tmp(&rel);
            // Whole-or-nothing: a complete `.meta.json` is a balanced JSON object
            // (a truncated atomic-write victim would be empty or unbalanced). We
            // check structural wholeness without a JSON dep (serde_json is gated
            // behind the `agent` feature; `/search` is a DEFAULT-build facility).
            let trimmed = body.trim();
            let opens = body.matches('{').count();
            let closes = body.matches('}').count();
            assert!(
                trimmed.starts_with('{') && trimmed.ends_with('}') && opens == closes,
                "an abandoned mid-burn-down `.meta` MUST be whole (atomic write), \
                 never truncated/corrupt (R18); {rel} is not a balanced JSON \
                 object (opens={opens} closes={closes}):\n{body}"
            );
        }
    }
}

// spec: design/int/agent.md §25.1 — the NEXT REPL session after a shutdown-
// interrupted burn-down rebuilds the index cleanly and `/search` returns correct
// results (no stale/partial index poisons the new session).
#[test]
fn search_next_session_rebuilds_index_cleanly_after_interrupt() {
    // First session: immediate EOF (interrupt the burn-down early).
    let first = search_session("");
    // Second session over the same tree: a full /search must return correct
    // results (the index rebuilds cleanly from source/`.meta`).
    let second = first
        .run_again()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .lib_dir("lib")
        .stdin("/search gcd2\n")
        .output();
    second.assert_stdout_contains("gcd2");
}

// spec: design/int/agent.md §25.1 — NEG: a flush / `--link` path drains object
// codegen ONLY and does NOT block on index work — the `IndexModule` worklist is
// never part of a correctness-gating flush. A `--link` over a tree with
// reachable-but-unindexed modules completes (and the produced binary runs)
// WITHOUT waiting on the indexer (and without arming it — batch mode, R18/§25.5).
#[test]
fn flush_neg_does_not_block_on_index_work() {
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file(
            "lib/mathx.cl",
            "(import [primitives [add-i64]])\n(defn gcd2 [x y] (add-i64 x y))\n",
        )
        // Reachable-but-unindexed sibling — must not gate the link.
        .file(
            "lib/extra.cl",
            "(import [primitives [add-i64]])\n(defn extra [x] (add-i64 x 7))\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (import [mathx [gcd2]])\n\
             (defn main [] (primitives/pure (gcd2 4 5)))",
        )
        .lib_dir("lib")
        .link_then_run("main")
        .output();
    // The link + run completes without blocking on index work (batch mode never
    // arms the indexer; the flush drains object codegen only).
    assert_eq!(
        out.status.code(),
        Some(9),
        "the linked binary must exit 9 (gcd2 4 5); stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
    assert!(
        !out.tmp_exists(".cranelisp-cache/extra.meta.json"),
        "a `--link` flush MUST NOT arm/drain the index worklist — the reachable \
         sibling `extra` MUST NOT be indexed (R18 abandon-not-drain + batch-inert)"
    );
}

// ===========================================================================
// S106 — `/search` docstring axis (FIXME 0540) + exact-in-scope surfacing and
// exact-above-partial ranking (FIXME 0543). All RED-first: docstring matching,
// relevance ranking, and the marked-in-scope exact match are not yet implemented.
// ===========================================================================

/// The ordered list of result-symbol names in a `/search` capture. Each result
/// header line has the shape `:<sig> <name>`; the name is the token after the
/// final `") "` (schemes end in `)`; e.g. `:(Fn [..] primitives/Int) gcd2`).
fn search_result_order(stdout: &str) -> Vec<String> {
    let mut names = Vec::new();
    for line in stdout.lines() {
        let t = line.trim();
        if t.starts_with(":(") || (t.starts_with(':') && t.contains(") ")) {
            if let Some(name) = t.rsplit(") ").next() {
                let name = name.trim();
                if !name.is_empty() && !name.contains(' ') {
                    names.push(name.to_string());
                }
            }
        }
    }
    names
}

/// A search session whose reachable lib module carries docstrings, for the
/// docstring-axis and ranking tests. `foo`-style names left to the caller.
fn search_session_docs(cmds: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file(
            "lib/docmod.cl",
            "(import [primitives [add-i64]])\n\
             (defn gcd2 \"compute the greatest common divisor of two integers\" \
             [x y] (add-i64 x y))\n\
             (defn divisor-count \"count something\" [x] (add-i64 x 1))\n",
        )
        .lib_dir("lib")
        .stdin(cmds)
        .output()
}

// spec: repl/spec.md §17.19.1 — the docstring axis: a query that appears in a
// symbol's DOCSTRING (but not its name or scheme) MUST surface that symbol. RED on
// HEAD (FIXME 0540): only name/scheme axes exist, so a docstring-only query returns
// the no-match note.
#[test]
fn search_matches_docstring_only_hit() {
    let out = search_session_docs("/search divisor\n");
    // `gcd2`'s docstring says "greatest common divisor"; its name/scheme do not
    // contain "divisor". The docstring axis MUST surface it.
    out.assert_stdout_contains("gcd2");
}

// spec: repl/spec.md §17.19.1a — ranking: a name hit MUST rank above a
// docstring-only hit. Query "divisor" matches `divisor-count` by NAME and `gcd2`
// only by DOCSTRING; `divisor-count` MUST precede `gcd2`. RED on HEAD (FIXME
// 0540/0543): no docstring axis and no relevance ranking (alphabetical only).
#[test]
fn search_docstring_hit_ranked_below_name_scheme_neg() {
    let out = search_session_docs("/search divisor\n");
    let order = search_result_order(&out.stdout);
    let pos_name = order.iter().position(|n| n == "divisor-count");
    let pos_doc = order.iter().position(|n| n == "gcd2");
    assert!(
        pos_name.is_some() && pos_doc.is_some(),
        "both the name hit `divisor-count` and the docstring-only hit `gcd2` MUST \
         appear (§17.19.1a); order={order:?}\nstdout:\n{}",
        out.stdout
    );
    assert!(
        pos_name < pos_doc,
        "a NAME hit (`divisor-count`) MUST rank ABOVE a docstring-only hit (`gcd2`) \
         (§17.19.1a tier 1 vs tier 6); order={order:?}\nstdout:\n{}",
        out.stdout
    );
}

// spec: repl/spec.md §17.19.1 — NEG: a query matching NO name, NO scheme, and NO
// docstring returns the self-documenting no-match note — the docstring axis does
// not manufacture spurious hits. GREEN-expected guard.
#[test]
fn search_docstring_no_false_hit_neg() {
    let out = search_session_docs("/search zzzncomatchanywhere\n");
    let lc = out.stdout.to_lowercase();
    assert!(
        lc.contains("no importable") || lc.contains("no match") || lc.contains("nothing"),
        "a query matching neither name/scheme nor docstring MUST render the no-match \
         note (§17.19.1), never spurious hits; stdout:\n{}",
        out.stdout
    );
}

/// A search session with (a) an exact name `foo` reachable via the PRELUDE (so it
/// is already in scope) and (b) partial out-of-scope matches `foobar`/`foobaz`.
fn search_session_inscope(cmds: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .prelude("(export [primitives [*]])\n(defn foo [x] (add-i64 x 1))\n")
        .repl()
        .file(
            "lib/more.cl",
            "(import [primitives [add-i64]])\n\
             (defn foobar [x] (add-i64 x 1))\n\
             (defn foobaz [x] (add-i64 x 2))\n",
        )
        .lib_dir("lib")
        .stdin(cmds)
        .output()
}

// spec: repl/spec.md §17.19 (R13) — an EXACT-name match that is already in scope
// MUST be surfaced, MARKED "already in scope — no import needed", rather than
// silently dropped. RED on HEAD (FIXME 0543): `is_already_in_scope` filters the
// exact `foo` out entirely, leaving only the partial `foobar`/`foobaz`.
#[test]
fn search_exact_in_scope_match_surfaced_marked() {
    let out = search_session_inscope("/search foo\n");
    // The exact in-scope `foo` is surfaced with the marker.
    assert!(
        out.stdout.to_lowercase().contains("already in scope"),
        "an EXACT in-scope match (`foo`) MUST be surfaced MARKED `already in scope` \
         rather than dropped (§17.19 R13); stdout:\n{}",
        out.stdout
    );
}

// spec: repl/spec.md §17.19.2 — NEG: the marked exact in-scope row does NOT offer
// an `(import …)` form (the symbol is already usable bare). RED on HEAD (the row is
// absent today; after the fix it is shown marked, without an import form).
#[test]
fn search_exact_in_scope_not_offered_import_form_neg() {
    let out = search_session_inscope("/search foo\n");
    assert!(
        !out.stdout.contains("(import [prelude [foo]])"),
        "the marked exact in-scope match MUST NOT offer an `(import …)` form \
         (§17.19.2 R13); stdout:\n{}",
        out.stdout
    );
}

/// A search session whose custom prelude carries a PRIVATE binding `secret`
/// (`defn-`). The prelude provides only its PUBLIC names (§8.8.1), so `secret`
/// is NOT in scope in `user` — no reference can resolve it, and `/search` must
/// not claim it is "already in scope".
fn search_session_private_prelude(cmds: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .prelude("(export [primitives [*]])\n(defn- secret [x] (add-i64 x 1))\n")
        .repl()
        .stdin(cmds)
        .output()
}

// spec: repl/spec.md §17.19 (R13) / spec/08-modules.md §8.8.1 — the prelude
// provides only its PUBLIC names, so a PRIVATE prelude binding (`secret`, a
// `defn-`) is NOT in scope: no reference resolves it. `/search secret` (exact
// name) MUST therefore return NO result row for `secret` — not a row that is
// merely unmarked, but an EMPTY result set (the self-documenting no-match note).
// The leak was the `exact_in_scope_hit` synthesis path (repl.rs ~1304): it
// SYNTHESIZED a row via the prelude-fallback for an exact query that resolved
// in-scope but was absent from the public index (a prelude symbol). Without the
// public-only gate on that fallback, the PRIVATE `secret` synthesized a row
// marked "already in scope". Before the gate landed this was RED: `secret`
// appeared as a marked result row; the gate made `exact_in_scope_hit` return
// None → empty result. This test guards BOTH the synthesis
// (`exact_in_scope_hit`) and mark (`is_already_in_scope`) paths — they share
// the `lookup_with_prelude_fallback` seam.
//
// defect: class=enumeration-miss locus=src/repl.rs::exact_in_scope_hit found=S108 owner=/dev
#[test]
fn search_private_prelude_binding_returns_no_result_row_neg() {
    let out = search_session_private_prelude("/search secret\n");
    let lc = out.stdout.to_lowercase();
    // (a) The result SET is empty — the no-match note, not a (marked) row. On a
    //     revert of the gate, `secret` synthesizes a marked row and this note is
    //     replaced by that row → the assertion fails (pins the result-set intent).
    assert!(
        lc.contains("no importable") || lc.contains("no match") || lc.contains("nothing"),
        "a PRIVATE prelude binding is NOT in scope — `/search secret` MUST return \
         NO result row (the empty-set no-match note), not synthesize a marked \
         in-scope row (§8.8.1, §17.19.1); stdout:\n{}",
        out.stdout
    );
    // (b) The mark path too — no "already in scope" claim for the private name.
    assert!(
        !lc.contains("already in scope"),
        "`/search secret` MUST NOT mark the PRIVATE prelude binding `already in \
         scope — no import needed` (§8.8.1); stdout:\n{}",
        out.stdout
    );
    // (c) A private name is not importable either (§5.9) — no import offer.
    out.assert_stdout_does_not_contain("(import [prelude [secret]])");
}

// spec: repl/spec.md §4.1.10 / spec/08-modules.md §8.8.1 — a bare reference to a
// PRIVATE prelude binding takes the UNBOUND path: the prelude provides only its
// public names, so `secret` is not in scope and MUST display as unbound, NOT as
// an in-scope symbol. (Resolution already filtered the private prelude head; this
// test guards that the display/enumeration seam was brought into agreement by the
// same public-only gate.)
#[test]
fn bare_private_prelude_reference_is_unbound() {
    let out = search_session_private_prelude("secret\n");
    let lc = out.stdout.to_lowercase();
    assert!(
        lc.contains("unbound") || lc.contains("undefined"),
        "a bare reference to a PRIVATE prelude binding MUST take the unbound path \
         (§4.1.10), never display as an in-scope symbol; stdout:\n{}",
        out.stdout
    );
}

/// A search session with an exact OUT-OF-SCOPE match `beta` and partial matches
/// `alpha-beta` (interior substring) and `beta-gamma` (prefix). Alphabetically
/// `alpha-beta` sorts first — so alphabetic order buries the exact match.
fn search_session_ranking(cmds: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file(
            "lib/g.cl",
            "(import [primitives [add-i64]])\n\
             (defn beta [x] (add-i64 x 1))\n\
             (defn alpha-beta [x] (add-i64 x 2))\n\
             (defn beta-gamma [x] (add-i64 x 3))\n",
        )
        .lib_dir("lib")
        .stdin(cmds)
        .output()
}

// spec: repl/spec.md §17.19.1a — an exact-name match MUST rank ABOVE partial
// substring matches. `/search beta` MUST list exact `beta` before `alpha-beta`
// (interior substring). RED on HEAD (FIXME 0543): results sort alphabetically, so
// `alpha-beta` precedes `beta`.
#[test]
fn search_exact_ranked_above_partial() {
    let out = search_session_ranking("/search beta\n");
    let order = search_result_order(&out.stdout);
    let pos_exact = order.iter().position(|n| n == "beta");
    let pos_partial = order.iter().position(|n| n == "alpha-beta");
    assert!(
        pos_exact.is_some() && pos_partial.is_some(),
        "both the exact match `beta` and the partial `alpha-beta` MUST appear; \
         order={order:?}\nstdout:\n{}",
        out.stdout
    );
    assert!(
        pos_exact < pos_partial,
        "the EXACT-name match `beta` MUST rank ABOVE the partial substring match \
         `alpha-beta` (§17.19.1a tier 1 vs tier 4), not sort alphabetically; \
         order={order:?}\nstdout:\n{}",
        out.stdout
    );
}

// ===========================================================================
// S108 (Increment 2) — `/search` indexes the BUILT-IN SEEDED modules (E1)
//
// The importable-symbol indexer enumerates the reachable set as the `.cl`
// modules on the lib-path ∪ project root (`resolve_module_file`). The built-in
// `primitives` module is bootstrap-seeded — it has NO `.cl` file — so it is
// never enumerated, and every primitive (`vec-len`, `str-len`, …) is invisible
// to `/search` even though `(primitives/vec-len [1 2 3])` evaluates. The S108
// user ruling (repl/spec.md §17.19 R10) brings seeded modules into scope: the
// reachable set = lib-path ∪ project-root `.cl` modules ∪ the built-in seeded
// modules (`primitives`, seeded `macros`).
// ===========================================================================

// spec: repl/spec.md §17.19 — R10 reachable scope INCLUDES the built-in seeded
// modules: `/search vec-len`, with `vec-len` NOT bare-in-scope (no prelude), MUST
// surface `primitives/vec-len` and offer the `(import [primitives [vec-len]])`
// payoff. RED on HEAD: the indexer omits seeded modules, so the query returns the
// "no importable symbols matched 'vec-len'" note. Owner: /dev (src/, int).
//
// The import form is the load-bearing, spec-exact assertion — §17.19 R10 names
// `(import [primitives [vec-len]])` verbatim and §17.19.2 facet 4 makes it the
// actionable payoff; it also carries the symbol-name (facet 1) and module (facet
// 3) facets, so a substring test on it proves the whole row surfaced. Rendering
// is /dev-owned, so we substring-match the payoff rather than a full row layout.
//
// defect: class=enumeration-miss locus=src/session_v4/index_worker.rs::resolve_module_file found=S108 owner=/dev
#[test]
fn search_finds_seeded_primitive_offers_import() {
    // No prelude — `vec-len` is NOT bare-in-scope, but `primitives/vec-len` is
    // bootstrap-seeded (primitives are seeded regardless of prelude).
    let out = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::None)
        .stdin("/search vec-len\n")
        .output();
    // The seeded primitive MUST surface with its actionable import-form payoff.
    out.assert_stdout_contains_all(&[
        "vec-len",                         // (1) symbol-name facet
        "(import [primitives [vec-len]])", // (4) the actionable payoff (§17.19 R10, §17.19.2)
    ]);
}

// spec: repl/spec.md §17.19 — R13 companion for a SEEDED symbol: when `vec-len`
// IS bare-in-scope (here via the primitives-glob prelude re-export), its exact
// row is shown-but-MARKED `already in scope — no import needed` and MUST NOT
// offer the `(import [primitives [vec-len]])` form. This is GREEN on HEAD (the
// exact-in-scope R13 path reaches the live symbol table directly, independent of
// the importable index) — it is a REGRESSION GUARD: after E1 adds seeded modules
// to the importable index, the in-scope exact match MUST stay MARKED and MUST NOT
// start offering an import form for a symbol the user can already reference bare.
#[test]
fn search_seeded_primitive_already_in_scope_marked_no_import() {
    // `(export [primitives [*]])` re-exports the primitives as bare names through
    // the user module's implicit prelude glob, so `vec-len` is bare-in-scope.
    let out = Cranelisp::new()
        .prelude("(export [primitives [*]])\n")
        .repl()
        .stdin("/search vec-len\n")
        .output();
    assert!(
        out.stdout.to_lowercase().contains("already in scope"),
        "an EXACT in-scope seeded match (`vec-len`) MUST be surfaced MARKED \
         `already in scope — no import needed`, not dropped (§17.19 R13); \
         stdout:\n{}",
        out.stdout
    );
    out.assert_stdout_does_not_contain("(import [primitives [vec-len]])");
}

// spec: repl/spec.md §17.19.3 — the not-ready note (`indexing N module(s)…`)
// lifecycle under a SEEDED-vs-FILE module-name COLLISION. A user file named
// `primitives.cl` (or `macros.cl`) enumerates to the SAME module name as a
// bootstrap-seeded module. The I-1 fix (`arm_burndown`'s `modules.retain(|m|
// !seeded_modules.contains(m))`) keeps the two feeds DISJOINT: the colliding
// file is dropped from the file worklist BEFORE arming, so the already-
// typechecked-and-mounted seeded module wins and `pending_count` settles to 0.
// WITHOUT that retain filter the colliding file is counted in `enumerated_total`
// (via `arm`) AND the seeded module is `record_preindexed`'d (+1 both
// `enumerated_total` and `indexed`) — a permanent double-count that wedges
// `pending_count` at ≥1 FOREVER, so EVERY `/search` serves a stuck
// `; indexing 1 module(s)… (results may be incomplete)` not-ready note and
// `; search index complete.` never fires.
//
// The wedge is DETERMINISTIC (permanent, not a race), so — unlike the timing-
// coupled E2 lifecycle messages deferred below — it IS e2e-testable: `/search`'s
// handler (`src/repl.rs::handle_search`) calls `wait_for_index_settled` (a
// bounded 5s poll to `pending_count()==0`) BEFORE serving. On HEAD the tiny
// burn-down settles in ms → the wait returns with pending==0 → NO note. A wedged
// index instead spins the full timeout and still serves the note. The note's
// presence AFTER the SUT's own settle-wait is therefore a reliable wedge signal,
// not the arm-vs-serve race. This test relies on the SUT-side settle mechanism,
// so it needs no harness-side settle hook.
//
// defect: class=enumeration-miss locus=src/session_v4/index_worker.rs::arm_burndown found=S108 owner=/dev
#[test]
fn search_seeded_file_name_collision_does_not_wedge_pending_note() {
    // A user file at the PROJECT ROOT named `primitives.cl` — its enumerated
    // module name (`primitives`) COLLIDES with the bootstrap-seeded `primitives`
    // module. Innocuous body: an identity `defn` (no imports needed). No prelude,
    // so `vec-len` is not bare-in-scope and the importable-index path is exercised.
    let out = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::None)
        .file("primitives.cl", "(defn shadow-me [x] x)\n")
        .stdin("/search vec-len\n")
        .output();
    out
        // (1) seeded-wins: the REAL seeded primitive `vec-len` surfaces with its
        //     actionable import payoff — the colliding file must NOT shadow or
        //     replace the seeded `primitives` module in results (§17.19 R10). The
        //     file defines no `vec-len`, so the payoff proves the seeded feed
        //     survived the collision, not the file.
        .assert_stdout_contains_all(&["vec-len", "(import [primitives [vec-len]])"])
        // (2) not-wedged: after the SUT's bounded settle-wait, `/search` output
        //     MUST NOT carry a stuck not-ready note. Its presence after settle =
        //     the collision wedged `pending_count` (the retain filter defeated).
        .assert_stdout_does_not_contain("results may be incomplete")
        .assert_stdout_does_not_contain("indexing");
}

// ===========================================================================
// S108 (Increment 3) — E3: `/search` drops an already-LOADED module's
// importable-but-not-in-scope symbols.
//
// `/search`'s reachable set is (per §17.19 R10) the union of file-resolved lib/
// project-root `.cl` modules, the built-in seeded modules (Inc2), AND the
// live/registered modules already loaded into the session. Branch (a) of the
// indexer (`is_registered(module) → mark_skipped`) records ZERO importable rows
// for a loaded module, so a symbol that is importable-but-not-bare-in-scope
// (defined in a module some OTHER symbol of which was imported) is invisible to
// `/search`. This is the THIRD sighting of the `enumeration-miss` class in the
// `/search` indexer (Inc2 seeded modules = first/second; E3 loaded modules).
//
// Deterministic fixture (SPRINT.md §E3): `foo.cl` defines `count` + `other`; the
// prelude `(export [foo [other]])` LOADS/registers `foo` AND publicly re-exports
// `other`, so the implicit-prelude glob (§8.8.1 — provides the prelude's PUBLIC
// names) puts `other` in the user module's scope; `count` is neither exported nor
// imported by the prelude, so it stays importable-but-not-in-scope. `/search count`
// MUST surface `foo/count` with the `(import [foo [count]])` payoff. Serve
// determinism via the SUT's own settle-wait (`handle_search` →
// `wait_for_index_settled`), the Inc2 pattern — no new harness infra.
//
// NB: the prelude line MUST be `export`, not `import`. A private `(import [foo
// [other]])` binds `other` PRIVATE in the prelude (§8.4.0), so it is NOT a public
// name of the prelude and the implicit-prelude glob does NOT provide it to the
// user (verified S108: bare `other` is `undefined variable` under a private import,
// and `/search other` offers an import form rather than marking it in-scope). The
// R13 in-scope control below requires `other` to be LEGITIMATELY in scope, which
// only a public re-export (`export`) achieves.
// ===========================================================================

/// An E3 session: a project whose prelude `(export [foo [other]])` LOADS `foo`
/// (defining `count` + `other`) into the session AND publicly re-exports `other`,
/// so `other` is in the user module's scope while `count` stays importable-but-
/// not-in-scope, plus an UNLOADED reachable sibling `unloaded.cl` (defining
/// `unloaded-count`) on the same lib-dir. Pipes `cmds` and captures. Both feeds
/// (loaded-module live table + unloaded-module file resolution) must contribute rows.
fn e3_search_session(cmds: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        // Prelude PUBLICLY re-exports ONE symbol of `foo` — loads/registers the
        // module and makes `other` a public prelude name (→ in the user's scope via
        // the implicit-prelude glob, §8.8.1), while `count` stays importable-but-
        // not-in-scope. MUST be `export`, not `import`: a private import binds
        // `other` private in the prelude (§8.4.0) → not provided to the user.
        .prelude("(export [primitives [*]])\n(export [foo [other]])\n")
        .repl()
        // The LOADED module: `count` (not in scope) + `other` (re-exported via prelude).
        // The null import keeps `foo`, which the prelude loads, off a cycle with
        // the prelude through its implicit prelude import (§8.8.1).
        .file(
            "lib/foo.cl",
            "(import [prelude []])\n(export [primitives [*]])\n(defn count [x] x)\n(defn other [x] x)\n",
        )
        // An UNLOADED reachable sibling — indexed via the file feed (branches b/c),
        // NOT the live-table feed. Its `unloaded-count` shares the `count` substring.
        .file(
            "lib/unloaded.cl",
            "(export [primitives [*]])\n(defn unloaded-count [x] x)\n",
        )
        .lib_dir("lib")
        .stdin(cmds)
        .output()
}

// spec: repl/spec.md §17.19 — R10 reachable scope INCLUDES already-LOADED
// (registered) modules: a symbol that is importable-but-not-bare-in-scope in a
// loaded module MUST surface with its `(import …)` payoff. `foo` is loaded by the
// prelude's `(import [foo [other]])`, so `count` (also defined in `foo`, NOT
// imported) is importable-but-not-in-scope → `/search count` MUST surface
// `foo/count` and offer `(import [foo [count]])`.
//
// RED on HEAD (the E3 defect): branch (a) `mark_skipped`s the loaded module
// `foo`, recording ZERO importable rows for it, so the query surfaces only the
// UNLOADED file-feed hit `unloaded-count` and NOT `foo/count`. The import-form
// payoff is the load-bearing, spec-exact assertion (§17.19 R10 / §17.19.2 facet 4).
//
// defect: class=enumeration-miss locus=src/session_v4/index_worker.rs::index_one_module (branch (a) mark_skipped) found=S108 owner=/dev
#[test]
fn search_finds_loaded_module_not_in_scope_symbol_offers_import() {
    let out = e3_search_session("/search count\n");
    out.assert_stdout_contains_all(&[
        "count",                  // (1) symbol-name facet
        "(import [foo [count]])", // (4) the actionable payoff for the LOADED module
    ]);
}

// spec: repl/spec.md §17.19 — R13 control for the LOADED feed: the in-scope exact
// match `other` is shown-but-MARKED `already in scope — no import needed` and MUST
// NOT offer an `(import …)` form. `other` is legitimately in scope because the
// prelude PUBLICLY re-exports it (`(export [foo [other]])`), so it is a public
// prelude name provided to the user via the implicit-prelude glob (§8.8.1); a
// private `(import [foo [other]])` would bind it private in the prelude (§8.4.0)
// and it would NOT be in scope — see the fixture note above. GREEN control — guards
// R13 against the Wave-B fix of branch (a): after loaded-module rows enter the
// index, an already-in-scope symbol must NOT start being offered as importable.
#[test]
fn search_loaded_module_in_scope_exact_match_still_marked_not_imported_neg() {
    let out = e3_search_session("/search other\n");
    assert!(
        out.stdout.to_lowercase().contains("already in scope"),
        "an EXACT in-scope match (`other`, imported by the prelude) MUST be surfaced \
         MARKED `already in scope — no import needed`, not dropped (§17.19 R13); \
         stdout:\n{}",
        out.stdout
    );
    // The marked in-scope row MUST NOT offer an import form (it is usable bare).
    out.assert_stdout_does_not_contain("(import [foo [other]])");
}

// spec: repl/spec.md §17.19 — R10 control: an UNLOADED reachable module still
// indexes via the file feed (branches b/c) ALONGSIDE the new live-table feed for
// loaded modules. `unloaded.cl` is reachable but never imported; its
// `unloaded-count` (a `count` substring hit) MUST still surface. GREEN control —
// guards the file path against the Wave-B rewrite of branch (a) (feed-union
// completeness: loaded ∪ file ∪ seeded, no source dropped).
#[test]
fn search_unloaded_module_still_indexes_alongside_loaded_feed_neg() {
    let out = e3_search_session("/search count\n");
    out.assert_stdout_contains("unloaded-count");
}

// ===========================================================================
// S108 (Increment 2) — indexing-lifecycle messages (E2): DEFERRED to /dev unit
// tests. NOT authored here — the two messages are timing-coupled and cannot be
// pinned deterministically in the subprocess harness.
//
// FIXME(/testing): E2's two lifecycle messages resist a deterministic e2e repro
// and were DELIBERATELY not committed here (a racy e2e test is forbidden — root
// AGENTS.md §Testing / tests/AGENTS.md "no `timing-sensitive` tests"):
//
//   * "indexing N modules…" (the not-ready note, spec §17.19.3) fires only when a
//     `/search` lands while file modules are still burning down. Empirically the
//     burn-down BEATS the first `/search` even with 30 reachable `.cl` modules on
//     the lib-path (measured 2026-07-11: no note across repeated trials) — there
//     is no way to hold pending_count > 0 at search-serve time deterministically,
//     because seeded modules index synchronously and file modules index faster
//     than the first piped line is served. Whether the note fires is exactly the
//     arm-vs-serve race, which is non-deterministic by construction.
//
//   * "search index complete." (spec §17.19.3, timing (b)) fires only AFTER a
//     not-ready note was shown this session — so it inherits the same
//     non-determinism (no note ⇒ no completion latch armed). Neither message
//     appears on HEAD across repeated trials.
//
// Per /arch's mechanism ruling (SPRINT.md §"Design outcome"), the not-ready-note
// + completion-latch logic is pinned by /dev UNIT tests at the `IndicesInner`
// seam — deterministic there: `take_completion_notice()` check-and-set, the
// `note_shown` gate, and `pending_count` accounting (incl. the `record_preindexed`
// arm-time count in BOTH enumerated_total and indexed). If the harness ever gains
// a way to hold the burn-down open (e.g. an injectable per-module index delay or
// a barrier env var), revisit for a deterministic e2e repro.
// ===========================================================================

// ===========================================================================
// Sprint 109/Sprint 121 — MV-1/MV-3 (0570 `mod-` search-exclude twin), EV-3
// (macro declarations excluded from search; ACT-0952 retains future full
// semantic indexing), EV-4 (search-row ≡ bare-lookup envelope), DC-10
// (constructor listed once, canonical form). The [historical QA allocation](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md)
// records S109 J/G/D. Stdlib-free; PrimitivesOnly; reachable modules built inline.
// ===========================================================================

/// A REPL session with a parent module declaring a PRIVATE `(mod- priv)` and a
/// PUBLIC `(mod pub)` submodule via the child-file pattern, on a lib-dir. Drives
/// `cmds` through /search.
fn mod_dash_search_session(cmds: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file(
            "lib/host.cl",
            "(import [primitives [Int]])\n\
             (mod- priv)\n\
             (mod pub)\n\
             (defn host-fn [] :Int 1)\n",
        )
        .file(
            "lib/host/priv.cl",
            "(import [primitives [Int]])\n(defn secret-priv-sym [] :Int 42)\n",
        )
        .file(
            "lib/host/pub.cl",
            "(import [primitives [Int]])\n(defn public-pub-sym [] :Int 7)\n",
        )
        .lib_dir("lib")
        .stdin(cmds)
        .output()
}

// spec: spec/08-modules.md §8.2.3 + repl/spec.md §17.19.2 (NEG) — a `(mod- priv)`
// private submodule's symbol MUST NOT appear as a `/search` row nor carry an
// `(import …)` hint (surfacing it as importable is exactly the reference §8.2.3
// forbids). RED today: the raw module-scan surfaces the private submodule symbol.
// defect: class=enumeration-miss locus=src/session_v4/index_worker.rs (search indexer scans child files without consulting `mod-` privacy) found=S108 owner=/dev
#[test]
fn mod_dash_submodule_symbols_absent_from_search_neg() {
    let out = mod_dash_search_session("/search secret-priv-sym\n");
    assert!(
        !out.stdout.contains("secret-priv-sym"),
        "a `(mod- priv)` private submodule's symbol MUST NOT surface in /search \
         (§8.2.3); got:\n{}",
        out.stdout
    );
    assert!(
        !out.stdout.contains("import [host.priv"),
        "a private submodule MUST NOT be advertised with an (import …) hint; got:\n{}",
        out.stdout
    );
}

// spec: spec/08-modules.md §8.2.5 (control) — a PUBLIC `(mod pub)` sibling's
// symbol DOES appear in /search (proves MV-1 asserts privacy, not a dead index).
#[test]
fn bare_mod_submodule_symbols_present_in_search() {
    let out = mod_dash_search_session("/search public-pub-sym\n");
    out.assert_stdout_contains("public-pub-sym");
}

// spec: repl/spec.md §17.19.2a (NEG) — /search ignores macro declarations rather
// than manufacturing a searchable compiler binding for an uncompiled clause.
// The ordinary definition in the same module is the live-index control.
// defect: class=display-envelope-mirror locus=src/session_v4/index_worker.rs (the indexer fabricated a scalar-typed macro row; macro rows are now excluded) found=S108 owner=/dev
#[test]
fn search_ignores_macro_declaration_but_keeps_ordinary_definition_neg() {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file(
            "lib/macx.cl",
            "(import [primitives [Int add-i64]])\n\
             (defmacro twice [x] `(add-i64 ~x ~x))\n\
             (defn searchable [] :Int 7)\n",
        )
        .lib_dir("lib")
        .stdin("/search twice\n/search searchable\n")
        .output();
    assert!(
        !out.stdout.contains("twice") && !out.stdout.contains("; defmacro"),
        "a macro declaration MUST NOT produce any /search row (§17.19.2a); got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains("searchable") && out.stdout.contains("primitives/Int"),
        "the ordinary public definition in the same module must remain searchable; got:\n{}",
        out.stdout
    );
}

// spec: repl/spec.md §1.1 one-envelope + §17.19.2 — a symbol's /search row
// primary line carries the SAME type signature as its bare lookup (one canonical
// envelope, §1.1). The signature envelope agrees byte-for-byte for `gcd2`.
#[test]
fn search_row_primary_line_byte_identical_to_bare_lookup() {
    let sig = ":(Fn [primitives/Int primitives/Int] primitives/Int)";
    // /search leg.
    let search = search_session("/search gcd2\n");
    assert!(
        search.stdout.contains(sig),
        "the /search row MUST carry the canonical signature envelope; got:\n{}",
        search.stdout
    );
    // bare-lookup leg (after import).
    let bare = search_session("(import [mathx [gcd2]])\ngcd2\n");
    assert!(
        bare.stdout.contains(sig),
        "the bare lookup MUST carry the SAME signature envelope (§1.1 one-envelope); \
         got:\n{}",
        bare.stdout
    );
}

// spec: repl/spec.md §17.19.2b — a constructor is listed in /search ONCE, under
// its canonical `Type.Ctor` form; the bare alias is never a second row. RED
// today: the row shows the bare ctor name, not the canonical `Gadget.Widget`.
// defect: class=display-envelope-mirror locus=src/session_v4/index_worker.rs (ctor search row uses the bare alias, not the canonical Type.Ctor form) found=S108 owner=/dev
#[test]
fn search_lists_constructor_once_canonical_form() {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file(
            "lib/gadget.cl",
            "(import [primitives [Int]])\n(deftype Gadget (Widget [:Int n]))\n",
        )
        .lib_dir("lib")
        .stdin("/search Widget\n")
        .output();
    assert!(
        out.stdout.contains("Gadget.Widget"),
        "a constructor's /search row MUST use the canonical `Type.Ctor` form \
         (§17.19.2b); got:\n{}",
        out.stdout
    );
}

// spec: repl/spec.md §17.19.2b (NEG) — the bare alias is never a second /search
// row for the same constructor. Fail-on-revert guard for the two-entry (canonical
// + bare alias) dotted-ctor change: `Widget` is surfaced by exactly one module
// import hint, not duplicated.
#[test]
fn search_neg_no_bare_duplicate_ctor_row() {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file(
            "lib/gadget.cl",
            "(import [primitives [Int]])\n(deftype Gadget (Widget [:Int n]))\n",
        )
        .lib_dir("lib")
        .stdin("/search Widget\n")
        .output();
    assert_eq!(
        out.stdout.matches("in gadget").count(),
        1,
        "the constructor MUST NOT be listed twice (canonical + bare-alias) in \
         /search (§17.19.2b, E4); got:\n{}",
        out.stdout
    );
}

// spec: spec/08-modules.md §8.2.3 — a private `(mod- test)` submodule's symbols
// MUST NOT be surfaced as importable `/search` rows (repl/spec.md §17.19.2). The
// entry module `user` declares a private `(mod- test)` child (child-file backed at
// `user/test.cl`), loaded+registered at startup. After `/mod sibling` switches the
// current module to the root module `sibling` (`sibling.cl`, loaded first by a
// qualified reference) — OUTSIDE `user`'s subtree — a `/search` for the
// child's symbol MUST NOT advertise `(import [user.test [...]])`: importing
// `user.test` from `sibling` is rejected by §8.2.3 ("importer 'sibling' is not
// within the 'user' subtree"), so the row advertises an import that FAILS.
// Residual of FIXME 0570 (the stdlib `collections.vec.test`/`num.bits.test` leak
// reduced free-standing; the entry-child + `/mod` shape makes the leak
// DETERMINISTIC — the racy background file-index feed surfaces an outside-subtree
// child only intermittently, but the entry's own registered child is served from
// the deterministic loaded feed).
// defect: class=enumeration-miss locus=search importable-set private-submodule filter found=S109 owner=/dev
#[test]
fn search_neg_private_mod_dash_submodule_not_surfaced_to_outside_subtree() {
    let out = Cranelisp::new()
        .repl()
        .file(
            "user.cl",
            "(defn pubfn [:primitives/Int x] :primitives/Int x)\n(mod- test)\n",
        )
        .file(
            "user/test.cl",
            "(import [super [pubfn]])\n\
             (defn test-secretxyz [] :primitives/Int (pubfn 42))\n",
        )
        .file("sibling.cl", "(defn seed [] 0)\n")
        .stdin("(sibling/seed)\n/mod sibling\n/search test-secretxyz\n")
        .output();
    // `sibling` is outside `user`'s subtree, so `user.test` is NOT importable from
    // it (§8.2.3). /search MUST NOT advertise the private submodule's import hint.
    out.assert_stdout_does_not_contain("(import [user.test");
}

fn s124_search_reach_session(query: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file(
            "p.cl",
            "(import [primitives [Int]])\n(defn pf [:Int n] n)\n",
        )
        .file(
            "m.cl",
            "(import [primitives [Int]])\n(import [p [pf]])\n(defn mf [:Int n] (pf n))\n",
        )
        .file(
            "t.cl",
            "(import [primitives [Int]])\n(import [m [mf]])\n(defn tf [:Int n] (mf n))\n",
        )
        .file(
            "x.cl",
            "(import [primitives [Int]])\n(import [missing [absent]])\n(defn xf [:Int n] n)\n",
        )
        .stdin(&format!(
            "/search pf\n/search pf\n/search {query}\n/search {query}\n"
        ))
        .output()
        .assert_ok()
}

fn s124_second_search_has_row(out: &helpers::e2e::CrOutput, row: &str) -> bool {
    // Input is not echoed; prompt boundaries retain multi-line search answers.
    out.stdout
        .rsplit("; user> ")
        .nth(1)
        .expect("final search response")
        .contains(row)
}

// spec: repl/spec/17a-agent-language-awareness.md §17.19 — T-SEARCH-REACH one dependency
// defect: class=enumeration-miss locus=src/session_v4/index_worker.rs::checked_typecheck_module found=S124 owner=/dev (ACT-1092)
#[test]
fn s124_search_reach_unloaded_dependency() {
    let out = s124_search_reach_session("mf");
    assert!(
        out.stdout
            .split("; user> ")
            .nth(2)
            .unwrap()
            .contains("(import [p [pf]])"),
        "feed control: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(
        s124_second_search_has_row(&out, "(import [m [mf]])"),
        "second search must include m: {}{}",
        out.stdout,
        out.stderr
    );
}

// spec: repl/spec/17a-agent-language-awareness.md §17.19 — T-SEARCH-REACH transitive dependency
// defect: class=enumeration-miss locus=src/session_v4/index_worker.rs::checked_typecheck_module found=S124 owner=/dev (ACT-1092)
#[test]
fn s124_search_reach_transitive_unloaded_dependency() {
    let out = s124_search_reach_session("tf");
    assert!(
        out.stdout
            .split("; user> ")
            .nth(2)
            .unwrap()
            .contains("(import [p [pf]])"),
        "feed control: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(
        s124_second_search_has_row(&out, "(import [t [tf]])"),
        "second search must include t: {}{}",
        out.stdout,
        out.stderr
    );
}

// spec: repl/spec/17a-agent-language-awareness.md §17.19 — T-SEARCH-REACH invalid dependency control
#[test]
fn s124_search_reach_neg_missing_dependency_no_row() {
    let out = s124_search_reach_session("xf");
    assert!(
        out.stdout
            .split("; user> ")
            .nth(2)
            .unwrap()
            .contains("(import [p [pf]])"),
        "feed control: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(
        !s124_second_search_has_row(&out, "(import [x [xf]])"),
        "{}{}",
        out.stdout,
        out.stderr
    );
}

fn s124_child_index_session(project_file: bool) -> helpers::e2e::CrOutput {
    let session = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .lib_dir("lib")
        .file("lib/m.cl", "(mod t)\n(import [m.t [v]])\n(defn f [] (v))\n")
        .file("lib/m/t.cl", "(defn v [] 5)\n(defn libonly-zq [] 1)\n");
    let session = if project_file {
        session.file("m/t.cl", "(defn v [] 6)\n(defn projonly-zq [] 2)\n")
    } else {
        session
    };
    session
        .stdin(
            "/search projonly-zq\n/search projonly-zq\n\
             /search libonly-zq\n/search libonly-zq\n\
             (import [m [f]])\n(f)\n(m.t/projonly-zq)\n(m.t/libonly-zq)\n",
        )
        .output()
}

fn s124_child_index_turn(out: &helpers::e2e::CrOutput, turn: usize) -> &str {
    out.stdout
        .split("; user> ")
        .nth(turn)
        .unwrap_or_else(|| panic!("missing turn {turn}: {}{}", out.stdout, out.stderr))
}

// spec: spec/08-modules.md §8.11.2 — T-MOD-CHILD-INDEX clause 1
// defect: class=wrong-scope-lookup locus=src/session_v4/index_worker.rs::enumerate_cl_modules_excluding found=S124 owner=/dev (ACT-1096)
// The historical locus was deleted; read pipeline::module_file_target today.
#[test]
fn s124_child_index_not_offering_project_file() {
    let out = s124_child_index_session(true).assert_ok();
    assert!(
        !s124_child_index_turn(&out, 2).contains("(import [m.t [projonly-zq]])"),
        "project file must have no import row: {}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/08-modules.md §8.11.2 — T-MOD-CHILD-INDEX clause 2
// defect: class=wrong-scope-lookup locus=src/session_v4/index_worker.rs::enumerate_cl_modules_excluding found=S124 owner=/dev (ACT-1096)
// The historical locus was deleted; read pipeline::module_file_target today.
#[test]
fn s124_child_index_offering_library_child() {
    let out = s124_child_index_session(true).assert_ok();
    assert!(
        s124_child_index_turn(&out, 4).contains("(import [m.t [libonly-zq]])"),
        "library child must have its import row: {}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/08-modules.md §8.11.2 — T-MOD-CHILD-INDEX clause 3
// defect: class=wrong-scope-lookup locus=src/process_form/dependency.rs::enrol_declared_submodule found=S124 owner=/dev (ACT-1096) fixed=S127
// The fix deleted the historical locus.
#[test]
fn s124_child_index_import_calls_library_value() {
    let out = s124_child_index_session(true).assert_ok();
    assert!(
        s124_child_index_turn(&out, 6)
            .lines()
            .any(|line| line == ":primitives/Int 5"),
        "f must return the library value: {}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/08-modules.md §8.11.2 — T-MOD-CHILD-INDEX clause 4, library member
// defect: class=wrong-scope-lookup locus=src/process_form/dependency.rs::enrol_declared_submodule found=S124 owner=/dev (ACT-1096) fixed=S127
// The fix deleted the historical locus.
#[test]
fn s124_child_index_qualified_library_member_returns_value() {
    let out = s124_child_index_session(true).assert_ok();
    assert!(
        s124_child_index_turn(&out, 8)
            .lines()
            .any(|line| line == ":primitives/Int 1"),
        "qualified library member must return its value: {}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/08-modules.md §8.11.2 — T-MOD-CHILD-INDEX clause 4, project member
// defect: class=wrong-scope-lookup locus=src/process_form/dependency.rs::enrol_declared_submodule found=S124 owner=/dev (ACT-1096) fixed=S127
// The fix deleted the historical locus.
#[test]
fn s124_child_index_qualified_project_member_not_callable() {
    let out = s124_child_index_session(true).assert_ok();
    let response = s124_child_index_turn(&out, 7);
    assert!(
        response.contains("Error:")
            && response.contains("projonly-zq")
            && !response.contains(":primitives/Int 2"),
        "qualified project member must be refused: {}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/08-modules.md §8.11.2 — T-MOD-CHILD-INDEX clause 5
#[test]
fn s124_child_index_project_file_presence_not_an_error() {
    let out = s124_child_index_session(true).assert_ok();
    for turn in 0..7 {
        assert!(
            !s124_child_index_turn(&out, turn).contains("Error:"),
            "turn before the intended refusal must not error: {}{}",
            out.stdout,
            out.stderr
        );
    }
    out.assert_stderr_empty();
}

// spec: spec/08-modules.md §8.11.2 — T-MOD-CHILD-INDEX control, no project file
#[test]
fn s124_child_index_library_only_control() {
    let out = s124_child_index_session(false)
        .assert_ok()
        .assert_stderr_empty();
    assert!(
        s124_child_index_turn(&out, 4).contains("(import [m.t [libonly-zq]])"),
        "{}",
        out.stdout
    );
    assert!(
        s124_child_index_turn(&out, 6)
            .lines()
            .any(|line| line == ":primitives/Int 5"),
        "{}",
        out.stdout
    );
    let refusal = s124_child_index_turn(&out, 7);
    assert!(
        refusal.contains("Error:") && refusal.contains("projonly-zq"),
        "{}",
        out.stdout
    );
    assert!(
        s124_child_index_turn(&out, 8)
            .lines()
            .any(|line| line == ":primitives/Int 1"),
        "{}",
        out.stdout
    );
    for turn in 0..7 {
        assert!(
            !s124_child_index_turn(&out, turn).contains("Error:"),
            "{}",
            out.stdout
        );
    }
}

// spec: repl/spec/17a-agent-language-awareness.md §17.19
// defect: class=enumeration-miss locus=src/session_v4/index_worker.rs found=S125 owner=/dev
#[test]
fn s125_1092_unloaded_macro_import_keeps_ordinary_definitions() {
    let out = Cranelisp::new()
        .file("p.cl", "(defn pf [:primitives/Int n] n)")
        .file("mac.cl", "(defmacro identity [x] x)")
        .file(
            "m.cl",
            "(import [mac [identity]])
(defn indexed-zq [:primitives/Int n] n)
",
        )
        .staged_output(&[
            helpers::e2e::Stage::LineUntilOutput("/search pf", "(import [p [pf]])"),
            helpers::e2e::Stage::Line("/search indexed-zq"),
            helpers::e2e::Stage::Line("/search indexed-zq"),
        ])
        .assert_ok();
    assert!(
        out.stdout.contains("(import [m [indexed-zq]])"),
        "ordinary definitions must be indexed despite unloaded macro dependency: {}{}",
        out.stdout,
        out.stderr
    );
}

fn s125_empty_import_search(target: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("existing.cl", "(defn value [] 7)")
        .file(
            "m.cl",
            &format!("(import [{target} []])\n(defn null-marker [x] x)\n"),
        )
        .staged_output(&[Stage::Line("/search marker"), Stage::Line("/search marker")])
        .assert_ok()
}

// spec: spec/08-modules.md §8.3.7 — indexing must neither resolve nor load an empty import.
// defect: class=enumeration-miss locus=src/session_v4/index_worker.rs found=S125 owner=/dev (W8 F2)
#[test]
fn s125_empty_import_search_missing_module_keeps_definition() {
    let out = s125_empty_import_search("does-not-exist");
    let listed = out.stdout.contains("(import [m [null-marker]])");
    let names_missing_module =
        out.stdout.contains("does-not-exist") || out.stderr.contains("does-not-exist");
    assert!(
        listed && !names_missing_module,
        "empty import must leave null-marker searchable and name no missing module; \
         listed={listed}, names_missing_module={names_missing_module}\n{}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/08-modules.md §8.3.7 — existing-target control for empty-import indexing.
#[test]
fn s125_empty_import_search_existing_module_control() {
    s125_empty_import_search("existing")
        .assert_stdout_contains("(import [m [null-marker]])")
        .assert_stderr_empty();
}

fn s127_unreferenced_depth_session(depth: usize) -> Cranelisp {
    let quoted = format!("'{}0{}", "(".repeat(depth), ")".repeat(depth));
    Cranelisp::new()
        .env_remove("RUST_MIN_STACK")
        .file("deep.cl", &format!("(defn depth-marker [] {quoted})\n"))
}

fn s127_assert_unreferenced_file_keeps_session(out: helpers::e2e::CrOutput) {
    let evaluated = out.stdout.contains(":primitives/Int 3");
    let exhausted =
        out.stdout.contains("stack exhausted") || out.stderr.contains("stack exhausted");
    assert!(
        evaluated && !exhausted && out.status.code() == Some(0),
        "unreferenced deep.cl must preserve evaluation and exit 0 without stack exhaustion: \
         evaluated={evaluated}, exhausted={exhausted}, status={}\nstdout:\n{}\nstderr:\n{}",
        out.status,
        out.stdout,
        out.stderr
    );
}

// spec: spec/02-grammar.md §2.3 — C-INDEX-DEPTH: unreferenced source nesting cannot end a REPL session.
// defect: class=input-depth-stack-exhaustion locus=src/ found=S127 owner=/dev
#[test]
fn s127_unreferenced_depth_64_not_end_repl() {
    s127_assert_unreferenced_file_keeps_session(
        s127_unreferenced_depth_session(64)
            .stdin("(primitives/add-i64 1 2)\n/quit\n")
            .output(),
    );
}

// spec: spec/02-grammar.md §2.3 — C-INDEX-DEPTH: a larger stack must not merely move the crashing depth.
// defect: class=input-depth-stack-exhaustion locus=src/ found=S127 owner=/dev
#[test]
fn s127_unreferenced_depth_512_not_end_repl() {
    s127_assert_unreferenced_file_keeps_session(
        s127_unreferenced_depth_session(512)
            .stdin("(primitives/add-i64 1 2)\n/quit\n")
            .output(),
    );
}

// spec: spec/02-grammar.md §2.3; repl/spec/17a-agent-language-awareness.md §17.19 — C-INDEX-DEPTH: shallow control remains indexed without import.
#[test]
fn s127_unreferenced_depth_4_indexed_control() {
    let out = s127_unreferenced_depth_session(4).staged_output(&[
        Stage::Line("(primitives/add-i64 1 2)"),
        Stage::LineUntilOutput("/search depth-marker", "(import [deep [depth-marker]])"),
        Stage::Line("/quit"),
    ]);
    let out = out.assert_stdout_contains("(import [deep [depth-marker]])");
    s127_assert_unreferenced_file_keeps_session(out);
}

fn s130_ix1(kind: &str) {
    let mut cr = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .user("(defn z [] 1)\n")
        .file("tr.cl", "(defn gen [x] 1)\n");
    let body = match kind {
        "import" => "(import [tr [gen]])\n(defn bone [] (gen 1))\n",
        "missing" => "(defn bone [] (missing/gen 1))\n",
        "two" => {
            cr = cr.file("mid.cl", "(defn gen [x] (tr/gen x))\n");
            "(defn bone [] (mid/gen 1))\n"
        }
        _ => "(defn bone [] (tr/gen 1))\n",
    };
    if kind == "missing" {
        cr = cr.env("CRANELISP_MODULE_TRACE", "1");
    }
    let out = cr.file("b.cl", body).staged_output(&[
        Stage::LineUntilOutput("/search gen", "(import [tr [gen]])"),
        Stage::Line("/search bone"),
    ]);
    eprintln!("IX1 {kind}: {}{}", out.stdout, out.stderr);
    assert!(
        out.stdout.contains("(import [tr [gen]])"),
        "IX1 gen control: {}{}",
        out.stdout,
        out.stderr
    );
    if kind == "missing" {
        assert!(
            !out.stdout.contains("(import [b [bone]])")
                && out.stderr.contains("could not index b")
                && out.stderr.contains("missing"),
            "IX1 failed pass: {}{}",
            out.stdout,
            out.stderr
        );
    } else {
        assert!(
            out.stdout.contains("(import [b [bone]])"),
            "IX1 missing module: {}{}",
            out.stdout,
            out.stderr
        );
    }
}
// spec: repl/spec/17a-agent-language-awareness.md §17.19 R10 — IX1 indexes a qualified dependency without preloading it.
// defect: class=enumeration-miss locus=src/session_v4/index_worker.rs found=S130 owner=/dev
#[test]
fn s130_ix1_qualified() {
    s130_ix1("qualified");
}
// spec: repl/spec/17a-agent-language-awareness.md §17.19 R10 — IX1 follows two qualified steps.
// defect: class=enumeration-miss locus=src/session_v4/index_worker.rs found=S130 owner=/dev
#[test]
fn s130_ix1_two_steps() {
    s130_ix1("two");
}
// spec: repl/spec/17a-agent-language-awareness.md §17.19 R10 — IX1 explicit-import control.
#[test]
fn s130_ix1_import_control() {
    s130_ix1("import");
}
// spec: repl/spec/17a-agent-language-awareness.md §17.19 R10 — IX1 reports a failed index pass.
#[test]
fn s130_ix1_missing_refused() {
    s130_ix1("missing");
}

// spec: repl/spec/17a-agent-language-awareness.md §17.19 — legal program names beginning __ remain searchable; compiler functions do not (IX2).
// defect: class=enumeration-miss locus=src/session_v4/index_worker.rs found=S130 owner=/dev
#[test]
fn s130_ix2_program_double_underscore_name_is_searchable() {
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file(
            "m.cl",
            "(defn __x [] 7)\n(defn index-ready [] 3)\n(defmacro helper [x] x)\n9\n",
        )
        .file(
            "loaded.cl",
            "(defmacro loaded-helper [x] x)\n(defn ready [] 7)\n",
        )
        .staged_output(&[
            Stage::LineUntilOutput("/search index-ready", "(import [m [index-ready]])"),
            Stage::Line("818181"),
            Stage::Line("/search __x"),
            Stage::Line("919191"),
            Stage::Line("/search helper"),
            Stage::Line("/search expression"),
            Stage::Line("(loaded/ready)"),
            Stage::Line("/search loaded-helper"),
            Stage::Line("/search macro"),
        ]);
    assert!(
        out.stdout.contains(":primitives/Int 7"),
        "loaded macro module control: {}{}",
        out.stdout,
        out.stderr
    );
    let result = helpers::e2e::marked_repl_turn(&out);
    assert!(
        !out.stdout.contains("[__macro_")
            && !out.stdout.contains("[(macro ")
            && !out.stdout.contains("[(expression)]"),
        "compiler functions offered: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(
        out.status.success() && result.contains("(import [m [__x]])"),
        "IX2: {}{}",
        out.stdout,
        out.stderr
    );
}
