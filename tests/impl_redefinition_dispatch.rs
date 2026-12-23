// Impl replacement within its declaring module, and coherence across modules.

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::{CrOutput, Cranelisp, PreludeVariant, Stage};

fn restart_failed_entry(cache: bool) {
    let bad = "(defn good [] 17)\n(defn broken [] (primitives/add-i64 true 1))\n";
    let repaired = "(defn good [] 17)\n(defn broken [] 41)\n";
    let configure = |c: Cranelisp| {
        if cache { c } else { c.cli_flag("--no-cache") }
    };
    let first = configure(
        Cranelisp::new()
            .with_prelude(PreludeVariant::None)
            .user(bad),
    )
    .staged_output(&[Stage::Line("0"), Stage::Line("0"), Stage::Line("/quit")])
    .assert_ok();
    eprintln!(
        "cache={cache}, first: {:?}\n{}{}",
        first.status, first.stdout, first.stderr
    );
    let meta = ".cranelisp-cache/user.meta.json";
    if first.tmp_exists(meta) {
        eprintln!(
            "cache={cache}, entry metadata after first session: {}",
            first.read_tmp(meta)
        );
    } else {
        eprintln!("cache={cache}, entry metadata after first session: absent");
    }
    assert_eq!(first.read_tmp("user.cl"), bad);
    let first_text = format!("{}{}", first.stdout, first.stderr);
    let second = configure(first.run_again())
        .staged_output(&[
            Stage::Line("(good)"),
            Stage::Line("(broken)"),
            Stage::Line("/quit"),
        ])
        .assert_ok();
    eprintln!(
        "cache={cache}, second: {:?}\n{}{}",
        second.status, second.stdout, second.stderr
    );
    assert_eq!(second.read_tmp("user.cl"), bad);
    let second_text = format!("{}{}", second.stdout, second.stderr);
    let third = configure(second.run_again().user(repaired))
        .staged_output(&[Stage::Line("(good)"), Stage::Line("(broken)")]);
    eprintln!(
        "cache={cache}, repaired third: {:?}\n{}{}",
        third.status, third.stdout, third.stderr
    );

    let diagnostic = first_text
        .lines()
        .find(|line| line.contains("type error"))
        .expect("first session must report the entry's type error");
    assert!(
        diagnostic.contains("at "),
        "error must be located: {diagnostic}"
    );
    assert!(
        second_text.lines().any(|line| line == diagnostic),
        "restart must report the same located type error: {second_text}"
    );
    assert_eq!(
        second_text
            .matches("Cannot evaluate: the session is locked")
            .count(),
        2,
        "both entry function calls must be refused: {second_text}"
    );
    assert!(
        !second_text.contains(":primitives/Int 17\n")
            && !second_text.contains(":primitives/Int 41\n")
            && !second_text.contains("user/good")
            && !second_text.contains("user/broken"),
        "no entry definition may resolve after failed startup: {second_text}"
    );
    third
        .assert_ok()
        .assert_stderr_empty()
        .assert_stdout_does_not_contain("Error:")
        .assert_stdout_contains_all(&[":primitives/Int 17\n", ":primitives/Int 41\n"]);
}

// spec: spec/08-modules.md §8.5.4 — a failed entry remains failed across restart, then loads after repair; S127 evidence delta §19.49.
#[test]
fn session_restarted_on_an_entry_that_failed_typechecking_reports_it_again() {
    restart_failed_entry(true);
}

// spec: spec/08-modules.md §8.5.4 — cache-off control for failed-entry restart and repair; S127 evidence delta §19.49.
#[test]
fn session_restarted_on_an_entry_that_failed_typechecking_reports_it_again_cache_off_control() {
    restart_failed_entry(false);
}

fn repl(transcript: &str) -> String {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .stdin(transcript)
        .output();
    format!("{}{}", out.stdout, out.stderr)
}

fn count(haystack: &str, needle: &str) -> usize {
    haystack.matches(needle).count()
}

// The ruled branch (FIXME 0790 sharpening of the S114 polarity-safe pin): after a
// same-type re-`impl`, dispatch MUST use the NEW body — and MUST keep doing so on
// a THIRD re-impl, so hot-reload is not a one-shot. The stale-value count is
// asserted exactly (12 appears once, from the pre-re-impl dispatch only): the
// disjunctive predecessor would have passed a silent-ignore regression, and a
// bare `contains("7")` would pass even if the old body still dispatched.
// spec: spec/05-definitions.md §5.4.5 — Implementation Semantics (redefinition is
// hot-reload; an implementation MUST NOT silently ignore a re-`impl`).
// defect: class=silent-accept locus=src/worker.rs::derive_codegen_batch found=S114 owner=/dev
#[test]
fn reimpl_same_type_hot_reloads_dispatch() {
    let out = repl(
        "(deftype Box (Bx [:Int v]))\n\
         (deftrait Sizeable (size [x] Int))\n\
         (impl Sizeable Box (defn size [x] 12))\n\
         (size (Bx 0))\n\
         (impl Sizeable Box (defn size [x] 7))\n\
         (size (Bx 0))\n\
         (impl Sizeable Box (defn size [x] 99))\n\
         (size (Bx 0))\n",
    );
    assert!(
        out.contains(":primitives/Int 7"),
        "the FIRST re-impl MUST hot-reload dispatch to 7 (§5.4.5); got:\n{out}"
    );
    assert!(
        out.contains(":primitives/Int 99"),
        "a THIRD `impl` MUST also take — hot-reload is not a one-shot; got:\n{out}"
    );
    assert_eq!(
        count(&out, ":primitives/Int 12"),
        1,
        "the original body (12) MUST dispatch exactly ONCE — before the re-impl. \
         A second occurrence means the re-impl was silently ignored and the FIRST \
         implementation is still dispatching (§5.4.5's named defect); got:\n{out}"
    );
}

// 0791 — the explicit→DEFAULT revert. A re-`impl` that OMITS a method the prior
// impl overrode MUST fall back to the trait's DEFAULT body (§5.4.5 "replaces the
// previous implementation" + §7.1.5 default synthesis), not keep dispatching the
// stale override. Before the S115 W6b fix the W6 enrollment iterated
// `impl_.methods` — the methods the NEW impl explicitly provides — so an omitted
// method was never enrolled and `weight` kept answering the stale 55.
//
// Read this cell with the one below it: the REVERSE direction (default → explicit
// override) worked even while this was broken, which is what localised the fault.
// spec: spec/05-definitions.md §5.4.5 — Implementation Semantics (a re-`impl`
// REPLACES the previous implementation; an omitted method reverts to the default).
// defect: class=silent-accept locus=src/worker.rs::derive_codegen_batch — per-method `{trait}.{method}$` enrollment could not reach a method the re-impl omits; widened to the trait-wide `{trait}.` prefix found=S115 owner=/dev
#[test]
fn reimpl_omitting_a_method_reverts_it_to_the_trait_default() {
    let out = repl(
        "(deftype Box (Bx [:Int v]))\n\
         (deftrait Sizeable (size [x] Int) (weight [x] 100))\n\
         (impl Sizeable Box (defn size [x] 12) (defn weight [x] 55))\n\
         (weight (Bx 0))\n\
         (impl Sizeable Box (defn size [x] 7))\n\
         (weight (Bx 0))\n\
         (size (Bx 0))\n",
    );
    assert!(
        out.contains(":primitives/Int 100"),
        "after a re-impl that OMITS `weight`, dispatch MUST revert to the trait \
         DEFAULT (100) — the prior impl's override does not survive a replacement \
         that does not provide it (§5.4.5); got:\n{out}"
    );
    assert_eq!(
        count(&out, ":primitives/Int 55"),
        1,
        "the stale override (55) MUST dispatch exactly ONCE — before the re-impl. \
         A second occurrence is the 0791 defect: the omitted method was never \
         re-enrolled and the stale override survived the replacement; got:\n{out}"
    );
    assert!(
        out.contains(":primitives/Int 7"),
        "the method the re-impl DOES provide must still hot-reload (7) — the \
         default-revert fix must not cost the explicit→explicit case; got:\n{out}"
    );
}

// The full CYCLE — default → override → default — in one session. Neither
// direction is a special case of the other: the first transition adds a mangled
// method `Def` where a synthesized default stood, the second removes one and must
// re-stage the default. Pinning the cycle (rather than each leg in its own
// session) is what catches an enrollment that is correct once and then latches.
// spec: spec/05-definitions.md §5.4.5 — Implementation Semantics (redefinition is
// hot-reload, in both directions, repeatedly).
// defect: class=silent-accept locus=src/worker.rs::derive_codegen_batch found=S115 owner=/dev
#[test]
fn reimpl_default_then_override_then_default_cycles() {
    let out = repl(
        "(deftype Box (Bx [:Int v]))\n\
         (deftrait Sizeable (size [x] Int) (weight [x] 100))\n\
         (impl Sizeable Box (defn size [x] 1))\n\
         (weight (Bx 0))\n\
         (impl Sizeable Box (defn size [x] 2) (defn weight [x] 55))\n\
         (weight (Bx 0))\n\
         (impl Sizeable Box (defn size [x] 3))\n\
         (weight (Bx 0))\n\
         (size (Bx 0))\n",
    );
    assert_eq!(
        count(&out, ":primitives/Int 100"),
        2,
        "the trait default (100) MUST dispatch TWICE — once before the override is \
         introduced and once after it is dropped again. One occurrence means a leg \
         of the cycle latched (either the override never took, or it survived the \
         revert); got:\n{out}"
    );
    assert_eq!(
        count(&out, ":primitives/Int 55"),
        1,
        "the override (55) MUST dispatch exactly once — while it is the live impl; \
         got:\n{out}"
    );
    assert!(
        out.contains(":primitives/Int 3"),
        "`size` must be on its THIRD body by the end of the cycle; got:\n{out}"
    );
}

// NEGATIVE (FIXME 0790 half 2) — a re-`impl` whose body changes the method's TYPE
// is REJECTED at the conformance seam. §5.4.5: the re-`impl` carries the same-type
// constraint, so a non-conforming re-`impl` "is rejected exactly as any other
// non-conforming impl". Three things must hold together, and the third is the one
// a lone error-message assertion would miss: nothing is staged, so the PRIOR impl
// keeps dispatching.
// spec: spec/05-definitions.md §5.4.5 — Implementation Semantics (a re-`impl` whose
// methods do not type-check against the trait signature is rejected).
#[test]
fn reimpl_neg_type_changing_body_rejected_and_prior_impl_keeps_dispatching() {
    let out = repl(
        "(deftype Box (Bx [:Int v]))\n\
         (deftrait Sizeable (size [x] Int))\n\
         (impl Sizeable Box (defn size [x] 12))\n\
         (size (Bx 0))\n\
         (impl Sizeable Box (defn size [x] \"hi\"))\n\
         (size (Bx 0))\n",
    );
    assert!(
        out.contains("type mismatch"),
        "a re-impl whose body changes the method's type MUST be rejected at the \
         conformance seam, not silently confirmed (§5.4.5); got:\n{out}"
    );
    assert!(
        out.contains("primitives/String"),
        "the rejection MUST name the conflicting type so the user can see WHICH \
         conformance failed; got:\n{out}"
    );
    assert_eq!(
        count(&out, ":primitives/Int 12"),
        2,
        "the PRIOR impl MUST keep dispatching (12) after the rejected re-impl — a \
         rejected re-impl stages nothing, so both dispatches answer 12. Fewer than \
         two means the failed re-impl damaged the live implementation; got:\n{out}"
    );
    assert!(
        !out.contains(":primitives/String"),
        "the rejected body MUST NOT dispatch — no `:primitives/String` result may \
         appear; got:\n{out}"
    );
}

fn s127_duplicate_impl(mode: &str) {
    let forms = "(deftrait Val (val [self] primitives/Int))\n(impl Val primitives/Int (defn val [_] 17))\n(impl Val primitives/Int (defn val [_] 42))";
    let cr = Cranelisp::new().with_prelude(PreludeVariant::None);
    let out = if mode == "run" {
        cr.file(
            "main.cl",
            &format!("{forms}\n(defn main [] (primitives/pure (val 0)))\n"),
        )
        .run("main.cl")
        .output()
    } else {
        cr.stdin(&format!("(begin {forms})\n(val 0)\n/quit\n"))
            .output()
    };
    let text = format!("{}{}", out.stdout, out.stderr);
    let diagnostic = text
        .lines()
        .find(|line| line.contains("duplicate implementation of trait"))
        .expect(&format!("duplicate refusal: {text}"));
    assert!(
        diagnostic.contains("Val") && diagnostic.contains("primitives/Int"),
        "pair named: {text}"
    );
    for forbidden in [
        "0..0",
        "ModuleError",
        "staging token",
        "impl$",
        "typecheck error:",
    ] {
        assert!(
            !text.contains(forbidden),
            "internal diagnostic {forbidden}: {text}"
        );
    }
    if mode == "run" {
        assert!(
            diagnostic.contains("main.cl:3:"),
            "second impl line: {text}"
        );
    } else {
        let input = format!("(begin {forms})");
        let second = input.rfind("(impl").unwrap();
        assert!(
            ::regex::Regex::new(r"(\d+)\.\.(\d+)")
                .unwrap()
                .captures_iter(diagnostic)
                .any(|c| {
                    let start: usize = c[1].parse().unwrap();
                    let end: usize = c[2].parse().unwrap();
                    second <= start && start < end && end <= input.len() - 1
                }),
            "span inside second impl: {text}"
        );
    }
    assert!(
        !out.stdout.contains(":primitives/Int 17") && !out.stdout.contains(":primitives/Int 42"),
        "neither duplicate may dispatch: {text}"
    );
    if mode == "run" {
        out.assert_exit(1);
    } else {
        out.assert_ok();
    }
}

// spec: spec/05-definitions.md §5.4.5 — ACT-0985 item 1, whole-cluster duplicate refusal
// defect: class=wrong-diagnostic locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S127 fixed=S127 owner=/dev
#[test]
fn s127_duplicate_impl_pair_neg_run() {
    s127_duplicate_impl("run");
}

// spec: spec/05-definitions.md §5.4.5 — ACT-0985 item 1, whole-cluster duplicate refusal
// defect: class=wrong-diagnostic locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S127 fixed=S127 owner=/dev
#[test]
fn s127_duplicate_impl_pair_neg_repl() {
    s127_duplicate_impl("repl");
}

// spec: spec/05-definitions.md §5.4.5 — ACT-0985 item 1, later-turn replacement control
#[test]
fn s127_duplicate_impl_later_turn_replacement_control() {
    Cranelisp::new().with_prelude(PreludeVariant::None)
        .stdin("(deftrait Val (val [self] primitives/Int))\n(impl Val primitives/Int (defn val [_] 17))\n(val 0)\n(impl Val primitives/Int (defn val [_] 42))\n(val 0)\n/quit\n")
        .output().assert_ok().assert_stdout_contains(":primitives/Int 17")
        .assert_stdout_contains(":primitives/Int 42").assert_stdout_does_not_contain("Error:");
}

// spec: spec/05-definitions.md §5.4.5 — distinct pairs in one cluster dispatch independently.
#[test]
fn s127_two_impls_of_distinct_pairs_in_one_cluster_control() {
    let forms = "(deftrait Val (val [self] primitives/Int))\n(impl Val primitives/Int (defn val [_] 17))\n(impl Val primitives/Bool (defn val [_] 42))";
    Cranelisp::new().with_prelude(PreludeVariant::None)
        .file("main.cl", &format!("{forms}\n(defn main [] (primitives/pure (primitives/add-i64 (val 0) (val true))))\n"))
        .run("main.cl").output().assert_exit(59);
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .stdin(&format!("(begin {forms})\n(val 0)\n(val true)\n/quit\n"))
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 17")
        .assert_stdout_contains(":primitives/Int 42")
        .assert_stdout_does_not_contain("error");
}

const COHERENCE_TYPES: &str = "(deftype A MkA)\n(deftrait Size (size [self] primitives/Int))\n";
const COHERENCE_IMPORT: &str = "(import [t [A MkA Size size]])";
const COHERENCE_IMPL: &str = "(impl Size A (defn size [_] 42))";

fn coherence_home() -> String {
    format!("{COHERENCE_TYPES}(impl Size A (defn size [_] 17))\n")
}

fn coherence_fixture() -> Cranelisp {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("t.cl", &coherence_home())
}

fn coherence_turn(o: &CrOutput, index: usize) -> &str {
    ::regex::Regex::new(r"\d+\+\d+ms; \S+> ")
        .unwrap()
        .split(&o.stdout)
        .nth(index + 1)
        .unwrap_or_else(|| panic!("missing turn {index}: {}{}", o.stdout, o.stderr))
}

fn coherence_clean(t: &str) -> bool {
    let t = t.to_lowercase();
    !t.contains("error") && !t.contains("warning") && !t.contains("locked")
}

fn coherence_value(t: &str, n: i32) -> bool {
    t.lines()
        .any(|line| line.trim() == format!(":primitives/Int {n}"))
}

fn coherence_check(o: &CrOutput, checks: &[(bool, &str)]) {
    let failed: Vec<_> = checks
        .iter()
        .filter_map(|(ok, clause)| (!ok).then_some(*clause))
        .collect();
    assert!(
        failed.is_empty(),
        "clauses failed: {}\nstatus: {:?}\nstdout:\n{}\nstderr:\n{}",
        failed.join("; "),
        o.status,
        o.stdout,
        o.stderr
    );
}

fn coherence_module_named(t: &str, module: &str) -> bool {
    ::regex::Regex::new(&format!(
        r#"(?i)(?:module[ :]+[`'"]?{module}\b|[`'"]{module}[`'"]|\b{module}\.cl\b)"#
    ))
    .unwrap()
    .is_match(t)
}

fn coherence_refusal(t: &str) -> bool {
    let lower = t.to_lowercase();
    lower.contains("error")
        && t.contains("Size")
        && ::regex::Regex::new(r"\bA\b").unwrap().is_match(t)
        && (lower.contains("already") || lower.contains("conflict") || lower.contains("competing"))
        && lower.contains("impl")
}

fn coherence_file_messages(diagnostic: &str) -> String {
    diagnostic
        .lines()
        .filter_map(|line| line.split_once("type error: ").map(|(_, message)| message))
        .collect::<Vec<_>>()
        .join("\n")
}

fn coherence_no_internal_tokens(t: &str) -> bool {
    !t.is_empty()
        && ![
            "ModuleError",
            "impl$",
            "cache",
            "staging",
            "Staged",
            "impl_shell",
        ]
        .iter()
        .any(|token| t.contains(token))
}

fn coherence_repl_attempt() -> CrOutput {
    coherence_fixture().user("").staged_output(&[
        Stage::Line(COHERENCE_IMPORT),
        Stage::Line("(size MkA)"),
        Stage::Line(COHERENCE_IMPL),
        Stage::Line("(size MkA)"),
    ])
}

// spec: spec/07-traits.md §7.3 — another module cannot replace t's impl; refusal preserves dispatch and persistence.
// defect: class=silent-accept locus=src/ found=S127 owner=/dev
#[test]
fn impl_for_a_pair_held_by_another_module_refused_repl() {
    let o = coherence_repl_attempt();
    let refusal = coherence_turn(&o, 2);
    let saved = o.read_tmp("user.cl");
    coherence_check(
        &o,
        &[
            (
                o.status.code() == Some(0) && o.stderr.is_empty(),
                "REPL exits normally without stderr",
            ),
            (
                coherence_clean(coherence_turn(&o, 0))
                    && coherence_value(coherence_turn(&o, 1), 17),
                "import and initial dispatch succeed",
            ),
            (
                coherence_refusal(refusal),
                "turn refused: pair already implemented",
            ),
            (
                coherence_module_named(refusal, "t"),
                "refusal names t as declaring module",
            ),
            (
                coherence_clean(coherence_turn(&o, 3))
                    && coherence_value(coherence_turn(&o, 3), 17),
                "refusal preserves dispatch to 17",
            ),
            (!saved.contains("(impl"), "no user impl is saved"),
            (
                coherence_no_internal_tokens(refusal),
                "refusal contains no internal module, impl, cache or staging token",
            ),
        ],
    );
}

// spec: spec/07-traits.md §7.3 — competing main and t impls are refused in batch modes.
// defect: class=silent-accept locus=src/ found=S127 owner=/dev
#[test]
fn two_modules_with_impls_of_one_pair_meet_refused() {
    // Capture both modes before asserting, so a run-mode failure cannot hide link evidence.
    let outputs: Vec<_> = [false, true]
        .into_iter()
        .map(|link| {
            let c = coherence_fixture().file(
                "main.cl",
                &format!(
            "{COHERENCE_IMPORT}\n{COHERENCE_IMPL}\n(defn main [] (primitives/pure (size MkA)))\n"),
            );
            (
                link,
                if link {
                    c.link_then_run("main.cl")
                } else {
                    c.run("main.cl")
                }
                .output(),
            )
        })
        .collect();
    for (link, o) in &outputs {
        eprintln!(
            "{}: {:?}\n{}{}",
            if *link { "--link" } else { "--run" },
            o.status,
            o.stdout,
            o.stderr
        );
    }
    for (_, o) in &outputs {
        let diagnostic = format!("{}{}", o.stdout, o.stderr);
        coherence_check(
            o,
            &[
                (
                    o.status.code() == Some(1),
                    "exit 1; main does not return its 42",
                ),
                (
                    coherence_refusal(&diagnostic),
                    "refusal names the competing pair",
                ),
                (
                    coherence_module_named(&diagnostic, "t")
                        && coherence_module_named(&diagnostic, "main"),
                    "refusal names both declaring modules",
                ),
                (
                    diagnostic.contains("main.cl:2:1"),
                    "refusal is located at main's impl",
                ),
                (
                    diagnostic
                        .lines()
                        .filter(|line| line.to_lowercase().contains("error:"))
                        .count()
                        == 1,
                    "one refusal diagnostic",
                ),
                (
                    coherence_no_internal_tokens(&coherence_file_messages(&diagnostic)),
                    "no internal diagnostic tokens",
                ),
            ],
        );
    }
}

fn coherence_libraries() -> Cranelisp {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("t.cl", COHERENCE_TYPES)
        .file(
            "a.cl",
            &format!(
                "{COHERENCE_IMPORT}\n(impl Size A (defn size [_] 17))\n(defn a-marker [] 71)\n"
            ),
        )
        .file(
            "b.cl",
            &format!("{COHERENCE_IMPORT}\n{COHERENCE_IMPL}\n(defn b-marker [] 72)\n"),
        )
}

// spec: spec/07-traits.md §7.3 — coherence follows the declaring modules, even when neither is the trait's home.
// defect: class=silent-accept locus=src/ found=S127 owner=/dev
#[test]
fn two_library_modules_with_impls_of_one_pair_meet_refused() {
    let o = coherence_libraries().file("main.cl", &format!(
        "{COHERENCE_IMPORT}\n(import [a [a-marker]])\n(import [b [b-marker]])\n(defn main [] (primitives/pure (size MkA)))\n"
    )).run("main.cl").output();
    let diagnostic = format!("{}{}", o.stdout, o.stderr);
    coherence_check(
        &o,
        &[
            (
                o.status.code() == Some(1),
                "competing library impls refused before main runs",
            ),
            (
                coherence_refusal(&diagnostic),
                "refusal names competing pair",
            ),
            (
                coherence_module_named(&diagnostic, "a")
                    && coherence_module_named(&diagnostic, "b"),
                "refusal names a and b, not just trait home t",
            ),
            (
                coherence_no_internal_tokens(&coherence_file_messages(&diagnostic)),
                "no internal diagnostic tokens",
            ),
        ],
    );
}

// spec: spec/07-traits.md §7.3; repl/spec/18-redefinition.md §18.7 — a module may replace its own impl.
#[test]
fn impl_replaced_in_its_declaring_module_repl() {
    let o = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .staged_output(&[
            Stage::Line("(deftype A MkA)"),
            Stage::Line("(deftrait Size (size [self] primitives/Int))"),
            Stage::Line("(impl Size A (defn size [_] 17))"),
            Stage::Line("(size MkA)"),
            Stage::Line(COHERENCE_IMPL),
            Stage::Line("(size MkA)"),
        ]);
    coherence_check(
        &o,
        &[
            (
                o.status.code() == Some(0) && o.stderr.is_empty() && coherence_clean(&o.stdout),
                "own-module replacement accepted",
            ),
            (
                coherence_value(coherence_turn(&o, 3), 17),
                "original dispatch is 17",
            ),
            (
                coherence_value(coherence_turn(&o, 5), 42),
                "replacement dispatch is 42",
            ),
        ],
    );
}

// spec: spec/07-traits.md §7.3; repl/spec/18-redefinition.md §18.8 — saving the declaring file may replace its impl.
#[test]
fn impl_replaced_in_its_declaring_file_by_a_save() {
    let o = coherence_fixture().staged_output(&[
        Stage::Line(COHERENCE_IMPORT),
        Stage::Line("(size MkA)"),
        Stage::Line("/sh printf '(deftype A MkA)\\n(deftrait Size (size [self] primitives/Int))\\n(impl Size A (defn size [_] 42))\\n' > t.cl"),
        Stage::Line("(size MkA)"),
    ]);
    coherence_check(
        &o,
        &[
            (
                o.status.code() == Some(0) && o.stderr.is_empty() && coherence_clean(&o.stdout),
                "declaring-file save accepted",
            ),
            (
                coherence_value(coherence_turn(&o, 1), 17),
                "original dispatch is 17",
            ),
            (
                coherence_turn(&o, 2).contains("[updated:"),
                "save rebuild reported",
            ),
            (
                coherence_value(coherence_turn(&o, 3), 42),
                "saved replacement dispatches 42",
            ),
        ],
    );
}

fn coherence_legal_program(fixture: fn() -> Cranelisp, imports: &str) {
    for mode in ["repl", "run", "link"] {
        let forms = format!("{COHERENCE_IMPORT}\n{imports}\n");
        let c = fixture();
        let o = if mode == "repl" {
            c.stdin(&format!("{forms}(size MkA)\n")).output()
        } else {
            let c = c.file(
                "main.cl",
                &format!("{forms}(defn main [] (primitives/pure (size MkA)))\n"),
            );
            if mode == "link" {
                c.link_then_run("main.cl")
            } else {
                c.run("main.cl")
            }
            .output()
        };
        coherence_check(
            &o,
            &[
                (
                    coherence_clean(&format!("{}{}", o.stdout, o.stderr)),
                    "legal impl topology has no diagnostic",
                ),
                (
                    if mode == "repl" {
                        o.status.code() == Some(0) && o.stdout.contains(":primitives/Int 17\n")
                    } else {
                        o.status.code() == Some(17)
                    },
                    "dispatch follows the one reachable impl: 17",
                ),
            ],
        );
    }
}

// spec: spec/07-traits.md §7.3; spec/08-modules.md §8.6.7 — unrelated implementations that never meet are legal.
#[test]
fn unrelated_modules_with_impls_of_one_pair_that_never_meet() {
    coherence_legal_program(coherence_libraries, "(import [a [a-marker]])");
}

fn coherence_diamond() -> Cranelisp {
    coherence_fixture()
        .file("a.cl", "(import [t [Size]])\n(defn a-marker [] 71)\n")
        .file("b.cl", "(import [t [Size]])\n(defn b-marker [] 72)\n")
}

// spec: spec/07-traits.md §7.3 — reaching one declaration through multiple routes is not competing impls.
#[test]
fn same_impl_reached_by_two_routes_is_one() {
    coherence_legal_program(
        coherence_diamond,
        "(import [a [a-marker]])\n(import [b [b-marker]])",
    );
}

// spec: spec/07-traits.md §7.3; repl/spec/15-session-persistence.md §15.6 — refusing another module's impl leaves no invalid saved state on restart.
// defect: class=silent-accept locus=src/ found=S127 owner=/dev
#[test]
fn impl_for_a_pair_held_by_another_module_refused_after_restart() {
    let first = coherence_repl_attempt();
    let o = first
        .run_again()
        .staged_output(&[Stage::Line("(size MkA)")]);
    coherence_check(
        &o,
        &[
            (
                o.status.code() == Some(0) && o.stderr.is_empty() && coherence_clean(&o.stdout),
                "restart reports no error",
            ),
            (
                coherence_value(coherence_turn(&o, 0), 17),
                "restart dispatches to t's impl: 17",
            ),
            (
                !o.read_tmp("user.cl").contains("(impl"),
                "restart has no saved refused impl",
            ),
        ],
    );
}

// spec: spec/07-traits.md §7.3; repl/spec/14-file-watching.md §14.5; repl/spec/15-session-persistence.md §15.2.3, §15.6 — a saved competing impl is refused at startup and its file is preserved.
// defect: class=silent-accept locus=src/ found=S127 owner=/dev
#[test]
fn session_starting_with_a_saved_impl_for_another_modules_pair_refused() {
    let saved = format!("{COHERENCE_IMPORT}\n{COHERENCE_IMPL}\n");
    let o = coherence_fixture()
        .user(&saved)
        .stdin("(size MkA)\n(defn attempted [] 99)\n/quit\n")
        .output();
    let text = format!("{}{}", o.stdout, o.stderr);
    let refusal = text
        .lines()
        .find(|line| coherence_refusal(line))
        .unwrap_or("");
    coherence_check(
        &o,
        &[
            (
                coherence_refusal(refusal),
                "startup refuses the competing pair",
            ),
            (
                coherence_module_named(refusal, "t") && coherence_module_named(refusal, "user"),
                "refusal names both declaring modules",
            ),
            (
                text.contains("[errors: user.cl]")
                    && refusal.contains(&format!(
                        "at {}..{}:",
                        COHERENCE_IMPORT.len() + 1,
                        saved.len() - 1
                    )),
                "refusal is located at the saved impl",
            ),
            (
                coherence_no_internal_tokens(refusal),
                "refusal has no internal tokens",
            ),
            (
                o.read_tmp("user.cl") == saved,
                "saved user.cl remains byte-identical",
            ),
            (
                (o.status.success() && text.to_lowercase().contains("locked"))
                    || o.status.code() == Some(1),
                "session is locked or entry is refused",
            ),
            (
                !coherence_value(&o.stdout, 42) && !o.stdout.contains("user/attempted"),
                "neither invalid dispatch nor a definition is evaluated",
            ),
        ],
    );
}

#[path = "helpers/s130.rs"]
mod s130_evidence;

// spec: repl/spec/18-redefinition.md §18.7 — RI1, refusal preserves every materialized method type and saved source.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S130 owner=/dev
#[test]
fn s130_ri1_reimpl_type_changes_are_refused_without_damage() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    for (name, setup, before, change, after, n) in [
        (
            "direct",
            "(deftrait Z (zz [self] 7)) (impl Z primitives/Int) (defn u [] (primitives/add-i64 1 (zz 3)))",
            "(u)",
            "(impl Z primitives/Int (defn zz [x] \"abc\"))",
            "(u)",
            8,
        ),
        (
            "reverse",
            "(deftrait Z (zz [self] \"abc\")) (impl Z primitives/Int) (defn u [] (primitives/str-len (zz 3)))",
            "(u)",
            "(impl Z primitives/Int (defn zz [x] 7))",
            "(u)",
            3,
        ),
        (
            "value",
            "(deftrait Z (zz [self] 7)) (impl Z primitives/Int) (defn u [] (let [f zz] (primitives/add-i64 1 (f 3))))",
            "(u)",
            "(impl Z primitives/Int (defn zz [x] \"abc\"))",
            "(u)",
            8,
        ),
        (
            "generic-caller",
            "(deftrait Z (zz [self] 7)) (impl Z primitives/Int) (defn g [:Z x] (zz x)) (defn u [] (primitives/add-i64 1 (g 3)))",
            "(u)",
            "(impl Z primitives/Int (defn zz [x] \"abc\"))",
            "(u)",
            8,
        ),
        (
            "begin",
            "(deftrait Z (zz [self] 7)) (impl Z primitives/Int) (defn u [] (primitives/add-i64 1 (zz 3)))",
            "(u)",
            "(begin (impl Z primitives/Int (defn zz [x] \"abc\")) (u))",
            "(u)",
            8,
        ),
        (
            "no-caller",
            "(deftrait Z (zz [self] 7)) (impl Z primitives/Int)",
            "0",
            "(impl Z primitives/Int (defn zz [x] \"abc\"))",
            "(zz 3)",
            7,
        ),
    ] {
        let o = e::reentry(setup, before, change, after);
        evidence.leg(
            &format!("RI1 {name} setup"),
            e::clean(e::turn(&o, 0))
                && e::value(e::turn(&o, 1), if name == "no-caller" { 0 } else { n }),
            &o,
        );
        let refusal = e::turn(&o, 3);
        evidence.leg(
            &format!("RI1 {name} refusal naming both types"),
            refusal.to_lowercase().contains("error")
                && refusal.contains("does not conform")
                && refusal.contains("zz")
                && refusal.contains("Int")
                && refusal.contains("String")
                && !refusal.contains("internal"),
            &o,
        );
        evidence.leg(
            &format!("RI1 {name} prior dispatch"),
            o.status.success() && e::clean(e::turn(&o, 4)) && e::value(e::turn(&o, 4), n),
            &o,
        );
        evidence.leg(&format!("RI1 {name} byte-identical"), e::preserved(&o), &o);
        let next = e::restart(o, after);
        evidence.leg(
            &format!("RI1 {name} restart"),
            next.status.success() && e::clean(&e::text(&next)) && e::value(&next.stdout, n),
            &next,
        );
    }
    for (name, bounded, change_bounded) in
        [("bound-added", false, true), ("bound-removed", true, false)]
    {
        let plain = "(impl G (Box a) (defn gg [b] 7))";
        let bound = "(impl G (Box :V a) (defn gg [b] 7))";
        let setup = format!(
            "(deftype (Box a) (Bx [:a v])) (deftrait V (vv [self] primitives/Int)) (impl V primitives/Int (defn vv [x] 1)) (deftrait G (gg [self] primitives/Int)) {}",
            if bounded { bound } else { plain }
        );
        let o = e::reentry(
            &setup,
            "(gg (Bx 3))",
            if change_bounded { bound } else { plain },
            "(gg (Bx 3))",
        );
        evidence.leg(
            &format!("RI1 {name} setup"),
            e::clean(e::turn(&o, 0)) && e::value(e::turn(&o, 1), 7),
            &o,
        );
        evidence.leg(
            &format!("RI1 {name} refused"),
            e::turn(&o, 3).to_lowercase().contains("error") && !e::turn(&o, 3).contains("internal"),
            &o,
        );
        evidence.leg(
            &format!("RI1 {name} prior dispatch and file"),
            e::value(e::turn(&o, 4), 7) && e::preserved(&o),
            &o,
        );
        let next = e::restart(o, "(gg (Bx 3))");
        evidence.leg(
            &format!("RI1 {name} restart"),
            next.status.success() && e::clean(&e::text(&next)) && e::value(&next.stdout, 7),
            &next,
        );
    }
    for (name, setup, change, expr, n) in [
        (
            "same-type",
            "(deftrait Z (zz [self] 7)) (impl Z primitives/Int) (defn u [] (primitives/add-i64 1 (zz 3)))",
            "(impl Z primitives/Int (defn zz [x] 40))",
            "(u)",
            41,
        ),
        (
            "new-name",
            "(deftrait Z (zz [self] 7)) (impl Z primitives/Int) (defn u [] (primitives/add-i64 1 (zz 3)))",
            "(begin (deftrait Z2 (zs [self] \"abc\")) (impl Z2 primitives/Int) (defn u [] (primitives/str-len (zs 3))))",
            "(primitives/add-i64 (u) (zz 3))",
            10,
        ),
    ] {
        let o = e::reentry(setup, "0", change, expr);
        evidence.leg(
            &format!("RI1 twin {name} live"),
            e::clean(&e::text(&o)) && e::value(e::turn(&o, 4), n),
            &o,
        );
        let next = e::restart(o, expr);
        evidence.leg(
            &format!("RI1 twin {name} restart"),
            e::clean(&e::text(&next)) && e::value(&next.stdout, n),
            &next,
        );
    }
    let o = e::bare().user("(deftrait Z (zz [self] \"abc\"))\n(impl Z primitives/Int)\n(defn u [] (primitives/str-len (zz 3)))\n").stdin("(u)\n/quit\n").output();
    evidence.leg(
        "RI1 twin file edited consistently then restarted",
        e::clean(&e::text(&o)) && e::value(&o.stdout, 3),
        &o,
    );
    evidence.finish();
}

// spec: repl/spec/18-redefinition.md §18.7 — RI2, changed impl-fixed binding is refused and the old pair survives.
#[test]
fn s130_ri2_changed_impl_fixed_binding_is_refused() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    let o = e::reentry(
        "(deftrait (Lk [e]) (el [self] e)) (impl Lk primitives/Int (defn el [x] 7))",
        "(el 3)",
        "(impl Lk primitives/Int (defn el [x] \"abc\"))",
        "(el 3)",
    );
    evidence.leg("RI2 setup", e::value(e::turn(&o, 1), 7), &o);
    evidence.leg(
        "RI2 refusal",
        e::turn(&o, 3).contains("impl of trait `user/Lk` for `primitives/Int` fixes the trait's variable to primitives/String, which disagrees with the implementation it replaces, which fixes it to primitives/Int for `primitives/Int` (spec §7.3.6)")
            && e::turn(&o, 3).contains("error")
            && !e::turn(&o, 3).contains("disagrees with the implementation of the pair it replaces"),
        &o,
    );
    evidence.leg(
        "RI2 retained pair and bytes",
        e::value(e::turn(&o, 4), 7) && e::preserved(&o),
        &o,
    );
    let next = e::restart(o, "(el 3)");
    evidence.leg(
        "RI2 restart",
        e::clean(&e::text(&next)) && e::value(&next.stdout, 7),
        &next,
    );
    evidence.finish();
}

// spec: repl/spec/18-redefinition.md §18.7 — RG1, replacing a method template replaces already-used instances.
// defect: class=partial-record-update locus=src/redefine.rs found=S130 owner=/dev
#[test]
fn s130_rg1_reimpl_replaces_existing_method_instances() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    let world = "(deftype (Box a) (Bx [:a v])) (deftrait G (gg [self] primitives/Int))";
    for name in [
        "direct",
        "inherited",
        "value",
        "bounded-caller",
        "unused",
        "imported",
        "plain-target-generic-method",
        "two-level",
    ] {
        let (setup, before, change, after, expected) = match name {
            "inherited" => ("(deftype (Box a) (Bx [:a v])) (deftrait G (gg [self] 1)) (impl G (Box a))".into(), "(gg (Bx 3))", "(begin (deftrait G (gg [self] 2)) (impl G (Box a)))", "(gg (Bx 3))",2),
            "plain-target-generic-method" => ("(deftrait P (pp [self :a y] primitives/Int)) (impl P primitives/Int (defn pp [x y] 1))".into(), "(pp 3 4)", "(impl P primitives/Int (defn pp [x y] 2))", "(pp 3 4)",2),
            "two-level" => ("(deftrait P (pp [self :a y] primitives/Int)) (impl P primitives/Int (defn pp [x y] (if (primitives/eq-i64 x 0) 3 (primitives/add-i64 40 (pp 0 y)))))".into(), "(pp 1 4)", "(impl P primitives/Int (defn pp [x y] (if (primitives/eq-i64 x 0) 3 (primitives/add-i64 60 (pp 0 y)))))", "(pp 1 4)",63),
            "unused" => (format!("{world} (impl G (Box a) (defn gg [b] 1))"), "0", "(impl G (Box a) (defn gg [b] 2))", "(gg (Bx 3))",2),
            _ => (format!("{world} (impl G (Box a) (defn gg [b] 1)) (defn bc [:G x] (gg x)) (defn old [] (let [f gg] (primitives/add-i64 0 (f (Bx 3)))))"), if name=="unused" {"0"} else if name=="value" {"(old)"} else if name=="bounded-caller" {"(bc (Bx 3))"} else {"(gg (Bx 3))"}, "(impl G (Box a) (defn gg [b] 2))", if name=="value" {"(old)"} else if name=="bounded-caller" {"(bc (Bx 3))"} else {"(gg (Bx 3))"},2),
        };
        // The imported trait has the same implementation in user; only its owner changes.
        let o = if name == "imported" {
            e::bare().file("m.cl", &(world.to_owned()+"\n")).stdin("(import [m [Box Bx G gg]])\n(impl G (Box a) (defn gg [b] 1))\n(gg (Bx 3))\n(impl G (Box a) (defn gg [b] 2))\n(gg (Bx 3))\n(gg (Bx \"s\"))\n/quit\n").output()
        } else {
            let observers = if ["plain-target-generic-method", "two-level"].contains(&name) {
                format!(
                    "{after}\n{}",
                    if name == "two-level" {
                        "(pp 1 \"s\")"
                    } else {
                        "(pp 3 \"s\")"
                    }
                )
            } else {
                format!(
                    "{after}\n(gg (Bx \"s\"))\n(defn n [] (gg (Bx 3)))\n(n)\n(let [f gg] (primitives/add-i64 0 (f (Bx 3))))"
                )
            };
            e::reentry(&setup, before, change, &observers)
        };
        let answer_turn = 4;
        evidence.leg(
            &format!("RG1 {name} setup"),
            e::clean(e::turn(&o, 0))
                && e::value(
                    e::turn(&o, if name == "imported" { 2 } else { 1 }),
                    if name == "unused" {
                        0
                    } else if name == "two-level" {
                        43
                    } else {
                        1
                    },
                ),
            &o,
        );
        evidence.leg(
            &format!("RG1 {name} used type"),
            e::clean(e::turn(&o, answer_turn)) && e::value(e::turn(&o, answer_turn), expected),
            &o,
        );
        evidence.leg(
            &format!("RG1 {name} new type live"),
            e::clean(e::turn(&o, 5)) && e::value(e::turn(&o, 5), expected),
            &o,
        );
        if !["imported", "plain-target-generic-method", "two-level"].contains(&name) {
            evidence.leg(
                &format!("RG1 {name} new definition live"),
                e::value(e::turn(&o, 7), 2),
                &o,
            );
            evidence.leg(
                &format!("RG1 {name} fresh value live"),
                e::value(e::turn(&o, 8), 2),
                &o,
            );
        }
        let expr = if name == "plain-target-generic-method" {
            "(pp 3 4)"
        } else if name == "two-level" {
            "(pp 1 4)"
        } else {
            "(gg (Bx 3))"
        };
        if !["plain-target-generic-method", "two-level"].contains(&name) {
            let live = o
                .run_again()
                .stdin("(gg (Bx 3))\n(gg (Bx \"s\"))\n/quit\n")
                .output();
            evidence.leg(
                &format!("RG1 {name} restart both types"),
                e::clean(&e::text(&live))
                    && live.stdout.matches(":primitives/Int 2\n").count() == 2,
                &live,
            );
        } else {
            let next = e::restart(o, expr);
            evidence.leg(
                &format!("RG1 {name} restart"),
                e::clean(&e::text(&next)) && e::value(&next.stdout, expected),
                &next,
            );
        }
    }
    for (name, setup, before, change, after) in [
        (
            "plain-target",
            "(deftype Bi B) (deftrait G (gg [self] primitives/Int)) (impl G Bi (defn gg [x] 1))",
            "(gg B)",
            "(impl G Bi (defn gg [x] 2))",
            "(gg B)",
        ),
        (
            "ordinary-generic",
            "(defn f [x] (let [y x] 1)) (defn u [] (f 3))",
            "(u)",
            "(defn f [x] (let [y x] 2))",
            "(u)",
        ),
    ] {
        let o = e::reentry(setup, before, change, after);
        evidence.leg(
            &format!("RG1 control {name} setup"),
            e::value(e::turn(&o, 1), 1),
            &o,
        );
        evidence.leg(
            &format!("RG1 control {name} live"),
            e::clean(e::turn(&o, 3)) && e::value(e::turn(&o, 4), 2),
            &o,
        );
        let next = e::restart(o, after);
        evidence.leg(
            &format!("RG1 control {name} restart"),
            e::clean(&e::text(&next)) && e::value(&next.stdout, 2),
            &next,
        );
    }
    evidence.finish();
}

// spec: spec/07-traits.md §7.3 — coherence diagnostic checks exclude location text and retain forbidden message tokens.
#[test]
fn coherence_message_check_distinguishes_location_from_message() {
    let diagnostic = |message: &str| {
        format!(
            "x.cl:1:1: error: module error in /tmp/cache/staging/x.cl: at 0..1: module 'x' failed: type error: {message}"
        )
    };
    assert!(coherence_no_internal_tokens(&coherence_file_messages(
        &diagnostic("conflicting implementations")
    )));
    for token in [
        "cache",
        "ModuleError",
        "impl$",
        "staging",
        "Staged",
        "impl_shell",
    ] {
        assert!(
            !coherence_no_internal_tokens(&coherence_file_messages(&diagnostic(token))),
            "message token {token} must be rejected"
        );
    }
    assert!(!coherence_no_internal_tokens(&coherence_file_messages(
        "no diagnostic"
    )));
}
