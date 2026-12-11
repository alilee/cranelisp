// qualified_self_reference_mc_x3.rs — MC-X3 (S113, FIXME 0655).
//
// A module-qualified name naming the current module (`user/qloop` inside module
// `user`) always means that module's declaration (spec §8.6.1; user ruling
// 2026-12-03, "own-module qualified names are canonical"). It is not another
// spelling of the bare name: a `let`, `fn` or `match` binder never captures it,
// and it selects the current module's declaration where the bare spelling is
// ambiguous with an import (§8.6.5 rule 1). An unshadowed self-reference inside
// a definition's own body behaves as the bare self-call does, so the cells below
// that compare a qualified self-reference with its bare twin hold. The
// `s126_own_home_*` cells pin the canonical reading. Free-standing (no stdlib).

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::{Cranelisp, PreludeVariant};

fn has_codegen_leak(c: &str) -> bool {
    c.contains("undefined function") || c.contains("codegen error")
}

// Mode 1 — batch `--run`. The qualified self-reference is caught at the module
// graph (`circular dependency detected`) BEFORE codegen — a clean reject, no
// codegen leak. Ruling-agnostic invariant holds.
// spec: spec/08-modules.md §8.6.6 — qualified references; a self-module qualified
// reference must not leak a codegen error.
#[test]
fn qualified_own_module_self_ref_batch_no_codegen_leak() {
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .run("user.cl")
        .user(
            "(defn qloop [x] 0)\n\
             (defn qloop [x] (if true 0 (user/qloop 5)))\n\
             (defn main [] (primitives/pure (qloop 1)))\n",
        )
        .output();
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !has_codegen_leak(&c),
        "[batch] a qualified own-module self-reference MUST NOT leak a codegen \
         error — it is caught at the module graph; got:\n{c}"
    );
}

// Mode 2 — REPL, fresh self-referencing defn. Caught at typecheck (`module 'user'
// has no member 'qloop'`) — a clean reject, no codegen leak.
// spec: spec/08-modules.md §8.6.6 — qualified references (REPL fresh).
#[test]
fn qualified_own_module_self_ref_repl_fresh_no_codegen_leak() {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .stdin("(defn qloop [x] (if true 0 (user/qloop 5)))\n")
        .output();
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !has_codegen_leak(&c),
        "[repl-fresh] a qualified own-module self-reference MUST NOT leak a codegen \
         error — it is caught at typecheck; got:\n{c}"
    );
}

// Mode 3 — REPL, REDEFINE. The second defn typechecks (the pipeline reaches
// codegen) then fails hard: `codegen error … undefined function: user/qloop`. This
// is the RED — a well-typed program reaching a hard codegen error (the carrier was
// never recorded for `user/qloop` although typecheck resolved it). Flip: /dev
// (typecheck) records the carrier OR rejects check-side, uniformly across modes.
// spec: spec/08-modules.md §8.6.6 — qualified references (REPL redefine).
// defect: class=check-gate-leak locus=crates/cranelisp-typecheck/src/checker.rs::record_reference_target (qualified leg silently drops the recording failure the typing path tolerated; well-typed form → codegen `undefined function: user/qloop`) found=S113 owner=/dev
#[test]
fn qualified_own_module_self_ref_repl_redefine_no_codegen_leak() {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .stdin(
            "(defn qloop [x] 0)\n\
             (defn qloop [x] (if true 0 (user/qloop 5)))\n",
        )
        .output();
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !has_codegen_leak(&c),
        "[repl-redefine] a qualified own-module self-reference in a REDEFINITION \
         MUST NOT reach a hard codegen error on a well-typed program — typecheck \
         must record the carrier OR reject check-side (P25 check-gate); got:\n{c}"
    );
}

// ---- MC-X3a — qualified own-module reference ≡ bare twin (ACCEPT, born-green) ----

// The fresh self-recursive cell: `user/qloop` inside `qloop`'s own definition is
// legal recursion (≡ bare `qloop`). Both spellings run identically. `(qloop 3)` = 42.
// spec: spec/08-modules.md §8.6.6 — a current-module-qualified reference is the bare
// name (TB-25 resolved-identity).
#[test]
fn qualified_self_recursive_equals_bare_twin() {
    let prog = |call: &str| {
        format!(
            "(defn qloop [x] (if (eq-i64 x 0) 42 ({call} (add-i64 x -1))))\n\
             (defn main [] (primitives/pure (qloop 3)))\n"
        )
    };
    let run = |src: &str| {
        Cranelisp::new()
            .with_prelude(PreludeVariant::PrimitivesOnly)
            .run("user.cl")
            .user(src)
            .output()
            .status
            .code()
    };
    let qualified = run(&prog("user/qloop"));
    let bare = run(&prog("qloop"));
    assert_eq!(
        qualified, bare,
        "the qualified self-recursive call `user/qloop` MUST behave identically to \
         the bare `qloop` (§8.6.6 resolved-identity); qualified={qualified:?} bare={bare:?}"
    );
    assert_eq!(
        qualified,
        Some(42),
        "both MUST run to 42; got {qualified:?}"
    );
}

// The REPL face of the qualified≡bare twin.
// spec: spec/08-modules.md §8.6.6 — qualified own-module ref (REPL).
#[test]
fn qualified_self_ref_repl_equals_bare() {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .stdin("(defn q [x] (if (eq-i64 x 0) 42 (user/q (add-i64 x -1))))\n(q 3)\n")
        .output();
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.contains(":primitives/Int 42") && !has_codegen_leak(&c),
        "[repl] `(q 3)` with a qualified self-recursive `user/q` MUST run to 42; got:\n{c}"
    );
}

// ---- MC-X3b — absent own-module member: uniform "no member" diagnostic (neg) ----

// A qualified reference to a genuinely-ABSENT own-module member is a UNIFORM
// resolution error in batch AND REPL-fresh — never a circular-dependency reject,
// never a codegen leak (mode-uniformity, AG-2 extract-and-compare). Post-fix the
// qualifier normalizes to the bare name, so the diagnostic uniformly names the
// absent member (`nosuch`) as an undefined variable — the same across modes.
// spec: spec/08-modules.md §8.6.6 — an absent own-module member is a uniform
// resolution error across modes.
#[test]
fn qualified_absent_own_member_uniform_diagnostic_neg() {
    // batch
    let batch = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .run("user.cl")
        .user("(defn f [] (user/nosuch 5))\n(defn main [] (primitives/pure 0))\n")
        .output();
    let bc = format!("{}{}", batch.stdout, batch.stderr);
    // REPL-fresh
    let repl = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .stdin("(defn f [] (user/nosuch 5))\n")
        .output();
    let rc = format!("{}{}", repl.stdout, repl.stderr);
    for (mode, c) in [("batch", &bc), ("repl-fresh", &rc)] {
        assert!(
            c.contains("nosuch") && !c.contains("circular") && !has_codegen_leak(c),
            "[{mode}] an absent own-module member `user/nosuch` MUST be a uniform \
             resolution error naming `nosuch` — never a circular-dependency reject, \
             never a codegen leak; got:\n{c}"
        );
    }
    // Mode-uniformity: both diagnostics name the member the same way.
    assert!(
        bc.contains("undefined variable: nosuch") == rc.contains("undefined variable: nosuch"),
        "batch and REPL-fresh MUST agree on the absent-member diagnostic \
         (AG-2 mode-uniformity).\nbatch:\n{bc}\nrepl-fresh:\n{rc}"
    );
}

// ---- MC-X5 — multi-sig SELF-QUALIFIED self-call at the infer_apply raw-name gate --

// The overload gates at `infer.rs:658/:678` read RAW AST names, so a multi-sig
// SELF-QUALIFIED self-call (`user/msig` inside `msig`) is not normalized at the gate
// — the written-name-identity class (register §3 row 7's sibling) at the overload-
// gate seam. Per the MC-X3 normalization contract, the qualified-spelled self-call
// MUST behave identically to the bare twin (accept + same dispatch). `(msig 3)` = 6.
// RED: today the qualified spelling is rejected at the gate. Bare twin GREEN.
// spec: spec/05-definitions.md §5.1.2 + spec/08-modules.md §8.6.6 — a qualified
// self-call to a multi-sig base is the bare name (dispatches identically).
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/infer.rs:658/:678 (overload gate reads raw AST name; self-qualified multi-sig self-call not normalized — written-name-identity class) found=S113 owner=/dev
#[test]
fn multi_sig_self_qualified_self_call_equals_bare() {
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .run("user.cl")
        .user(
            "(defn msig\n\
             \x20 ([n]     (user/msig n 0))\n\
             \x20 ([n acc] (if (eq-i64 n 0) acc (msig (add-i64 n -1) (add-i64 acc n)))))\n\
             (defn main [] (primitives/pure (msig 3)))\n",
        )
        .output();
    out.assert_exit(6);
}

// MC-X5 bare twin (GREEN) — the same multi-sig with a BARE self-call in the 1-arg
// entry clause dispatches to 6.
// spec: spec/05-definitions.md §5.1.2 — a bare multi-sig self-call.
#[test]
fn multi_sig_bare_self_call_control_green() {
    Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .run("user.cl")
        .user(
            "(defn msig\n\
             \x20 ([n]     (msig n 0))\n\
             \x20 ([n acc] (if (eq-i64 n 0) acc (msig (add-i64 n -1) (add-i64 acc n)))))\n\
             (defn main [] (primitives/pure (msig 3)))\n",
        )
        .output()
        .assert_exit(6);
}

// C-QUAL-OWN-HOME — tests/plan/s126-evidence-delta.md §29, condition 47.
fn s126_own_home_fixture() -> Cranelisp {
    Cranelisp::new()
        .cli_flag("--no-cache")
        .file("m.cl", "(defn f [:primitives/Bool n] (if n 3 4))\n")
}

const S126_OWN_HOME_SETUP: &str =
    "(import [m [f]])\n(defn f [:primitives/Int n] (primitives/mul-i64 n 9))\n";

// spec: spec/08-modules.md §8.6.1, §8.6.5 rule 1 — condition 47 clause 1.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-types/src/resolve.rs::resolve_qualified_candidates found=S126 owner=/dev fixed=S126/49dc7bbb
#[test]
fn s126_own_home_qualified_repl_selects_local() {
    s126_own_home_fixture()
        .stdin(&format!("{S126_OWN_HOME_SETUP}(user/f 2)\n"))
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 18")
        .assert_stdout_does_not_contain("Error:");
}

// spec: spec/08-modules.md §8.6.1, §8.6.5 rule 1 — condition 47 clause 2, staged same-cluster definition.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-types/src/resolve.rs::resolve_qualified_candidates found=S126 owner=/dev fixed=S126/49dc7bbb
#[test]
fn s126_own_home_qualified_run_selects_staged_local() {
    s126_own_home_fixture()
        .file(
            "prog.cl",
            &format!("{S126_OWN_HOME_SETUP}(defn main [] (primitives/pure (prog/f 2)))\n"),
        )
        .run("prog.cl")
        .output()
        .assert_exit(18)
        .assert_stdout_does_not_contain("Error:")
        .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.4, §8.6.5 — condition 47 clause 7; qualification must not introduce bare-name shadowing.
#[test]
fn s126_own_home_neg_bare_call_stays_ambiguous() {
    let out = s126_own_home_fixture()
        .stdin(&format!("{S126_OWN_HOME_SETUP}(let [g f] 0)\n"))
        .output()
        .assert_ok();
    let diagnostic = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diagnostic.contains("ambiguous bare name 'f'")
            && diagnostic.contains("m/f")
            && diagnostic.contains("user/f"),
        "{diagnostic}"
    );
    out.assert_stdout_does_not_contain(":primitives/Int 18")
        .assert_stdout_does_not_contain(":primitives/Int 3");
}

// spec: spec/08-modules.md §8.6.5 rule 1 — condition 47 control: other module's own definition excludes its private imports.
#[test]
fn s126_own_home_other_module_control() {
    Cranelisp::new()
        .cli_flag("--no-cache")
        .file("k.cl", "(defn f [:primitives/Bool n] (if n 3 4))\n")
        .file(
            "j.cl",
            "(import [k [f]])\n(defn f [:primitives/Int n] (primitives/mul-i64 n 9))\n",
        )
        .stdin("(j/f 2)\n")
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 18")
        .assert_stdout_does_not_contain("Error:");
}

// spec: spec/08-modules.md §8.6.5 rule 1 — condition 47 control: imported definition has its own distinguishable value.
#[test]
fn s126_own_home_imported_definition_control() {
    s126_own_home_fixture()
        .stdin(&format!("{S126_OWN_HOME_SETUP}(m/f true)\n"))
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 3")
        .assert_stdout_does_not_contain(":primitives/Int 18")
        .assert_stdout_does_not_contain("Error:");
}

fn s126_own_home_dotted_fixture() -> Cranelisp {
    Cranelisp::new()
        .cli_flag("--no-cache")
        .file("m.cl", "(deftype T (MkT [:primitives/Int x]))\n")
}

const S126_OWN_HOME_DOTTED_LOCAL: &str = "(deftype T (MkT [:primitives/Int x]))\n";

// spec: spec/08-modules.md §8.6.5 rule 1 — a self-qualified dotted constructor selects the local parent despite an imported T (S126 §31.2 A).
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/checker.rs::normalize_self_qualified found=S126 owner=/dev fixed=S126/571c6cd9
#[test]
fn s126_own_home_dotted_run_selects_local_parent() {
    s126_own_home_dotted_fixture()
        .file(
            "prog.cl",
            &format!(
                "(import [m [T]])\n{S126_OWN_HOME_DOTTED_LOCAL}\
             (defn main [] (primitives/pure (match (prog/T.MkT 4) [(MkT v) v])))\n"
            ),
        )
        .run("prog.cl")
        .output()
        .assert_exit(4)
        .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.5 rule 1 — a self-qualified dotted constructor selects the local parent despite an imported T (S126 §31.2 A).
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/checker.rs::normalize_self_qualified found=S126 owner=/dev fixed=S126/571c6cd9
#[test]
fn s126_own_home_dotted_repl_selects_local_parent() {
    s126_own_home_dotted_fixture()
        .stdin(&format!(
            "(import [m [T]])\n{S126_OWN_HOME_DOTTED_LOCAL}\
             (match (user/T.MkT 2) [(MkT v) v])\n"
        ))
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 2")
        .assert_stdout_does_not_contain("Error:")
        .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.5 rule 1 — no-import control for the self-qualified dotted constructor under --run.
#[test]
fn s126_own_home_dotted_run_no_import_control() {
    s126_own_home_dotted_fixture()
        .file(
            "prog.cl",
            &format!(
                "{S126_OWN_HOME_DOTTED_LOCAL}\
             (defn main [] (primitives/pure (match (prog/T.MkT 4) [(MkT v) v])))\n"
            ),
        )
        .run("prog.cl")
        .output()
        .assert_exit(4)
        .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.5 rule 1 — no-import control for the self-qualified dotted constructor at the REPL.
#[test]
fn s126_own_home_dotted_repl_no_import_control() {
    s126_own_home_dotted_fixture()
        .stdin(&format!(
            "{S126_OWN_HOME_DOTTED_LOCAL}(match (user/T.MkT 2) [(MkT v) v])\n"
        ))
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 2")
        .assert_stdout_does_not_contain("Error:")
        .assert_stderr_empty();
}

// §31.2 B: the module function returns 45; a captured identity binder returns 5.
const S126_OWN_HOME_FUNCTION: &str =
    "(defn f [:primitives/Int n] :primitives/Int (primitives/mul-i64 n 9))\n";

fn s126_own_home_binder_run(definition: &str, call: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .cli_flag("--no-cache")
        .with_prelude(PreludeVariant::None)
        .file(
            "prog.cl",
            &format!(
                "{S126_OWN_HOME_FUNCTION}{definition}\n(defn main [] (primitives/pure {call}))\n"
            ),
        )
        .run("prog.cl")
        .output()
}

fn s126_own_home_parameter_definition(home: &str, binder: &str) -> String {
    format!(
        "(defn g [:(Fn [primitives/Int] primitives/Int) {binder}] :primitives/Int ({home}/f 5))"
    )
}

fn s126_own_home_parameter_repl(binder: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .cli_flag("--no-cache")
        .with_prelude(PreludeVariant::None)
        .stdin(&format!(
            "{S126_OWN_HOME_FUNCTION}{}\n(g (fn [x] x))\n",
            s126_own_home_parameter_definition("user", binder)
        ))
        .output()
}

// spec: spec/08-modules.md §8.6.1 — qualification bypasses a same-named fn parameter under --run.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/checker.rs::normalize_self_qualified found=S126 owner=/dev fixed=S126/571c6cd9
#[test]
fn s126_own_home_parameter_shadow_run_selects_module_function() {
    s126_own_home_binder_run(
        &s126_own_home_parameter_definition("prog", "f"),
        "(g (fn [x] x))",
    )
    .assert_exit(45)
    .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.1 — qualification bypasses a same-named fn parameter in the REPL.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/checker.rs::normalize_self_qualified found=S126 owner=/dev fixed=S126/571c6cd9
#[test]
fn s126_own_home_parameter_shadow_repl_selects_module_function() {
    s126_own_home_parameter_repl("f")
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 45")
        .assert_stdout_does_not_contain(":primitives/Int 5")
        .assert_stdout_does_not_contain("Error:")
        .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.1 — qualification bypasses a same-named let binder.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/checker.rs::normalize_self_qualified found=S126 owner=/dev fixed=S126/571c6cd9
#[test]
fn s126_own_home_let_shadow_run_selects_module_function() {
    s126_own_home_binder_run(
        "(defn g [] (let [f (fn [:primitives/Int x] x)] (prog/f 5)))",
        "(g)",
    )
    .assert_exit(45)
    .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.1 — qualification bypasses a same-named match binder.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/checker.rs::normalize_self_qualified found=S126 owner=/dev fixed=S126/571c6cd9
#[test]
fn s126_own_home_match_shadow_run_selects_module_function() {
    s126_own_home_binder_run(
        "(defn g [] (match (fn [:primitives/Int x] x) [f (prog/f 5)]))",
        "(g)",
    )
    .assert_exit(45)
    .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.1 — renamed-parameter control for the qualified call under --run.
#[test]
fn s126_own_home_parameter_renamed_run_control() {
    s126_own_home_binder_run(
        &s126_own_home_parameter_definition("prog", "h"),
        "(g (fn [x] x))",
    )
    .assert_exit(45)
    .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.1 — renamed-parameter control for the qualified call in the REPL.
#[test]
fn s126_own_home_parameter_renamed_repl_control() {
    s126_own_home_parameter_repl("h")
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 45")
        .assert_stdout_does_not_contain(":primitives/Int 5")
        .assert_stdout_does_not_contain("Error:")
        .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.1 — renamed-let-binder control for the qualified call.
#[test]
fn s126_own_home_let_renamed_run_control() {
    s126_own_home_binder_run(
        "(defn g [] (let [h (fn [:primitives/Int x] x)] (prog/f 5)))",
        "(g)",
    )
    .assert_exit(45)
    .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.1 — renamed-match-binder control for the qualified call.
#[test]
fn s126_own_home_match_renamed_run_control() {
    s126_own_home_binder_run(
        "(defn g [] (match (fn [:primitives/Int x] x) [h (prog/f 5)]))",
        "(g)",
    )
    .assert_exit(45)
    .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.5 rule 1 — an import alone does not define user/f (S126 §32.3).
// defect: class=silent-accept locus=crates/cranelisp-types/src/resolve.rs::resolve_qualified_candidates found=S126 owner=/dev fixed=S126/49dc7bbb
#[test]
fn s126_import_only_neg_qualified_repl_value_is_undefined() {
    let out = s126_own_home_fixture()
        .stdin("(import [m [f]])\n(user/f 2)\n")
        .output()
        .assert_ok();
    let diagnostic = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diagnostic.contains("f")
            && (diagnostic.contains("undefined") || diagnostic.contains("no member")),
        "import-only user/f must be undefined; got:\n{diagnostic}"
    );
    out.assert_stdout_does_not_contain(":primitives/Int 3");
}

// spec: spec/08-modules.md §8.6.5 rule 1 — an import alone does not define user/f under --run (S126 §32.3).
// defect: class=silent-accept locus=crates/cranelisp-types/src/resolve.rs::resolve_qualified_candidates found=S126 owner=/dev fixed=S126/49dc7bbb
#[test]
fn s126_import_only_neg_qualified_run_is_undefined() {
    let out = s126_own_home_fixture()
        .user("(import [m [f]])\n(defn main [] (primitives/pure (user/f 2)))\n")
        .run("user.cl")
        .output()
        .assert_exit(1);
    let diagnostic = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diagnostic.contains("f")
            && (diagnostic.contains("undefined") || diagnostic.contains("no member")),
        "import-only user/f must be undefined; got:\n{diagnostic}"
    );
}

// spec: spec/08-modules.md §8.6.5 rule 1 — /sig must not expose an import as user/f (S126 §32.3).
// defect: class=silent-accept locus=crates/cranelisp-types/src/resolve.rs::resolve_qualified_candidates found=S126 owner=/dev fixed=S126/49dc7bbb
#[test]
fn s126_import_only_neg_qualified_sig_is_undefined() {
    let out = s126_own_home_fixture()
        .stdin("(import [m [f]])\n/sig user/f\n")
        .output()
        .assert_ok();
    let diagnostic = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diagnostic.contains("user/f")
            && (diagnostic.contains("unknown symbol")
                || diagnostic.contains("undefined")
                || diagnostic.contains("not found")
                || diagnostic.contains("no member")),
        "/sig user/f must report an undefined name; got:\n{diagnostic}"
    );
    out.assert_stdout_does_not_contain(") m/f ; defn");
}

// spec: spec/08-modules.md §8.6.5 rule 1 — the imported function remains callable through its defining home.
#[test]
fn s126_import_only_defining_home_control() {
    s126_own_home_fixture()
        .stdin("(import [m [f]])\n(m/f true)\n")
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 3")
        .assert_stdout_does_not_contain("Error:")
        .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.5 rule 1 — the import still supplies the bare spelling.
#[test]
fn s126_import_only_bare_name_control() {
    s126_own_home_fixture()
        .stdin("(import [m [f]])\n(f true)\n")
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 3")
        .assert_stdout_does_not_contain("Error:")
        .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.5 rule 1 — an export permits another module to use exporter/f.
#[test]
fn s126_import_only_exported_name_control() {
    s126_own_home_fixture()
        .file("exporter.cl", "(export [m [f]])\n")
        .stdin("(exporter/f true)\n")
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 3")
        .assert_stdout_does_not_contain("Error:")
        .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.5 rule 1 — a definition in user supplies user/f.
#[test]
fn s126_import_only_local_definition_control() {
    s126_own_home_fixture()
        .stdin(&format!("{S126_OWN_HOME_SETUP}(user/f 2)\n"))
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 18")
        .assert_stdout_does_not_contain(":primitives/Int 3")
        .assert_stdout_does_not_contain("Error:")
        .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.5 rule 1; spec/06-pattern-matching.md §6.2.1 — a self-qualified pattern selects its own parent, not the import (S126 §32.3).
#[test]
fn s126_own_home_dotted_pattern_run_selects_local_parent() {
    for (value_home, expected_exit) in [("prog", 4), ("m", 1)] {
        let out = s126_own_home_dotted_fixture()
            .file(
                "prog.cl",
                &format!(
                    "(import [m [T]])\n{S126_OWN_HOME_DOTTED_LOCAL}\
                     (defn main [] (primitives/pure \
                     (match ({value_home}/T.MkT 4) [(prog/T.MkT v) v])))\n"
                ),
            )
            .run("prog.cl")
            .output()
            .assert_exit(expected_exit);
        if value_home == "prog" {
            out.assert_stderr_empty();
        } else {
            out.assert_stderr_contains("type mismatch: m/T vs prog/T");
        }
    }
}

fn s126_definition_export_fixture(definition: &str) -> Cranelisp {
    Cranelisp::new()
        .cli_flag("--no-cache")
        .file("m.cl", "(defn f [] 23)\n")
        .file("x.cl", &format!("{definition}(export [m [f]])\n"))
}

fn s126_assert_definition_export_refused(out: &helpers::e2e::CrOutput) {
    let diagnostic = format!("{}{}", out.stdout, out.stderr);
    let lower = diagnostic.to_lowercase();
    assert!(
        lower.contains("error")
            && lower.contains('f')
            && (lower.contains("export")
                || lower.contains("conflict")
                || lower.contains("already defined")),
        "a private definition of x/f beside an export of m/f must receive a compile-time definition/export diagnostic; status={}; got:\n{diagnostic}",
        out.status
    );
}

// spec: spec/08-modules.md §8.6.4 — a private definition cannot share its name with an export of a different canonical declaration.
// defect: class=silent-accept locus=src/imports.rs::install_exports found=S126 owner=/dev
#[test]
fn s126_definition_export_private_conflict_run_refused() {
    let out = s126_definition_export_fixture("(defn- f [:primitives/Int x] 11)\n")
        .user("(defn main [] (primitives/pure (x/f)))\n")
        .run("user.cl")
        .output();
    s126_assert_definition_export_refused(&out);
    out.assert_exit(1);
}

// spec: spec/08-modules.md §8.6.4 — the REPL must refuse a module with a private definition and a different exported f.
// defect: class=silent-accept locus=src/imports.rs::install_exports found=S126 owner=/dev
#[test]
fn s126_definition_export_private_conflict_repl_refused() {
    let out = s126_definition_export_fixture("(defn- f [:primitives/Int x] 11)\n")
        .stdin("818181\n(x/f)\n919191\n")
        .output()
        .assert_ok();
    assert!(
        helpers::e2e::marked_repl_turn(&out)
            .to_lowercase()
            .contains("error"),
        "{}",
        out.stdout
    );
    s126_assert_definition_export_refused(&out);
    out.assert_stdout_does_not_contain(":primitives/Int 23");
}

// spec: spec/08-modules.md §8.6.4 — an export without a same-name local definition remains valid under --run.
#[test]
fn s126_definition_export_without_definition_run_control() {
    s126_definition_export_fixture("")
        .user("(defn main [] (primitives/pure (x/f)))\n")
        .run("user.cl")
        .output()
        .assert_exit(23)
        .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.4 — an export without a same-name local definition remains valid in the REPL.
#[test]
fn s126_definition_export_without_definition_repl_control() {
    s126_definition_export_fixture("")
        .stdin("(x/f)\n")
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 23")
        .assert_stdout_does_not_contain("Error:")
        .assert_stderr_empty();
}

// spec: spec/08-modules.md §8.6.1, §8.6.5 rule 1 — condition 47 own-home never falls through to imported Bool candidate.
#[test]
fn s127_own_home_wrong_argument_refused_neg() {
    let out = s126_own_home_fixture()
        .stdin(&format!("{S126_OWN_HOME_SETUP}(user/f true)\n"))
        .output();
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(
        text.to_lowercase().contains("error") && text.contains("Int") && text.contains("Bool"),
        "{text}"
    );
    assert!(
        !out.stdout.contains(":primitives/Int 3"),
        "imported candidate must not answer: {text}"
    );
}
