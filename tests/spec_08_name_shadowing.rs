// §8.6.4 refuses overlapping module-scope value declarations at registration.
// Disjoint declarations remain candidates selected at uses by §8.6.5; lexical
// bindings shadow by §8.6.3. Historical test names remain for coverage citations.

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::{CrOutput, Cranelisp};

// A prelude that re-exports primitives (so bare `pure`/`vec-len`/`add-i64`
// resolve) and defines a sentinel prelude-provided function `gulp`.
const PRELUDE_GULP: &str = "\
(export [primitives [*]])
(defn gulp [x] (add-i64 x 1))
";

// A bare primitives re-export prelude (no sentinel), for the explicit
// import/export collision shapes (they contest a local module name, not a
// prelude name).
const PRELUDE_PRIMS: &str = "(export [primitives [*]])\n";

// A prelude re-exporting primitives and providing a sentinel trait `Show`
// (for the deftrait-over-prelude rows R2/R3 and import-over-local-deftrait R8).
const PRELUDE_SHOW: &str = "\
(export [primitives [*]])
(deftrait Show (shw [x] Int))
";

// A prelude re-exporting primitives and providing a sentinel type `Zed`
// (for the deftype-over-prelude row G7).
const PRELUDE_ZED: &str = "\
(export [primitives [*]])
(deftype Zed (ZedC [:Int n]))
";

fn combined(out: &CrOutput) -> String {
    format!("stdout:\n{}\nstderr:\n{}", out.stdout, out.stderr)
}

// =============================================================================
// 1. Selective imports and local definitions
// =============================================================================

// spec: spec/08-modules.md §8.6.4 — condition 51; later input refused, earlier declaration survives.
#[test]
fn def_over_import_repl_rejected() {
    let out = Cranelisp::new()
        .prelude(PRELUDE_PRIMS)
        .file("util.cl", "(defn measure [v] (vec-len v))\n")
        .stdin(
            "(import [util [measure]])\n818181\n(defn measure [v] 99)\n919191\n(measure [1 2 3])\n",
        )
        .output();
    assert!(
        helpers::e2e::marked_repl_turn(&out)
            .to_lowercase()
            .contains("error"),
        "{}",
        combined(&out)
    );
    assert!(
        out.stdout.contains(":primitives/Int 3"),
        "earlier declaration survives: {}",
        combined(&out)
    );
}

// spec: spec/08-modules.md §8.6.4 — condition 51; refuse the overlapping pair without a use.
#[test]
fn def_over_import_run_rejected() {
    let out = Cranelisp::new().prelude(PRELUDE_PRIMS)
        .file("util.cl", "(defn measure [v] (vec-len v))\n")
        .file("main.cl", "(import [util [measure]])\n(defn measure [v] 99)\n(defn main [] (primitives/pure 0))\n")
        .run("main.cl").output();
    assert_eq!(
        out.status.code(),
        Some(1),
        "unused pair must be refused: {}",
        combined(&out)
    );
}

// spec: spec/08-modules.md §8.6.4 — condition 51; refuse the overlapping pair without a use.
#[test]
fn def_over_import_link_rejected() {
    let out = Cranelisp::new().prelude(PRELUDE_PRIMS)
        .file("util.cl", "(defn measure [v] (vec-len v))\n")
        .file("main.cl", "(import [util [measure]])\n(defn measure [v] 99)\n(defn main [] (primitives/pure 0))\n")
        .link("main.cl").output();
    assert_eq!(
        out.status.code(),
        Some(1),
        "unused pair must be refused: {}",
        combined(&out)
    );
}

// spec: spec/08-modules.md §8.6.4 — condition 51; refuse the overlapping pair without a use.
#[test]
fn import_over_def_run_rejected() {
    let out = Cranelisp::new().prelude(PRELUDE_PRIMS)
        .file("util.cl", "(defn measure [v] (vec-len v))\n")
        .file("main.cl", "(defn measure [v] 99)\n(import [util [measure]])\n(defn main [] (primitives/pure 0))\n")
        .run("main.cl").output();
    assert_eq!(
        out.status.code(),
        Some(1),
        "unused pair must be refused: {}",
        combined(&out)
    );
}

// =============================================================================
// 2. Glob imports are registration peers
// =============================================================================

// spec: spec/08-modules.md §8.6.4 — condition 51; refuse the overlapping pair without a use.
#[test]
fn def_over_glob_import_run_rejected() {
    let out = Cranelisp::new()
        .prelude(PRELUDE_PRIMS)
        .file("util.cl", "(defn measure [v] (vec-len v))\n")
        .file(
            "main.cl",
            "(import [util [*]])\n(defn measure [v] 99)\n(defn main [] (primitives/pure 0))\n",
        )
        .run("main.cl")
        .output();
    assert_eq!(
        out.status.code(),
        Some(1),
        "unused pair must be refused: {}",
        combined(&out)
    );
}

// =============================================================================
// 3. Re-exported names are registration peers
// =============================================================================

// spec: spec/08-modules.md §8.4.0 — condition 48; public definition conflicts with an export.
// defect: class=silent-accept locus=src/imports.rs::install_exports found=S126 owner=/dev
#[test]
fn def_over_export_repl_rejected() {
    for forms in [
        "(export [util [measure]])\n818181\n(defn measure [v] 99)\n919191\n(measure [1 2 3])\n",
        "(defn measure [v] 99)\n818181\n(export [util [measure]])\n919191\n(measure [1 2 3])\n",
    ] {
        let out = Cranelisp::new()
            .prelude(PRELUDE_PRIMS)
            .file("util.cl", "(defn measure [v] (vec-len v))\n")
            .stdin(forms)
            .output();
        assert!(
            helpers::e2e::marked_repl_turn(&out)
                .to_lowercase()
                .contains("error"),
            "{}",
            combined(&out)
        );
        let expected = if forms.starts_with("(export") { 3 } else { 99 };
        assert!(
            out.stdout.contains(&format!(":primitives/Int {expected}")),
            "first input survives: {}",
            combined(&out)
        );
    }
}

// spec: spec/08-modules.md §8.4.0 — condition 48; public definition conflicts with an export.
// defect: class=silent-accept locus=src/imports.rs::install_exports found=S126 owner=/dev
#[test]
fn def_over_export_run_rejected() {
    let out = Cranelisp::new().prelude(PRELUDE_PRIMS)
        .file("util.cl", "(defn measure [v] (vec-len v))\n")
        .file("main.cl", "(export [util [measure]])\n(defn measure [v] 99)\n(defn main [] (primitives/pure 0))\n")
        .run("main.cl").output();
    assert_eq!(
        out.status.code(),
        Some(1),
        "entry module is refused without any use: {}",
        combined(&out)
    );
}

// =============================================================================
// 4. Prelude candidates are registration peers
// =============================================================================

// spec: spec/08-modules.md §8.6.4 — condition 51; later input refused, earlier declaration survives.
#[test]
fn def_over_prelude_repl_rejected() {
    let out = Cranelisp::new()
        .prelude(PRELUDE_GULP)
        .file("util.cl", "(defn measure [v] (vec-len v))\n")
        .stdin("818181\n(defn gulp [x] (add-i64 x 100))\n919191\n(gulp 10)\n")
        .output();
    assert!(
        helpers::e2e::marked_repl_turn(&out)
            .to_lowercase()
            .contains("error"),
        "{}",
        combined(&out)
    );
    assert!(
        out.stdout.contains(":primitives/Int 11"),
        "earlier declaration survives: {}",
        combined(&out)
    );
}

// spec: spec/08-modules.md §8.6.4 — condition 51; refuse the overlapping pair without a use.
#[test]
fn def_over_prelude_run_rejected() {
    let out = Cranelisp::new()
        .prelude(PRELUDE_GULP)
        .file("util.cl", "(defn measure [v] (vec-len v))\n")
        .file(
            "main.cl",
            "(defn gulp [x] (add-i64 x 100))\n(defn main [] (primitives/pure 0))\n",
        )
        .run("main.cl")
        .output();
    assert_eq!(
        out.status.code(),
        Some(1),
        "unused pair must be refused: {}",
        combined(&out)
    );
}

// spec: spec/08-modules.md §8.6.4 — condition 51; refuse the overlapping pair without a use.
#[test]
fn def_over_prelude_link_rejected() {
    let out = Cranelisp::new()
        .prelude(PRELUDE_GULP)
        .file("util.cl", "(defn measure [v] (vec-len v))\n")
        .file(
            "main.cl",
            "(defn gulp [x] (add-i64 x 100))\n(defn main [] (primitives/pure 0))\n",
        )
        .link("main.cl")
        .output();
    assert_eq!(
        out.status.code(),
        Some(1),
        "unused pair must be refused: {}",
        combined(&out)
    );
}

// =============================================================================
// 5. Mode and registration-order parity
// =============================================================================

// spec: spec/08-modules.md §8.6.4 — condition 51; later input refused, earlier declaration survives.
#[test]
fn mode_parity_def_over_import_same_rejection_all_modes() {
    let out = Cranelisp::new()
        .prelude(PRELUDE_PRIMS)
        .file("util.cl", "(defn measure [v] (vec-len v))\n")
        .stdin(
            "(import [util [measure]])\n818181\n(defn measure [v] 99)\n919191\n(measure [1 2 3])\n",
        )
        .output();
    assert!(
        helpers::e2e::marked_repl_turn(&out)
            .to_lowercase()
            .contains("error"),
        "{}",
        combined(&out)
    );
    assert!(
        out.stdout.contains(":primitives/Int 3"),
        "earlier declaration survives: {}",
        combined(&out)
    );
    for link in [false, true] {
        let c = Cranelisp::new().prelude(PRELUDE_PRIMS)
            .file("util.cl", "(defn measure [v] (vec-len v))\n")
            .file("main.cl", "(import [util [measure]])\n(defn measure [v] 99)\n(defn main [] (primitives/pure 0))\n");
        let out = if link {
            c.link("main.cl")
        } else {
            c.run("main.cl")
        }
        .output();
        assert_eq!(out.status.code(), Some(1), "{}", combined(&out));
    }
}

// spec: spec/08-modules.md §8.6.4 — condition 51; later input refused, earlier declaration survives.
#[test]
fn import_over_def_repl_separate_turn_rejected() {
    let out = Cranelisp::new()
        .prelude(PRELUDE_PRIMS)
        .file("util.cl", "(defn measure [v] (vec-len v))\n")
        .stdin(
            "(defn measure [v] 99)\n818181\n(import [util [measure]])\n919191\n(measure [1 2 3])\n",
        )
        .output();
    assert!(
        helpers::e2e::marked_repl_turn(&out)
            .to_lowercase()
            .contains("error"),
        "{}",
        combined(&out)
    );
    assert!(
        out.stdout.contains(":primitives/Int 99"),
        "earlier declaration survives: {}",
        combined(&out)
    );
}

// =============================================================================
// 6. POSITIVE (legal) — the escape hatches the rule PRESERVES
// =============================================================================

// spec: spec/08-modules.md §8.6.6/§8.8.3 — the FQ reference reaches the
// shadowed prelude name: suppress the prelude, define your OWN `gulp`, and
// reach the prelude's `gulp` via `prelude/gulp`. GREEN today, stays green.
#[test]
fn fq_reference_reaches_shadowed_prelude_name() {
    Cranelisp::new()
        .prelude(PRELUDE_GULP)
        .file(
            "main.cl",
            "(import [prelude []])\n\
             (import [primitives [pure add-i64]])\n\
             (defn gulp [x] (add-i64 x 100))\n\
             (defn main [] (primitives/pure (prelude/gulp 5)))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(6); // prelude/gulp = (+1); (prelude/gulp 5) = 6
}

// spec: spec/08-modules.md §8.8.3 — "not loading" is legal (NOT shadowing): a
// suppressed prelude leaves the name out of scope, so a local def of that name
// compiles freely. GREEN today, stays green (the Optional-prelude escape).
#[test]
fn suppressed_prelude_allows_local_def_of_prelude_name() {
    Cranelisp::new()
        .prelude(PRELUDE_GULP)
        .file(
            "main.cl",
            "(import [prelude []])\n\
             (import [primitives [pure add-i64]])\n\
             (defn gulp [x] (add-i64 x 100))\n\
             (defn main [] (primitives/pure (gulp 5)))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(105); // local gulp = (+100); (gulp 5) = 105
}

// spec: spec/08-modules.md §8.8.3 — with NO prelude at all, a name that a
// prelude WOULD have provided is out of scope and free to define. GREEN today.
#[test]
fn no_prelude_allows_local_def_of_would_be_prelude_name() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure add-i64]])\n\
             (defn gulp [x] (add-i64 x 100))\n\
             (defn main [] (primitives/pure (gulp 5)))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(105);
}

// spec: spec/08-modules.md §8.4.0/§8.6.4 — reuse-by-re-export: an
// `(import [m [X]])` + `(export [m [X]])` for the same terminal DEDUPS (same
// terminal source), it does NOT collide. GREEN today, stays green.
#[test]
fn reuse_by_reexport_same_terminal_dedups() {
    Cranelisp::new()
        .prelude(PRELUDE_PRIMS)
        .file("libc.cl", "(defn helper [x] (add-i64 x 1))\n")
        .file(
            "main.cl",
            "(import [libc [helper]])\n\
             (export [libc [helper]])\n\
             (defn main [] (primitives/pure (helper 41)))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(42);
}

// spec: spec/08-modules.md §8.6.3 — a lexical `let` binding of a
// prelude-provided name is layer-1 scoping, NOT a module-local redefinition;
// it is allowed. GREEN today, stays green.
#[test]
fn lexical_let_binding_of_prelude_name_allowed() {
    Cranelisp::new()
        .prelude(PRELUDE_GULP)
        .file(
            "main.cl",
            "(defn main [] (let [gulp 7] (primitives/pure gulp)))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(7);
}

// spec: spec/08-modules.md §8.6.3 — a lexical `fn` PARAMETER named after a
// prelude-provided name is layer-1 scoping, allowed. GREEN today, stays green.
#[test]
fn lexical_fn_param_of_prelude_name_allowed() {
    Cranelisp::new()
        .prelude(PRELUDE_GULP)
        .file(
            "main.cl",
            "(defn use-it [gulp] (add-i64 gulp 1))\n\
             (defn main [] (primitives/pure (use-it 41)))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(42);
}

// =============================================================================
// 7. Syntactic-role filtering across declaration kinds
//
// Trait, macro, trait-method, and ordinary value candidates may share an
// unqualified spelling. Registration succeeds. A syntactic role that leaves
// exactly one candidate selects it before HM filtering; explicit qualification
// still reaches the other canonical declaration.
// =============================================================================

// spec: spec/08-modules.md §8.6.4 — explicit-import and local trait candidates
// with distinct canonical identities both register.
#[test]
fn deftrait_over_explicitly_imported_trait_rejected_neg() {
    Cranelisp::new()
        .prelude(PRELUDE_SHOW)
        .file(
            "main.cl",
            "(import [prelude [Show pure]])\n\
             (deftrait Show (shw2 [x] primitives/Int))\n\
             (defn main [] (primitives/pure 0))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(0);
}

// spec: spec/08-modules.md §8.6.4/§8.8.1 — implicit-prelude and local
// trait candidates follow the same registration rule.
#[test]
fn deftrait_over_prelude_provided_trait_rejected_neg() {
    Cranelisp::new()
        .prelude(PRELUDE_SHOW)
        .file(
            "main.cl",
            "(deftrait Show (shw2 [x] Int))\n\
             (defn main [] (primitives/pure 0))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(0);
}

// spec: spec/08-modules.md §8.6.4 — trait candidate registration has mode
// parity across REPL, `--run`, and `--link`.
#[test]
fn deftrait_over_prelude_mode_parity_all_modes() {
    // REPL leg — registration is accepted and identifies the local trait.
    let repl = Cranelisp::new()
        .repl()
        .prelude(PRELUDE_SHOW)
        .stdin("(deftrait Show (shw2 [x] Int))\n")
        .output();
    assert!(
        repl.stdout.contains(":user/Show ; deftrait"),
        "REPL must register the local canonical trait without replacing the \
         prelude candidate; {}",
        combined(&repl)
    );

    // --run and --link accept the same declaration set.
    Cranelisp::new()
        .prelude(PRELUDE_SHOW)
        .file(
            "main.cl",
            "(deftrait Show (shw2 [x] Int))\n\
             (defn main [] (primitives/pure 0))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(0);

    Cranelisp::new()
        .prelude(PRELUDE_SHOW)
        .file(
            "main.cl",
            "(deftrait Show (shw2 [x] Int))\n\
             (defn main [] (primitives/pure 0))\n",
        )
        .link_then_run("main.cl")
        .output()
        .assert_exit(0);
}

// spec: spec/08-modules.md §8.6.4–§8.6.6 — a local macro and prelude
// function both register. Macro-head syntax selects the macro; qualification
// selects the prelude function.
#[test]
fn defmacro_over_prelude_provided_name_rejected_neg() {
    Cranelisp::new()
        .prelude(PRELUDE_GULP)
        .file(
            "main.cl",
            "(defmacro gulp [x] x)\n\
             (defn main [] (primitives/pure (add-i64 (gulp 3) (prelude/gulp 3))))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(7);
}

// spec: spec/08-modules.md §8.6.4–§8.6.6 — the same role filtering holds
// when the function candidate was imported explicitly.
#[test]
fn defmacro_over_explicit_import_rejected_neg() {
    Cranelisp::new()
        .prelude(PRELUDE_GULP)
        .file(
            "main.cl",
            "(import [prelude [gulp pure add-i64]])\n\
             (defmacro gulp [x] x)\n\
             (defn main [] (primitives/pure (add-i64 (gulp 3) (prelude/gulp 3))))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(7);
}

// spec: spec/08-modules.md §8.6.4 — condition 51; refuse the overlapping pair without a use.
#[test]
fn deftrait_method_name_over_prelude_provided_name_rejected_neg() {
    let out = Cranelisp::new()
        .prelude(PRELUDE_GULP)
        .file("util.cl", "(defn measure [v] (vec-len v))\n")
        .file(
            "main.cl",
            "(deftrait Zork (gulp [x] Int))\n(defn main [] (primitives/pure 0))\n",
        )
        .run("main.cl")
        .output();
    assert_eq!(
        out.status.code(),
        Some(1),
        "unused pair must be refused: {}",
        combined(&out)
    );
}

// spec: spec/08-modules.md §8.6.4 — condition 51; refuse the overlapping pair without a use.
#[test]
fn deftrait_method_name_over_explicit_import_rejected_neg() {
    let out = Cranelisp::new().prelude(PRELUDE_GULP)
        .file("util.cl", "(defn measure [v] (vec-len v))\n")
        .file("main.cl", "(import [prelude [gulp pure]])\n(deftrait Zork (gulp [x] Int))\n(defn main [] (primitives/pure 0))\n")
        .run("main.cl").output();
    assert_eq!(
        out.status.code(),
        Some(1),
        "unused pair must be refused: {}",
        combined(&out)
    );
}

// spec: spec/08-modules.md §8.6.4 — registration remains order-independent
// when the local trait precedes the imported trait.
#[test]
fn import_over_local_deftrait_rejected_neg() {
    Cranelisp::new()
        .prelude(PRELUDE_SHOW)
        .file(
            "main.cl",
            "(deftrait Show (shw-local [x] primitives/Int))\n\
             (import [prelude [Show pure]])\n\
             (defn main [] (primitives/pure 0))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(0);
}

// spec: spec/08-modules.md §8.6.4–§8.6.6 — registration remains
// order-independent when the local macro precedes the imported function;
// syntactic role and qualification still select the two candidates.
#[test]
fn import_over_local_defmacro_rejected_neg() {
    Cranelisp::new()
        .prelude(PRELUDE_GULP)
        .file(
            "main.cl",
            "(defmacro gulp [x] x)\n\
             (import [prelude [gulp pure add-i64]])\n\
             (defn main [] (primitives/pure (add-i64 (gulp 3) (prelude/gulp 3))))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(7);
}

// =============================================================================
// 8. Type and private-definition candidates
// =============================================================================

// spec: spec/08-modules.md §8.6.4 — local and prelude type candidates with
// distinct canonical identities both register.
#[test]
fn deftype_over_prelude_provided_type_rejected_neg() {
    Cranelisp::new()
        .prelude(PRELUDE_ZED)
        .file(
            "main.cl",
            "(deftype Zed (Other [:Int m]))\n\
             (defn main [] (primitives/pure 0))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(0);
}

// spec: spec/08-modules.md §8.6.4 — condition 51; refuse the overlapping pair without a use.
#[test]
fn private_defn_over_prelude_provided_name_rejected_neg() {
    let out = Cranelisp::new()
        .prelude(PRELUDE_GULP)
        .file("util.cl", "(defn measure [v] (vec-len v))\n")
        .file(
            "main.cl",
            "(defn- gulp [x] (add-i64 x 100))\n(defn main [] (primitives/pure 0))\n",
        )
        .run("main.cl")
        .output();
    assert_eq!(
        out.status.code(),
        Some(1),
        "unused pair must be refused: {}",
        combined(&out)
    );
}
