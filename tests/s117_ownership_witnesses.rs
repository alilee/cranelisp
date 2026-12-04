//! Sprint 117 R-2 production-path ownership witnesses.
//!
//! These tests compile ordinary Cranelisp source through the public binary.
//! They use normal `/clif` output plus Run/Link/REPL behavior. They add no
//! runtime trace, allocator hook, fault injection, or detector mode.

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::{Cranelisp, PreludeVariant, run_through_all_modes};

fn clif(forms: &str, name: &str, ownership_off: bool) -> String {
    let mut run = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .stdin(&format!("{forms}\n/clif {name}\n"));
    if ownership_off {
        run = run.env("CRANELISP_NO_OWNERSHIP", "1");
    } else {
        run = run.env_remove("CRANELISP_NO_OWNERSHIP");
    }
    let out = run.output();
    assert!(
        out.stdout.contains(&format!("; clif ir for {name}")),
        "ordinary /clif did not expose wrapper {name}; stdout:\n{}\nstderr:\n{}",
        out.stdout,
        out.stderr
    );
    out.stdout
}

// spec: design/typecheck/ownership-inference.md §9.1 — Borrowed scalar-result
// behavior preserves a live source and accepts a temporary in every mode.
#[test]
fn r2_borrowed_scalar_result_live_and_temporary_all_modes() {
    let src = "(import [primitives [*]])\n\
               (defn main []\n\
                 (let [s \"abc\"]\n\
                   (primitives/pure (add-i64 (str-len s)\n\
                                  (add-i64 (str-len s)\n\
                                           (str-len (str-concat \"a\" \"b\")))))))\n";
    run_through_all_modes(src, PreludeVariant::None).assert_all_equal(8);
}

// spec: design/typecheck/ownership-inference.md §9.1 — source and returned
// AliasOf(0) value remain usable with distinct scope uses in all modes.
#[test]
fn r2_alias_of_string_identity_source_and_alias_all_modes() {
    let src = "(import [primitives [*]])\n\
               (defn main []\n\
                 (let [s \"abc\" a (string-identity s)]\n\
                   (primitives/pure (add-i64 (str-len a) (str-len s)))))\n";
    run_through_all_modes(src, PreludeVariant::None).assert_all_equal(6);
}

// spec: design/typecheck/ownership-inference.md §9.3 — ProjectionOf(0)
// materializes ownership for a heap element; the scalar-element control does
// not emit heap RC materialization.
#[test]
fn r2_projection_of_heap_element_has_production_clif_materialization() {
    let heap = clif(
        "(defn project-string [:(Vec String) v] (vec-get v 0))",
        "project-string",
        false,
    );
    let scalar = clif(
        "(defn project-int [:(Vec Int) v] (vec-get v 0))",
        "project-int",
        false,
    );
    assert!(
        heap.contains("atomic_rmw.i64 add"),
        "heap projection MUST materialize one owned element result:\n{heap}"
    );
    assert!(
        !scalar.contains("atomic_rmw.i64 add"),
        "scalar projection control MUST NOT materialize heap ownership:\n{scalar}"
    );
}

// spec: design/typecheck/ownership-inference.md §9.3 — a projected String and
// its source Vec remain usable in both relative-use orders across all modes.
#[test]
fn r2_projection_of_heap_element_and_root_all_modes() {
    let src = r##"(import [primitives [*]])
(defn main []
(let [v ["abc"] x (vec-get v 0)]
(primitives/pure (add-i64 (match x [primitives/None -91 (primitives/Some text) (str-len text)]) (match (vec-get v 0) [primitives/None -91 (primitives/Some observed) (str-len observed)])))))
"##;
    run_through_all_modes(src, PreludeVariant::None).assert_all_equal(6);
}

// The COW arms are observed behaviourally by
// robust_primitive_results::s126_vset_linear_reuse_and_copy_control and
// s126_vset_some_pure_*; golden CLIF covers emission drift.

// spec: design/typecheck/ownership-inference.md §9.3 — unique and shared
// MayAliasOf(0) branches return correct values while the shared old Vec
// remains unchanged, uniformly through Run/Link/REPL.
#[test]
fn r2_may_alias_vec_set_unique_and_shared_all_modes() {
    let src = r##"(import [primitives [*]])
(defn main []
(let [u (vec-set [1 2] 0 9)
old [1 2]
alias old
changed (vec-set alias 0 9)]
(primitives/pure (match (match u [primitives/None primitives/None (primitives/Some updated) (vec-get updated 0)]) [primitives/None -91 (primitives/Some observed) (add-i64 observed
(match (vec-get old 0) [primitives/None -91 (primitives/Some left_value) (match (match changed [primitives/None primitives/None (primitives/Some updated) (vec-get updated 0)]) [primitives/None -91 (primitives/Some observed) (add-i64 left_value observed)])]))]))))
"##;
    run_through_all_modes(src, PreludeVariant::None).assert_all_equal(19);
}
