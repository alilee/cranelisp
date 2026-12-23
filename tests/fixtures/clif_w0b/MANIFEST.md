# W0.b synthetic-body golden-CLIF corpus — MANIFEST

**Purpose:** the CLIF byte-identity gate for the entry classes whose codegen
view typecheck builds with the lenient (types-only) builder, per
`design/arch/backend-keyed-consumer.md` §4. A passing suite proves only that
these bodies still run; this corpus proves their generated code is unchanged.
**Owner:** `test` (corpus, goldens, this manifest and the harness
`tests/golden_clif_w0b.rs`).

## Entries

| # | Entry | Class | Focus frame(s) | Exit |
|---|---|---|---|---|
| 01 | `corpus/01_ctor_def.cl` | constructor `Def` synthetic body | `user::Box.MkBox` | 5 |
| 02 | `corpus/02_synth_accessor.cl` | synthesised field accessor | `user::Point.x`, `user::Point.y` | 10 |
| 03 | `corpus/03_multisig_variant.cl` | `f$Var` multi-sig variant body | `user::pick$overload-arm$0`, `user::pick$overload-arm$1` | 12 |
| 04 | `corpus/04_expr_disposition3.cl` | `__expr` §3.11.2-disposition-3 body | `user::__expr` | 0 |
| 05 | `corpus/05_macro_clause.cl` | non-concretized macro-clause body | `user::twice$macro-clause$0` | 10 |

`pure` construction is inline; no golden carries an `IO.Pure`
constructor-instance frame. Entry 05 also carries the `SList.SCons` Sexp
instance frame. The remaining lenient
class in the design — a generic template reached by direct compile — has no
free-standing program that reaches codegen, so it has no e2e golden here.

## Capture contract

- **Mechanism:** `CRANELISP_CODEGEN_DUMP='*'`, cold-cache `--run --no-cache`,
  except entry 04, which sends the corpus as REPL turns because file-level
  expressions are forbidden (spec §2.1). One invocation per corpus entry in an
  isolated tmpdir (self-importing —
  `(import [primitives [*]])`, no prelude file). `--no-cache` eliminates the
  nice-worker `.o` cache-write pass, so each symbol dumps exactly once. A
  **duplicate frame is a hard error**, never deduped.
- **Frames** are extracted per `; === CLIF <name> ===` …
  `; === end CLIF <name> ===` block, where `<name>` is the rest of the header
  line: canonical constructor-instance names contain spaces, for example
  `user::(macros/SList.SCons [macros/Sexp (macros/SList macros/Sexp)] (macros/SList macros/Sexp))`.
  Frames are sorted by name, content **byte-verbatim, NO canonicalization**.
  **Zero frames, a duplicate frame, disagreeing start/end names and a header no
  complete frame accounts for are hard errors.** The dump channel is STDERR.
  Keep the extraction in step with `tests/ownership_fences.rs`
  (`extract_clif_frames`) and `tests/scripts/clif_golden.sh`.
- **No normalization:** SSA value numbers, block labels, GOT-slot operands and
  wrapper identity are load-bearing — masking them would hide carrier-versus-code
  drift. Byte identity is admissible because the dump is deterministic; a
  nondeterministic class is an ordering bug to investigate, not a reason to
  canonicalize.
- **Outcome:** every capture asserts the entry's exit against the Entries pin.
  Entry 04 evaluates its expression interactively and defines a zero-returning
  `main`; its REPL process exits 0. S127 moved this capture to REPL turns without
  changing any golden CLIF bytes.
- **Determinism self-test:** `assert_golden_clif` double-captures each entry
  and byte-compares before the golden compare, on every run.
- **Config pins:** the same emission-affecting and trace variables are unset
  as in the [L-B1 capture contract](../clif_baseline/MANIFEST.md#capture-contract);
  keep the lists in step.
- **Extension ≠ re-baseline; scoped re-baseline only.** An emission-affecting
  change re-captures only the drifted entries and attributes every changed
  frame to the change's seam in its commit message. Wholesale re-capture
  without attribution is forbidden. The Git history of `golden/` holds each
  attributed re-baseline.

## S130 DG-1 re-baseline attribution

Checkpoint: `cacc2f7a` plus the reviewed DG-1 intrinsics/backend working tree.
Re-captured entries: 01, 02 and 05. The new `runtime/drain_discharge` catalog
entry shifts JIT function references by one in `user::main` (01),
`user::Point.x` and `user::Point.y` (02), and `user::twice$macro-clause$0` (05).
These are the only changed frames; masking only `u0:<id>` makes each complete
entry byte-identical. No instruction or signature changes occur.

Capture uses the harness's existing `capture_frames` and double-capture check,
including the manifest exit pins. Checked-in CLIF remains byte-verbatim.
Carry this attribution into the committing change-set's body.

## S130 macro-call string re-baseline attribution

Re-captured entry: 05, after the DG-1 re-baseline above. Every macro clause
takes a second `String` parameter that identifies the macro call
([quasiquote fold §9.3](../../../design/frontend/quasiquote-fold.md#93-one-substitution)).
`user::twice$macro-clause$0` does not use it, so it releases it at entry. That
is the only changed frame: with the parameter and its release removed, and the
signature, function, external-name and value numbers shifted back, the entry is
byte-identical to the earlier golden.
