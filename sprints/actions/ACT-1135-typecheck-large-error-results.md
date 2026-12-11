---
id: ACT-1135
title: Reduce typecheck's large error results
status: open
priority: required
from: sprint
to: dev
sprint: 127
filed_at: 2026-12-11
refers_to:
  - crates/cranelisp-typecheck/src/lib.rs
  - tests/plan/s127-evidence-delta.md
---

## Request

Clippy's `result_large_err` lint fires 23 more times on `cranelisp-typecheck`
after S127 than before it. The other lints S127 added were fixed at its close.
The count and its comparison against `66561a42` are in
[evidence delta §19.70](../../tests/plan/s127-evidence-delta.md).

The user ruled at the S127 Phase 6b → 7 checkpoint (2026-12-11, verbatim): "we'll fix
the large result next time typecheck is focus module."

## Resolution

Schedule this in the next sprint that has `cranelisp-typecheck` as its focus
module. If reducing an error's size changes a type another crate names, it
goes through `arch`'s public-API gate first. Closed when clippy reports no
`result_large_err` on the crate, or each remaining one is accepted with a
reason.
