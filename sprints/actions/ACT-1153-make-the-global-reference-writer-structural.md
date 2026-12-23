---
id: ACT-1153
title: Make the single global-reference writer structural inside typecheck
status: open
priority: normal
from: sprint
to: design
sprint: 131
filed_at: 2026-12-19
refers_to:
  - design/typecheck/typecheck.md §12
  - tests/plan/s130-evidence-delta.md §13.203
  - design/arch/interfaces.md
---

# Make the single global-reference writer structural inside typecheck

## Request

Typecheck `design` sizes and schedules a private marker ledger. The ledger's only way to add a `Global` reference marker would also record that marker's dependency edge. A use without its edge would then fail to compile inside `cranelisp-typecheck`.

## Context

- **The S130 fix.** FD1 records each global reference and its edge through one crate-private writer, `record_global_reference`. A direct `var_refs` insert still compiles, so the claim is graded measured: invariant 2 (every dependency marker has its edge) catches it in test builds.
- **The arch decision.** `arch` ruled that making the field private in `cranelisp-types` would not help, so the structural form belongs inside typecheck, with no gate row.
- **Cost estimate.** `dev` measured the ledger at about 150–250 lines across about 15 files. The markers are read directly in about 20 places, and passed whole through the instance recheck. Edges travel separately in `body_frame.user_fn_refs`.

## Done when

Either:

- the ledger is built, a direct marker write no longer compiles, and invariant 2 stays as its check;

or

- `design` records why measured remains the right grade, and this action closes.
