---
id: ACT-1098
title: Typecheck maintenance-economy findings from the S124 audit (R2, R4, R5; R3 closed)
status: open
priority: advisory
from: sprint
to: arch
sprint: 124
filed_at: 2026-11-20
refers_to:
  - design/arch/principles/27-dev-tier-optimises-only-against-blow-up.md
---

## Request

Carry three findings of the [S124 typecheck audit](https://github.com/alilee/cranelisp/blob/8d983bae5a32e83c7ca6ebcd6a53cee92ad86854/audits/cranelisp-typecheck-s124.md) (§4; retired from `audits/` at the S127 close)
through S127, the typecheck sprint. The audit states each finding, its
evidence and its cost class; this action does not restate them.
`arch` scoped them in the
[S127 architecture review](https://github.com/alilee/cranelisp/blob/7f59af952124f45094b9024c5a3baae0de0f599e/sprints/s127-architecture-review.md) §6 item 6 (retired from `sprints/` at the S128 close).

- **R2** — monomorphisation discards an identity it has already selected and
  resolves it again. It rides defect 1075; `design`(typecheck) and `dev` close
  it there.
- **R4** — settlement repeats work across several windows. No restructure is
  scheduled. If defect 1074 or T-NARROW can only be fixed by adding another
  settlement window, `design`(typecheck) returns to `arch` before building it
  ([Principle 26](../../design/arch/principles/26-record-from-settled-state.md)).
  - **Returned 2026-12-05 for T-NARROW.** Writing a constrained scheme back at the
    body boundary adds no window and builds now
    ([monomorphisation §5.1](../../design/typecheck/monomorphisation.md#51-generalisation-ordering-debt)).
  - **The helper-last cure waits on the user's ruling** on whether a cluster is one
    binding group or is generalised in dependency order. The ruling picks the
    cure: one writeback at finalization for the first, callee-first over the
    resolved call edges for the second. Either retires
    `resettle_polymorphic_schemes` and adds no window. `arch` approves that
    direction; nothing is built before the ruling, and `design`(typecheck)
    measures the corpus under each reading for it.
- **R5** — published explanations no longer describe the delivered context.
  In scope: row TE-1 of the
  [batch record](../../design/arch/interfaces.md#approved-changes-not-yet-in-source-s124)
  for the facade; `design`(typecheck) and `dev` for their own texts.

## R3: closed

**Closed by the user, 2026-12-05, by citation to
[Principle 27](../../design/arch/principles/27-dev-tier-optimises-only-against-blow-up.md).
No S127 work.** R3 asked `arch` to put retention against isolation or removal
of the ownership analysis that has no dev-tier consumer.

- **What was opened (2026-12-05, working tree).** Audit §4 R3: the default
  compiler computes, publishes, persists and tests ownership facts the dev
  lowering does not read, and the audit asks for the trade-off to go to the
  user. Principle 27, "Retained facts": a fact typecheck computes for an
  optimisation keeps being produced, persisted and tested when its dev
  consumer retires, as the one exception to "no analysis without a consumer".
  The principle was ratified at the S123 close (2026-11-16), before the audit.
- **Disposition.** The principle already decides the question the finding
  asks. The facts stay on the default path with their producer tests.
- **What reopens it.** A revision of Principle 27, taken at a sprint close.
  The audit's own condition also stands: reconsidering needs a release-tier
  consumer with measured benefit.

## Completion evidence

- R2: defect 1075's cells pass and monomorphisation resolves the selected
  identity once.
- R4: no settlement window is added in S127, or `arch` has decided the one
  proposed.
- R5: row TE-1 is in source and reported; the typecheck design and rustdoc
  texts the audit names describe the delivered context.

`arch` deletes this action when the three are met.

## Other findings of the same audit

- R1 is carried by the open typecheck defect filings (ACT-1071, 1073, 1074,
  1075, 1076, 1080, 1082).
- R6 is ACT-1097.
- R7 is with `spec`, to frame for the user's ruling.
