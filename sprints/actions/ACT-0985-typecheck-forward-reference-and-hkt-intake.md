---
id: ACT-0985
title: May a trait method signature constrain a non-Self type variable?
status: open
priority: required
from: qa
to: spec
sprint: 127
filed_at: 2026-09-22
refers_to:
  - spec/03-types.md §3.3.2
  - spec/03-types.md §3.9.2
  - design/typecheck/inference.md
  - tests/plan/s127-evidence-delta.md
---

## Request

`spec` frames one question for the user: **may a trait method signature
carry a trait constraint on a type variable other than `Self`?**

- [Spec §3.9.2](../../spec/03-types.md#392-trait-constraint-annotations)
  states the constraint annotation for a parameter and names no position
  where it is unavailable. [§3.3.2](../../spec/03-types.md) requires a
  constrained variable at a quantified position to be held abstract in the
  body.
- **Observed** (`66561a42`, S127 Phase 3): four spellings in a `deftrait`
  method are refused before any body is checked (`:Disp y`, `:main/Disp y`,
  `:(Disp a) y`, `:Disp :a y`), as ``unknown type `Disp` (from module ``)``,
  with an empty module name, or ``unknown type `<trait-bounds>` ``. `:a y`
  compiles there, and `(defn use-it [:Disp y] …)` compiles.
- **Why it matters.** [Typecheck inference §4.3](../../design/typecheck/inference.md#43-realisation)
  designs rigidity for such a variable in an impl-method body. With no
  legal spelling, that condition cannot be constructed and takes no cell.
- **Either answer leaves a defect.** If the form is legal, the refusal is a
  wrong reject. If it is not, the diagnostic names an empty module and an
  internal placeholder ([S127 evidence delta §8.6](../../tests/plan/s127-evidence-delta.md#86-act-0985-item-4-and-the-s127-phase-3-second-intake)).

The earlier items of this action have cells and are closed here: two `impl`
forms for one pair, an `impl` placed before its type, and a result-only
constructor variable (S127 evidence delta §8.3, §9).

## Completion evidence

The question is ruled or deferred with a rationale. `qa` then allocates the
rigidity cell or the diagnostic cell the ruling decides, and `spec` deletes
this action.

## S127 Phase 3: separate decision remains open (2026-12-07)

Source verification: opened all four `refers_to` sources: §3.3.2's
quantified-position rule and §3.9.2's constraint annotations,
inference §4.3's impl-method frame, and evidence delta §8.6's observed
refusals. Also opened §7.1, §7.3.6 and the user ruling in
[S127 Notes](../archive/sprint-127.md#notes).

[Appendix D S127-Q2](../../spec/appendix-d-open-questions.md#s127-q2-one-method-constraint-rule-for-ordinary-and-higher-kinded-traits)
records decisions 1–3 adopted and scribed: `(Trait [a])` declares an impl-fixed
variable and `(Trait Type)` constrains its binding. Decision 4 was not ruled.

This action stays open: an impl-fixed variable does not decide whether a
caller-chosen non-`self` method variable may carry a constraint. The vector
impl's `Eq` bound is on its target, not such a method variable. The user still
rules on or explicitly defers this separate question; `qa` then allocates the
rigidity or refusal-diagnostic cell before this action is deleted. No tests run.
