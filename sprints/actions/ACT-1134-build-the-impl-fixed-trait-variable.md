---
id: ACT-1134
title: Build the impl-fixed trait variable the specification now states
status: open
priority: required
from: qa
to: dev
sprint: 127
filed_at: 2026-12-10
refers_to:
  - tests/s127_impl_fixed.rs
  - spec/07-traits.md
  - tests/plan/s127-evidence-delta.md
---

## Request

S127 wrote the impl-fixed trait variable into the specification (S127-Q2,
decisions 1 to 3) and carried its implementation out of the sprint by the
user's decision. Ten cells in `tests/s127_impl_fixed.rs` were written to the
specification then and have failed in every run since, the acceptance run of
wave 6 included
([evidence delta §12 condition 55 and §19.64](../../tests/plan/s127-evidence-delta.md)).
The first of them stops where the rest do: the bracketed trait head
`(deftrait (Lookup [a]) …)` is refused at the declaration.

They are not defects and carry no defect line: nothing built is wrong. This
action is what names their owner. The band rows that depend on them in
`spec/03-types.md`, `spec/05-definitions.md` and `spec/07-traits.md` say
"condition 55".

## Resolution

Closed when the ten cells pass and `qa` has re-marked those rows. The order is
`design` (typecheck) for the binding and its conformance check, `arch` for any
change to the public types that carry a trait's head, then `dev` on the
frontend and typecheck surfaces in turn. `qa` owns this record.
