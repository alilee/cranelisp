---
id: ACT-1120
title: A primitive that orders Unicode scalar values, for Ord String
status: open
priority: advisory
from: sprint
to: spec
filed_at: 2026-12-03
refers_to:
  - stdlib/plan-stdlib.md
  - spec/appendix-a-builtins.md
---

## Request

The reference library cannot implement `Ord` for `String`: no primitive
compares two strings or two scalar values. `stdlib/plan-stdlib.md` §6.3 says
this request "is routed as an action", but none was filed (found by `dev` on
`stdlib/`, S126 Phase 6a). With `String` defined as Unicode scalar values
(S126-Q8), the request can be stated precisely: a primitive that orders
strings by scalar value, or one that exposes a scalar's code point. The user
arbitrates whether the language offers it; `spec` scribes the ruling.

## Completion evidence

- The ruling, recorded in `spec/appendix-d-open-questions.md`, and if
  accepted a row in `spec/appendix-a-builtins.md` A.3.
