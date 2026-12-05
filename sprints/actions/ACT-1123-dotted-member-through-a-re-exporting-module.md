---
id: ACT-1123
title: Dotted member unreachable through a re-exporting module
status: open
priority: advisory
from: sprint
to: qa
filed_at: 2026-12-04
refers_to:
  - tests/plan/s126-evidence-delta.md
  - spec/08-modules.md
---

## Request

Defect intake: `qa` observed this while probing the S126 re-acceptance
(evidence plan §33) and has not attributed it yet. A module `x` that re-exports
a type `T` makes `x/T` reachable, but not its dotted member:
- Inside `x`, `x/T.MkT` is an undefined variable.
- From another module, it is refused with "module x has no member T.MkT".

Spec §8.5.2 appears to require the member to be reachable. The outside case
takes the foreign-module path, which S126 did not change. The provisional grade
is C.

Reproduce it with a control and attribute it. Allocate a failing cell.

## Completion evidence

- A failing, un-ignored cell, with the class, owner and grade attributed. Or a
  classification as conforming behaviour, citing the spec.
