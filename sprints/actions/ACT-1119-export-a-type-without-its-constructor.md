---
id: ACT-1119
title: Export a type without its constructor
status: open
priority: advisory
from: sprint
to: spec
filed_at: 2026-12-03
refers_to:
  - spec/05-definitions.md
  - exemplar/grid.cl
---

## Request

A module cannot export a type while keeping its constructor private: spec §5.2
offers `deftype-`, which hides the whole type. So `exemplar/grid.cl` cannot
make a wrong-size `Grid` unrepresentable at construction, and every walk
checks the size through `walk-step` instead (found by `dev` on `exemplar/`,
S126 Phase 6a). This is a usability finding, not a defect. Whether the
language should offer an export of a type with a private constructor is the
user's to decide; `spec` scribes the question.

## Completion evidence

- The user's ruling, recorded in `spec/appendix-d-open-questions.md`.
