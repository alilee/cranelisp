---
id: ACT-1121
title: Release-tier cost of Option results from scalar primitives
status: open
priority: advisory
from: sprint
to: arch
filed_at: 2026-12-03
refers_to:
  - tests/plan/s126-evidence-delta.md
  - exemplar/plan-exemplar.md
---

## Request

Every `Some` is one 16-byte heap node; `None` allocates nothing. `qa` ruled in
S126 (evidence plan §19) that this is the declared design, with no user
decision needed for the development build. The exemplar's warm `smoke.cl`
solve went from 14,867 to 39,781 allocations; the hard puzzle makes about
20.6 million allocations. `qa` named three options for a release build: keep
the boxed form, store a scalar `Option` unboxed, or skip building the node
when the call's result is matched immediately. Decide whether and when a
release tier takes one of them, under Principle 27.

## Completion evidence

- `arch`'s disposition, recorded in `design/arch/` or carried to a dated
  increment.
