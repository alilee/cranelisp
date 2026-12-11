---
id: ACT-1136
title: One stdlib test sets the full suite's wall time
status: open
priority: recommended
from: sprint
to: qa
sprint: 127
filed_at: 2026-12-11
refers_to:
  - tests/stdlib_conformance.rs
  - tests/plan/s127-evidence-delta.md
---

## Request

The S127 acceptance run took 486 s for 9,826 tests
([evidence delta §19.70](../../tests/plan/s127-evidence-delta.md)). About 242 s of
that is one test, `stdlib_all_public_modules_compile_and_run`. Because nextest
runs tests in parallel, the longest single test sets the floor for the run's
wall time. On 2026-11-22 the whole suite took about 265 s.

## Resolution

`qa` decides whether the test's evidence needs its present shape. `test`
changes it, or a compiler cost it exposes is filed against its owner. Closed
when the full suite's post-build wall time no longer depends on that one test,
and the figure in the root `AGENTS.md` §Testing is updated.
