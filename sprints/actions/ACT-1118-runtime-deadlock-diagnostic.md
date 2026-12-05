---
id: ACT-1118
title: Build the runtime deadlock diagnostic
status: open
priority: advisory
from: sprint
to: arch
filed_at: 2026-11-30
refers_to:
  - spec/appendix-d-open-questions.md
  - spec/12-runtime.md
---

## Request

The user ruled on 2026-11-29, in S126-Q3, that the runtime SHOULD, where the
platform permits and at no cost to execution that is not stalled, exit with a
one-line deadlock diagnostic when nothing can make progress (no runnable
strand, no pending IO, no armed timer). On 2026-11-30 the user said: "leave
should language and defer to a future sprint."

The spec keeps the SHOULD. S126 builds nothing for it.

Route:

1. `arch`: place the stall detection across the scheduler and platform
   boundary, through the public-API gate if it changes one.
2. `qa`: allocate evidence for the diagnostic and its no-cost condition.
3. `sprint`: schedule the work in a future sprint.
