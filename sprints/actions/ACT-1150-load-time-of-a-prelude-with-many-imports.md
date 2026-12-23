---
id: ACT-1150
title: The load time of a prelude grows faster than its number of imports
status: deferred
priority: optional
from: design
to: design
sprint: 130
filed_at: 2026-12-18
refers_to:
  - design/int/s130-src-defects.md §38
  - src/process_form.rs
---

## Request

An uncached start whose prelude imports many modules, each with one child,
takes longer than in proportion to their number. The coordinator measured,
with one worker and before section 38 was built:

| Imports | Time |
|---|---|
| 100 | 0.84 s |
| 200 | 3.08 s |
| 300 | 6.79 s |

Nothing else was measured. No answer is wrong, and a real prelude is far
smaller. The repeated walk that section 38 added (PR4) is another matter and
is repaired there.

*Lead, from reading only, not confirmed:* the prelude's pass starts again
from its first form after each import that it waits for, so the work repeats
with each import.

## Resolution

`design` (binary) has a profile taken that confirms or refutes the lead, and
then either designs a repair with a row that counts the repeated work, or
records why the cost is accepted. Closed by either.
