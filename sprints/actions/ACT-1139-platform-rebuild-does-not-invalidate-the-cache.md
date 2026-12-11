---
id: ACT-1139
title: A platform library rebuilt without a source edit does not invalidate the cache
status: open
priority: recommended
from: sprint
to: design
sprint: 128
filed_at: 2026-12-11
refers_to:
  - design/int/int.md §7.6 Known gaps 5
  - tests/plan/s128-evidence-delta.md §10.3 residual 13
---

## Request

The cache's dependency record does not include a platform library's identity.
A platform rebuilt with a changed schema, and with no Cranelisp source edit,
can leave cached artefacts that the record still treats as valid. This is int
§7.6 *Known gaps* 5. Before S128 it had no user ruling.

The user accepted it as an S128 residual on 2026-12-11, at the Phase 3 → 4
checkpoint ("decisions approved"). `qa` reported, in residual 13, that on the
probed paths the entry's `platform` form still runs the layout-hash gate on a
warm run, so the observed exposure is narrower than the gap's statement.

## Resolution

`design` (int) decides whether the dependency record carries the platform
library's identity, or states why the layout-hash gate already covers every
restore path. `arch` reviews any change to the cache schema.

## Completion evidence

Either a red-first cell where a rebuilt platform with an unchanged source
forces a recompile (or a refusal), or a design statement with a measured
falsifier showing that the gate covers every restore path. Delete this action
when one of them lands.
