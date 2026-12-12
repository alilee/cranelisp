---
id: ACT-1145
title: Consolidate the int master's open-obligations section into current state
status: deferred
priority: recommended
from: sprint
to: design
sprint: 129
filed_at: 2026-12-12
refers_to:
  - design/int/int.md §16.0
  - audits/src-s129.md R4
---

## Request

`design/int/int.md` §16.0 ("Open Binary/int obligations") holds about 670 of
the master's lines in 19 dated entries, several describing work already
built. The preamble carries sprint narratives, and some index rows still say
"awaits review and the suite run". A reader must reconcile these against
source before changing the normal path. Source: the S129 `src/` audit, R4;
`design`(int) sized it at about one sprint of design work.

The user ruled at the S129 Phase 6a → 6b checkpoint (2026-12-12): R4's
consolidation is filed as an action; its small corrections were done in S129.

In S129 Phase 6b, `design`(int) corrected the S127 load-drive and
`run_tests` claims. It also found, still in this scope:

- `concurrency-architecture.md` §2.11's heading says "not in source", but the
  compile stack and nesting limit are built. Renaming the heading needs
  `arch`'s link edits in `design/arch/bounded-contexts.md` and
  `design/arch/interfaces.md` in the same change.
- Other dated entries in `int.md` §16.0 still say "uncommitted" or "awaits review" (the
  S126 R-MACRO-WARM, introspection and R-META-SPAN entries); they are
  unchecked against source.

## Resolution

`design`(int) verifies each §16.0 entry against source, folds built intent
into the master's current-state sections, keeps genuinely open obligations
and live anchors, and retires redundant status narrative. Closed when §16.0
lists only open obligations and no `design/int/` status line contradicts
source.
