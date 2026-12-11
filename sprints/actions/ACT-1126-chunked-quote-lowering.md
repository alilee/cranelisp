---
id: ACT-1126
title: Chunked lowering of large quoted lists
status: open
priority: advisory
from: sprint
to: design
sprint: 127
filed_at: 2026-12-07
refers_to:
  - design/frontend/quasiquote-fold.md
  - spec/appendix-c-nfr.md
---

## Request

S127 sets a compilation nesting limit of 512 (row NL-1). The quote lowering
nests one level per element, so a flat quoted list stops at about 510
elements. `design` (frontend) proposed a chunked lowering of about 2√n
levels, which would raise that bound to about 65,000 elements; see
`design/frontend/quasiquote-fold.md`.

The user ruled on 2026-12-07 not to build it in S127: "no - future action".

## Resolution

`design` (frontend) designs the chunked lowering for a later sprint.
`qa` allocates a flat-list-length cell when it is scheduled.
