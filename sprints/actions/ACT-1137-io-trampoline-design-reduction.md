---
id: ACT-1137
title: Reduce the backend IO trampoline design to its current state
status: open
priority: recommended
from: sprint
to: design
sprint: 127
filed_at: 2026-12-11
refers_to:
  - design/backend/io-trampoline.md
  - sprints/archive/sprint-123.md
---

## Request

The S122 backend audit's R5 was accepted at S123: rewrite
`design/backend/io-trampoline.md` as current state. S123 delivered it in part,
and S124 carried the rest. Sections 12–17 still hold delivered slice plans and
migration instructions, such as the S94 poll-construction arm and the S95
two-pool partition, along with the history stubs the audit cited. The audit
remainder was extracted here when its report was retired at the S127 close
([backend S122 assessment](https://github.com/alilee/cranelisp/blob/66561a42/audits/cranelisp-backend-s122.md), R5).

## Resolution

`design` (backend) states the trampoline's current design, and Git holds the
delivery history. Closed when the document has no delivered slice plans or
migration instructions left.
