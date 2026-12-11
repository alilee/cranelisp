---
id: ACT-1138
title: Remove typecheck's copied builtin docstring catalog
status: open
priority: recommended
from: sprint
to: dev
sprint: 127
filed_at: 2026-12-11
refers_to:
  - crates/cranelisp-typecheck/src/builtins.rs
  - design/primitives/primitives.md
  - sprints/archive/sprint-126.md
---

## Request

The S126 primitives audit's F3 found the builtin docstring catalog copied
outside its owner. S126 scheduled two cleanups. The primitives half was
delivered. The typecheck half is not: `builtin_docstring` in
`crates/cranelisp-typecheck/src/builtins.rs` and its test-only callers still
maintain the copy. The primitives design acknowledges the copy (invariant 11)
but does not carry its removal. The audit remainder was extracted here when its
report was retired at the S127 close
([primitives S126 assessment](https://github.com/alilee/cranelisp/blob/66561a42/audits/cranelisp-primitives-s126.md), F3).

## Resolution

`dev` (typecheck) reads the docstrings from their single source, or removes
what only the test seed needs. Any new cross-crate consumer edge goes through
`arch` first. Closed when the copied catalog is gone and the primitives design
no longer needs to acknowledge it.
