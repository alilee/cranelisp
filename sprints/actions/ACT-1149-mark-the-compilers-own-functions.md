---
id: ACT-1149
title: Mark the compiler's own functions by type, not by the spelling of their names
status: deferred
priority: required
from: sprint
to: arch
sprint: 130
filed_at: 2026-12-17
refers_to:
  - design/arch/interfaces.md (row XN-1)
  - design/int/s130-src-defects.md §31
---

## Request

The compiler tells its own functions from a program's by how the name is spelled:
the wrapper of a prompt expression, the clauses of a macro, and every name that
holds a `$`. Three faults came from that, all older than S130: a program's own
`__expr` crashed the session (cell XN1), a retyped `__macro_` name gave a wrong
value (cell XN2), and a name with a `$` made by a macro is not saved (cell MN1).

S130 gives the wrapper and the clauses names that source cannot spell. The marker
is still the spelling. `arch` approved that for S130 and carries the typed form:
a role on `Defn`, a `CallableOrigin` for each kind, and every reader asking the
binding. Plan it with ACT-1148, which reworks the same keys and the same listing
test. Q-0084 decides whether a macro can build such a spelling.

## Completion evidence

- No reader in `src/`, typecheck, frontend or backend decides that a function is
  the compiler's own from the text of its name.
- Cells XN1 and XN2 stay green, with a plant that gives a program's function one
  of the compiler's names.
