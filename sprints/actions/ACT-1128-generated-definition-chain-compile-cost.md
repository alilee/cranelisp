---
id: ACT-1128
title: Generated definition chains compile quadratically, and a module is capped at 1,024 definitions
status: open
priority: advisory
from: qa
to: dev
sprint: 127
filed_at: 2026-12-08
refers_to:
  - design/int/s127-module-load-drive.md
  - tests/plan/s127-evidence-delta.md
---

## Request

`qa` probed the S127 wave 3 build
([evidence delta §19.18](../../tests/plan/s127-evidence-delta.md)). A file of
sibling calls, each emitting a macro and a function, took 4.1 s at 100
calls and 14.1 s at 200. The same forms written out took 0.4 s and 1.0 s.
No failing test can hold a compile-time cost, so this action is the record.

`design` (int) assessed it
([load-drive design §4.4](../../design/int/s127-module-load-drive.md#44-generated-definition-chains-and-module-capacity)):
the quadratic term is not located, part of it is older than the S127 walk,
and `dev`'s ownership scan is not the cause.

## Resolution

Owner `dev` (`src/`), until a profile names another crate.

1. Profile the 200-call fixture first. No mechanism is credited without it.
2. Whatever the profile shows, give `live_macro_call_entry` a per-module
   index from call to entry in place of its scan of every live record.

**Falsifier of "fixed"**, single-shot and at order-of-magnitude precision:
when the calls double, generated time grows by at most the written ratio,
and at 200 calls generated time is within twice the written time.

## Open question for `spec` and the user

A module holds at most 1,024 definitions: the slot table is fixed per
module. The specification and appendix C state no limit. Should a module
definition cap exist, and at what size? `spec` puts it to the user. The
cap's diagnostic is a separate defect, held by a failing cell (evidence
delta §19.19).
