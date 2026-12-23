---
id: ACT-1142
title: Remove the unused linker axis with the next change to its signatures
status: deferred
priority: recommended
from: sprint
to: arch
sprint: 129
filed_at: 2026-12-12
refers_to:
  - crates/cranelisp-types/src/module.rs
  - https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/s129-architecture-review.md §6
---

## Request

`SymbolTable.linker` is written `None` at three sites and read nowhere, and
`LinkerStore` has no method, yet the second generic parameter it requires is
threaded through `SymbolTable`, `SymbolTables`, `View`, `ResolutionScope` and
their consumers in types, typecheck, backend and the binary. `arch`'s S129
review §6 states the exact subtraction and its baseline effect; it has no
schema or ABI effect. Source: the S128 `cranelisp-types` audit, R2.

The user ruled at the S129 Phase 2 → 3 checkpoint (2026-12-12, verbatim):
"D4 - defer until related change".

## Resolution

Trigger: the next approved change-set that alters the signatures of those
types. `arch` presents §6's subtraction as a batch in that change-set. Closed
when the trait, the field and the parameter are gone and the baselines show
the removal.
