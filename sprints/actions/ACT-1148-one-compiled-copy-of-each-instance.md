---
id: ACT-1148
title: Hold one compiled copy of each generic instance, outside every module
status: deferred
priority: required
from: sprint
to: arch
sprint: 130
filed_at: 2026-12-17
refers_to:
  - design/arch/symbol-table-lifecycle.md §5.2
  - design/backend/per-module-got.md §2
---

## Request

The user ruled on 2026-12-17 (Q-0069), verbatim: "Q69: A, no notice needed."
The direction behind it, the same day, verbatim: "we don't want duplicated
monomorphisations sprinkled over modules."

Today each module that uses a generic at some types compiles and keeps its own
copy, so a redefinition in the generic's module leaves old code running in the
others. S130 carries that fault by name: cell XM1, red in
`tests/repl_redefinition.rs`.

S131 opens with this work:

1. `arch` and the typecheck, backend and binary designs settle one instance per
   template and types, held by no module.
2. A prototype, measured before anything is ruled, answers what reading could
   not: one symbol for each instance in the object format and in the cache's
   linker on both platforms; an instance's independence from the module that
   asked for it; roll-back when a type argument is still staged; the slots the
   shared table needs; the total size.
3. The build follows the design.

If Q-0093 is answered A, a second module that reuses an instance must still be
judged: a bound on a value that only an instance decides is kept as a fact of
the template and read at every use
([symbol-table lifecycle, §5.2](../../design/arch/symbol-table-lifecycle.md)).

An update of every module's copy (binary design §23.5, Route A) is not to be
built. Nothing added meanwhile records a holder for an instance.

## Completion evidence

- XM1's cell is green in every leg.
- A program in which two modules use one generic at the same types holds one
  compiled copy, under `--run`, `--link` and the REPL, fresh and from the cache.
- Binary design §23.5 is closed.
