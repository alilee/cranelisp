---
id: Q-0004
title: Accept a module-capacity error without a source position when no written definition can be identified?
status: open
owner: spec
sprint: 130
raised: 2026-12-13
checkpoint: cacc2f7a plus Phase 2–3 working tree; sources checked 2026-12-13
record: "[Appendix D S130-Q7](../../../spec/appendix-d-open-questions.md#s130-q7-may-a-module-level-capacity-refusal-omit-a-position)"
blocks: the capacity diagnostic's rendering (row MC-1) and `qa`'s cell for a generated item
---

# Accept a module-capacity error without a source position when no written definition can be identified?

## Situation

The compiler gives each callable a numbered storage slot. One written
function may need several slots, and the compiler may generate additional
callables. This implementation has 1,024 slots per module.

Error messages normally include a file and source position. The sole current
exception is a file with no `main`: there is no written `main` to point at.
This sprint is rebuilding the capacity error so it names the module and its
actual limit without misreporting a type error.

## Complication

A generated callable can exhaust the slots without having its own written
definition. For example, using the generic `id` at a new type can require a
new compiled version:

```clojure
(defn id [x] x)
;; many other definitions use the remaining slots
(id "last") ; may need another compiled version after the table fills
```

The planned locator uses the failing callable's identity to find its written
origin, or the input's sole written form. In a file with several forms, a
generated callable may not match either route. Exhaustion while publishing
compiled code can also lack a position. These are designed fallback cases;
their frequency has not been measured.

The current schematic message has no position and calls this a type error:

```text
error: module error … type error: GOT slot table exhausted
```

## Alternatives

### A — allow an honest module-level fallback

Use a position when the locator finds one; otherwise identify the module
and capacity without inventing a line.

```clojure
(id "last") ; if no written origin is found, proposed diagnostic below
```

```text
error: module user is full: 1,024 slots in use (implementation limit)
```

The user knows which module is full, but may need to inspect its definitions
to find what consumed the slots. The example wording is illustrative; the
renderer reads the actual capacity.

### B — require the originating written form to remain identifiable

Every capacity refusal must identify the written form that required the
callable, including generated callables and publication failures.

```clojure
(id "last") ; on file.cl line 12: the originating use must be identified
```

```text
file.cl:12:1: error: module user is full: 1,024 slots in use (implementation limit)
```

This is a proposed origin policy, not an output the current design can
produce in every case. For a generated version, the user sees its triggering
use; for a generated constructor or method, the responsible declaration.
The compiler must preserve enough origin information through publication.

## Recommendation

The integration `design` role proposes A, which fits its planned locator.
`spec` offers no independent preference; B requires a revised design and
cost assessment before it can be scheduled.

## Trade-offs

| | A — module fallback | B — always locate the origin |
|---|---|---|
| For users | Some errors name only the full module | Every refusal points to the responsible source form |
| Compiler work | Error-presentation exception and planned renderer | Origin tracking for generated callables and publication, then locator changes |
| Risk | Less help finding the cause | Incorrect attribution if origin information is lost or mistaken |
| Fits this sprint | Yes, within planned capacity work | Unestablished; design and architecture sizing required |

A needs no extra interface, cache or binary-format change beyond the planned
capacity diagnostic. B's additional cross-stage interfaces, cache effects and
binary-interface effects have not been assessed. Neither alternative changes
the capacity limit itself.

## Further detail

- Evidence opened: [question record](../../../spec/appendix-d-open-questions.md#s130-q7-may-a-module-level-capacity-refusal-omit-a-position),
  [capacity design](../../../design/int/s130-src-defects.md#5-the-module-capacity-diagnostic),
  [architecture assessment](../../s130-architecture-review.md#38-row-mc-1-the-module-capacity-diagnostic),
  and [current position requirement](../../../repl/spec/05-error-presentation.md#51-error-format).
- MC-1 is the capacity-diagnostic migration. Its shared types and typecheck
  carriers change public interfaces but are not persisted; that row itself
  changes neither cache schema nor runtime ABI. Its failed-mint key can name
  an instance rather than a written definition. B goes beyond that approved row.
- Checkpoint: `cacc2f7a` plus Phase 2–3 working tree, checked 13 December 2026.
  The decision blocks fallback rendering and QA's generated-item evidence.
  `sprint` routes the ruling to `spec`, `arch`, integration `design` and `qa`.

## Verdict

Open.
