---
id: Q-0080
title: Build the check on edited trait defaults in S130, now that it is larger than expected?
status: ruled
owner: sprint
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree; the five faults observed by typecheck `design` on `cranelisp-src229`
record: "[Typecheck design, a new default a live implementation could not inherit](../../../design/typecheck/traits.md#310-a-new-default-is-refused-when-a-live-implementation-could-not-inherit-it)"
blocks: whether the check is built before S130 closes; its failing test is already planned
---

# Build the check on edited trait defaults in S130, now that it is larger than expected?

## Situation

A trait method can have a default body, and an `impl` that does not write the
method inherits it. On 2026-12-17 you ruled, verbatim, "q68 a a70 b". The first
part says that a trait edit is refused when a loaded `impl` inherits the method
and could not use the new default. That rule is settled. Only the schedule is
asked here.

## Complication

The rule was put to you as work for S130. When designed, it proved medium and not
small. Without it, this is accepted:

```clojure
(deftrait R (present [self] 7))
(impl R primitives/Bool)
; later, at the prompt:
(deftrait R (present [self] (primitives/add-i64 self 1)))  ; accepted today
(present true)   ; 7, from the old default
; the next start refuses the saved file, and the session locks
```

`design` found five kinds of edit that do this. The compiler before S130 does it
too.

## Alternatives

### A — build it in S130

```clojure
(deftrait R (present [self] (primitives/add-i64 self 1)))
; refused: the implementation for Bool inherits present and could not inherit
; this one. The trait and its implementations are unchanged.
```

### B — carry it to S131 by name

S130 closes with a failing test for it. The edit is accepted as today, and the
file must be repaired by hand before the next start.

## Recommendation

A, recommended by `sprint`. The ruling is made, the design is ready, and the fault
leaves you with a file that does not load.

## Trade-offs

| | A — build now | B — carry |
|---|---|---|
| For users | A bad edit is refused when you make it | A bad edit locks the next start |
| Compiler work | Medium, in the type checker; no line estimate; eleven module tests | None now |
| Interfaces and cache | One record gains a fact, approved by `arch`: six interface lines added and two changed; no further cache step if it lands in S130 | The same later, with a cache step of its own |
| Risk | Moderate: a new trial step, only when a trait is re-entered | The known fault remains |
| Fits this sprint | Yes, late in the type checker's queue; S130 closes later | Yes |

## Further detail

- **Place in the queue:** next to last of the type checker's remaining steps.
- **Evidence:** cell RT2, grade B (S130 evidence delta, section 13.52).
- **Interface change:** row WI-1 in `design/arch/interfaces.md`.

## Verdict

Ruled 2026-12-17, verbatim: "Q80: A"

The check is built in S130.
