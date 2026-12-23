---
id: Q-0094
title: May a method body need a trait that its implementation does not mention?
status: withdrawn
owner: sprint
sprint: 130
raised: 2026-12-18
checkpoint: cacc2f7a plus Sprint 130 working tree; every result run by `sprint` on the build after the trait requirement fix
record: "[Typecheck design, traits section 3.11](../../../design/typecheck/traits.md)"
blocks: nothing in Sprint 130; the compiler keeps today's behaviour until this is answered
---

# May a method body need a trait that its implementation does not mention?

## Situation

```clojure
(deftype (Box a) (Bx [:a v]))
;; E is implemented for Int and Bool, F for Int only
(impl E (Box :E a)
  (defn ee [x] (match x [(Bx v) (ff v)])))   ; needs F, says only E
```

## Complication

The implementation says that it applies to every `Box` of a type with `E`. Its
body also needs `F`. The specification does not say where that is an error.
Language §7.3.5 says that the body "must work for every type admitted by the
target and its constraints", and requires a refusal only when a body forces one
particular type. Language §7.8.2 treats written and inferred requirements alike.

Today the implementation is accepted and the call is judged:

```clojure
(ee (Bx 3))      ;=> 7
(ee (Bx true))   ; Error: no impl of trait user/F for type Bool
```

## Alternatives

### A — the call is judged, as today

The body's need is added to what the implementation requires, as for an ordinary
function: `(defn h [:E v] (ff v))` is accepted today and needs both.

### B — the implementation is refused

```clojure
(impl E (Box :E a) …)      ; Error: the body needs F, which the target does not state
```

The author must then state both, which the language cannot write today:
`(Box :E :F a)` is a parse error.

## Recommendation

A, recommended by `sprint`: functions already work this way, no wrong program
runs, and B would refuse valid programs that cannot be rewritten.

## Trade-offs

| | A | B |
|---|---|---|
| For users | The requirement is seen at the call, or by reading the body | The implementation's first line tells the whole requirement |
| Compiler work | None; one sentence in the specification | A new check, and a way to write two bounds |
| Risk | Low | Moderate |
| Interfaces and cache | None | Not sized |
| Fits this sprint | Yes | No |

## Further detail

- No implementation in the standard library, the examples or the user
  documentation would be refused under B, by reading.
- The compile-time correction BN3 is right under both answers.

## Verdict

Withdrawn 2026-12-22 by `sprint`, unanswered. No change is wanted: a method body's needs are judged at the call, as for a function. `spec` may propose one clarifying sentence with its next edit of §7.3.5.
