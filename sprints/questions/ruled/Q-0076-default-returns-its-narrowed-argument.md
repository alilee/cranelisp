---
id: Q-0076
title: Does a default returning its narrowed argument promise the implementing type or Int?
status: ruled
owner: spec
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree
record: "[Default result design](../../../design/typecheck/traits.md#36-a-method-conforms-to-the-type-its-default-fixes)"
blocks: acceptance of the Sprint 130 check of an override against its default; override conformance and generic callers of a default returning its narrowed argument
---

# Does a default returning its narrowed argument promise the implementing type or Int?

## Situation

A default can require an `Int` argument. An override can accept another
implementing type while preserving the result the default independently fixes.
On 2026-12-17 the user selected that rule, verbatim, "q68 a a70 b".

```clojure
(deftrait Z (zz [self] (primitives/add-i64 self 1)))
(impl Z primitives/Bool (defn zz [x] 5)) ; accepted by the ruling
```

Here the addition itself returns `Int`, so the promised result is clear.

## Complication

This default instead returns its argument after using it in an addition:

```clojure
(deftrait Z
  (zz [self] (let [k (primitives/add-i64 self 1)] self)))
```

In an inherited body, `self` must be `Int`, so its result is also `Int`.
Without that argument requirement, the returned expression has the
implementing type. The text does not specify which relationship an override
must preserve, or which result a generic caller can promise.

## Alternatives

### A — preserve the relationship to the implementing type

The method promises to return the implementing type, even when its default
can only run for `Int`.

```clojure
(impl Z primitives/Bool (defn zz [x] x)) ; accepted
; instead: (impl Z primitives/Bool (defn zz [x] 5)) ; refused
(defn relay [:Z x] (zz x)) ; result has the same type as x
(relay true) ;=> true
```

Users may replace the body for another type while retaining its input/output
relationship.

### B — preserve the concrete result inferred from the whole body

The body fixes an `Int` result, including when that follows from narrowing
the returned argument.

```clojure
(impl Z primitives/Bool (defn zz [x] 5)) ; accepted
; instead: (impl Z primitives/Bool (defn zz [x] x)) ; refused
(defn relay [:Z x] (zz x)) ; result is Int for every Z
(relay true) ;=> 5
```

Users must return `Int` from every override, even though the returned
expression in the default is `self`.

## Recommendation

`spec` recommends A because it preserves the explicit relationship to `self`
while removing the argument requirement. The earlier ruling does not
explicitly choose this reading. `sprint` also recommends A.

## Trade-offs

| | A | B |
|---|---|---|
| For users | Returning self continues to mean returning the implementing type | Every override returns Int |
| Compiler work | Distinguish the result relationship from argument narrowing | Retain the inferred concrete result after removing the input restriction |
| Risk | Separating those facts must not discard independently concrete results | A use in a discarded local changes the promised result type |
| Fits this sprint | Yes: a second step in a check already scheduled, not sized apart | Yes: the simpler half of the same check, which is built first either way |

## Further detail

- [Language §7.1.5](../../../spec/07-traits.md#715-default-method-implementations): inference in the context of parameters, and the independently fixed result rule. It gives no definition deciding this example.
- [Language §5.4.5](../../../spec/05-definitions.md#545-implementation-semantics): override conformance refers to the same rule.
- [Language §7.8](../../../spec/07-traits.md#78-constrained-polymorphism-interaction): a generic caller may use a result determined without selecting the receiver; which result this body determines is the unresolved point.
- [Recorded rulings](../../archive/sprint-130.md): Q-0070 B, 2026-12-17.
- The linked design and its [generic-caller proposal](../../../design/typecheck/traits.md#38-a-caller-that-does-not-know-the-receiver-reads-what-the-default-fixes) choose A by separating argument requirements. That mechanism is a proposal, not an additional user ruling. No cargo or compiler probes ran for this reading.
- Next: `sprint` presents this question, then routes the ruling to `spec`, typecheck `design`, `qa` and `test`.

## Verdict

Ruled 2026-12-17, verbatim: "Q76: A"

An override keeps the relationship to the implementing type when the default returns `self`, even if its body runs only for one type.
