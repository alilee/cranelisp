---
id: Q-0075
title: May an override avoid a default's requirement on the trait's associated type?
status: withdrawn
owner: spec
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree
record: "[Default conformance design](../../../design/typecheck/traits.md#36-a-method-conforms-to-the-type-its-default-fixes)"
blocks: conformance checking when a default constrains an associated type through another method's result
---

# May an override avoid a default's requirement on the trait's associated type?

## Situation

A trait can declare a type variable whose type each implementation chooses.
Here `a` is that associated type: `el` returns it. A default may call another
method of its trait.

```clojure
(deftrait (E [a])
  (el [self] a)
  (ez [self] (primitives/add-i64 (el self) 1)))
```

The default for `ez` needs `el` to return `Int`, and itself returns `Int`.
The implementing type need not be `Int`.

## Complication

```clojure
(impl E primitives/Bool
  (defn el [x] "s")
  (defn ez [x] 5))
```

This implementation chooses `String` for `a` and overrides `ez` with an
`Int` result. The existing rule frees an override from the default body's
argument requirements. It does not say whether that includes a requirement
on another method's result. The requirement is on `a`, not on any argument
of `ez`.

On 2026-12-17 the user ruled, verbatim, "q68 a a70 b". The recorded result
rule preserves a default's independently fixed result while freeing an
override from its argument requirements. Neither that wording nor the shared
binding rule explicitly settles this case.

## Alternatives

### A — overriding removes this requirement too

Only an implementation that inherits `ez` must choose `Int` for `a`.

```clojure
(impl E primitives/Bool (defn el [x] "s") (defn ez [x] 5))
; accepted: a is String; ez returns Int
(ez true) ;=> 5
```

Users can implement the trait with a different associated type by overriding
the default. The default still fixes `ez`'s result as `Int`.

### B — the associated-type requirement survives overriding

The default fixes `a` to `Int` for every implementation, including overrides.

```clojure
(impl E primitives/Bool (defn el [x] "s") (defn ez [x] 5))
; refused: el chooses String but the default requires a to be Int
(impl E primitives/Bool (defn el [x] 3) (defn ez [x] 5))
; accepted
```

Users must choose `Int` for `a` or change the trait, even when replacing `ez`.

## Recommendation

`spec` recommends A for consistency with defaults imposing requirements on
their inheritors. This is a proposal, not an interpretation already authorized.
`sprint` also recommends A.

## Trade-offs

| | A | B |
|---|---|---|
| For users | Overrides permit other associated types | A default restricts all associated bindings |
| Compiler work | Exclude this requirement from override conformance | Retain it during shared-binding conformance |
| Risk | Must still enforce the fixed Int result | Could surprise users who replaced the default |
| Fits this sprint | Yes: the compiler accepts this today, and nothing is built for it | Not sized; a new check |

## Further detail

- [Language §7.1.5](../../../spec/07-traits.md#715-default-method-implementations): per-impl defaults, argument requirements and independently fixed results. Both alternatives preserve the `Int` result; an override returning `String` is refused.
- [Language §7.3.6](../../../spec/07-traits.md#736-inline-constraints-on-type-arguments): explicit methods and inherited templates share one binding; it does not say an overridden template contributes a binding requirement.
- [Recorded rulings](../../archive/sprint-130.md): Q-0070 B, 2026-12-17. The user's quoted selection is preserved above; the question files have already been removed after transcription.
- The linked design flags this exact case as undecided. Its implementation observations are leads, not language authority. This reading ran no cargo or compiler probes.
- Next: `sprint` presents this question, then routes the ruling to `spec`, typecheck `design`, `qa` and `test`.

## Verdict

Withdrawn 2026-12-22 by `sprint`, unanswered. Settled by your ruling on [Q-0106](Q-0106-must-a-trait-default-state-its-result-type.md), as `sprint` reads it: what a default's body needs is judged where the default is inherited. An override owes only the result type. That is A.
