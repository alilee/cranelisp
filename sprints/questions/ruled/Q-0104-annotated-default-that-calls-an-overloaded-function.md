---
id: Q-0104
title: May an annotated trait default call an overloaded function on `self`?
status: withdrawn
owner: sprint
sprint: 130
raised: 2026-12-22
checkpoint: cacc2f7a plus Sprint 130 working tree; every result below run by `sprint` 2026-12-22 on the newest saved build
record: "[Language §7.1.5](../../../spec/07-traits.md)"
blocks: the wording in Q-0100, change 1
---

# May an annotated trait default call an overloaded function on `self`?

This is the one case left from Q-0088.

## Situation

### What the specification asks of a default

A trait may give a method a default body, which each `impl` can inherit. The
method's result type must be determined in the `deftrait` itself, by inference
or by an annotation on the body (language §7.1 and §7.1.5). A caller can then
rely on the type without knowing which `impl` it will meet.

### What you have ruled

- On defaults in general, 2026-12-17: "I think the trait should be able to
  unambiguously determine the types, either by inference or type annotation."
- On a default that calls an overloaded function, 2026-12-18: "I think it's
  overloaded and consequently makes (size self) ambiguous for the default in the
  trait."

The second is built. An overloaded function's clause is chosen by its
argument's type, and `self` has no type in the trait:

```clojure
(defn size ([:Int x] x) ([:String s] 99))
(deftrait Sized (sz [self] (size self)))
; Error: … its default `sz` calls `size`, whose clause would be chosen by the
;        implementing type, so the trait cannot choose it …
```

## Complication

The two rulings meet when the default is annotated:

```clojure
(deftrait Sized (sz [self] :Int (size self)))
```

The annotation determines the type, as the first ruling asks. The trait still
cannot choose the clause, which was the reason for the second.

**What the compiler does today: accepts it.** Each `impl` that inherits the
default chooses the clause for its own type:

| Entered | Result |
|---|---|
| `(impl Sized Int)`, then `(sz 7)` | `7` |
| `(impl Sized String)`, then `(sz "ab")` | `99` |
| `(impl Sized Bool)`, which `size` has no clause for | Refused at the `impl`: "no matching signature for 'size'" |
| The same trait, if the `String` clause returned a `String` | Refused at that `impl`: "expected String, got Int" |

**A trait method in the same place is accepted without an annotation.** If
`size` is a method of a trait, `(sz [self] (size self))` is accepted, each
`impl` finds its own `size`, and `(impl Sized Bool)` is refused at the `impl` for
want of one. The trait does not choose there either. What differs is that a
trait method declares its result type and an overloaded function does not.

**The specification's model points one way.** A default is "a per-impl template"
(§7.1.5): the trait fixes the method's result type, and everything else in the
body is judged for each `impl` that inherits it. The newest build treats every
other need of a default that way:

| What the default needs | Judged |
|---|---|
| `self` to be one type, `(add-i64 self 1)` | At the `impl`: "expected Int, got String" |
| `self` to have another trait, `(sh self)` | At the `impl`: "no impl of trait Sh" |
| The trait's associated type to be `String` | At the `impl`, when annotated |
| A clause of an overloaded function for `self`, when annotated | At the `impl` |

## Alternatives

### A — refused, annotated or not

A default may never let `self` choose an overloaded function's clause. Write
the method in each `impl`, or make `size` a trait method.

### B — accepted when annotated

The annotation supplies the one thing the trait lacked, the result type. Each
`impl` chooses the clause, as it does for a trait method. A type without a
fitting clause is refused at its `impl`, and may write `sz` itself.

## Recommendation

B, recommended by `sprint` (revised 2026-12-22; it recommended A before). It
is what the template model gives, follows your first ruling, and keeps one repair
for every undetermined default: annotate it. Your second
ruling still holds for the default without an annotation.

**Against B:** your reason was that the trait cannot choose the clause, and an
annotation does not change that. The answer is that the trait never chooses such
things for a default; it only promises the result type.

## Trade-offs

| | A | B |
|---|---|---|
| For users | One simple rule, one more thing refused | Annotation repairs this case like the others |
| When a type does not fit | Not applicable | Found at the `impl`, not at the `deftrait` |
| Compiler work | Remove a switch; six unit tests and four end-to-end tests change | None: it is built |
| Risk | Low | Low |
| Fits this sprint | Yes | Yes |

## Further detail

- **The error message** for the default without an annotation suggests other
  repairs. Under B it should also name the annotation.
- **Wording:** Q-0100's change 1 gains "unless the body is annotated" under B.
- **The switch** is `ANNOTATED_OVERLOAD_ACCEPTED` in the type checker, now true.
- **Design:** [traits design, section 2](../../../design/typecheck/traits.md).

## Verdict

Withdrawn 2026-12-22 by `sprint`, unanswered: [Q-0106](../ruled/Q-0106-must-a-trait-default-state-its-result-type.md) asks the wider question and settles this case with it.
