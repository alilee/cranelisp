---
id: Q-0082
title: May another trait's implementation fix the result every override must return?
status: ruled
owner: sprint
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree; the restart lock of the related case reproduced by `sprint`, this case probed by typecheck `design`
record: "[Traits design, the type a default fixes (§3.6)](../../../design/typecheck/traits.md)"
blocks: acceptance of the Sprint 130 check of an override against its default
---

# May another trait's implementation fix the result every override must return?

## Situation

You ruled (Q-0070 B) that an override keeps the result type the trait's default
fixes. A default may call a method of another trait. When that method declares
its result, the specification already decides: the default fixes that type,
whatever implementations exist.

## Complication

The other method's result may instead be the other trait's own type parameter,
which each implementation chooses:

```clojure
(deftrait (E [a]) (el [self] a))
(deftrait R (pr [self] (el 3)))           ; what does this promise?
(impl R primitives/Bool (defn pr [x] 5))
(impl E primitives/Int (defn el [x] "i")) ; el on an Int gives a String
```

The specification says a default fixes no result "that remains dependent on the
selected impl". It does not say whether `(el 3)` is such a result once `E` has an
implementation for `Int`. Today's build accepts all four lines and then refuses
the saved file at the next start.

## Alternatives

### A — only declarations fix a result

```clojure
(impl R primitives/Bool (defn pr [x] 5))   ; accepted, before or after E's impl
(impl R primitives/Char (defn pr [x] "c")) ; accepted too
```

The trait `R` then promises no common result type. A trait that wants one
declares it: `(pr [self] primitives/String)`.

### B — an existing implementation can fix it

```clojure
(impl E primitives/Int (defn el [x] "i"))
(impl R primitives/Bool (defn pr [x] 5))   ; refused: pr must return String
```

In the other order the override is accepted first. A further rule is then
needed: either `(impl E primitives/Int …)` is refused because of an override of
an unrelated trait, or it makes that override invalid.

## Recommendation

A, recommended by `sprint` and typecheck `design`: a trait's promise can be read
from declarations, and does not change when someone implements another trait.

## Trade-offs

| | A | B |
|---|---|---|
| For users | The verdict on an override never depends on other implementations or on order | Overrides agree with what the default really returns, once the implementation exists |
| Compiler work | Small to medium; designed | Medium, with a second rule to design |
| Risk | Low: generic callers get no fixed result here | Higher: adding an implementation can break another trait's |
| Interfaces and cache | None | Not designed |
| Fits this sprint | Yes | Doubtful |

## Further detail

- **Not asked:** a default that calls a method with a declared result, as
  `(sh 3)` where `sh` returns `String`. It fixes `String` under either answer;
  today's build gets this wrong and is being repaired.
- **Specification:** language §7.1.5 and §7.3.
- **Design:** traits §3.6, "No implementation is consulted", row DF8.

## Verdict

Ruled 2026-12-17, verbatim: "Q82: it seems that E is ambiguous, and R even more so. I think the trait should be able to unambiguously determine the types, either by inference or type annotation."

Neither A nor B as written. Read by `sprint`; the user confirmed the second point
the same day, verbatim: "keep E legal".

- The declaration of `R` is refused: nothing in it determines what `pr` returns.
  Either annotation repairs it: `(pr [self] :primitives/String (el 3))`, or a
  type parameter of the trait, `(deftrait (R [a]) (pr [self] :a (el self)))`.
- `E` stays legal: its result is its own declared parameter, which each
  implementation fixes (the associated types of Q-0078).
