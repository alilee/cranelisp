---
id: Q-0106
title: Must a trait's default method state its result type?
status: ruled
owner: sprint
sprint: 130
raised: 2026-12-22
checkpoint: cacc2f7a plus Sprint 130 working tree; every result below run by `sprint` 2026-12-22 on the newest saved build unless it says otherwise
record: "[Language §7.1.5](../../../spec/07-traits.md)"
blocks: what is done about defect AD1, grade C; replaces Q-0104
---

# Must a trait's default method state its result type?

We could not make the present requirement work reliably, so this asks whether
it is worth having.

## Situation

A trait method without a default must state its result type. A method with a
default may leave it out, and the compiler works it out from the body:

```clojure
(deftrait T (m [self]))                  ; refused: no result type
(deftrait T (m [self] Int))              ; the result type
(deftrait T (m [self] :Int 5))           ; a default that states it
(deftrait T (m [self] 5))                ; a default that does not; Int is inferred
```

The last form follows your ruling on Q-0082: the trait should determine the
types "either by inference or type annotation".

## Complication

In a `defn`, inference sees everything it needs. In a default it does not:
`self` has no type yet, and neither has the trait's associated type. The
compiler has to guess which clashes in the body matter now and which belong to a
later `impl`.

```clojure
(deftrait (P [a])
  (w1 [self :a y] Int)
  (w2 [self] (w1 self "s")))     ; plainly an Int
```

- **As it stood,** this is refused, because `"s"` fixes `a` to `String`. That is
  defect AD1. The oldest build of this sprint accepted it.
- **A repair built today** accepted it. Review then found four other defaults it
  reads wrongly, so that a correct `impl` is refused and a wrong one accepted. One
  of the four was right before the repair. The repair is being taken out.
- **The designer now has a second rule.** It would refuse a default that works
  today, `(w2 [self] (ss self))` where `ss` returns its own argument.

**Writing the type avoids all of it.** Every one of these defaults is accepted
once it states its result, in every case the designer ran. The compiler then
has nothing to infer, and each `impl` checks the body with its own types.

The code that does this inference is 1,219 lines, with 2,153 lines of tests, and
is new in this sprint.

## Alternatives

### A — a default always states its result type

```clojure
(!= [a b] :Bool (not (= a b)))
; without it: Error: default `!=` must state its result type, as `:Bool (…)`
```

- One rule: every trait method states its result, with or without a default.
- What a default needs is judged at each `impl` that inherits it.
- That includes a call on `self` to an overloaded function, the case Q-0104
  asked about: `(sz [self] :Int (size self))` is accepted, and an `impl` for a
  type that `size` has no clause for is refused.

### B — inferred when the body is plain, stated otherwise

The body is read once, with `self` as an unknown type. If anything in it clashes
with that, the compiler asks for the type instead of guessing.

- `(!= [a b] (not (= a b)))` stays as it is. `w2` above must state its type.
- Q-0104's case is accepted when stated, as in A.

### C — always inferred when it can be, as now

`w2` is a defect to repair, in Sprint 131, by the second rule.

## Recommendation

A, recommended by `sprint`. A trait is a promise to its callers and to everyone
who implements it, and the result type is the part of the promise that a
default leaves unsaid. The standard library already states it on all four of its
defaults.

**Against A:** it changes your Q-0082 ruling, and it makes `!=` longer for a
type that anyone can see. B keeps both. Its price is that you learn by trial
which bodies are plain, and the compiler keeps a reading that can still be wrong.

## Trade-offs

| | A | B | C |
|---|---|---|---|
| For users | Always write it | Write it when asked | Rarely write it |
| Can the compiler read it wrongly? | No: nothing is read | Less likely; the rule is not designed | Yes, on this sprint's record |
| Compiler work | Remove the inference and its tests | Replace it by something smaller; not sized | One more rule, one more review |
| Programs that change | Examples 20 and 26 and their shared library, the traits guide, and tests not yet counted | Tests not yet counted | None in the libraries |
| Fits Sprint 130 | No: first in Sprint 131. Meanwhile AD1 stops being a defect, since the program is meant to be refused | The same | AD1 is carried as a regression |

## Further detail

- **Other languages:** Haskell and Rust require the type of every trait method,
  and infer nothing from a default.
- **If you choose A or B,** Q-0100's wording for §7.1.5 is written again, shorter,
  and three smaller open points about inferred defaults disappear.
- **Two faults remain until the inference goes:** in a rare default, an override of
  the wrong type is accepted, as before this sprint; and one valid program gives
  an internal error at compile time. Stating the type avoids both. Each keeps a
  failing test.

## Verdict

Ruled 2026-12-22, verbatim:

> Q106: type inference for a default should be local to the trait default function, not across, and should be unambiguous. The types should be self, associated or another type by simple inference using external reference points. If it can't be determined from that the deftrait is in error.

This is B, with the rule for "plain" given. `sprint`'s reading, for the user to
correct:

- **What is inferred is the result type only.** It is `self`, the trait's
  associated type, or another type read from outside the default: a literal, a
  written type, or the declared result of a function or trait method.
- **Local:** a default does not take its result from another default of the trait
  that has not stated its own.
- **Unambiguous:** if the body gives two answers, or none, the `deftrait` is in
  error and the message asks for the type.
- **A stated type is always enough.** What else the body needs is judged at each
  `impl`. That settles Q-0104's case: `(sz [self] :Int (size self))` is accepted.

| Default | Under the rule | Newest saved build, 2026-12-22 |
|---|---|---|
| `(m [self] self)` | Accepted, `self` | Accepted |
| `(m [self] (el self))`, `el` declared to return `a` | Accepted, `a` | Accepted |
| `(ne [a b] (if (eq a b) false true))` | Accepted, `Bool` | Accepted |
| `(w2 [self] (w1 self "s"))`, `w1` declared `Int` (AD1) | Accepted, `Int`; an `impl` whose `a` is not `String` is refused if it inherits | **Refused** |
| `(m2 [self] (m1 self))`, where `m1` is a default with no stated type | In error | **Accepted** |
| `(m [self] (if true self 5))` | In error | Refused |
| Two defaults that only call each other | In error | Refused |

AD1 therefore remains a defect. Its cell fails as it should, and Sprint 131
builds the rule in place of the present inference.
