---
id: Q-0003
title: Accept a string comparison primitive returning a negative, zero or positive integer?
status: open
owner: spec
sprint: 130
raised: 2026-12-13
checkpoint: cacc2f7a plus Phase 2–3 working tree; sources checked 2026-12-13
record: "[Appendix D S130-Q3a](../../../spec/appendix-d-open-questions.md#s130-q3a-what-name-and-result-contract-does-string-ordering-use); ACT-1120"
blocks: the primitive's Appendix A row, its cells, and `Ord String` in `stdlib/`
---

# Accept a string comparison primitive returning a negative, zero or positive integer?

## Situation

The user has already chosen whole-string ordering by Unicode scalar value.
A scalar is a Unicode character value; for example, `"a"` precedes `"b"`.
Compare the first differing scalar; a shorter proper prefix comes first.
There is no language-specific alphabet sorting or normalization (rewriting
visually equivalent text to one representation).

On 13 December 2026, the user ruled: "A - we need future spec sections for
string and numeric primitive types."

## Complication

The compiler currently offers string equality but no ordering primitive:

```clojure
(primitives/str-eq "apple" "banana") ;=> false
```

That result cannot distinguish “before” from “after”. The capability is
settled; the remaining decision is which callable comparison contract to
provide. All proposed names below are placeholders until accepted.

## Alternatives

### A — compare once, guarantee only the sign

Provide `primitives/str-compare`, returning a negative Int for before, zero
for equal, and a positive Int for after.

```clojure
(primitives/str-compare "apple" "banana") ;=> a negative Int
(primitives/str-compare "pear" "pear")    ;=> 0
(primitives/str-compare "b" "a")          ;=> a positive Int
(primitives/str-compare "" "a")           ;=> a negative Int
(primitives/str-compare "a" "ab")         ;=> a negative Int
```

One call distinguishes all three outcomes. Callers test the sign; depending
on exactly `-1` or `1` would be incorrect.

### B — compare once, guarantee exactly -1, 0 or 1

Provide the same name, with a fixed integer for each outcome.

```clojure
(primitives/str-compare "apple" "banana") ;=> -1
(primitives/str-compare "pear" "pear")    ;=> 0
(primitives/str-compare "b" "a")          ;=> 1
```

Callers may compare the result directly with `-1` or `1`; implementations
must preserve those exact values.

### C — provide a before predicate

Provide `primitives/str-lt?`, returning whether the first string precedes the second.

```clojure
(primitives/str-lt? "apple" "banana") ;=> true
(primitives/str-lt? "pear" "pear")    ;=> false
(primitives/str-lt? "b" "a")          ;=> false
```

This directly answers “before?”. Distinguishing equal from after takes
another comparison or the existing equality primitive.

## Recommendation

`spec` recommends A: it gives all three outcomes in one call and follows
the sign convention of Clojure's `compare`, consistent with the project's
library naming principle. This recommends a contract; it does not adopt it.

## Trade-offs

| | A — sign | B — exact integers | C — predicate |
|---|---|---|---|
| For users | One call; test sign | One call; equality on result is safe | Simple before test; another call for all outcomes |
| Compiler work | One primitive declaration and body | Same scope, canonical result values | Same scope, Boolean result |
| Risk | Callers may wrongly assume -1 | Stronger permanent result guarantee | Callers may confuse equal and after |
| Fits this sprint | Planned | Same planned surface | Same planned surface |

All choices belong in the primitives library beside string equality, with
fixture and standard-library consumers. They add no public Rust item or
platform binary-interface change. A cache version change is needed because
primitive slot assignments can move. The standard library's string-ordering
trait implementation waits for this contract.

## Further detail

- Evidence opened: [capability ruling and exact contract proposal](../../../spec/appendix-d-open-questions.md#s130-q3a-what-name-and-result-contract-does-string-ordering-use)
  and [architecture cost](../../s130-architecture-review.md#24-act-1120-a-primitive-that-orders-strings).
  The record checks Appendix A §A.3 and the stdlib plan §6.3.
- ACT-1120 is the primitive request; ACT-1146 separately carries future
  primitive-type specification sections. `Ord String` is the library consumer.
  Appendix A is a non-normative reference, not the capability's authority.
- A's proposed type is `(Fn [primitives/String primitives/String] primitives/Int)`;
  C returns `primitives/Bool`. Comparing UTF-8 bytes implements the settled
  scalar order; no scalar-decoding primitive is needed.
- Checkpoint: `cacc2f7a` plus Phase 2–3 working tree, checked 13 December 2026.
  After ruling, `spec` records the primitive row; `sprint` routes the exact
  contract to `arch`, `qa` and standard-library `dev` before implementation.

## Verdict

Open.
