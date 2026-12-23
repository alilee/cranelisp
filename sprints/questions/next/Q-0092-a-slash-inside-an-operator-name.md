---
id: Q-0092
title: May an operator name contain `/`?
status: open
owner: sprint
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree; today's results run by `sprint` on the newest build
record: "[Definition names, section 7.7](../../../design/frontend/binder-head-reject.md)"
blocks: finding DN7, grade C, which Sprint 130 carries until this is answered
---

# May an operator name contain `/`?

## Situation

An operator name is made of characters such as `+`, `<` and `/`. The
specification does not exclude `/` beside others, so `+/+` is a name.

`/` also separates a module from a name, as in `a.b/c`.

## Complication

The compiler cuts every name at its first `/`:

```clojure
(defn +/+ [] 7)
; Error: '+/+' is a qualified name ... write '+'
```

A name that ends in `/` is worse: it is accepted, and cannot be called.

```clojure
(defn +/ [] 6)   ; accepted
(+/)             ; Error: module '+' ... not found
```

`/` alone works.

## Alternatives

### A — no `/` in an operator name, except `/` itself

```clojure
(defn +/+ [] 7)
; Error: an operator name cannot contain `/`    ; placeholder wording
```

### B — allow it

```clojure
(defn +/+ [] 7)
(+/+)            ;=> 7
```

## Recommendation

A, recommended by `sprint`: `/` then has one meaning, and no program in the
project uses such a name.

## Trade-offs

| | A | B |
|---|---|---|
| For users | A few rare names are not available | All operator names work |
| Compiler work | One message | About 35 places in six crates that cut a name at `/` |
| Risk | Low | Moderate |
| Interfaces and cache | None | One public function in the shared types |
| Fits this sprint | Yes | No, S131 |

## Further detail

- **Specification:** language §1.4.2.

## Verdict

Open.
