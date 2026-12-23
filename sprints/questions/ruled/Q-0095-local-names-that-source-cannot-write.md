---
id: Q-0095
title: Should a local name that source cannot write be refused too?
status: withdrawn
owner: sprint
sprint: 130
raised: 2026-12-18
checkpoint: cacc2f7a plus Sprint 130 working tree; both programs run by `sprint` on the newest build
record: "[Definition names, section 7.8](../../../design/frontend/binder-head-reject.md)"
blocks: nothing
---

# Should a local name that source cannot write be refused too?

## Situation

Your ruling on Q-0084 refuses a definition whose name source cannot write
(language §1.4.9). It speaks of definitions only.

## Complication

A macro can still produce such a name for a parameter or a `let`:

```clojure
(defmacro mk []
  `(defn h [~(macros/SexpSym "q$r")] ~(macros/SexpSym "q$r")))
(mk)
(h 4)        ;=> 4
```

It works, and nothing outside `h` can see the name. One such program gave a
wrong answer, because it built a name that the compiler used for itself; that
is repaired in the compiler, whatever the answer here.

## Alternatives

### A — leave local names alone

Nothing changes.

### B — refuse them, as for definitions

```clojure
(mk)
; Error: `q$r` is not a valid name for a parameter ...    ; placeholder wording
```

## Recommendation

A, recommended by `sprint`: no other wrong result is known, and a local name is
never typed by a user of the macro.

## Trade-offs

| | A | B |
|---|---|---|
| For users | None | One rule for all names |
| Compiler work | None | About 25 lines |
| Risk | Low | Low |
| Interfaces and cache | None | None |
| Fits this sprint | Yes | Yes, after the repair |

## Further detail

- Names made with `x#` are accepted under both answers.

## Verdict

Withdrawn 2026-12-22 by `sprint`, unanswered. No change is wanted: local names stay as they are. No program is known to go wrong.
