---
id: Q-0083
title: Should the language specification state the compiler's internal function names?
status: withdrawn
owner: sprint
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree; specification text read; a dollar sign in a name refused by a probe of today's build
record: "[Language §7.4.2](../../../spec/07-traits.md#742-name-mangling)"
blocks: nothing in Sprint 130; the specification text is inaccurate until it is ruled
---

# Should the language specification state the compiler's internal function names?

## Situation

The specification gives the internal name under which a compiled method or
overload is stored, as `Display.show$Int` for `show` on an `Int`. A program
cannot write such a name: `$` is not allowed in names.

## Complication

The stated form for methods is already out of date: the compiler writes
`Display.show$primitives/Int`. It is also about to change again. Two traits of
one short name in different modules collide under it, and the repair adds the
trait's module. Each such change makes the specification wrong, with no effect
on any program.

## Alternatives

### A — the specification states the behaviour only

```clojure
(a/zz 1) ; calls the method of a's trait Z
(b/zz 1) ; calls the method of b's trait Z, even for the same type
```

It says that each trait, method and type selects its own implementation. The
names move to the compiler's design documents.

### B — the specification keeps the names, corrected

```text
(a/zz 1)   Z.zz$primitives/Int$a
(b/zz 1)   Z.zz$primitives/Int$b
```

## Recommendation

A, recommended by `sprint`: the names cannot be used in a program, and the
repair shows that they change for reasons of the compiler's own.

## Trade-offs

| | A | B |
|---|---|---|
| For users | A shorter specification that says what they can observe | The names that show in some messages and in `/clif` are explained there |
| Compiler work | None | None |
| Risk | None known | The text goes stale again at the next change |
| Interfaces and cache | None | None |
| Fits this sprint | Yes, `spec` only | Yes, `spec` only |

## Further detail

- **Sections:** language §7.4.2 for methods; the overload names in §4 and §5
  follow the same answer.
- **The repair itself** does not wait for this: architecture row TK-1.

## Verdict

Withdrawn 2026-12-22 by `sprint`, unanswered. It asks the same as [Q-0090](../next/Q-0090-internal-method-names-in-the-language-text.md), which stays.
