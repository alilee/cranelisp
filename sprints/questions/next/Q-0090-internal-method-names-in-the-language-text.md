---
id: Q-0090
title: Should the language specification describe the compiler's internal method names?
status: open
owner: sprint
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree; the text compared with the new names in source
record: "[Language §7.4.2](../../../spec/07-traits.md#742-name-mangling)"
blocks: nothing
---

# Should the language specification describe the compiler's internal method names?

## Situation

Language §7.4.2 says that a trait method call becomes an internal name such as
`Display.show$Int`, and gives a table of examples.

## Complication

That name does not tell apart two traits called `Display` from two modules.
Sprint 130 repaired this by adding the module, so the text is now out of date. A
program cannot write or observe these names, except in some error messages.

## Alternatives

### A — remove the internal names, and state the guarantee

> Implementations of different traits are distinct, also when the traits have
> the same name and the same method names.

### B — correct the table

```text
Display.show$Int   becomes   Display.fmt.show$primitives/Int   ; with the trait's module
```

## Recommendation

A, recommended by `sprint`: the guarantee is what a user relies on, and the
names can then change without changing the language.

## Trade-offs

| | A | B |
|---|---|---|
| For users | Nothing changes | Nothing changes |
| Compiler work | None | None |
| Risk | None | The text goes out of date again |
| Fits this sprint | Yes, text only | Yes, text only |

## Further detail

- The design documents keep the exact form of the names.

## Verdict

Open.
