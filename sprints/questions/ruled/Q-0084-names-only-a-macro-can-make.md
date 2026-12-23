---
id: Q-0084
title: May a macro define a name that cannot be written in source?
status: ruled
owner: sprint
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree; the lost definition reproduced by `sprint` on three binaries, the lost implementation probed by typecheck `design`
record: "[Traits design, the method key (§3.1)](../../../design/typecheck/traits.md)"
blocks: how a silently lost definition is repaired; the crash first reported here does not depend on it
---

# May a macro define a name that cannot be written in source?

## Situation

The specification says what a symbol looks like (language §1.4). The reader
enforces it: `q$r` cannot be typed as a name. A macro builds symbols from
strings, and nothing checks those. The compiler itself uses `$` in its internal
names and hides every name that holds one.

## Complication

```clojure
(import [macros [*]])
(defmacro md [b]                        ; expands to (defn q$r [x] b)
  (SexpList (SCons (SexpSym "defn") (SCons (SexpSym "q$r")
    (SCons (SexpBracket (SCons (SexpSym "x") SNil)) (SCons b SNil))))))
(defmacro ck [a]                        ; expands to (q$r a)
  (SexpList (SCons (SexpSym "q$r") (SCons a SNil))))
(md (primitives/add-i64 x 6))
(ck 1)                                  ; 7
```

The definition is taken for an internal one and is left out of the saved file
without a message, so after a restart it is gone. In a related case a saved file
loses an `impl` the same way. With the name `qr` everything works.

## Alternatives

### A — a definition's name must be one that source can spell

```clojure
(md (primitives/add-i64 x 6))
; Error: `q$r` is not a valid name for a definition
```

The check applies to every definition, written or from a macro. Names made by
`x#` in a template are not affected.

### B — a macro may define any name

```clojure
(md (primitives/add-i64 x 6)) ; accepted, saved, and (ck 1) is 7 after a restart
```

Only other macros can refer to such a name. The compiler must then tell its own
names apart from the program's everywhere, not by `$`.

## Recommendation

A, recommended by `sprint` and typecheck `design`: one check closes the lost
definition, the lost `impl` and the name collisions, and no program gains from a name that
nobody can type.

## Trade-offs

| | A | B |
|---|---|---|
| For users | A macro that makes such a name gets an error where it is used | Any string can name a definition, reachable only through macros |
| Compiler work | Small, in one place | Medium to large: every place that recognises internal names by `$`, and the keys |
| Risk | A macro that does this today is refused; none in the standard library, examples or exemplar spells a `$` | Moderate: a missed place loses a definition |
| Interfaces and cache | None expected | Cache format probably changes |
| Fits this sprint | Yes | Doubtful |

## Further detail

- **The crash is separate.** Today the next start also crashes at `(ck 1)`. An
  earlier version of this question said that A repairs it. It does not: programs
  without such a name crash in the same way (binary design, section 29, cell
  MN1). Its repair is the same under either answer.
- **Specification:** language §1.4 for symbols, §9 for macros.
- **Not asked:** a `$` in the name of an entry file. It does no harm alone.

## Verdict

Ruled 2026-12-17, verbatim: "Q84: A"

A definition's name must be one that source can spell, whether the definition is
written or comes from a macro. Names made by `x#` in a template are not affected.
