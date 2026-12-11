---
id: ACT-1131
title: A pattern constructor's name has no span, so its diagnostic column is derived
status: open
priority: advisory
from: arch
to: design
sprint: 127
filed_at: 2026-12-09
refers_to:
  - design/typecheck/traits.md
  - crates/cranelisp-typecheck/src/program/order.rs
---

## Request

An accepted residual, carried from S127 by `arch`.

The S127-Q6 declaration check reports an undefined constructor in a default
body's pattern (spec §7.1.5). `Pattern::Constructor` carries only the
pattern's span, so typecheck derives the name's column. A space or comment
after `(` shifts the reported column. The refusal and the message are
unaffected. [Design typecheck traits §4.1](../../design/typecheck/traits.md)
records the limitation.

`arch` declined the fix in S127. `Pattern` is serialised, so the field is
a public change and a persisted-shape change, it would need a cache-schema
step, and about nine non-test sites name the variant's fields exhaustively.
That cost is late in the sprint for a cosmetic column.

## Resolution

When this is scheduled, `arch` reviews the delta as its own row:

- `name_span: Span` on `cranelisp_types::Pattern::Constructor`;
- the frontend's pattern builder fills it from the name token;
- typecheck's `free_references` reads it;
- synthesised patterns carry `Span::SYNTHETIC`.

**Falsifier.** A reported column that is off by the whitespace or comment
after `(`.

**Trigger.** A second consumer needs the constructor name's span, or a user
reports the misplaced column.
