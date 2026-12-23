---
id: ACT-1154
title: Put typecheck's text-only hash-map iterations in a total order
status: open
priority: normal
from: sprint
to: dev
sprint: 131
filed_at: 2026-12-19
refers_to:
  - design/typecheck/traits.md §7.0.11
  - tests/plan/s130-evidence-delta.md §13.214
---

# Put typecheck's text-only hash-map iterations in a total order

## Request

Typecheck `dev` puts the seven hash-map iteration sites into a total order. These are the sites whose order can change a message's text but not a verdict. They are listed in traits design §7.0.11, under "Review of step 12, two corrections".

## Context

- **Where the list came from:** S130's ND1 defect showed that iterating a hash map could decide a verdict. `design` then surveyed typecheck by reading the code and found 12 sites, plus 4 that affect only how fresh variables are numbered.
- **Fixed in S130:** ND1's site and four others that can reach a verdict or choose which mismatch is reported.
- **What is left:** the seven text-only sites, carried here. Meanwhile the replays, run twice on the same binary and compared, measure them; a varying text shows up as a differing row, which is grade D.
- **Added 2026-12-23, by `review`:** two sorted sites still have ties, which can vary a text and not a verdict: `bounds_on` in `program/drain.rs` sorts by the variable after substitution (add the original variable to the key), and `retain_body_constraints` in `traits/default_type.rs` can fill one variable's list in map order. In the same pass, remove the unused `ordinal` parameter of `close_binding` in `traits/impl_check.rs`.
- **Option, not adopted:** a crate-wide lint that refuses hash-map iteration and allows each remaining site by name. This would make the property structural. It is a build-standard question, and the project currently declines that standard.

## Done when

- Each of the nine sites iterates in a total order, and a row or plant shows the text is fixed.

or

- `qa` records why a site needs no order, and this action closes.
