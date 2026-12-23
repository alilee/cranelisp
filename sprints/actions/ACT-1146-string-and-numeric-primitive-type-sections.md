---
id: ACT-1146
title: Specify the string and numeric primitive types in their own sections
status: deferred
priority: recommended
from: sprint
to: spec
sprint: 130
filed_at: 2026-12-13
refers_to:
  - spec/03-types.md §3.1
  - spec/appendix-a-builtins.md
  - spec/appendix-d-open-questions.md
---

## Request

The user ruled S130-Q3 (ACT-1120) option A on 2026-12-13, verbatim: "A - we
need future spec sections for string and numeric primitive types." The ruling's
primitive is S130 work. This action carries the second half: the language
specification gains a section for the string primitive type and one for the
numeric primitive types, stating each type's value model and the operations
the language guarantees on it. Today the value model sits in §3.1's table and
the operations in Appendix A, which is a non-normative reference.

`spec` frames the structure and any normative question for the user before
writing; `qa` re-reads the traceability band of every moved statement.

## Completion evidence

- The two sections exist, are linked from `spec/index.md`, and state the value
  model and guaranteed operations of `String` and the numeric types.
- Every normative statement moved into them keeps or regains its coverage
  annotation, and no statement is stated in two places.
