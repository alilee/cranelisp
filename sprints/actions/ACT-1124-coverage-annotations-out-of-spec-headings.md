---
id: ACT-1124
title: Move coverage annotations out of spec headings
status: open
priority: advisory
from: sprint
to: qa
sprint: 127
filed_at: 2026-12-05
refers_to:
  - AGENTS.md
  - tests/plan/spec_coverage_reconcile.py
  - spec/08-modules.md
  - standing-documents.toml
---

## Request

The user asked on 2026-12-05 for the traceability annotations to move out of
spec headings: "the test coverage [...] information in spec headings is very
distracting especially when voluminous. could they be moved into something
just after the heading and suppressed in the md display (<!-- or something)?"
The user then said: "let's do the annotation change in the right phase. add
the action."

Today the annotations (`[Tested …]`, `[Tested+Neg …]`, `[S{M}]`, cleared
markers) sit in the heading text of `spec/` and `repl/spec/`, roughly 1,200 of
them. A heading's link anchor is derived from its full text, so every
coverage change also renames the anchor and breaks inbound links.

`qa` owns the annotation band and decides the representation with `spec`
(root `AGENTS.md` §Requirements/Test Traceability). The outcome is:
- headings that carry only their number and title;
- coverage held next to the heading, hidden when the Markdown is rendered;
- the reconcile script, the document checker's citation validation and the
  root `AGENTS.md` convention agreeing with the new form.

Scheduled for the S127 clean-up step. `spec` owns the prose around the
annotations, `test` owns any change to the reconcile tooling, and the root
`AGENTS.md` convention changes with the user's approval.

## Completion evidence

- No spec or REPL-spec heading carries a coverage annotation.
- `tests/plan/spec_coverage_reconcile.py` reports the same covered,
  uncovered and cleared counts before and after the move.
- The document checker still validates the test citations in the new form,
  shown by planting a dead citation and seeing it reported.
- Root `AGENTS.md` describes the new form.
