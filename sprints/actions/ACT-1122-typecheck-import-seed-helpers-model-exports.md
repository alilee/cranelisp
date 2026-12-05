---
id: ACT-1122
title: Typecheck import seed helpers install exports
status: open
priority: advisory
from: sprint
to: dev
filed_at: 2026-12-04
refers_to:
  - tests/plan/s126-evidence-delta.md
  - crates/cranelisp-typecheck/src/program/test_support.rs
  - crates/cranelisp-typecheck/src/checker/tests.rs
---

## Request

Narrow-deployed to `cranelisp-typecheck`. The fixture helpers
`seed_specific_import` and `seed_glob_import` install public exposures. Under
the S126 ruling, a public exposure is an export. The helpers' comments say they
mirror an import, which `src/imports.rs` installs as a private exposure. One
copy is in `program/test_support.rs` and one in `checker/tests.rs`.

`qa` found that no current cell depends on the difference (evidence plan §33).
A later cell asserting reach through the module's own qualifier could still
pass only because the fixture exported the name.

Grade D, outside the focus module. Change the helpers to seed private
exposures, fold the duplicate into the shared helper, run the typecheck tier,
and attribute every cell that flips.

## Completion evidence

- The helpers install private exposures, and only one copy remains.
- The typecheck tier passes, or each cell that flipped is attributed.
