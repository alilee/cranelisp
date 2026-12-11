---
id: ACT-1133
title: The REPL-only refusal does not say which import reached the runner
status: open
priority: advisory
from: qa
to: dev
sprint: 127
filed_at: 2026-12-10
refers_to:
  - stdlib/test-runner.cl
  - tests/stdlib_conformance.rs
  - tests/plan/s127-evidence-delta.md
---

## Request

A usability finding, not a defect. Under `--run` and `--link` a program that
reaches `test-runner` is refused, as the user's ruling of 2026-12-09 intends.
The diagnostic is located in `stdlib/test-runner.cl` and names
`test-runner/run-all` and `discover-tests`
(`tests/stdlib_conformance.rs::entry_importing_the_runner_module_refused_neg`
shows the text). It does not name the user's module whose import reached the
runner.

When the entry imports the runner directly the cause is plain. When it
reaches it through another module, such as the scratch module the ruling's
pattern uses, the user is shown a library file and nothing of theirs. The
pattern depends on the entry's graph staying clear of that module, so the
import that broke it is the useful fact.

Spec §8.5.4 item 5 asks for the failed module and its underlying error, which
this diagnostic gives; nothing here is nonconforming
([evidence delta §19.63](../../tests/plan/s127-evidence-delta.md)).

## Resolution

Closed when the refusal names the importing module or the chain from the
entry, with a cell asserting it, or when `docs` states in `user/` how to find
the import and the owner declines the change. `dev` (`src/`) owns the
diagnostic; `qa` owns this record.
