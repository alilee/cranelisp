---
id: ACT-1132
title: Pass-owned scheduler records outside S127's registration gate
status: open
priority: defect
from: qa
to: dev
sprint: 127
filed_at: 2026-12-10
refers_to:
  - src/scheduler.rs
  - src/process_form.rs
  - design/int/int.md
  - tests/plan/s127-evidence-delta.md
---

## Request

S127 wave 6 gave a typecheck pass an identity, its registration, and made a
stale pass's success report mark nothing (`mark_generation_published_as` and
the load-claim endings in `src/scheduler.rs`). That closed a fault measured at
18 failures in 2,000 loaded runs
([evidence delta §19.52 and §19.56](../../tests/plan/s127-evidence-delta.md)).

Review then found that records a pass writes about its own module still go to
whichever registration is current. Evidence delta §19.57 takes the failure
dependencies, the cycle failure and the restored-load ending into S127. These
remain, keyed by module alone:

| Path in `src/scheduler.rs` | What a stale write would leave |
|---|---|
| `record_structural_type_refusal` | a refusal on a registration that redeclares nothing |
| the refusal records written beside it | a refusal belonging to the superseded attempt |
| `cache_static_closure` | a closure computed from the superseded source |
| `finish_restore` | a restore's ending credited to a later registration |
| a load claim won before a rebuild holds its registration | its prologue continues; a failed read fails the held registration, and the rebuild reports that failure |
| `release_rebuild` answering that the registration is no longer current | the answer is not acted on |

The last two rows are `dev` (`src/`)'s own residuals from the final round
(evidence delta §19.59); neither hangs nor yields a wrong value as reported.

None is reproduced. Each is derived from source, and no test holds it. The
window review gave for the paths taken into S127 is the model: an attempt
marked failed keeps unwinding after its module is registered again, and
writes into the new registration.

## Resolution

Closed when every record a pass writes about its own module takes the
registration that made it, so an ungated write does not compile, or when each
path above has a module test showing a stale write changes nothing. The first
is preferred: the gated entry point takes an optional registration today, and
a caller that passes none is not checked.

If S127's change for the failure dependencies and the cycle failure makes the
registration a required argument of every such write, this action closes with
it and `qa` deletes it at the sprint's close.

**Falsifier of "these are harmless":** a module reported refused after a save
that repaired it, or a restored module missing code after a re-registration,
in any run. `dev` (`src/`) owns the change; `design` (int) states the rule in
`design/int/int.md` §7.1; `qa` owns this record.
