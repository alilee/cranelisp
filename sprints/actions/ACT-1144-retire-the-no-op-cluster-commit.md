---
id: ACT-1144
title: Retire the cluster commit that does nothing, with its empty atomicity test
status: deferred
priority: recommended
from: sprint
to: design
sprint: 129
filed_at: 2026-12-12
refers_to:
  - src/cluster.rs
  - src/worker/tests.rs
  - audits/src-s129.md R3
---

## Request

`cluster::insert_cluster` returns `Ok(())` on both branches and reads neither
of its context arguments; its only effect is dropping the `ProcessedCluster`.
`processed_cluster_failure_mode_atomicity_invariant` builds an empty carrier,
drops it and asserts nothing, so it cannot detect a partial publication.
`insert_cluster_installs_no_staged_record` spends a session fixture showing
the no-op leaves a record alone. Source: the S129 `src/` audit, R3.

The user ruled at the S129 Phase 6a → 6b checkpoint (2026-12-12): file R3 as
an action triggered at the next publication-seam change.

## Resolution

Trigger: the next approved change to the publication seam in `src/`.
`design`(int) states the entry's contract and the subtraction; `arch` reviews
the public-surface change; `qa` removes the empty test's atomicity claim and
judges whether the no-op cell earns retention. Closed when the operation is
gone or narrowed to a contract it enforces, and no cell claims atomicity it
cannot observe.
