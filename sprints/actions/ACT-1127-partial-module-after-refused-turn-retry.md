---
id: ACT-1127
title: A load claim won before a rebuild's hold can fail the rebuild or leave a generation open
status: open
priority: defect
from: qa
to: dev
sprint: 127
filed_at: 2026-12-08
refers_to:
  - src/scheduler.rs
  - src/session_v4/lifecycle.rs
  - src/session_v4/nice_worker.rs
  - tests/s127_module_rules.rs
  - tests/plan/s127-evidence-delta.md
---

## Request

This action was filed for a module restored without its definitions after a
refused turn's retry. That fault and the ones found beside it are closed in
S127, each on a row red first
([evidence delta §19.47, §19.56 and §19.59](../../tests/plan/s127-evidence-delta.md)):
the refused turn's discard, the metadata writer, the rebuild's order, live
publication, a superseded token, preamble and docstring edits, startup
recovery, and impl shells kept out of the persisted table. The two loops that
measured them read 0 in 24,000 and 0 in 6,000.

One site remains, carried out of S127 by the user's ruling of 2026-12-10.
The rebuild waits for the module to settle and then takes its hold
(`hold_for_rebuild` in `src/scheduler.rs`). These are two operations. A
cached load can claim the module between them. The hold resets the module's
scheduler state and does not stop that load's prologue, which can then:

- fail the registration the rebuild holds, so the rebuild reports a failure
  its source does not have; or
- open a generation that nothing closes, so a wait on the module's object
  does not return.

Derived from source by review; not observed in any run.

**Its record is a module row,** failing and not ignored:
`a_load_claimed_before_the_rebuilds_hold_does_not_fail_the_rebuild` in
`src/session_v4/nice_worker.rs` (evidence delta §19.61). A hook wins a real
load claim between the settle wait and the hold, which shows the window is
reachable. The claimant's failed prologue is then stood in for by a direct
`fail_generation` call, and the row fails because the rebuild reports that
failure. It records the first consequence only. No row holds the second: a
red row for a wait that does not return would cost every suite run its
timeout.

## Resolution

Closed when both hold:

- that row passes, with the stand-in replaced by a claimant running its own
  prologue on its own thread, paused by a hook, so the fix is shown against
  the path that fails and not only against the call;
- a second row, red before the fix, shows that a claimant losing to the hold
  leaves no generation open: a wait on the module's object returns.

The change makes the settle wait and the hold one operation against a load
claim, or ends a losing claim without touching the held registration or its
generation.

**Falsifier of "it does not happen":**
`tests/s127_module_rules.rs::refused_dotted_entry_save_stays_refused` red
again, or a session that does not exit on `/quit` after a save. `dev`
(`src/`) owns the change; `design` (int) states the rule in
`design/int/int.md` §7.7; `qa` owns this record.
