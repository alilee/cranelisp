---
id: ACT-1151
title: A chain mended after a failed start sometimes stays locked with four workers
status: resolved
priority: required
from: sprint
to: design
sprint: 130
filed_at: 2026-12-18
refers_to:
  - design/int/s130-src-defects.md §35
  - tests/plan/s130-evidence-delta.md §13.159
  - src/process_form/dependency.rs
---

## Request

PP2 (grade B) remains open in one case. A project fails at its start
because a module three levels deep fails. A save then mends that module. With
four workers, about 1 start in 360 stays locked, and the lock reports one of
these false messages:

- "'user.ii.jj' does not declare `(mod kk)`" (twice in 1,080 starts)
- "'user.ii.ii' does not declare `(mod ii)`" (once in 1,080 starts)

All three failures came when the plan was forced to run the shallowest module
first. One worker showed none in 360 starts. A restart mends the lock. No
text is lost and no value is wrong.

**The rate rises with load** (evidence delta §13.169, one busy loop per
processor): 7 of 1,800 four-worker starts on one build and 6 of 1,800 on the
next, about 1 in 277; none of 3,600 one-worker starts. Under a whole lib run
it is nearer 1 start in 60. The four-worker leg runs only in the close-time
full count; the one-worker leg stays in the ordinary run, and a red there
ends the carry. The falsifier is a rate above 1 in 100 under that recipe.

**Recipe:** row 6e's four-worker leg,
`a_chain_after_a_failed_start_is_mended_in_any_order` in
`src/session_v4/refused_mod_tests.rs`, with `CRANELISP_S130_FULL_STARTS=1`
(1,080 starts).

**What is ruled out:**
- Rows 6e and 6f repaired a rebuilding ancestor's table being read before its
  `mod` forms were recorded.
- `design`'s 6g reading was falsified: the code already treats a module with
  an open load as loading, and the forced read gave the value 3 of 3.

**Lead, from reading only:** an ancestor table that lacks its declaration
outside any rebuild hold. It may be a table left behind after the start
failure is cleared.

**Hold until repaired:** run the full count at each close and write the red
count into that close's record. Any falsifier in §13.159 returns this to
`qa` for grading.

## Resolution

Resolved 2026-12-23. `qa` counted 0 red in 3,690 four-worker starts under load,
where the old rate gives about 13, and closed PP2 (evidence delta §13.219). The
likely repair is rows 6l and 6s of binary design §35, which keep a waiting
module's declarations; no plant of it was run against this row. Sprint 131's
close counts once more, and one red start reopens it as a B. This file is
deleted when the comment in `src/session_v4/refused_mod_tests.rs` that names it
is next edited; the source is frozen for Sprint 130.
