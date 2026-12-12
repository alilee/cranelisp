---
id: ACT-1143
title: A linked executable does not check its runtime archive against the compiler
status: deferred
priority: recommended
from: sprint
to: ops
sprint: 129
filed_at: 2026-12-12
refers_to:
  - src/exe.rs
  - design/arch/interfaces.md
---

## Request

`find_bundle_lib` in `src/exe.rs` returns the first runtime archive it finds
and compares nothing. The linked start compares the platform against the
runtime, never the compiler against the runtime, so a stale archive built
under another sum-type inline policy, or any other runtime-contract revision,
can be linked. `arch` measured this in S129 and declined a stamp for that
sprint (row SR-8 in the batch record): with one policy per revision the
exposure is the existing one for every runtime-contract change, and the
documented rebuild prevents it.

## Resolution

Reopens at Phase H release scoping, when a second policy becomes selectable in
one build, or on a `--link` failure attributed to an archive older than its
compiler. `ops` brings the release-provenance design; any new public line goes
through `arch`'s gate. Closed when a linked executable refuses an archive that
does not match its compiler, or the user accepts the residual for release.
