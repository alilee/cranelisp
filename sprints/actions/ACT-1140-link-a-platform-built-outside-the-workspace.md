---
id: ACT-1140
title: A platform built outside the compiler's workspace must be packageable and linkable
status: open
priority: recommended
from: sprint
to: arch
sprint: 128
filed_at: 2026-12-12
refers_to:
  - design/arch/platform-interface.md §2.1
  - https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/s128-architecture-review.md §13.3
---

## Request

Platform interface §2.1 records a constraint: `--link` accepts only a platform
archive built in the same Cargo build as the exe bundle. An archive from
another workspace compiles its own copy of the platform crate, and the link
fails on undefined symbols. The cdylib path, used by the REPL and `--run`,
already accepts a platform built anywhere. §2.1 left it to the user whether a
released compiler must link such a platform.

The user decided this on 2026-12-12, at the S128 Phase 5 → 6a checkpoint:
"we need to be able to package and link a dll platform at some point." It is
now a requirement. When it is delivered is still open.

## Resolution

`arch` records the requirement in platform interface §2.1 in place of the open
question. It designs the remedy, which §2.1 names: a self-contained platform
archive that meets the bundle only through the C ABI. If the requirement needs
normative wording, `arch` routes it to `spec`, so that it is user-approved
before delivery. `sprint` schedules the work, at the latest by Phase H release
scoping. This action closes when a platform built outside the workspace links,
and a cell proves it.
