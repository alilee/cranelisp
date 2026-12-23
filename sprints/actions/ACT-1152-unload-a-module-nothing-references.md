---
id: ACT-1152
title: Size unloading a module that nothing references any more
status: open
priority: normal
from: sprint
to: arch
sprint: 131
filed_at: 2026-12-18
refers_to:
  - sprints/questions/ruled/Q-0088-consequences-of-two-rulings.md
  - spec/08-modules.md §8.5.4
---

# Size unloading a module that nothing references any more

## Request

The user asked, answering Q-0088 item 7, whether a module can be unloaded when
the last reference to it goes, so that the session matches a restart. Size it
for a question to the user in S131.

- **References:** an `import`, a `mod` declaration, a qualified name in any
  loaded module's code (§8.5.4 loads on reference), the prelude, and `/mod` as
  the active module.
- **To size:** dropping the module's tables, compiled code, cache entries and
  watches across crates; what a later qualified reference does; what it costs
  the scheduler and the REPL.

Until then, item 7's rule holds: a deleted file of a module still loaded is not
written back.
