---
id: ACT-1155
title: Let a typed redefinition change type or visibility while old callers keep the old version
status: open
priority: high
from: sprint
to: arch
sprint: 131
filed_at: 2026-12-22
refers_to:
  - sprints/questions/ruled/Q-0099-typed-mod-that-changes-visibility.md
  - repl/spec/18-redefinition.md §18.1
  - design/arch/total-concreteness.md
---

# Let a typed redefinition change type or visibility while old callers keep the old version

## Request

Build the interim of the user's ruling on Q-0099. Its words and `sprint`'s reading are in the question file.

- A typed `defn` that changes its type, or a typed `defn` or `defmacro` that changes its visibility, is accepted although something uses it.
- Compiled callers keep the old version, through its old slot, until they are compiled again. New code sees the new version.
- The prompt names the callers that keep the old version.

Record the long-term design as the direction it leads to, without building it: an undo stack for the prompt, compiling callers again recursively, and mending modules that do not compile before another expression runs.

## Context

- **Rules this replaces:** REPL §18.1 and §18.4, §15.6, and language §5.1 and §5.5, all from Sprint 121. `spec` brings the exact wording to the user.
- **A retained prior exists already.** On 2026-09-21 the user said that it "is retained to avoid stomping on existing callers, before we set up cascading recompiles" (`design/arch/total-concreteness.md`).
- **To settle in the design:** a generic caller that is made again at a new type after the change; how many old slots a module may hold; a macro whose compiled clause calls the changed function; what the cache records for a caller that keeps the old version.

## Done when

- The two kinds of change are accepted with callers present, old callers and new code each see their own version, and a restart compiles the saved text.
- The long-term direction is recorded in one owning design document.
