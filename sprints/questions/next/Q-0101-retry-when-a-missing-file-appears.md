---
id: Q-0101
title: Must a locked module be tried again when a file it asked for appears?
status: open
owner: sprint
sprint: 130
raised: 2026-12-18
checkpoint: cacc2f7a plus Sprint 130 working tree; nothing written; rewritten 2026-12-22; every result below run by `sprint` that day on the newest saved build
record: "[evidence delta §13.168](../../../tests/plan/s130-evidence-delta.md)"
blocks: `spec` writing REPL §14.1 and §14.6; the fix (V3) is built to the rule meanwhile
---

# Must a locked module be tried again when a file it asked for appears?

## Situation

`user.cl` asks for a module whose file does not exist. The session locks, which
is right, and says which file to make. You make it. Your Q-0081 answer has the
same expectation for lost files: they are put right "after the next cycle".

The REPL specification says when a failed module is tried again: when its own
file is saved, or when a module it depends on compiles again (§14.2, §14.6). It
does not mention a missing file that appears. It adds that new files "do not
trigger any action until they are referenced" (§14.1).

## Complication

| `user.cl` holds | You then create | Today |
|---|---|---|
| `(import [m [f]])` | `m.cl`, beside `user.cl` | Tried again; the lock clears |
| `(mod util)` | `util.cl` in the folder `user`, which already exists | **Stays locked** |
| `(mod util)` | the folder `user`, and `util.cl` in it | **Stays locked** |

In the last two rows the message still says "make it", and you have. The cause
is another rule of §14.1: the REPL "MUST NOT watch directories that contain no
source file loaded during the current session". A module's first child is always
in such a folder.

This file used to propose a rule for watched folders only. It would have left
the commonest case, a new child module, locked.

## Alternatives

### A — try again only for files in watched folders

The first row works, by rule. For the others you save `user.cl` again.

### B — look for the missing file before each input

While a module is failed for want of a file, the REPL looks for that one file
whenever you enter something. If it is there, the module is tried again first.
All three rows then work, and no more folders are watched.

## Recommendation

B, recommended by `sprint`. The message tells you to make the file, so making it
should be enough. It looks for named files only, and only while locked.

**Against B:** the lock clears at your next input, not when the file appears.
In a watched folder it still clears at once.

## Trade-offs

| | A | B |
|---|---|---|
| For users | A new child module needs a second save | Making the file is enough |
| Compiler work | Built | Not sized; the lock already records which file is missing |
| Risk | None | Low |

## The two changes, under B

1. **§14.1, new files**

   **Old:**
   > New files in watched directories SHOULD be detected, but they do not trigger any action until they are referenced by an import or module load, except for an entry backing file that appears mid-session (§14.9).

   **New:**
   > New files in watched directories SHOULD be detected. When a module has failed because a file it requested does not exist, and that file appears, the REPL MUST retry the module no later than before it evaluates the next input, without another save of the requesting module. This holds whether or not the file's directory is watched, and includes files requested through imports, exports, mounts, qualified references or submodule declarations. Other new files trigger no action until referenced by an import or module load, except for an entry backing file that appears mid-session (§14.9).

2. **§14.6, clearing**

   **Old:**
   > A failed module is cleared when it next recompiles successfully, after a save of its own file or as a dependent rebuilt after its dependency compiles (§14.2 step 4), and is removed from the error set.

   **New:**
   > A failed module is cleared and removed from the error set when it next recompiles successfully: after a save of its own file, as a dependent rebuilt after its dependency compiles (§14.2 step 4), or after a file it requested appears (§14.1).

**Under A,** the first change says "appears in a watched directory" and leaves
out "This holds whether or not the file's directory is watched".

## Verdict

Open.
