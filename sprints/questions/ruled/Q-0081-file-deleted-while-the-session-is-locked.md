---
id: Q-0081
title: Accept losing a module's definitions when its file is deleted while the session is locked?
status: ruled
owner: sprint
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree; today's behaviour reproduced by `qa` on two binaries, the rest read from source by binary `design`
record: "[Binary design, deleted files (§23.9)](../../../design/int/s130-src-defects.md)"
blocks: how much of the repair for cell RL5 is built in S130
---

# Accept losing a module's definitions when its file is deleted while the session is locked?

## Situation

The REPL specification says that deleting a module's file is no error: the
session keeps the definitions it holds and writes the file again at the next
definition. That works now, whenever the session is not locked.

On 2026-12-17 you ruled, about a definition whose save failed, verbatim: "Q79: B,
we don't want a big workaround for a rare transient error. There should be a
visible error message when the write fails though."

## Complication

One rare case is left. `user.cl` is deleted while the session is already locked
by another broken file:

```text
m.cl is saved with an error       ; the session locks, user waits for m
user.cl is deleted
m.cl is mended                    ; the session should open again
(k)                               ; today: locked, user.cl cannot be read
user.cl is put back               ; today: still locked, until a restart
```

Never opening again is a defect and is repaired under either answer. The choice
is whether the definitions survive when the file is not put back.

## Alternatives

### A — keep the definitions, as the specification says

```text
m.cl is mended
(k)                               ; 7, from the text the session kept
```

### B — do not keep them; the session opens once there is a file

```text
m.cl is mended
(k)                               ; locked: user.cl cannot be read
user.cl is put back               ; the session opens, and (k) is 7
```

An empty `user.cl`, or a restart, also clears the lock; the definitions are then
gone. The specification gains this exception.

## Recommendation

B, recommended by `sprint`: it is the reason you gave for a failed save. You
deleted the file yourself while the session was locked, the lock names the file,
and putting it back recovers everything.

## Trade-offs

| | A | B |
|---|---|---|
| For users | Nothing is lost in this case either | Definitions are lost unless the file is put back |
| Compiler work | 55 to 80 lines | About 5 lines, which A contains |
| Risk | Low to moderate: more text kept through a reload | Low |
| Interfaces and cache | None | None |
| Fits this sprint | Yes | Yes |

## Further detail

- **Not affected:** a file deleted while the session is not locked keeps every
  definition, as built this sprint.
- **Related case, under B:** at a start, `user` waits for a broken module and
  never compiled. If that module is saved broken again and user.cl is then
  deleted, mending it leaves the same lock. A removes it.
- **Specification:** REPL §14.9, with §14.5. **Cell:** RL5, grade B (S130
  evidence delta, sections 13.62 and 13.67).

## Verdict

Ruled 2026-12-17, verbatim: "Q81: files that are missing or can't be opened are expected to be replaced from the repl state after the next cycle. files that can't be written will cause an error at the repl, and should be written at the next cycle, when hopefully the write problem is resolved by the user."

This is A, and wider. A cycle is read as one turn at the prompt, an expression
included.

- A loaded module whose file is missing or cannot be opened is written again
  from the session's state after the next turn. It does not lock the session.
- A file that cannot be written gives the save error, and the write is tried
  again after each turn until it succeeds.
- The write comes before a reload caused by another module's save, so Q-0079 B
  loses a definition only while the write still fails.
