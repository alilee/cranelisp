---
id: Q-0086
title: Stop with an error when a file's inline module disagrees with the module's own file?
status: ruled
owner: sprint
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree; the dropped text reproduced by `sprint` and `qa` on the oldest and newest builds; the effect of B read from the design, not run
record: "[Binary design, section 35](../../../design/int/s130-src-defects.md)"
blocks: the file half of the repair of cell MI1, grade A, which S130 needs to close
---

# Stop with an error when a file's inline module disagrees with the module's own file?

## Situation

An inline module is written inside its parent: `(mod jj (defn c [] 3))`. The
compiler moves the body to a file of its own, `jj.cl`, and leaves `(mod jj)` in
the parent. The specification says: "Re-entering the inline form overwrites the
extracted file."

Today it does not. If `jj.cl` exists, the new body is dropped without a message.
That is a serious defect. At the prompt the repair is clear: you typed the new
body, so it replaces the old one. This question is about a *file* that holds the
inline form.

## Complication

```text
main.cl:  (mod jj (defn c [] 3))
jj.cl:    (defn c [] 5)
```

The compiler cannot tell which is newer. You may have pasted a new body into
`main.cl`, or you may have edited `jj.cl` after it was created from an inline
form that is still in `main.cl`. An `user.cl` written by hand and opened in the
REPL can be in the second state today.

## Alternatives

### A — stop with an error, and change nothing

```text
main.cl: the inline body of `jj` differs from jj.cl.
Keep one: delete jj.cl, or write (mod jj).      ; placeholder wording
```

If both texts are the same, the inline form is simply replaced by `(mod jj)`.

### B — the inline body wins, as the specification says now

```text
jj.cl:    (defn c [] 3)     ; the 5 is gone, without a message
main.cl:  (mod jj)
```

## Recommendation

A, recommended by `sprint`: it never destroys something you wrote, and the
repair is one deletion.

## Trade-offs

| | A | B |
|---|---|---|
| For users | One extra step when you mean to replace the file | No extra step, but an edited file can be lost |
| Compiler work | Less: files are not replaced while loading | About 220 lines, with the prompt's half |
| Risk | Low | Moderate: it replaces the user's files |
| Interfaces and cache | None | None |
| Fits this sprint | Yes | Yes |

## Further detail

- **At the prompt**, under either answer: the typed body replaces the file; if
  it does not compile, the old file and the old module stay; if the file has
  changes the session has not loaded, the form is refused.
- **Specification:** language §8.2.2. A limits its last sentence to the prompt.
- **Evidence:** S130 evidence delta, section 13.87.

## Verdict

Ruled 2026-12-17, verbatim: "Q86: B"

The inline body in a file replaces the module's own file, as language §8.2.2
already says. The text does not change.
