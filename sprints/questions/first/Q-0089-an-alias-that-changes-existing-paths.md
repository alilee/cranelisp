---
id: Q-0089
title: What does a typed alias do to code that already uses that path?
status: open
owner: sprint
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree; rewritten 2026-12-22, and again after the ruling on Q-0099; every result below run by `sprint` that day on the newest saved build
record: "[Language §8.11.2.1](../../../spec/08-modules.md#81121-module-path-ambiguity)"
blocks: the repair of cells AL1, grade A, and AL2, grade B
---

# What does a typed alias do to code that already uses that path?

## Situation

An alias gives a module a shorter name inside one module. It is consulted before
real module names (§8.6.6), so an alias may be spelled like a real module and
then hides it. After `(import [(x a) []])`, the path `a.b/c` means `x.b/c`.

There are two real modules: `a.b`, where `c` gives 1, and `x.b`, where `c`
gives 2. In a file, an alias applies to the whole module:

```clojure
;; user.cl
(import [(x a) []])
(defn k [] (a.b/c))      ; gives 2
```

The specification requires one meaning in both places: "The same paths have the
same meanings in saved source and at the prompt" (§8.11.2.1).

## Complication

Type the alias after the code, and the two differ:

```text
user> (defn k [] (a.b/c))
user> (k)                     ;=> 1
user> (import [(x a) []])     ; accepted and saved
user> (k)                     ;=> 1
                              ; restart
user> (k)                     ;=> 2, without a message
```

- The same happens to an earlier `(import [a.b [c]])`.
- **If `x` has no `b`,** the alias is still accepted and saved. The next form
  fails with "module 'x.b' … not found", and the next start is locked.
- **If you add the alias by editing `user.cl`** while the session runs, `(k)`
  gives 2 at once. So only typing goes wrong.

## Alternatives

### A — refuse the alias

```text
user> (import [(x a) []])
; Error: alias `a` would change `a.b/c`, used in `k`; choose another name
```

A file may still hold the alias. Only typing it is refused.

### B — do what editing the file does

```text
user> (import [(x a) []])
user> (k)                     ;=> 2 at once, and after a restart
```

The module is compiled again with the alias. If it no longer compiles, as when
`x` has no `b`, the alias is refused and nothing changes.

### D — compiled code keeps its meaning until it is compiled again

This is your Q-0099 ruling applied to aliases. It is also what happens today,
with a message added:

```text
user> (import [(x a) []])
; `k` keeps the old meaning of `a.b/c` until it is compiled again   ; placeholder wording
user> (k)                     ;=> 1
                              ; after a restart, or after typing k again
user> (k)                     ;=> 2
```

If `x` has no `b`, the module no longer compiles. The next form fails, and you
mend the file before going on, as today.

### C — an alias applies only to what is written after it

`k` keeps 1. This needs the saved file to keep the alias after `k`, but a file's
imports are saved at the top, and a definition may use names that come later. So
files would have to become ordered as a whole.

## Recommendation

D, recommended by `sprint` since your ruling on Q-0099 (it recommended B
before). One rule then covers everything typed at the prompt that changes
something older code uses. When callers are later compiled again automatically,
D becomes B without a new decision.

**Against D:** `(k)` can still give 1 today and 2 after a restart. The message
tells you so at the moment you type the alias, which is what is missing now.

## Trade-offs

| | A | B | C | D |
|---|---|---|---|---|
| For users | Choose another name | The alias works as in a file | Order matters in every file | Old code keeps its meaning, and you are told |
| Left wrong | A path that a macro builds from a string still changes at a restart; you would accept that by name | Nothing known | Not explored | The session and the next start differ, announced |
| Compiler work | About 70 lines | 130 to 170 lines, sized before the typed `mod` reload existed; to be sized again | A change of the language | A message; not sized. It needs the search for affected definitions that A needs |
| Risk | Low | Moderate | High | Low |
| Fits Sprint 130 | Yes | Only by lengthening it; otherwise first in Sprint 131, with its failing tests in place | No | With the Q-0099 work in Sprint 131 |

## Further detail

- **How rare:** the alias must be spelled as the first part of a path the module
  already uses. An alias with any other name behaves correctly today.
- **Exports:** an `export` that gives a module another name follows the same
  answer.
- **Evidence:** S130 evidence delta, section 13.89.

## Verdict

Open.
