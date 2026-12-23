---
id: Q-0107
title: Approve the wording for a typed `mod` that changes privacy, and for when a typed `mod` is refused?
status: ruled
owner: spec
sprint: 130
raised: 2026-12-23
checkpoint: cacc2f7a plus Sprint 130 working tree; every "today" result run by `spec` 2026-12-23 on a copy of the build of 04:57 that day; nothing written in `spec/` or `repl/spec/`
record: "[Q-0099](Q-0099-typed-mod-that-changes-visibility.md)"
blocks: "`spec` writing REPL §14.2 and §14.5 and language §8.2.3; the behaviour is built"
---

# Approve the wording for a typed `mod` that changes privacy, and for when a typed `mod` is refused?

## Situation

You ruled that a typed `(mod jj …)` acts "exactly as if the module file was
replaced" (Q-0087, 2026-12-18), and that a typed form may reduce visibility
(Q-0099, 2026-12-22). For `mod` and `mod-` this is built. The specification does
not say it yet. Three edits do, below.

## Complication

One behaviour goes beyond the rulings, and you may want to reverse it. While
`user.cl` does not parse, a typed *new* module is refused too:

```clojure
;; user.cl:  (mod jj)
;;           (defn k [] 7) )        ; one ) too many
user> (mod kk (defn k [] 1))
; Error: … '…/user.cl' does not parse: mend it and save it first; no file is changed
```

A build of 19 December accepted it: it wrote `kk.cl` and added `(mod kk)` at the
end of the broken file. A build of 16 December refused it, because the session
was locked.

## Alternatives

### A — the three edits as written

A new module waits until `user.cl` parses, as in the example.

### B — the same, but a new module is accepted

`kk.cl` is written and `(mod kk)` is added at the end of the broken `user.cl`. In
edit 1, the first case of the refusal then covers only a module that the file
may already declare.

## Recommendation

A, recommended by `spec`. The session cannot tell what a file that does not parse
declares, so it should not write into it.

**Against A:** the body you typed is not saved; you type it again after the mend.

## Trade-offs

| | A | B |
|---|---|---|
| For users | Mend the file, then type the module | The module is kept at once, in a file you are mending |
| Compiler work | None: built | Put back about 26 lines that were removed |
| Risk | None known | The session writes into a file it cannot read as forms |
| Fits this sprint | Yes | Yes, but a repair is reopened |

## The three edits

### 1. REPL §14.2, Eager Recompilation: two paragraphs added

**Old:** none. They go directly before the paragraph that begins
"Recompilation is **eager**".

**New:**

> **A typed `mod` that changes visibility.** A typed `mod` or `mod-` form, with
> or without a body, may differ in that word from the parent file's declaration
> of the submodule. The REPL MUST then change that word in the parent's file and
> no other byte of it, and recompile the submodule and its dependents as after a
> save. Without a body, the submodule's own file MUST NOT change. A module that
> may no longer use the submodule (language §8.7.3) fails at once and locks the
> session (§14.5). Typing the opposite form makes the submodule usable again, and
> the lock releases if no other module stands failed. [Uncovered S130]
>
> ```
> user> (mod- jj)          ; user.cl held (mod jj); other.cl calls (user.jj/d)
> [updated: jj.cl]
> [errors: other.cl]
>   … module `user.jj` is a private submodule of `user` …
> user> (mod jj)
> [updated: jj.cl]
> [updated: other.cl]
> [updated: user.cl]
> ```
>
> **When a typed `mod` is refused.** A typed `mod` or `mod-` form that has a body
> or changes a submodule's visibility MUST be refused, and no file changed, when
> the parent's file:
>
> - does not parse, even if the submodule is new;
> - declares that submodule more than once;
> - still holds that submodule's body inline; or
> - cannot be opened, and the session holds no state to replace it from (§14.9),
>   even if the submodule is new.
>
> The error MUST name the file. In the first three cases it MUST also say to mend
> and save the file first. [Uncovered S130]
>
> ```
> user> (mod jj (defn d [] 4))     ; user.cl holds (mod jj) and (mod- jj)
> Error: … '…/user.cl' declares `jj` more than once: mend it and save it first; no file is changed
> ```

### 2. REPL §14.5, Module State on Error: one item added

In the list "While the session is locked", directly before the item that begins
"an incomplete form pending at EOF".

**Old:** none. The first item, "every code turn is refused: a definition, an
expression, or a slash command that evaluates code", stays as it is.

**New:**

> - a turn made only of typed `mod` or `mod-` forms that each have a body or
>   change a submodule's visibility is a save (§14.2), not a code turn, and is
>   accepted. Beside any other form, it is refused with the whole turn
>   [Uncovered S130];

Example, with the session locked by `(mod- jj)`:

```clojure
user> (mod jj) (defn z [] 1)   ; Cannot evaluate: the session is locked …
user> (mod jj)                 ; accepted, and the lock releases
```

### 3. Language §8.2.3, Private Submodule Declaration: one sentence added at the end

**Old:** none.

**New:**

> At the REPL, typing `(mod- name)` for a submodule declared with `(mod name)`,
> or the reverse, changes its visibility (REPL §14.2). [Uncovered S130]

"REPL §14.2" is written there as a link.

Example: after `(mod- jj)`, `user.cl` says `(mod- jj)`. A call of `(user.jj/d)`
typed in `user` still answers, and one in `other.cl` is an error.

## Further detail

- **What each edit follows from:** the first paragraph of edit 1, and edit 3, from
  Q-0099. Edit 2 from Q-0087: a typed body is a save, and §14.5 already says that
  "saves are still recompiled" while locked. The refusals follow from the
  rulings' aim that the typed text is what counts: in each case a later read of
  the parent's file could undo it.
- **Only the module you name counts.** In a file that declares `jj` twice, or still
  holds its body, a new module `kk` is accepted.
- **A form with no body that changes nothing** is not a save. `(mod jj)` over
  `(mod jj)` is refused while locked, as now.
- **A file that cannot be opened:** the error says "cannot be read: Permission
  denied", without "mend it and save it first". The edit allows that.
- **Not in the edits:** if `user.cl` is read-only, a change of visibility is
  refused and nothing changes.
- **Q-0097** has the wording for a typed body. The two sets of edits do not
  overlap and can be approved in either order.
- **Design and tests:** [binary design, section 35](../../../design/int/s130-src-defects.md),
  rows 6h to 6s.

## Verdict

Ruled 2026-12-23. `sprint` asked "Do you approve the wording in Q-0105 and
Q-0107?", with option A as the meaning of a yes. Verbatim:

> yes to all

That is A, the three edits as written in this file: a new module, too, waits until the parent's file parses.
