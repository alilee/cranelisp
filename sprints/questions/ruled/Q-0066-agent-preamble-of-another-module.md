---
id: Q-0066
title: Should the agent record a module comment only for the module you are in?
status: ruled
owner: spec
sprint: 130
raised: 2026-12-16
checkpoint: cacc2f7a plus Phase 6a working tree; REPL specification and source read 2026-12-16
record: "[Binary design, the module-comment edit (§20.7)](../../../design/int/s130-src-defects.md)"
blocks: one sentence of the REPL specification and one leg of the test for the defect below; the defect's repair does not wait
---

# Should the agent record a module comment only for the module you are in?

## Situation

A module can open with a comment that documents it. The REPL's agent can
propose that comment and, once you agree, write it at the top of the module's
file:

```clojure
;; Solves a puzzle by guessing and backing out.
(defn solve [g] g)
```

The REPL has a *current module*, the one your definitions go into; `/mod`
changes it. The specification says an accepted comment goes into the named
module's own file. It does not say what happens when that module is not the
current one, or has not been loaded.

For a function's documentation the specification is already strict: the agent
may document only a function defined in the current module, and must refuse
anything else and not claim that it was recorded.

## Complication

Today the agent accepts any module name. For a module that is not loaded it
says the comment was recorded, changes no file, and leaves the module
impossible to import until you restart:

```text
record this as `ghost`'s preamble? y
recorded ghost's preamble          (ghost.cl is unchanged)
(import [ghost [f]])
error: module 'ghost' is not loaded and no load of it is in progress
```

The import and the false report are defects and are repaired under either
answer. The open decision is what the agent does instead.

## Alternatives

The message texts below are placeholders.

### A — only the current module

The agent refuses any other module before it asks for your agreement, and
says how to switch.

```text
/ask document ghost
cannot record ghost's preamble from user: switch to it with /mod ghost
/mod ghost
/ask document this module
record this as `ghost`'s preamble? y
recorded ghost's preamble          (written to ghost.cl)
```

### B — any module of the project

The agent loads the named module if it needs to, and writes that module's
file while you stay where you are.

```text
/ask document ghost
record this as `ghost`'s preamble? y
recorded ghost's preamble          (written to ghost.cl)
```

## Recommendation

A, recommended by binary design: it matches the rule for function
documentation, and B can replace the refusal later without undoing anything.

## Trade-offs

| | A — only the current module | B — any module |
|---|---|---|
| For users | One extra step, `/mod`, to document another module | The agent can document a whole project in one session |
| Compiler work | Small: one check before the question is asked | A writer that changes only the opening comment of a file, and rules for library files and for modules that fail to load |
| Risk | Low | The agent writes to files you are not looking at, after asking |
| Fits this sprint | Yes | Not without extending it |

## Further detail

- **Defect:** graded B by `qa`; test AG1 in the S130 evidence delta, §13.33.
- **Specification:** REPL §17.15.2 (an accepted preamble goes into the
  module's backing file) and §17.15.4 (no false "recorded"; the two refusals
  it lists are for docstrings).
- **Until the ruling:** A is built, because it only refuses.

- **User's direction (2026-12-17), verbatim:** "agent should only do what user
  can do, so should change modules and add the doc's. how would a user do the
  same thing though?" The agent therefore works on the current module and
  switches with `/mod`, as a user does; B is out.
- **What a user can do today** (probed 2026-12-17): no prompt command changes
  a module's comment, and a comment typed at the prompt is not saved. A user
  edits the file; the running session picks the change up. A user documents a
  function by entering its whole definition again. The agent has `set-preamble`
  and `set-doc`, which a user has not, and has no `/mod`.

## Verdict

Ruled 2026-12-17, verbatim: "Q66: using the repl commands is the way the user
would get that effect. we need a principle that the agent only uses tools
available to the user - agent is a teaching tool and works by driving the repl
for the user."

The agent works on the current module and switches with `/mod`. The principle is
in the REPL specification. Commands shared by user and agent, and the agent's
`/mod`, are planned for S131. This file is deleted once the last test that names
it is updated.
