---
id: Q-0079
title: Keep unsaved session definitions when another module's save triggers recompilation?
status: ruled
owner: spec
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree
record: "[Binary reload probes](../../../design/int/s130-src-defects.md#238-a-reload-skips-a-module-with-no-file-memory-safety)"
blocks: the rule for rebuilding a dependent whose file is behind its live definitions
---

# Keep unsaved session definitions when another module's save triggers recompilation?

## Situation

A module has a file, but a definition accepted at the prompt was not saved
because writing the file failed. The session can still call that definition.
The user then edits and saves a different module on which it depends, so the
REPL recompiles both modules.

```clojure
;; user.cl imports h from m and holds:
(defn a [] (h))
;; At the prompt; accepted, but saving user.cl fails:
(defn k [] 7)
;; The user then changes h's body in m.cl and saves m.cl.
```

## Complication

Today recompilation reads the older user.cl and silently loses k. Replacing
a previously saved definition at the prompt can likewise be silently undone.

The specification says that live input wins over restored definitions, but
does not explicitly say which text to use when another module's save triggers
recompilation. A save of user.cl itself is already settled: it rebuilds that
module from the newly saved file alone.

## Alternatives

### A — Recompile the session's definitions

When only its dependency's file changed, recompile the module from the
definitions the session holds, including accepted definitions whose save failed.

```clojure
(k)
;; => :primitives/Int 7, after m.cl's save
```

The same rule retains a replacement entered at the prompt. If those definitions
no longer compile against the changed dependency, ordinary recompilation
failure rules apply. Saving user.cl itself still replaces its contents from
the file, including dropping k if the saved file omits it.

### B — Recompile the older file

Even when only its dependency's file changed, recompile the module from its
backing file, discarding anything that was not saved there.

```clojure
(k)
;; => undefined variable: k, after m.cl's save
```

A replacement entered at the prompt reverts to its saved version. This keeps
the current choice of text; it does not decide a new notification requirement.

## Recommendation

`spec`, binary `design` and `sprint` recommend A. An unrelated file save should not undo accepted work,
and this makes the existing promise that live input wins explicit for this case.

## Trade-offs

| | A | B |
|---|---|---|
| For users | Accepted work survives a dependency's save | A dependency's save can discard unsaved work |
| Compiler work | Binary design estimates 30–45 additional lines and four rows after its prepared reload repair | No change to today's choice of text |
| Risk | Must retain the chosen text across failed rebuild attempts | Silent loss or reversion of accepted definitions |
| Interfaces and formats | Design reports no public-API or cache-format change | None |
| Fits this sprint | Design proposes a second step after the prepared repair; coordinator schedules it after ruling and QA grading | No implementation step for this choice |

## Further detail

- [REPL §14.2, steps 2–4](../../../repl/spec/14-file-watching.md#142-eager-recompilation): a changed file supplies its module's text; the dependent-recompilation step does not name its text source.
- [REPL §15.2.1, item 2](../../../repl/spec/15-session-persistence.md#1521-persistence-authority--restoration-governs-redefinition-wins): “On-disk authority never overrides live input,” in the startup-restoration account. This supports A, but no specific recorded ruling for dependent recompilation was found in the S113 archive or current sprint. This quotation is specification prose, not a verbatim user ruling.
- [Binary design §23.8](../../../design/int/s130-src-defects.md#238-a-reload-skips-a-module-with-no-file-memory-safety): reported probes on cranelisp-src23, 2026-12-17; its final tables give failed new saves, failed replacements, inline-module saves, deletion and own-file-save controls. No probes or cargo were run by spec.
- [REPL §14.9](../../../repl/spec/14-file-watching.md#149-backing-file-appearance-and-deletion) already requires retention when a loaded backing file is deleted. Deletion is not part of this choice; §14.5 explicitly excludes it from the failed-reload rule.

## Verdict

Ruled 2026-12-17, verbatim: "Q79: B, we don't want a big workaround for a rare transient error. There should be a visible error message when the write fails though."

When another module's save triggers the rebuild, a module is recompiled from its file. A definition whose save failed is then lost. A failed write must show a visible error when it happens.

Transcribed 2026-12-17: [REPL §14.2](../../../repl/spec/14-file-watching.md#142-eager-recompilation) and [§15.1–§15.2.1](../../../repl/spec/15-session-persistence.md#151-source-regeneration). Section 14.9 is unchanged.

Retained until references outside `sprints/` move to these normative homes.

Presentation reading for the coordinator: §5.1 places REPL errors on stdout;
§10 supplies error styling and plain non-TTY output. Neither fixes ordering
beside an accepted result. The smallest reading recorded in §15.1 is a
separate error line after that result and before the next prompt:

```text
Error: failed to save <path>: <reason>; the definition is not saved; a reload or restart loses it.
```

The coordinator should show this ordering and wording to the user. This
transcription changes no implementation.
