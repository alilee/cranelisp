---
id: Q-0074
title: Should a new import be saved after the file's existing imports?
status: withdrawn
owner: spec
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree
record: "[Persistence design, cases left open](../../../design/int/s130-src-defects.md#224-one-writer-size-and-the-existing-tests)"
blocks: settling where prompt-added imports are saved in files with existing imports below definitions
---

# Should a new import be saved after the file's existing imports?

## Situation

An existing file may have an import below a definition. Assume `m` declares
a child `m.child`, and no top-level module `a` exists. The file contains:

```clojure
(defn f [] 1)
(import [(m a) []])
```

The import gives `m` the alias `a`. At the prompt, the user adds:

```clojure
(import [(a.child n) []])
```

This uses the existing alias to give `m.child` the alias `n`.

On 2026-12-17 the user ruled, verbatim, “Q67: A”: saves preserve other
hand-written text; fixed section ordering applies only to session-added forms.

## Complication

The persistence text puts added imports at the top, while preserving existing
forms and requiring the saved file to reproduce the session. At the top, the
new import precedes the alias it uses. Written import targets can use only
earlier aliases, so the saved file would instead seek top-level `a.child`.
The ruling does not say how to reconcile these requirements.

## Alternatives

### A — put new imports after existing imports

Keep the existing imports in place and insert the new import after the last one:

```clojure
(defn f [] 1)
(import [(m a) []])
(import [(a.child n) []])
```

Restart retains the prompt's meaning. Session-added imports may consequently
sit below definitions; their written order remains the order entered.

### B — keep the top placement and refuse a turn that cannot round-trip

Put new imports at the top, and refuse this prompt import because its target
needs an alias that would follow it in the file. The file stays:

```clojure
(defn f [] 1)
(import [(m a) []])
```

The user can instead enter `(import [(m.child n) []])`, using the full path;
the saved file becomes:

```clojure
(import [(m.child n) []])
(defn f [] 1)
(import [(m a) []])
```

This adds a restriction on prompt imports to preserve the top-placement rule.
The diagnostic wording is not proposed here.

## Recommendation

A, recommended by binary design and `sprint`: the saved file keeps the order
you entered, so it loads with the same meaning, and no import is refused only
because of where it would be saved. `spec` makes no selection.

## Trade-offs

| | A | B |
|---|---|---|
| For users | Existing aliases remain usable at the prompt | Some imports require a full module path |
| Compiler work | None beyond the present design | About 100 more lines, 7 test rows and a new message (binary design's estimate) |
| Risk | Qualifies fixed section placement | Adds a refusal for an otherwise resolvable session import; a new alias at the top can also change what an older import in the file means |
| Fits this sprint | Matches the design's stated placement | Requires design sizing before commitment |

Both concern the binary's session/save behavior. No inter-crate API or cache
format change is proposed; `design` must confirm the chosen implementation's
scope and cost, and `qa` must allocate restart evidence.

## Further detail

- **Exports:** an `export` that mounts a module has the same conflict and
  follows the same answer.
- **Meanwhile:** only files with an import or export below a definition are
  affected. The build uses A's placement until the ruling.
- [REPL persistence](../../../repl/spec/15-session-persistence.md#154-regeneration-integrity): rule 1 requires round-trip correctness; rule 4 puts session-added structural forms at the top; rule 5 preserves existing text.
- [Module-path resolution](../../../spec/08-modules.md#81121-module-path-ambiguity): import targets read only earlier routes.
- [Recorded ruling](../../archive/sprint-130.md): Q-0067, 2026-12-17, “Q67: A”. It preserves existing forms but does not expressly choose the insertion point when import dependencies conflict with top placement.
- [Design case 2](../../../design/int/s130-src-defects.md#224-one-writer-size-and-the-existing-tests): currently chooses placement after existing imports. This question is a text reading, not a compiler probe; no cargo was run.

## Verdict

Withdrawn 2026-12-17 by `sprint`. The user, verbatim: "Q74: the output order is
defined I thought - mods, imports, exports, defstypes, traits, macros and then
defns, or something like that."

The order is defined for platforms, modules, exports and imports, which go at
the top in that order; definitions follow in the order entered. So the existing
rules decide this: a new import goes with the imports at the top. Where that
would change what it, or an import already in the file, refers to, the rule that
a saved file loads with the session's meaning puts it after the last import
instead.
