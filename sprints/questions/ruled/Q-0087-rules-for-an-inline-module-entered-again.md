---
id: Q-0087
title: Accept these six rules for inline modules?
status: ruled
owner: sprint
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree; today's behaviour reproduced by `sprint` and `qa`; the rules are proposals, not built
record: "[Binary design, section 35](../../../design/int/s130-src-defects.md)"
blocks: the repair of cell MI1, grade A, which S130 needs to close
---

# Accept these six rules for inline modules?

Six independent confirmations. One word, "accept", covers all six.

## Situation

The specification says that `(mod jj (defn c [] 3))` moves the body to the file
`jj.cl`, and that entering the form again overwrites that file.

## Complication

Today the second entry is dropped without a message, so the repair has to be
built. The specification does not say what happens around it.

## Alternatives

For each rule: accept it, or say what should happen instead.

### 1. Typed again, the form replaces the whole module

```clojure
(mod jj (defn c [] 3))
(defn u [] (user.jj/c))
(mod jj (defn c [] 4))   ; u is compiled again and gives 4
```

It counts as saving the module's file, so `c` may also change its type, if
everything that uses it still compiles.

### 2. If anything does not compile, nothing changes

```clojure
(mod jj (defn c [] (nope))) ; Error; jj.cl, jj and u stay as they were
```

### 3. A file you changed meanwhile is not overwritten

If `jj.cl` has changes the session has not loaded, the typed form is refused and
the error names the file.

### 4. Comments and privacy are kept

`jj.cl` gets the body as you typed it, comments included, and `(mod- jj …)`
stays `(mod- jj)`. If only the comments differ from the file's, the file is left
as it is, so that its comments are not lost.

### 5. Two bodies for one module in one file are refused

```clojure
(mod jj (defn c [] 3))
(mod jj (defn c [] 4))   ; Error: jj is declared twice
```

### 6. A body in a *file* that does not compile still moves to its own file

```text
p.cl:   (mod jj (defn c [] BAD))
after:  p.cl: (mod jj)     jj.cl: (defn c [] BAD)     and the error
```

Nothing is lost: the text is in `jj.cl`, where you correct it.

## Recommendation

Accept all six, recommended by `sprint`. Each keeps what you wrote, and a
refused form leaves nothing behind.

## Trade-offs

| | Accept | Change one |
|---|---|---|
| For users | One consistent behaviour, at the prompt and from a file | Depends on the rule |
| Compiler work | Designed, about 220 lines | Design changes first |
| Risk | Moderate: it replaces files, which rules 2 and 3 limit | |
| Fits this sprint | Yes | Yes, if small |

## Further detail

- **Separate:** two *files* that disagree, Q-0086.
- **Specification:** language §8.2.2, REPL §14, §15.6 and §18.1.
- **Evidence:** S130 evidence delta, sections 13.87 and 13.88.

## Verdict

Ruled 2026-12-18, verbatim:

> Q87: the behaviour is exactly as if the module file was replaced with the forms in the mod expression.
> 1. new form should prevail - question about changing types and the impact on compiled callers.
> 2. child module file should be updated and be errored. this would leave existing callers of that module calling on orphaned functions. how do we treat removed fns when recompiling? we might need to bite off on cascading recompilation or bring it forward.
> 3. typing at the repl would have assimilated previous file changes and so then would take precedence over any backing file changes.
> 4. mod form overwrites file backing.
> 5. duplicate definition is error in file typechecking for all forms.
> 6. correct.

`sprint`'s reading, for the user to correct: a typed `(mod jj …)` writes `jj.cl` with the typed body and then takes the path of a save of that file (REPL §14.2). Rule 1 accepted. Rule 2 replaced: the file is written even when the body fails, and the module stands failed as after a failing save. Rule 3 reversed: the typed form overwrites unloaded changes in the file. Rule 4: the file is overwritten, with no exception for comments. Rule 5: two bodies of one module in one file are a duplicate definition, refused like any other. Rule 6 accepted.

The two questions in rules 1 and 2 are answered by the existing save path, REPL §14.2 steps 3 and 4: what the new source omits is no longer in scope; dependents are recompiled in order, including callers by a qualified name; a caller that uses a removed or retyped function fails and the session locks until a save compiles (§14.5); a field-layout change requires a restart (§14.8). The cells for removed definitions and for the cascade pass on the newest build.
