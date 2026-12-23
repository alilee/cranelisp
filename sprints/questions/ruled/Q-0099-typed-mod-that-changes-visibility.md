---
id: Q-0099
title: May typing a definition change its visibility, as editing the file may?
status: ruled
owner: sprint
sprint: 130
raised: 2026-12-18
checkpoint: cacc2f7a plus Sprint 130 working tree; rewritten 2026-12-22; every result below run by `sprint` that day on the newest saved build
record: "[REPL §18.1](../../../repl/spec/18-redefinition.md#181-callable-redefinition)"
blocks: row 6h of the binary design (section 35); for `defn` and the others, nothing in Sprint 130
---

# May typing a definition change its visibility, as editing the file may?

You asked why it is right to change visibility by editing but not by typing,
and where that came from.

## Situation

### Where the rule came from

It is a rule of Sprint 121, which you approved with "yes" on 2026-09-04 in a
batch of redefinition rules (REPL §18.1 and §18.4, language §5.1 and §5.5). Its
recorded reason is "prevents live import/export/glob/prelude/macro-resolution
tables from diverging".

That is a reason about the compiler. A typed definition was patched into place,
and modules that import it were not looked at again, so they could keep a name
that had become private. An edited file is reloaded, and every module that
depends on it is checked. The rule says nothing about why a *user* should want
the two to differ.

### What typing and editing do elsewhere

In other clashes of names, the prompt refuses what a file would also refuse:

| Change | In the file | Typed at the prompt |
|---|---|---|
| A second import of a name already imported, same type | Refused | Refused, nothing changes |
| An alias already used for another module | Refused | Refused, nothing changes |
| `(defn f [] 1)` to `(defn- f [] 1)` | **Accepted**: `[updated: user.cl]` | **Refused** |
| `(defmacro m …)` to `(defmacro- m …)` | Accepted by the rule; not run | **Refused** |

## Complication

Your Q-0087 ruling made a typed `(mod jj …)` a save of `jj.cl`, "exactly as if
the module file was replaced". It does not mention `mod-`. Today the prompt
neither refuses it nor does it:

```clojure
;; user.cl holds (mod jj); other.cl calls (user.jj/d)
user> (mod- jj (defn d [] 2))      ; [updated: jj.cl], no message about mod-
user> (other/w)                    ;=> 2, though jj was typed as private
;; user.cl still says (mod jj)
```

So something must be built for `mod-`, and the S121 rule has lost its reason
for it.

## Alternatives

### A — typing does what editing does

A typed form with the other visibility is accepted and saved. The modules that
use the name are checked again, as after an edit.

```clojure
user> (mod- jj (defn d [] 2))      ; user.cl becomes (mod- jj)
; other.cl: module `user.jj` is a private submodule of `user` … not accessible
```

- **For `mod`,** a module that may no longer reach `jj` fails and the session
  locks, as Q-0087 rule 2 has it for any failure of a typed module.
- **For `defn`, `defmacro` and `deftype`,** a typed form that would break
  another module is refused and names it, as a typed change of type is now.
  Nothing changes.
- Sprint 130 builds it for `mod` only. The others follow in Sprint 131.

### B — `mod` as in A, and S121 stands for the others

`mod` is a file replacement and the others are not. The prompt can then do for
a module what it refuses for a function.

### C — refused for all, `mod` included

```clojure
user> (mod- jj (defn d [] 2))
; Error: jj is declared public in user.cl; edit user.cl to change it
```

## Recommendation

A, recommended by `sprint`. The typed form states the visibility you want, it
is saved to the file, and the file accepts it. The S121 rule protected a
mechanism, and Q-0087 has already given the prompt the other one.

**Against A:** a change to a typed `defn` stays inside its module today. Under
A, changing its visibility checks other modules, so that one kind of
redefinition is slower and can be refused because of a module you are not
looking at. A typed change of type already works that way.

## Trade-offs

| | A | B | C |
|---|---|---|---|
| For users | One rule for every form | `mod` differs from the rest | Edit the file, always |
| Work in Sprint 130 | A rewrite in place for `mod`, small | The same | A refusal, small |
| Work later | `defn`, `defmacro`, `deftype`: not sized | None | None |
| Specification | §18.1, §18.4, §15.6, §5.1 and §5.5 change | `mod` added | `mod` added |

## Further detail

- **Two typed changes stay refused though a file may accept them,** and A does
  not touch them. Changing a function's type while something uses it is refused
  even if the user would still compile. Changing a type's fields needs a
  restart, because existing values have the old layout. Both have reasons that
  a user can see.
- **Q-0089** asks whether a typed alias also does what editing does. The same
  reasoning applies there, but you can answer the two differently.
- **Evidence:** `sprints/archive/sprint-121.md`, "Redefinition visibility".

## Verdict

Ruled 2026-12-22, verbatim:

> Q99: The long term fix is to have a repl undo stack and a recursive recompile based on callers. non-compiling modules should be fixed through definitions in the repl or file-editing before executing another expression. The interim is - any existing caller can remain in its current compiled state if the old GOT pointer is maintained, but calling code will have the old behaviour until the caller is recompiled (ie. due to its own repl or file edit). This would support redefinitions that change the type or reduce visibility.

This goes further than A: a typed change of type is allowed too. It replaces the
Sprint 121 rules that refuse a change of visibility, and a change of type while
something uses the function.

`sprint`'s reading, for the user to correct:

- **Interim:** a typed `defn` may change its type or its visibility, and a typed
  `defmacro` its visibility. Code already compiled keeps calling the old
  version until it is itself typed again, its file is saved, or the session
  restarts. New code sees the new version.
- **The saved file holds the new text.** If an old caller does not fit it, the
  session goes on, and the next start is locked until the caller is mended. So
  the prompt names the callers that keep the old version.
- **`mod` and `mod-`** already go through a save under Q-0087, which compiles
  dependents again. That is the long-term behaviour, and it stays.
- **Not covered:** changing a type's fields still needs a restart, because
  existing values have the old layout.
- **When:** Sprint 130 builds the typed `mod-` only. The rest is
  [ACT-1155](../../actions/ACT-1155-redefinition-that-keeps-old-callers.md),
  Sprint 131 for the interim.
