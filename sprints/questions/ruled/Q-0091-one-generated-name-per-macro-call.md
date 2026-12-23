---
id: Q-0091
title: Should `x#` give one name per macro call, or a new name every time a template is used?
status: ruled
owner: sprint
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree; every result below run by `sprint` 2026-12-22 on the oldest and newest saved builds
record: "[Language §9.8.1](../../../spec/09-macros.md#981-auto-gensym)"
blocks: closing cell HY1, which this case raises to grade A under the present text
---

# Should `x#` give one name per macro call, or a new name every time a template is used?

Q-0096 explains what `x#` is for and what names it produces.

## Situation

### What the specification says

> Within a single quasiquote expansion, all occurrences of the same `x#` produce
> the same unique generated name. Different quasiquote expansions produce
> different names, preventing accidental variable capture. (language §9.8.1)

"Quasiquote expansion" is not defined. It can mean the template as written, each
use of the template, or each macro call.

### Why `x#` can appear outside a macro

`x#` belongs to the template, not to `defmacro`. A template is an ordinary
expression that builds code, legal wherever an expression is (language §9.4.4),
so that functions can help macros build code. `x#` came along with it, but its
promise is stated for an expansion, and a function call is not one. The
specification does not say what `x#` means there. That is where the gap opens.

### What the compiler does

It gives one name for each `x#` of each written template, in each macro call.

| Case | Names | Result |
|---|---|---|
| `x#` twice in one template | Same | As specified |
| `x#` in two templates of one macro | Different | As specified |
| A macro nested in its own argument | Different | As specified, since this sprint |
| The same call, `(direct 9 2)`, entered twice | Same | Differs from the literal text. Harmless: the two never meet |
| **One template used twice in one macro call** | **Same** | **The gap** |

## Complication

A template is used twice in one call when it is in a helper function. The
ordinary case is a name for each item of a list. This macro should evaluate its
arguments in order, then call `f`:

```clojure
;; user.cl: the macro
(defmacro in-order [f & args]
  (let [ns (names args)]
    `(let ~(SexpBracket (pairs ns args)) (~f ~@ns))))

;; h.cl: an ordinary function, which the macro calls while it expands
(defn names [args]
  (match args [SNil SNil
               (SCons a r) (SCons `g# (names r))]))

(in-order sub-i64 9 2)     ; 0, with no message; 7 was meant
;; expands to: (let [g… 9  g… 2] (sub-i64 g… g…))     one name, not two
```

`names` is a `defn` because the macro needs its result, a list of names, while
it is expanding. `pairs`, not shown, is another such function: it puts each name
before its argument. Both are in `h.cl` because a macro cannot call functions of
its own module.

If each use of the template is an "expansion", the compiler breaks the
specification. If the macro call is, the compiler is right and the text is
unclear. Either way, the author gets a wrong number and no message.

**What an author can do today.** Both of these give 7:

- Let the macro call itself once for each item. Each call has its own `g#`.
- Take one generated name and join a different suffix to it for each item.

**What Clojure does.** The same as here: its `x#` is fixed when the template is
read, so a helper function returns one name each time. Clojure also has a
function, `gensym`, that returns a new name at each call. Cranelisp has no
equivalent, and that is what the author of `in-order` is missing.

## Alternatives

### A — one name per macro call; say so

The specification states what the compiler does, names the list case, and shows
the two ways to write it. `(in-order sub-i64 9 2)` still gives 0.

### B — a new name every time a template is used

`(in-order sub-i64 9 2)` gives 7, and nobody has to know the rule. The helper
`names` then returns different names each time it is called with the same
arguments. No function in the language does that now.

### C — one name per macro call, and refuse a clash

As A, but an expansion that binds one generated name twice in the same `let` or
parameter list is an error:

```text
(in-order sub-i64 9 2)
; Error: the generated name `g#` is bound twice in one `let`    ; placeholder wording
```

It also refuses a template that rebinds its own name on purpose, such as
`` `(let [x# 1 x# (f x#)] …) ``. It does not see a clash spread over nested
`let`s.

### D — allow `x#` only directly in a macro's body

Templates stay legal everywhere. `x#` in a template inside a `defn`, or inside a
`fn` in a macro, is an error where it is written:

```text
(defn names [args] … `g# …)
; Error: `g#` makes a name for a macro call; use it directly in a `defmacro`    ; placeholder wording
```

Without a function, nothing in a macro's body runs twice. So each template is
used at most once in a call, and the specification's readings agree. A helper
that needs a private name takes it as an argument from the macro. The two ways
above to write the list case still work.

## Recommendation

D, recommended by `sprint` (revised 2026-12-22, after your question why the
notation works outside a macro). It gives `x#` a meaning only where it has one,
and the wrong answer becomes an error. The check is small, because `x#` is
replaced while the form is read, and that code already runs separately for a
macro's body and for every other form. `arch` recommended A before D was raised.

## Trade-offs

| | A | B | C | D |
|---|---|---|---|---|
| The list case | Wrong, no message, documented | Right | Refused with a message, in the usual form | Refused with a message, always |
| What is lost | Nothing | Same call, same answer, for functions that hold `x#` | Rebinding `x#` in one `let` | `x#` in helper functions, also where it is safe today |
| Compiler work | None | A new primitive and a new way to compile templates; not sized | A check on each macro result; not sized | A small check where `x#` is replaced; no interface or cache change. By `sprint`'s reading, to be confirmed by `design` |
| Fits this sprint | Yes | No | Not known until designed | Yes, on that reading |

## Further detail

- **Decision that follows if A, C or D is accepted:** should the language gain a
  function like Clojure's `gensym`? It would be a new question for S131.
- **Text to change under A, C or D:** language §9.8.1, and §1.4.6, which says "Within
  a single quasiquote" and "Different quasiquotes". The user guide's sentence on
  generated names gains the list case.
- **Inside a macro too:** a `fn` in a macro's body, called twice, gives the same
  wrong 0, which is why D covers `fn` as well.
- **Older than this sprint:** the oldest saved build also gives 0.
- **The version run** gave `names` and `pairs` explicit `Sexp` list types.
- **Interfaces:** row GM-1 in the architecture's list of interfaces.
- **Design:** the frontend's design of templates, section 9.

## Verdict

2026-12-22, verbatim: "D", answering `sprint`'s request for one answer to
Q-0091 and Q-0096 together. `design` confirms the size before anything is built.
