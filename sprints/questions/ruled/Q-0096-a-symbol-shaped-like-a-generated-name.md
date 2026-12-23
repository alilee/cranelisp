---
id: Q-0096
title: Is it enough that a generated name is ordinary text in a reserved form?
status: ruled
owner: sprint
sprint: 130
raised: 2026-12-18
checkpoint: cacc2f7a plus Sprint 130 working tree; every result below run by `sprint` 2026-12-22 on the oldest and newest saved builds
record: "[A forged mark, section 9.4.1](../../../design/frontend/quasiquote-fold.md#941-a-forged-mark-hy2)"
blocks: HY2 (grade A); S130 cannot close with it open
---

# Is it enough that a generated name is ordinary text in a reserved form?

Read this before Q-0091. This file covers what `x#` is for and how well it
serves; Q-0091 covers how often it gives a new name.

## Situation

### What the notation is for

A macro often needs a temporary variable in the code it writes. An ordinary
name can clash with one the caller uses:

```clojure
(defmacro cap [e] `(let [x 1] ~e))
(let [x 100] (cap x))        ; 1: the macro's x hid the caller's

(defmacro nocap [e] `(let [x# 1] ~e))
(let [x 100] (nocap x))      ; 100
```

`x#` in a template means "a private name; I do not care what it is". Cranelisp
does not rename a macro's variables for you, so `x#` is the only protection the
language offers. The alternative is an unlikely fixed name, as in `__case__`.
The notation comes from Clojure.

### What names it produces

Names are made in two steps.

1. **When the template is compiled,** `x#` becomes a *mark*: a symbol whose text
   identifies the template.
2. **When a macro call is expanded,** each mark in the result becomes the final
   name, which identifies the call.

| Where you look | What you see |
|---|---|
| The template | `x#` |
| A mark, for example `` `x# `` typed at the prompt | `x#288eba02d2305e10-0#` |
| The expanded program | `x__auto_08481e60e6bc_0` |

The second step is new in this sprint. Before it, every call of a macro shared
one name, and a macro used inside its own argument could clash with itself:

```text
/expand (dup (dup 5))
before: (let [x__auto_1000222 (let [x__auto_1000222 5] …
now:    (let [x__auto_08481e60e6bc_0 (let [x__auto_08481e60e6bc_1 5] …
```

### Is it adequate?

| A macro author needs | Today |
|---|---|
| A private variable that no caller can clash with | Works |
| The same macro nested in itself | Works, since this sprint |
| A private name for a generated definition, `` `(defn made# …) `` | Works; the same call gives the same name, so entering it again replaces it |
| One private name used in two templates of one macro | Not directly: each template has its own `x#`. Works by naming it once, `` (let [n `x#] …) ``, and inserting `~n` |
| A private name for each item of a list | **No.** Every item gets the same name, without a message. This is Q-0091 |
| A symbol that is certainly the text the macro built | **Almost.** This is the question here |

## Complication

A symbol in a macro is only text. So the second step recognises a mark by its
text, and a macro that builds that text itself is renamed too:

```clojure
(defmacro f []
  `(quote ~(macros/SexpSym "x#0123456789abcdef-0#")))

(f)   ; before this sprint: the symbol  x#0123456789abcdef-0#
      ; now:                the symbol  x__auto_2b3586f19f48_0
```

This wrong result was introduced by this sprint's repair.

**How far it reaches:**

- The text must have exactly the form of a mark: a name, `#`, 16 hex digits, `-`, a number and `#`.
- You cannot write such a symbol in source. A macro has to build it from a string.
- It cannot capture a variable of another macro call: each call has its own names.

The same design shows in one other place. A macro that turns a generated name
into a string gets the mark, `"x#772b9fb6630dfb64-0#"`, not the final name.

The specification says nothing about the form of a generated name, so it does
not say which of the two results of `(f)` is right.

## Alternatives

### A — reserve the form

The specification says that a symbol of this form, in a macro's result, is a
generated name, whoever built it. `(f)` is then right as it stands. A generated
name remains ordinary text that a macro can match, join and pass around.

### B — remember the marks

Each compiled macro records the marks its templates hold. Only those are
renamed, so `(f)` keeps its text. A macro can still work out a real mark and
build it.

### C — make a generated name its own kind of value

A macro would receive something like `(SexpGen …)` (placeholder) and not a
`SexpSym`. Nothing built from text could ever be one, so the fault cannot occur.
Every macro that inspects symbols must then handle a second kind, and joining
text to a generated name needs its own function.

### D — make the final name in one step

`x#` is a substitution made while the macro is read. It could be replaced by an
expression that builds the final name directly, from the template's own text and
a value that identifies the call, which the compiler hands to each macro call:

```text
x#   becomes   "x__auto_" + <this call>
```

There is then no mark, nothing to recognise in a macro's result, and no reserved
form. `(f)` keeps its text. It needs Q-0091's answer D, because only a macro
call has such a value. It replaces the two-step code built in this sprint.

## Recommendation

If you choose D in Q-0091, D here, recommended by `sprint` (revised 2026-12-22,
after you pointed out that the notation is a substitution made in the parser):
it removes the cause and most of the machinery. `design` has not yet confirmed
it. Otherwise A, recommended by `sprint` and `design`: nobody meets the form by
accident.

## Trade-offs

| | A | B | C | D |
|---|---|---|---|---|
| For users | One form of text is taken, and documented | Nothing visible | Macros that inspect symbols change | Nothing visible |
| Can it still go wrong? | No: the result is what the rule says | Yes, by deliberate effort | No | No |
| Compiler work | None; tests only | About 150 lines | Every part that reads macro data; not sized | One hidden argument for each macro call; the renaming step is removed; not sized |
| Interfaces and cache | None | One public line, a cache step | A change to the language's `Sexp` type | One public line fewer, a cache step |
| Fits this sprint | Yes | Only with a late interface review | No | To be confirmed by `design` |

## Further detail

- **Link with Q-0091:** if you choose there that every use of a template makes
  a new name, the two-step design is reopened, and this question with it.
- **Purpose in the specification:** language §9.8 and §9.8.1; the reader's rule
  is §1.4.6.
- **Hand-written final names:** a program that writes `x__auto_…` itself can meet
  a generated one under every alternative. Language §9.8.2 leaves such names to the author.
- **Use today:** `x#` appears in one example and one user guide page. The
  standard library and the exemplar do not use it.
- **Q-0095,** on local names that source cannot write, is separate.

## Verdict

2026-12-22, verbatim: "D", answering `sprint`'s request for one answer to
Q-0091 and Q-0096 together. `design` confirms the size before anything is built.
