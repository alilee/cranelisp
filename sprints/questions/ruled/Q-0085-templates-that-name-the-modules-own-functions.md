---
id: Q-0085
title: Is this the rule for functions a macro calls in its own module?
status: ruled
owner: sprint
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree; today's behaviour run by `sprint` on the newest build; the new rule and its sizes are `arch`'s analysis, not built
record: "[Language §9.3.4](../../../spec/09-macros.md#934-macro-availability-and-definition-order)"
blocks: the repair of cell MC1, grade B, which S130 needs to close
---

# Is this the rule for functions a macro calls in its own module?

## Situation

You answered the first version of this question, verbatim: "Q85: I thought this
was specified clearly too. The answer is: must be compiled before macro called -
needs clarification in the spec as to what this implies about top level form
ordering and cache miss processing."

## Complication

The specification says both things. Language §5.5 gives a macro "all functions
and macros defined before them". §9.3.4, approved by you in June 2026, forbids
functions of the macro's own module. The compiler follows the second in files.
The prompt follows neither:

```clojure
(defn h [x] :macros/Sexp x)
(defmacro m [a] (h a))     ; a file: refused
(m 3)                      ; the prompt: 3, and the next start is locked
```

"Before the macro is called" can mean two places, and one of them has to be
written down.

## Why the specification says what it says

You decided this on 2026-06-03 (Sprint 76, recorded in
`sprints/archive/sprint-76.md`), after a round of pressure-testing:

- **The rule:** a macro may call, while it expands, only functions of modules
  typechecked before its own module, and macros, its own module's included.
  Its own module's functions are not available.
- **The deciding reason:** the saved session file. It was written as one
  module, with the macros first, so a macro that used a function of its own
  module would not compile again from that file. Banning it made the prompt and
  a file agree "by construction".
- **The compile order that follows:** (1) the macros, expanding every call,
  compiling dependency modules on demand; (2) the functions' signatures; (3)
  their bodies. The ban is what makes this order sound: nothing in pass 1 can
  need pass 3.
- **What went wrong since:** §5.5 was never brought into line, and the prompt
  never enforced the ban. So the prompt accepts what the next start refuses.

`arch`'s case for A rests on one change: the saved file now keeps the order you
entered, so the reason for the ban has gone. But A replaces the three-pass order
with a compile in the order of the forms, and that is where its cost lies.

## Alternatives

### C — keep the June rule (your third reading)

```clojure
(defn h [x] :macros/Sexp x)
(defmacro m [a] (h a))     ; refused, at the prompt and in a file
```

- A helper a macro calls while it expands lives in another module, which is
  compiled first; a module is not typechecked until the macros it uses are.
- Macros of the same module, and code a macro *produces*, are unaffected.
- The compiler already works this way in files. The prompt's refusal is
  section 34, 60 to 80 lines, and fits S130. §5.5 is corrected to match.
- Every program valid under C stays valid under A, so A can follow later
  without breaking anything.

### A — above the `defmacro`

```clojure
(defn h [x] :macros/Sexp x)
(defmacro m [a] (h a))     ; accepted
(m 3)
```

- **Form order:** `h`, and everything `h` needs, stands above the `defmacro` and
  is compiled first. If any of it stands below, the `defmacro` is refused and the
  error names it. All other functions may still refer to later ones.
- **Cache miss:** the module is compiled in that same order.
- **Cache hit:** the module is loaded whole and no macro runs, so order does not
  matter.
- **At the prompt:** `h` cannot be redefined so that it needs something entered
  after `m`, because the saved file would not load. With the same type, the next
  use of `m` runs the new `h`; code already expanded stays as it is.

### B — above the first call

```clojure
(defmacro m [a] (h a))     ; accepted, not checked yet
(defn h [x] :macros/Sexp x)
(m 3)
```

A mistake inside `m` is then reported where `m` is called, not where it is
defined.

### Under both

Code that a macro *produces* may call any function of the module, in any order.
That works today and only the text is wrong:

```clojure
(defmacro m [a] `(h ~a))
(defn k [] (m 2))          ;=> 3
(defn h [x] (primitives/add-i64 x 1))
```

## Recommendation

`sprint` now recommends C for S130: it is what you decided in June, what files
already do, and the only alternative that closes MC1 this sprint. A stays open
as a later relaxation. `arch` recommended A before C was written down.

Earlier recommendation:

A, recommended by `arch` and `sprint`: a macro is checked where you define it,
and reading down the file tells you what it can use.

It does not fit S130. Until it is built in S131, the prompt would refuse what a
file refuses, so that no session locks. Every program accepted meanwhile stays
valid.

## Trade-offs

| | A | B |
|---|---|---|
| For users | Helpers go above the macro | Helpers may go below it; errors appear later |
| Compiler work | Medium to large in the main program, small in the type checker | A's, and more in the type checker |
| Risk | Which `impl`s a helper needs is still to be designed | The same, and later errors |
| Interfaces and cache | None expected | None expected |
| Fits this sprint | No, S131; the prompt's refusal fits, 60 to 80 lines | No |

## Further detail

- **What would be wanted from you:** A or B, and whether the refusal at the
  prompt is acceptable for one sprint.
- **Specification:** language §5.5, §5.13, §9.2.5, §9.3.4, §9.12; REPL §18.
- **Why the June rule can go:** the saved file then listed macros first. It now
  keeps the order you entered.

## Verdict

Ruled 2026-12-18, verbatim: "C".

The June 2026 rule stands. While it expands, a macro may call only functions of
modules typechecked before its own module, and macros, its own module's
included. The prompt refuses its own module's functions as a file does
(section 34 of the binary design), and language §5.5 is corrected to match;
`spec`'s exact wording comes to you first. A stays open as a later relaxation.
