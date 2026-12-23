# `defmacro` Shape Parse and Clause Synthesis

Interior design for `crates/cranelisp-frontend/src/defmacro.rs` — the frontend's
macro-definition surface. Spec: `spec/09-macros.md`.

This is **shape recognition and synthesis, not execution**. The frontend parses
the written `defmacro` form into a structural description and, on request,
synthesises an ordinary function definition for one clause. It never looks a
macro head up against a symbol table, never dispatches, and never calls compiled
code. Recognition and execution belong to the binary.

## 1. Shape parse

`parse_defmacro(sexp) -> DefmacroInfo` extracts the name, the optional docstring,
and the clause list, accepting both spellings §9.2.1 defines: the single-clause
shorthand `[params] body` and the multi-clause `([params] body)+`. Private
`defmacro-` sets the visibility bit. `DefmacroInfo` and `MacroClause` live in
`cranelisp-types` so the binary can name them uniformly after `build_form`; each
clause carries its fixed parameters, an optional rest parameter, and its raw
`body_sexp`.

The macro name and every parameter are binders and reject a qualified or dotted
spelling through the shared helper (`binder-head-reject.md`).

`is_defmacro`, `is_begin` and `flatten_begin` are the recognition helpers the
orchestrator uses to decide what it is holding before it calls a builder. They
are shape predicates over `Sexp`, with no symbol-table knowledge.

### 1.1 Every clause has exactly one body and at most one rest parameter, last

Both clause spellings produce a clause through the same rules, so neither can
accept a shape the other rejects:

- **One body.** The explicit clause already requires exactly two elements. The
  shorthand requires the body to be the last element of the form; a form after
  it is a located error at that form, as at the AST builder's body seam
  (`enforcement-matrices.md` §1). Keeping the first body and dropping the rest is
  the silent-drop class.
- **Rest last, at most once.** One parameter-sequence rule serves both the
  top-level parameter list and a bracket-destructuring pattern: it splits the
  written items into fixed items and an optional rest name, and rejects any item
  after a rest marker, at that item's span (§9.2.2: "exactly one … MUST be the
  last"). The two callers differ only in what a fixed item may be — a symbol or a
  nested bracket at top level, a symbol inside a bracket. A per-caller rest loop
  is how the overwrite and the accepted trailing parameter arose; the shared rule
  closes them for both callers at once.

A rest parameter is a simple symbol only (§9.2.1, S124-Q2), so `[& [a b]]` is
rejected. The reader carries that reject: it reads `&` only when a name follows
(§1.4.8), so `& [a b]` fails at the `&` and never reaches this parser. The
parameter-sequence rule therefore needs no rest-shape check of its own.
*Falsifier:* a reader that accepts `&` before a bracket.

## 2. Clause synthesis

`synthesize_macro_clause_defn(name, clause, span)` answers the finished `Defn` of one
clause ([row GM-2](../arch/interfaces.md#a-generated-name-is-made-in-the-macros-own-clause-row-gm-2)):

1. **Synthesise the form.** A private function writes an ordinary private function:

   ```clojure
   (defn- macro-clause
     [: (macros/SList macros/Sexp) ARGS  : primitives/String CALL]
     <chain>)
   ```

   `ARGS` and `CALL` stand for locals of the clause's own (§2.4). `<chain>`
   destructures the arguments (§2.1) and ends in the clause body, constrained to
   `Sexp` (§2.2).
2. **Lower its templates,** as a clause: the one place an `x#` is legal
   ([quasiquote fold §9.2](quasiquote-fold.md#92-where-x-is-legal)). A lowered `x#`
   reads `CALL`, the identity of the call.
3. **Build it** through the per-form builder, as any definition.
4. **Set the name** on the built `Defn`. `name` is the binary's key for the clause,
   which cannot stand at a head
   ([binder-head reject §7.3](binder-head-reject.md#73-generated-names-and-the-compilers-own)).

An error of steps 2 and 3 is the user's, located in the `defmacro` form. That step 3
answers one function is an invariant of step 1, not a case the caller sees.

- **Every clause has both parameters,** whether or not it holds an `x#`, so all clauses
  have one type, `(Fn [(SList Sexp) String] Sexp)`. The binary's scheme states the same
  type and is compared with it at every `defmacro`.
- **The clause must hold its body as written.** The locals are chosen from the text
  (§2.4). A lowered body already names a `CALL`; synthesis would choose another prefix
  and leave that name unbound. `parse_defmacro` and `build_form` both give the written
  body ([quasiquote fold §1.1](quasiquote-fold.md#11-placement-within-each-chokepoint)).

Three properties of the outer shape are load-bearing.

**The parameter type is fully qualified.** `macros/SList` and `macros/Sexp` are
written qualified because the synthesised `defn` lands in the *user's* module,
where short-name resolution is current-module-only (Principle 17). A bare `SList`
would require an explicit `(import [macros …])` in the user's scope; the
qualified form bypasses short-name lookup entirely and works regardless of what
the user imported. It is not enough by itself: a qualified name is read through the
module's aliases, so the compiler's own references also carry the module they name
([reference scope §3.2](reference-scope.md#32-quoted-data-and-macro-synthesis)).

**Annotations are constructed `Sexp::Annotated` nodes.** A synthetic tree bypasses
the reader, so the synthesiser builds the same structural node that reading
`:type form` would produce. If the annotation representation changes, these are
the sites that change with it — there is no second spelling that the AST builder
also accepts.

**The outer span is the span the caller supplies**, the whole `defmacro` form,
so a diagnostic raised against the synthesised function as a whole traces to the
form the user wrote.

### 2.1 Argument destructuring

The clause's first parameter is the argument list, an
`(SList Sexp)`. The chain destructures it with nested matches, one
`(macros/SCons head tail)` peel per fixed parameter:

```clojure
(match ARGS
  [(macros/SCons p1 TAIL2)
    (match TAIL2
      [(macros/SCons p2 TAIL1)
        (match TAIL1
          [(macros/SCons p3 rest-or-tail) <body>])])])
```

A rest parameter binds the final tail directly; without one, the last peel binds
a discardable tail. Each peel carries a wildcard arm returning a dead `Sexp`
value: arity is validated before invocation so the arm is unreachable, but the
typechecker requires exhaustive coverage of `SList`.

A bracket-destructuring parameter adds an inner peel of `SexpBracket` and then
walks its inner `SList`. Inner tails have a role of their own (§2.4); with the
outer tails' names they would shadow the outer chain's bindings and silently
mis-destructure.

### 2.2 The body is constrained to `Sexp` in every clause shape

§9.2.3 requires a macro body to have type `Sexp`, and §9.9.1 requires the
mismatch to be reported at the offending clause body within the `defmacro` form
(S124-Q3). The synthesiser wraps the clause
body itself in a `:macros/Sexp` annotation node. That one node:

- **constrains every shape alike.** A nullary clause returns its body bare and a
  rest-only clause binds with no dead arm, so a constraint that comes from the
  dead arms reaches neither (ACT-1057). The annotation does not depend on the
  parameter shape.
- **locates the mismatch.** The annotation node carries the body's own source
  span, so typecheck's annotation check reports a non-`Sexp` body at that body,
  inside the `defmacro` form, and names the offending clause of a multi-clause
  macro. The dead arms keep synthetic spans; once the body is annotated they
  agree with it and never decide the error.

Rejected alternatives:

- **A dead arm, or a `Sexp`-typed wrapper, for the parameterless shapes.** It
  constrains the body only through a synthetic span, which is the second half of
  ACT-1057's defect.
- **Annotating the whole chain or the function's return.** The chain's innermost
  arms unify with each other before the outer annotation is checked, so the
  mismatch is still raised at a dead arm's synthetic span.
- **The `defmacro` form's span on the annotation.** It equals the synthesised
  function's own span. Typecheck records expression types by span, so two nodes
  of different type sharing one span is a collision this design avoids.

*Falsifiers:* a nullary or rest-only clause whose body is not `Sexp` that
compiles; a mismatch located outside the source span of the `defmacro` form. The
second depends on typecheck reporting an annotation mismatch at the annotation
node's span, as it does today; a change there moves this location.

### 2.3 Shared construction

Both this module and `quasiquote.rs` build synthetic `Sexp` trees, and both draw
their primitives from `synth` rather than hand-rolling the
`Sexp::{Symbol,List,Bracket}` plus `next_synthetic_span()` shape. The
destructuring *pattern* `(macros/SCons head tail)` is built by the same
`synth::cons` that construction uses, so the pattern and the value it must match
cannot drift apart. The §2.2 annotation is the one synthetic node that carries a
source span instead of a synthetic one.

### 2.4 The clause's own local names

**In source** (S130). The clause binds locals
of the compiler's beside the program's parameters. None may meet a name the clause
holds: with a fixed text a program can write, such as `__bracket_1__`, a parameter of
that name was bound twice, and one such macro gave a wrong value.

**The rule.** The synthesiser walks the clause's parameters and body once, and takes
the smallest n for which no symbol there starts with `clause<n>-`. n is 0 in almost
every clause. `ClauseLocals` in `defmacro.rs` makes every local, from a closed set of
roles, so no builder holds a literal.

| Local | Where |
|---|---|
| `clause<n>-args` | the first parameter, the arguments |
| `clause<n>-call` | the second parameter, the call's identity |
| `clause<n>-tail-N` | the tail after a fixed parameter |
| `clause<n>-bracket-N` | the argument a bracket pattern opens |
| `clause<n>-items-N` | that bracket's `SList` |
| `clause<n>-inner-tail-N` | the tail inside a bracket pattern |

- The body is fully expanded when a clause is made, so the walk sees every name the
  clause will ever hold, a call of an imported function included.
- *Quoted data is walked too,* because the walk runs before quotes are lowered, when a
  quoted name is still a symbol. It could not meet a local in any case: lowering makes
  it a string, which neither binds nor refers. A name the body builds from a string when
  it runs is in the macro's output, which is compiled apart from the clause.
- *The names are the same at every start.* n depends on the clause's text alone, not on
  a counter, an order or the process. So a cached clause and a fresh one hold the same
  names.
- *A user never sees one.* `/expand` shows a macro's output, and no local is in it. A
  macro's shown signature comes from its written parameters. *Asserted,* by reading.
  *Falsifier:* any output that shows a `clause<n>-` name the program did not write.

**The other names the frontend puts beside a program's own:**

| Name | Can a program write it | What keeps them apart |
|---|---|---|
| the rest parameter, bound as the last tail | it is the program's own name | none needed |
| `_`, the dead arm | yes, and it binds nothing | none needed |
| `macro-clause`, the form's head | yes; it is replaced on the built `Defn` (§2) | none needed |
| the `macros/` constructors and functions, `primitives/String` and `primitives/str-concat`, here and in the quote lowering | they are references, not binders | a local cannot hold a `/`, and each is read at the module it names, whatever the program's aliases ([reference scope §3.2](reference-scope.md#32-quoted-data-and-macro-synthesis)) |
| `defn-`, `match` | yes, with the same meaning | none needed |
| `quote`, `quasiquote`, `unquote`, `unquote-splicing`, `anon-fn`, written by the reader for its short forms | yes, with the same meaning | none needed |
| the name from `x#` | yes: a template may define a function with it | [its own rule](quasiquote-fold.md#9-auto-gensym-names) |

The quote lowering binds nothing: it builds applications only.

#### A name built to meet a local (XN4)

A macro can build a parameter's name from any text, `(clause bracket 1)` or
`clause0-bracket-1` included. The rule covers it: the walk sees the name in the clause
and takes another n. So no name has to be refused, and the program gets its answer.

**Rejected.**

- *Texts that no source symbol has,* such as `(clause bracket 1)`. A macro can still
  build one, and gave a wrong value.
- *Refusing the built name*
  ([binder-head reject §7.8](binder-head-reject.md#78-the-same-rule-for-local-names)).
  The clause passes the same builder as a program's forms, so with unspellable locals
  the check would refuse the compiler's own in every macro.
- *A separate kind of name,* carried as a type through the form, the tree, typecheck and
  the backend. It gives the same at the price of a change to every crate that reads a
  `Symbol`.

| Row | Observes | Plant |
|---|---|---|
| CL1, frontend | Every name a clause binds is the program's, or occurs nowhere in its parameters and body: no parameter, fixed parameters, a rest, brackets, and names that start with `clause0-` and `clause1-`, `clause0-call` among them, written, in a `let` in the body and in quoted data. One clause synthesised twice, with others between, has equal locals | n fixed at 0; n taken from a counter |
| CL2, frontend | Every local that a `match` opens is the one the chain bound for it, and no two live locals share a name | the inner tail given the outer tail's role |

The end-to-end rows are `qa`'s (S130 evidence delta).

**Grade.** *A clause's local never meets a name the clause holds:* **measured,** by
CL1, on one choice at one site.

## 3. What this surface does not decide

- **Whether a clause matches a call.** Arity and structural clause matching
  happen at invocation, in the binary.
- **When clauses are compiled.** The orchestrator compiles each synthesised
  clause definition through the normal pipeline and registers the results; the
  frontend hands back a built `Defn` (§2) and stops.
- **The mismatch text.** Typecheck words the annotation mismatch; the frontend
  supplies only the constraint and its span.
- **Macro availability.** A macro is available only to forms after its own
  `defmacro`, in source order. That is the architecture's rule
  ([macro availability decision](../arch/macro-availability-model.md#1-the-rule)), and the frontend neither
  enforces nor depends on it.

## 4. Unit scenarios

| Mechanism | Positive | Negative |
|---|---|---|
| Shorthand body | `(defmacro m [x] x)` keeps one body | `(defmacro m [] 1 2)` rejects at `2` |
| Rest placement | `[& r]`, `[x & r]`, `[[a & r] b]`, `[[a & r] & s]` | `[& r x]`, `[& r & s]`, `[[& r a]]`, `[[& r & s]]`, each at the item after the rest; `[& [a b]]` at the `&`, by the reader |
| Finished clause | the `Defn` has the given name and two parameters, the list and the `String`, with and without an `x#` in the body; a program's own `macro-clause` beside it is untouched | an error in the body, and an `x#` inside a `fn`, are each refused at their own span |
| Body constraint | the synthesised clause for `[]`, `[& r]`, `[x]` and `[[a] & r]` wraps the body in one `macros/Sexp` annotation carrying the body's span | — |

## Cross-references

- `spec/09-macros.md` §9.2 and §9.9.1 — the `defmacro` form, its parameters and its return-type constraint; `spec/01-lexical.md` §1.4.8 — the rest marker.
- [macro availability decision](../arch/macro-availability-model.md), `design/arch/macro-expansion-ownership.md` — where recognition and execution live.
- `design/frontend/quasiquote-fold.md` — the sibling synthetic surface and the desugar contract.
- `design/frontend/binder-head-reject.md` — the macro-name and parameter binder reject.
- `design/frontend/enforcement-matrices.md` §1 — the body seam the shorthand mirrors.
