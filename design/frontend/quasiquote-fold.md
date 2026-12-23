# Quasiquote/Quote Desugaring and the AST-Entry Fold

Interior design for `crates/cranelisp-frontend/src/quasiquote.rs` and its fold
into the AST chokepoints. Spec: `spec/09-macros.md` §9.4.

Quote and quasiquote are legal **wherever an expression is legal** — a template
in an ordinary `defn` body or at top level is as valid as one in a `defmacro`
clause (spec §9.4.1 makes quasiquote reader-level sugar with no macro-body
restriction). Desugaring is therefore a property of every form, not of one call
site, and the design's whole job is to make that structural rather than
remembered.

## 1. The fold point

Desugaring folds into the two AST-entry chokepoints as their first step, so **no
caller can forget it** (Principle 7, Principle 18):

| Chokepoint | Production callers |
|---|---|
| `build_forms(sexps)` | int's one form-build path (`src/worker.rs`) |
| `build_form(sexp)` | test helpers; the single-form public entry |

`build_expr` is the internal expression-recursion primitive and the
bare-expression branch of `build_forms`. Its one production direct caller outside
the crate is typecheck's §7.1 method-tail judgment, which builds a subtree of a
form `build_forms` has already desugared. `build_expr` does not fold: folding
there would re-walk each subtree once per level of nesting, so it trusts its input
and keeps the backstop (§3) as the structural guard.

### 1.1 Placement within each chokepoint

Both chokepoints desugar the **whole** tree they receive before any head-shape
dispatch or annotated-node consumption.

- `build_forms` maps the desugar over the input slice once, up front, then runs
  the dispatch loop over the desugared vector. `expand_quasiquotes` preserves
  structure — each slice element maps to exactly one element, and an
  `Sexp::Annotated` remains one node — so desugar-then-build is order-safe and BC
  §1 invariant 9 is unaffected.
- `build_form` desugars its one form, then dispatches.
- **A `defmacro` form is the exception.** Its clause bodies
  are folded to refuse what a clause refuses (§9.2), and the result is discarded:
  the `DefmacroInfo` holds each body as written, as `parse_defmacro` gives it.
  Clause synthesis chooses its locals from the written body and lowers it
  ([clause synthesis §2](defmacro-synthesis.md#2-clause-synthesis)).

The public `build_form` is the desugar composed with a private
`build_form_inner` that assumes desugared input; `build_forms`' internal dispatch
calls the inner function, because it has already desugared the slice. That keeps
exactly one pass per form. Calling the public entry from the loop would also be
*correct* by idempotence, at the cost of one extra tree walk per top-level form.

## 2. Idempotence — the transform is a fixpoint

For every `Sexp s`, `expand_quasiquotes(expand_quasiquotes(s))` is structurally
identical to `expand_quasiquotes(s)`, **including spans and minted gensyms**. One
pass reaches the fixpoint: no quote-family head symbol in operator position
survives it.

Four facts hold it up, and each is worth an assertion:

1. The transform rewrites exactly the arity-2 list forms whose head symbol is
   `quote` or `quasiquote`, and structurally rebuilds every other node by
   recursing into its children.
2. Output heads are `macros/SexpSym`, `macros/SexpList`, `macros/SCons`,
   `macros/sconcat` and their siblings — none of which is a quote head. A quoted
   occurrence of the *word* becomes a string: `'quote` → `(macros/SexpSym "quote")`,
   where the token now sits inside a `Sexp::Str` and can never again be a head
   symbol.
3. Generated names (`x#`) and synthetic spans are made **only** while rewriting a
   template. A second pass finds no template, mints nothing, and returns a
   bit-identical tree. This is what makes the fixpoint hold including spans
   rather than merely up to structure. The written spans that lowered containers
   carry (§8.2) are copied from the template once and are untouched by a second
   pass.
4. `unquote` and `unquote-splicing` are meaningful only inside a template. A
   depth-0 `(unquote e)` or `(unquote-splicing e)` folds `e` in place, at the
   position it was written, so a template nested inside an unquote is desugared
   in the same pass. The lowering never re-walks its own output: everything it
   emits is either constructor applications it built or an unquoted expression
   already folded.

Every production path folds a form once. The property is what makes a second pass
harmless, whoever adds one.

## 3. Backstop — a surviving quote head is a bug

`build_list_expr` rejects a surviving `quote`/`quasiquote`/`unquote`/
`unquote-splicing` head. The rejection **stays**, as the structural enforcement
that the fold ran. Post-fold its two cases mean different things:

- A surviving **`quote` or `quasiquote`** head is always a compiler bug: these are
  desugared wherever they appear, so arrival means a new form-entry chokepoint
  was added that bypassed the fold. The backstop converts a silent mis-lowering
  into a loud diagnostic at exactly the seam that assumed desugaring.
- A surviving **`unquote` or `unquote-splicing`** head may also be a genuine user
  error — `~x` written outside any template. The transform leaves such forms
  untouched, so rejecting them is correct.

The backstop is a fence, not a feature gate. It is not removed or weakened.

## 4. The family is covered uniformly

The reader lowers the sigils at read time (`'x` → `(quote x)`, `` `x `` →
`(quasiquote x)`, `~x` → `(unquote x)`, `~@x` → `(unquote-splicing x)`), so all
four reach the fold as list forms. One walk covers the family: `quote` routes to
pure structural quotation; `quasiquote` routes to the depth-tracked template
expansion, which resolves unquotes at depth 0 and re-quotes them structurally at
greater depth; standalone unquotes fall through to §3.

### 4.1 One classifier decides membership

Membership is decided once, by `cranelisp_types::quote_head`
(`design/arch/interfaces.md` §"Reader-quote structural predicate"). The frontend
carries **no** local notion of what a quote is; creating an
`is_quote`/`is_quasiquote` helper here is a review reject. Int's two scope-aware shields consume the same function, so the
fold and the shields cannot disagree about which subtree is data — the divergence
that would double-desugar or mis-qualify a quoted subtree is unrepresentable
rather than merely tested for.

**The exactness is a condition on the classifier, not an assumption about it.**
The classifier recognises a bare-symbol head with full string equality and
exactly two children, so a qualified spelling such as `macros/quote` is not a
quote head. If `cranelisp-types` ever widened recognition — a qualified head, a
suffix match, another arity — the fold would silently change meaning. That is the
standing falsifier, and it is why the unit tier keeps the equivalence pins.

Three sites consume the classifier, and two of them carry **negative** facts a
careless rewrite loses:

| Site | Decision | Must preserve |
|---|---|---|
| The fold's list arm | `Quasiquote` → template expansion; `Quote` → structural quotation | `Unquote` and `UnquoteSplicing` **fall through to ordinary child recursion**; §3, not this arm, reports them |
| `expand_qq_list`, `macros/SexpList` branch | `Unquote` → depth-0 splice / depth-n re-quote; `UnquoteSplicing` → depth-0 error / depth-n re-quote; `Quasiquote` → depth increment | `Quote` is **not** tested here and must not become tested: a `(quote …)` inside a template is re-quoted structurally like any other list |
| Splice detection for a template's children | `UnquoteSplicing` at depth 0 | the depth-0 guard stays outside the classifier |

The bracket branch keeps its own guard: special heads are recognised only under
`macros/SexpList`, because a bracket cannot carry one. That is a *position* rule
and stays in the fold; the classifier answers only "what head is this".

`QuoteHead` is a closed sum so that a new quote head fails to compile at every
walker. The frontend matches on it **without a `_` arm**: each site names all four
variants and `None`, grouping the ones it treats alike so the grouping is a
visible decision rather than an accident. A wildcard arm forfeits the point of the
closed sum.

## 5. The pipeline chain

The chain is drawn in [the master design](frontend.md#3-form-classification-and-dispatch).
Desugar runs **after** macro expansion and **before** per-form build. That
ordering is load-bearing for §6.

## 6. The paired seam — int's quote shield

The frontend's side of the contract: it desugars the quote family **exactly once,
at the `build_forms`/`build_form` boundary, over the fully-macro-expanded tree**.
It does **not** desugar before macro expansion, so **macros receive raw
`(quote …)`/`(quasiquote …)` argument sexps** — the conservative semantics, where
a macro sees the sexp the user wrote. Desugaring before expansion would change
macro-argument representation observably.

The complementary obligation is int's and is named here, not designed here:
Pass-1 macro expansion must not rewrite the interior of quoted literals. It holds
`quote` subtrees verbatim and, within `quasiquote`, descends only into unquote
bodies — the ordinary expression positions where a macro call *should* expand —
tracking nesting depth so a nested quasiquote stays shielded. Without the shield,
a macro-call-shaped list inside quoted data would be expanded as code: silent data
corruption. `design/int/int.md` owns it.

Both halves recognise the family through the one classifier (§4.1), so "shield
and fold stay in lockstep" is a property of the code rather than a discipline.

## 7. Testability

The fold is unit-testable at the frontend boundary with no session, and four
classes of assertion discriminate different failures:

- **Positive** — a template in an ordinary `defn` body and at top level builds to
  the `macros/`-constructor AST, for each of the four family members.
- **Idempotence** — a second desugar is bit-identical for representative inputs
  including `'quote`, `` `(m ~x) `` and nested templates, asserting span and
  gensym stability (§2).
- **Backstop** — a hand-built surviving `(unquote x)` outside any template still
  errors at `build_expr`, and a raw `(quote x)` fed to `build_expr` directly still
  hits the backstop, because `build_expr` does not fold.
- **Classifier equivalence** — the two negative facts of §4.1 get their own pins,
  because a passing suite does not discriminate them: a `(quote …)` inside a
  template is re-quoted structurally rather than routed to structural quotation,
  and a standalone unquote still reaches the backstop. A wrong-arity control
  (`(quote a b)`) and a qualified-head control (`(macros/quote x)`) must both
  remain ordinary lists.
- **Nesting** (§8) — a quoted form whose lowered depth is exactly the limit
  lowers, and one level more is refused at its written list's span; the same
  pair for a template whose written nesting is at the limit; each lowered
  container's span equals the written node it replaced and occurs once in the
  output; a list far past the limit is refused without its chain being built;
  an unquoted or spliced expression adds no emitted depth, so a form the gate
  builds is not refused by the lowering.

## 8. Nesting

The fold and the lowering run between the binary's expand loop and the gate, on
a tree no walk has counted since expansion. They bound themselves with
`COMPILATION_NESTING_LIMIT`, in the unit and with the location rule of
[the master design](frontend.md#4-the-compilation-nesting-limit).

### 8.1 Two bounds: what the walk descends, and what it emits

- **The descent.** The fold and the template walks count the levels of the
  input they descend, from the form's root through the quote into the template,
  and on into an unquoted or spliced expression from the position it was
  written. Written input has already been held to the limit by the reader and
  macro-written input by the binary's walks. The count bounds the fold's own
  recursion for any caller, including one that hands `expand_quasiquotes` a
  hand-built tree. This count is a nesting level; it is separate from the
  quasiquote level the template walk carries for unquote resolution.
- **The emitted tree.** The lowering computes the depth of what it emits, in the
  levels the gate will count. That is one for the container's constructor, one
  for each cons cell or `sconcat` before an element, and the element's own
  emitted depth; a lowered atom is one level (an `x#` two, §9.3), and an unquoted or spliced
  expression is none, because the lowering emits it as written. When a lowered container's depth passes the
  limit, the lowering refuses at that container's written span (§8.2). The
  innermost such container is found first, because depth is computed as each
  container is completed.
- **Depth is checked before the chain is built.** A container's depth follows
  from its elements' depths alone, so the lowering refuses before it allocates
  the cons chain. Building first and refusing after would leave a chain n deep
  for a flat list of n elements, and dropping it would recurse n deep, so a long
  enough list would exhaust the stack instead of being refused.
- **No second pass.** An unquoted or spliced expression is folded in place
  (§2), so the lowering's output is never walked again inside the frontend. A
  re-walk of the output would be one more recursion on the emitted tree and
  would need its own bound.

The emitted bound counts only what the lowering itself emits — constructors,
cons cells, `sconcat` joins and lowered atoms — so an unquoted or spliced
expression adds no emitted depth. Its own nesting is held by the descent bound,
and the whole tree by the gate. Counting it in bracket levels would refuse forms
the gate builds, because the gate does not count the fixed-shape brackets
(`let` binding vectors, parameter vectors, `match` arm vectors) such code may
hold. Neither bound therefore refuses a form the gate would build
([row NL-1](../arch/interfaces.md#the-compilation-nesting-limit-row-nl-1)).

### 8.2 Lowered containers carry their written span

Each container the lowering emits in place of a written list, vector or
annotated form — the `macros/SexpList`, `macros/SexpBracket` or
`macros/SexpAnnotated` application — carries that form's span. The root of a
lowered quote carries the span of the `(quote …)` or `(quasiquote …)` form it
replaces. Cons cells, `sconcat` joins, constructor heads and lowered atoms keep
fresh synthetic spans.

- **Spans stay unique.** Each replacement is one-for-one, and the written node
  leaves the tree as its container enters it. The reader's sigil list and its
  head symbol share one span, and both leave the tree, so their span appears
  only on the root that replaces them. The span-keyed consumers that depend on
  uniqueness ([backend-keyed consumer §1.1](../arch/backend-keyed-consumer.md))
  therefore see no duplicate.
- **Any diagnostic inside quoted data is better placed.** Every error located at
  a lowered container now names the written list rather than a synthetic
  position. One example is a missing `macros` constructor under an empty
  prelude.
- **A template that a macro wrote has empty spans.** Its containers carry empty
  spans in turn, and the binary re-anchors them like any expansion output.
- **Falsifier:** a span-keyed consumer that finds two nodes with one span in a
  lowered tree.

### 8.3 A flatter lowering for long lists

**Potential extension.** A quoted list of n elements lowers to a cons chain n deep, so a flat list of
about 510 elements is refused although the user wrote no nesting. The user
ruled on 2026-12-07 not to change this in S127; the design is carried as
[ACT-1126](../../sprints/actions/ACT-1126-chunked-quote-lowering.md). Its
trigger is a user or corpus program that meets the limit through a flat quoted
list. The longest quoted or quasiquoted list in `stdlib/`, `examples/`,
`exemplar/` and `repl/demos/` has 7 elements (measured 2026-12-07).

- **The rule.** Split a run of n consecutive elements into chunks of length
  c = max(16, ⌈√n⌉). Each chunk lowers to the cons chain it lowers to today, and
  the chunks join by right-nested `macros/sconcat`, the join the splice path
  already uses for its segments. A run of 16 or fewer elements is unchanged.
- **Depth.** A flat list costs about 2√n levels instead of n, and passes the
  limit at about 65,000 elements.
- **Cost.** `sconcat` copies its left argument, so a right-nested join copies
  each chunk once and building stays linear in n
  ([Principle 27](../arch/principles/27-dev-tier-optimises-only-against-blow-up.md)).
- **Surface.** No public item, schema, ABI or specification changes: `sconcat`
  is a public `macros` primitive (spec §9.7.3), and spec §9.4.4 promises only
  ordinary applications of that module.
- **Not changed by it.** Nested quoted data still costs three levels per written
  level (`'(a (a …))` is refused past about 170 written levels).

**Rejected alternatives.**

- *A balanced `sconcat` tree.* It gives logarithmic depth but copies each
  element once per level, which is n log n and changes the growth rate.
- *Quoted data as a constant.* Lowering a quoted form to one static value would
  remove nesting cost entirely. It needs a new expression form crossing types,
  typecheck and the backend, so it belongs to `arch`. Its trigger is quoted
  nesting depth, not breadth, meeting a user.
- *A vector literal passed to a list builder.* The vector literal is flat, but
  the builder would be a new `macros` primitive, a change to the surface spec
  §9.7 defines.

## 9. Auto-gensym names

**In source** (S130). The user answered D to
[Q-0091](../../sprints/questions/ruled/Q-0091-one-generated-name-per-macro-call.md)
and [Q-0096](../../sprints/questions/ruled/Q-0096-a-symbol-shaped-like-a-generated-name.md),
and `arch` approved the interface as
[row GM-2](../arch/interfaces.md#a-generated-name-is-made-in-the-macros-own-clause-row-gm-2).
### 9.1 What the name belongs to

An `x#` name belongs to one macro call. All uses of `x#` in one template share it;
another template of the same call, and any other call, gets another name. A name baked
into the compiled clause cannot do this (HY1): two calls share it, and so can two
macros compiled by different processes.

A local is met only inside the expanded form it was made in. A *definition* named
from `foo#` is met again, by a later turn and by a cached importer, and language
§9.6.1 expects an identical call to give the same names. So the name is a function of
the written call, not of a process.

### 9.2 Where `x#` is legal

`x#` at the outer level of a template is legal only in a macro clause's body, outside
any `fn`. Elsewhere it is a located error at the symbol. Templates stay legal
everywhere.

- *The reason.* Only a macro call has an identity to name from. And with no function
  around it, nothing in a clause's body is evaluated twice, so each template is used
  at most once in a call.
- *The two cases are told apart by entry.* Clause synthesis lowers a clause;
  `build_form` and `build_forms` lower every other form, and refuse. A `defmacro` form
  given to those two is checked as a clause is (§1.1), so a dry run meets the same
  refusals. A lowered clause never returns to them.
- *`fn` is judged where it is code:* a list headed by a function head, in active
  position, an unquote's body included. A `fn` that is template text,
  `` `(fn [x#] x#) ``, is data, and its `x#` is legal.
- *The function heads are the builder's:* `fn` and `lambda`. The language has only
  `fn`, but `build_list_expr` also builds a function from `(lambda [x] …)`. A refusal
  that named `fn` alone would let one template be used twice in a call, which is the
  wrong value it exists to stop. The builder and the fold ask one predicate, so if the
  spelling is withdrawn, or `#(…)` is built, both change together.
- *Under a nested quasiquote* `x#` is data, and stays as written. It gets its meaning
  when the code that holds it is itself compiled.
- *A plain quote depends on where it stands.* A quote that is active code, `'x#` or one
  inside an unquote, leaves `x#` as written. A quote in a template's own text is part of
  that text (§4.1), so in `` `(f 'x#) `` the `x#` gives the generated name.

### 9.3 One substitution

In a clause's body the fold replaces `x#` by an expression that builds the final name:

```clojure
(macros/SexpSym (primitives/str-concat "x__auto_<n>_" CALL))
```

`n` is the template's place among the clause's templates. `CALL` is the clause's second
parameter, a `:primitives/String` that every clause has, with or without an `x#`. It is
one of [the clause's own locals](defmacro-synthesis.md#24-the-clauses-own-local-names),
so it meets no name the clause holds. One call runs one clause,
so `n` separates its templates, and `CALL` separates calls.

- The macro receives the final name: matched, joined or turned into a string, it is the
  text the expansion shows.
- Nothing reads a macro's output for generated names.
- The name reads back to one stem, one `n` and one `CALL`: they are cut at its last
  `__auto_`. So two different sets never give one text. This rests on the two text
  conditions on `CALL` below.
- The lowered `x#` is two applications deep, one more than any other atom, and the
  fold counts it so (§8.1).

**What the binary supplies:** one string for each macro invocation, passed as an owned
value. `synthesize_macro_clause_defn`'s rustdoc states its contract:

- it is not empty, and holds symbol characters only;
- it never holds `__auto_`, and starts with a letter or a digit. Without the second
  condition, a `CALL` of `_auto_5_c` would give `x#` in template 0 and `x__auto_0#` in
  template 5 of a call `c` the one text `x__auto_0__auto_5_c`;
- it differs between two invocations made for one written form, and between different
  written calls;
- it is the same when one written call is expanded again.

### 9.4 Consequences

- *A helper that returned `` `g# ``* is refused where it is written. It takes the name
  as an argument from the macro.
- *One name used many times on purpose,* `` (let [n `g#] …) `` with `n` returned by a
  function for each item, is one name. The refusal does not see it, and should not.
- *A macro that produces a `defmacro`:* an inner-level `x#` belongs to the produced
  macro's own calls. An outer-level one belongs to the producing call, so every call of
  the produced macro shares it.
- *A macro that produces a function holding a template with `x#`:* refused when the
  produced form is built, as the written one is.

### 9.4.1 A forged mark (HY2)

There is no mark, so no text can be taken for one: a symbol a macro builds keeps its
text whatever its form. A program that writes a final `x__auto_` name by hand can still
meet one, as language §9.8.2 allows for any name it chooses.

### 9.5 Rejected

- *A process counter, or a clock, in the name:* a stored definition's name would differ
  in each run, and an identical call would never give the same names.
- *The call's identity as a hidden first element of the argument list:* the machine
  signature stays, but every clause gains two matches, two dead arms and their nesting.
- *A primitive that answers the current call:* a function could call it, so the refusal
  would mean nothing, and it would be the first function that answers differently each time.

### 9.6 Interface, order, rows and grade

*Public API and cache:* [row GM-2](../arch/interfaces.md#a-generated-name-is-made-in-the-macros-own-clause-row-gm-2)
holds the delta, its conditions and the schema step. In this crate:

- `synthesize_macro_clause_defn` answers the finished clause: lowered, built and named
  ([clause synthesis §2](defmacro-synthesis.md#2-clause-synthesis));
- `expand_quasiquotes` is crate-private.

*A form built before its macros are expanded* has an `x#` in a macro call's argument
refused. The builder's contract is an expanded form; the binary's `design` disposes of
the callers that pass another.

*Outside any template* `x#` is not a name, and the builder refuses it with its own
message. The message says that `x#` stands for a generated name, that it is written only
in a template directly in the body of a `defmacro`, and that an ordinary name is wanted
here. It does not say that the form is unsupported.

| Row | Observes | Plant |
|---|---|---|
| AG1 | In one clause: one `x#` twice gives one expression, two templates give different ones, and synthesising the clause again gives the same. A clause whose body holds `clause0-call` gets another parameter name | `n` left out |
| AG2 | `x#` is refused at its own span in a `defn`, at top level, in a `fn` and a `lambda` of a clause, and in a `fn` inside an unquote. Accepted: directly in a clause, in a template's own `fn` text, under a nested quasiquote or an active quote. A quote in a template's text gives the generated name. The clause cases are asked of clause synthesis and of `build_form` on the `defmacro` | the clause entry used for every form; the function test left out; the function test applied to template text |
| AG2b | `build_form` on a `defmacro` whose body holds a template with `x#` answers the clauses `parse_defmacro` gives | the folded form handed on |

The binary's rows and the end-to-end rows are `qa`'s to reallocate.

**Grade.** *`x#` has a meaning only in a macro call:* **measured**, by AG2. *Two
templates of one call never share a name, and no built text is renamed:* **structural**.
*Two calls never share a name:* as strong as the binary's string.

## Cross-references

- `spec/09-macros.md` §9.4 — quasiquote semantics and the expansion rules.
- `spec/appendix-c-nfr.md` §C.7 — the nesting limit that section 8 above bounds; [row NL-1](../arch/interfaces.md#the-compilation-nesting-limit-row-nl-1) sets its value and gate.
- `design/arch/interfaces.md` §"Reader-quote structural predicate" — the `QuoteHead`/`quote_head` contract.
- [Pass-1 quote shield](../int/int.md#66-pass-1-quote-shield) — the paired int-side obligation.
- `design/frontend/defmacro-synthesis.md` — the sibling synthetic surface.
