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
3. Auto-gensym (`x#`) and synthetic spans are minted **only** while rewriting a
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

The practical consequence: int's macro-clause synthesis path already calls
`expand_quasiquotes` on the tree it hand-builds, and the fold desugars it again.
That second pass is a structural no-op. The explicit call is retained
deliberately — it documents intent at the one site that constructs a
compiler-generated `Sexp` — and idempotence is precisely what makes keeping it
safe.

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
  emitted depth; a lowered atom is one level, and an unquoted or spliced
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

## Cross-references

- `spec/09-macros.md` §9.4 — quasiquote semantics and the expansion rules.
- `spec/appendix-c-nfr.md` §C.7 — the nesting limit that section 8 above bounds; [row NL-1](../arch/interfaces.md#the-compilation-nesting-limit-row-nl-1) sets its value and gate.
- `design/arch/interfaces.md` §"Reader-quote structural predicate" — the `QuoteHead`/`quote_head` contract.
- [Pass-1 quote shield](../int/int.md#66-pass-1-quote-shield) — the paired int-side obligation.
- `design/frontend/defmacro-synthesis.md` — the sibling synthetic surface.
