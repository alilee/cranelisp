# design/frontend/

Interior design for `crates/cranelisp-frontend/` — reading, syntactic
validation, AST construction, module-declaration extraction and quasiquote
desugaring. Owned by `design`, narrow-deployed to this surface.

These documents describe **how** the frontend solves its problems: algorithms,
seams, data shapes and the judgments behind them. They are distinct from
`design/arch/bounded-contexts.md` §1 (the boundary contract), the crate's
`lib.rs` rustdoc (the public surface), and `spec/` (what behaviour is correct).
Cite those rather than restating them.

## Document collection

| Collection | Purpose | Boundary |
|---|---|---|
| `frontend-designs` | Frontend interior designs. | The named Markdown products directly under `design/frontend/`, excluding this memory. |

An established collection with live reference checking. Every product is
current: a document whose subject is delivered states the delivered shape and
the judgments that hold it, not the migration that produced it.

- [frontend.md](frontend.md) — the master design: what the surface is, its
  public shape, its interior modules, the form-classification chain, and the
  compilation nesting limit's shared unit.
- [reader.md](reader.md) — source bytes to `Sexp`: precedence, reader macros,
  name lexing, comment preservation, the nesting bound.
- [ast-builder.md](ast-builder.md) — `Sexp` to AST: entry points, `build_form`,
  head classification, type expressions and trait bounds, `deftype`, patterns,
  the nesting gate.
- [modules.md](modules.md) — structural-declaration extraction, import and
  export entry classification, and `super` normalisation.
- [module-preamble.md](module-preamble.md) — leading comment-block capture and
  its round-trip contract.
- [defmacro-synthesis.md](defmacro-synthesis.md) — `defmacro` shape parse and
  per-clause definition synthesis.
- [quasiquote-fold.md](quasiquote-fold.md) — quote-family desugaring, its
  fold into the AST chokepoints, the nesting bounds of the lowering, and
  auto-gensym names.
- [annotation-and-declaration-shape.md](annotation-and-declaration-shape.md) —
  the read-time annotation fold, `deftype` declaration-shape enforcement and
  the §7.1 trait-method tail.
- [binder-head-reject.md](binder-head-reject.md) — the one reject for a
  qualified or dotted spelling in any binder position, and the rule that a
  definition's name is one source can spell.
- [enforcement-matrices.md](enforcement-matrices.md) — one item per expression
  position, the body seam and the reader's dangling-qualifier rejects.
- [reference-scope.md](reference-scope.md) — a symbol's reference scope:
  the positions that copy it onto a reference node, and those that ignore it.
- [trait-impl-head-parse.md](trait-impl-head-parse.md) — the `deftrait` and
  `impl` head grammar: the bare, constructor and impl-fixed heads, and the
  refusal of `self` at every type-variable binder.

## What belongs here

The frontend is **purely syntactic**: text → `Sexp` → AST. It does no macro
recognition and no macro execution — recognition is
`cranelisp_types::ResolutionScope::resolve_macro_head`, driven by the binary;
execution is the binary's. Quasiquote desugaring is the whole of its macro-adjacent role. The reader
is a **hand-written recursive-descent** parser; there is no parser-generator
grammar.

Record a decision here when it shapes the crate's interior: a seam that
single-sources a rule, a placement judgment and why the alternative was wrong, a
representation that makes an invalid state unrepresentable, or a boundary the
frontend deliberately does not cross. Record the falsifier when a claim rests on
a neighbouring crate's behaviour.

Do not record: public signatures (the rustdoc and `public-api.txt` own them),
spec rules (cite the section), a neighbouring context's interior (name its
capability in its owner's language), or the sequence of sprints that produced the
current shape (git carries that).

## Conventions

- One file per subsystem or per cross-cutting judgment, named for the subject
  rather than for the increment that produced it.
- Prefer a diagram only where the data flow is not obvious from prose.
- Record a rejected alternative when a reader could reasonably re-propose it, and
  say what makes it wrong.
- A design that no longer matches the source is worse than none. When the
  implementation changes, the design changes with it in the same increment.
