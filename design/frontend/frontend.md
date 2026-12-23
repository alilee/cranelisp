# Frontend — Master Design

> Interior design for `crates/cranelisp-frontend/`. Owned by `design`, narrow-deployed to this surface.
>
> **Contract sources** (canonical, normative — this document does not restate them):
> - `design/arch/bounded-contexts.md` §1 — the Frontend bounded context and its invariants.
> - `crates/cranelisp-frontend/src/lib.rs` `//!` preamble and per-item rustdoc — the public surface. There is no separate facade document.
> - `crates/cranelisp-frontend/public-api.txt` — the as-built enumeration, gated at PR time.
>
> This document states HOW the crate fulfills that contract.

---

## 1. What the frontend is

The frontend is **purely syntactic**: source bytes → `Sexp` → AST. It owns three
operations and nothing else.

1. **Read** — source bytes → `Vec<Sexp>`, with an optional comment-preserving
   mode and the leading-comment-block preamble capture (`reader.rs`,
   `preamble.rs`).
2. **Quasiquote desugar** — `` ` `` / `~` / `~@` / `(quote …)` → `macros/`-qualified
   constructor applications (`quasiquote.rs`). Pure `Sexp → Sexp`, no execution.
3. **Build** — desugared `Sexp` → `ParsedEntry` / `Expr` / `TypeExpr`
   (`ast_builder.rs`), plus structural-declaration extraction: import and export
   entry classification, bound-name derivation and `super` resolution
   (`module_extract.rs`).

It performs **no macro recognition and no macro execution** (BC §1 invariant 2).
Recognition is `cranelisp_types::ResolutionScope::resolve_macro_head`, driven by
the binary; execution is the binary's. Quasiquote desugaring is the
entirety of the frontend's remaining macro-adjacent role, and it is syntactic.

The frontend is the only crate that touches raw source bytes, names no `Type`,
`Scheme` or `TypeId`, and depends only on `cranelisp-types` (Principle 3 —
dependency flows toward stability). Its manifest's direct `dashmap` dependency is
unused — no frontend source names it, and the type alias its comment cites is not
exported — so `dev` removes it rather than re-justifying it (audit R5). Public functions borrow their input
immutably — `flatten_begin` alone consumes its `Sexp` — and return owned values,
so nothing the frontend returns aliases caller state.

Because the crate is stateless apart from one atomic counter and the gate's
thread-scoped nesting count, which every entry leaves as it found it
([AST builder §9.2](ast-builder.md#92-the-count-is-carried-by-the-descent)),
every public function is callable in isolation from a source string with no session — the
structural testability the REPL's `/expand`, `/sexp` and `/source` depend on
(Principle 5).

---

## 2. Public surface

The crate-root `//!` preamble is the canonical statement of the surface; the
table below records only where each item lives and which interior design covers
it.

| Surface item | Home | Interior design |
|---|---|---|
| `parse`, `parse_preserving_comments` | `lib.rs` → `reader.rs` | `reader.md` |
| `COMPILATION_NESTING_LIMIT` | `lib.rs` | [this document §4](#4-the-compilation-nesting-limit) |
| `capture_module_preamble` | `preamble.rs` | `module-preamble.md` |
| `extract_module_declarations` → `ExtractedDeclarations` | `module_extract.rs` | `modules.md` |
| `build_form`, `build_forms`, `build_expr` | `ast_builder.rs` | `ast-builder.md` |
| `parse_type_expr` | `ast_builder.rs` | `ast-builder.md` §4 |
| `parse_defmacro`, `synthesize_macro_clause_defn`, `is_defmacro`, `is_begin`, `flatten_begin` | `defmacro.rs` | `defmacro-synthesis.md` |
| `next_synthetic_span` | `quasiquote.rs` | `quasiquote-fold.md` |

`build_form` and `build_expr` are **mode-agnostic**: they take no
`CodegenBehaviour` and behave identically under REPL, `--run` and `--link`. A
mode-conditional rejection at the build layer would be a defect. `(trace …)` is
available in every mode (spec §4.12.9; [tracing §2.5](../arch/tracing.md#25-build-modes));
nothing in the frontend or the link refuses it. The crate root's claim that it
fails at link time is false and is corrected by `dev` (audit R5).

`ExtractedDeclarations` is the frontend's one public DTO — structural sugar over
`cranelisp-types` items, `#[non_exhaustive]` so a new declaration category is
additive. Consumers import types-owned items from `cranelisp-types` directly
(Principle 15), with one exception: `DefmacroInfo` and `MacroClause` are
re-exported beside the `defmacro` helpers that take and return them, so the
binary's macro pipeline names the helper family and its carriers from one place.

### 2.1 Interior modules

| File | Responsibility |
|---|---|
| `lib.rs` | Public re-exports, the `parse` wrappers, and the surface narrative |
| `reader.rs` | Hand-written recursive descent: bytes → `Vec<Sexp>`, spans, comment mode |
| `ast_builder.rs` | `Sexp` → AST: head classification, form lowering, type expressions, patterns, traits and impls |
| `module_extract.rs` | Peels `mod`/`mod-`/`import`/`export`/`platform`; classifies each import and export entry and derives its bound name; reads each specifier's module, `super` included, through `cranelisp_types::ModuleReference::read` |
| `defmacro.rs` | `defmacro` shape parse → `DefmacroInfo`; per-clause `Defn` synthesis |
| `quasiquote.rs` | Quote-family desugaring; the monotonic synthetic-span counter |
| `preamble.rs` | Leading `;;` comment-block capture (spec §8.16) |
| `synth.rs` | `pub(crate)` synthetic-`Sexp` primitives shared by `quasiquote` and `defmacro` |
| `nesting.rs` | The nesting limit's one unit of count, its one diagnostic, and the AST build's thread-scoped gate (§4) |

`synth` is the single synthetic-`Sexp` construction kit: both `quasiquote` and
`defmacro` compose their module-specific shapes on top of its primitives rather
than re-deriving the `Sexp` + span pattern, so a change to how a synthetic form
is spanned is one edit (Principle 7). Every primitive draws from the one counter
behind `next_synthetic_span`, which is what makes BC §1 invariant 4 (synthetic
spans are unique) hold across threads.

### 2.2 The defmacro helper family is permanently public

`parse_defmacro`, `synthesize_macro_clause_defn`, `is_defmacro`, `is_begin` and
`flatten_begin` are internal-but-exposed: public at the crate root, not part of
the form-by-form boundary, and consumed directly by int's macro pipeline. They
stand on those consumers; no planned change narrows them back to `pub(crate)`.

---

## 3. Form classification and dispatch

The form-by-form scheduler (Decision 30) processes one source form at a time. The
frontend's contribution to each unit of source is:

1. **`parse` runs once per source unit** (a file load or one REPL submission),
   returning a flat, source-ordered `Vec<Sexp>`.
2. **`extract_module_declarations` runs once immediately after**, peeling the
   structural declarations, reading each module specifier (`super` included)
   against the parsing module's path, and returning the residual form vector.
   Structural extraction precedes macro expansion (spec §8.12.1), so a macro
   cannot expand into a `(mod …)` or `(import …)` — these are recognised syntactically. `modules.md` states the
   extraction and the append contract.
3. **`build_forms` / `build_form` lower the residual forms**, after int has run
   Pass-1 macro expansion over them. Quasiquote desugaring is the first step
   inside the chokepoints, so no caller can bypass it.

```
reader ── '/`/~/~@ lowered to (quote …)/(quasiquote …)/…; :Type folded to Sexp::Annotated
  → int Pass-1 macro expansion (quote-shielded)
  → build_forms / build_form  ── quasiquote desugar fold ──┐
       ├─ build_form_inner  (top-level forms)              │ one fixpoint pass
       └─ build_expr        (bare and annotated exprs)     ┘ over the whole tree
```

There is **no defmacro pre-pass**: a macro is available only to forms after its
own `defmacro`, in source order (BC §1 invariant 8;
[macro availability rule](../arch/macro-availability-model.md#1-the-rule)).

Five interior judgments elaborate this chain, each in its own document:

- **Annotation and declaration shape** — the read-time `Sexp::Annotated` fold,
  `deftype` explicit parameters and field types, constructor and field
  uniqueness, and the one §7.1 trait-method tail: `annotation-and-declaration-shape.md`.
- **Quasiquote fold** — the chokepoint set, the idempotence contract, the
  surviving-quote-head backstop, and the paired int quote shield:
  `quasiquote-fold.md`.
- **Binder heads** — the one shared reject for a qualified or dotted spelling in
  any binder position: `binder-head-reject.md`. The refusal of `self` at a
  type-variable binder is its sibling: `trait-impl-head-parse.md` §3.1.
- **Operand-position and annotation lexing** — one item per expression position,
  the one body seam and the reader's dangling-qualifier rejects:
  `enforcement-matrices.md`.
- **Reference scope** — a symbol's scope copied onto the reference node built
  from it, and ignored by every binder, syntax head, type variable and quoted
  datum: `reference-scope.md`.

Two shapes carry their own documents because their grammar is settled
independently: `trait-impl-head-parse.md` (the echo-the-head `impl` slot-1 form)
and `defmacro-synthesis.md` (`defmacro` shape parse and clause synthesis).

---

## 4. The compilation nesting limit

Spec appendix C §C.7 requires a finite nesting limit, refused with a located
compile error, covering macro-expanded code as well as written code.
[Row NL-1](../arch/interfaces.md#the-compilation-nesting-limit-row-nl-1) sets
it: `COMPILATION_NESTING_LIMIT`, 512, a public constant at the crate root, with
the AST build as the gate. This section holds what the frontend's three bounded
walks share, which the crate-private `nesting` module single-sources. Each
walk's own bound is designed with that walk:

| Walk | Bounds | Design |
|---|---|---|
| The reader | its own recursion, on the forms it reads | [reader](reader.md#nesting-bound) |
| The quote fold and lowering | its own recursion, and the depth of the tree it emits | [quasiquote fold §8](quasiquote-fold.md#8-nesting) |
| The AST build — the gate | the built tree, after expansion and lowering | [AST builder §9](ast-builder.md#9-the-nesting-gate) |

**One unit.** Every walk counts levels the same way. A list, a vector and an
annotated form each take one level below the form that holds them, and an atom
takes none. The form an entry receives is at level 1, and a node at a level
above 512 is refused. A bare top-level expression of 512 nested applications is
therefore the deepest that compiles, by the reader's count and the gate's alike.
Counting annotated forms keeps every walk's count equal to its recursion,
because each walk descends into an annotation's halves as it descends into a
list. The binary's expand loop and macro-result conversion should count the
same way, so that one form meets the same limit whichever walk counts it first.

**Walks before the gate refuse only bracket nesting past the limit.** NL-1
holds two depths to the limit. The reader, the fold's descent and the binary's
walks hold bracket nesting, which can exceed built nesting where a form has
binding or parameter vectors. `build_form` and `build_forms` fold before they
build, so through those entries a form past the limit in bracket nesting is
refused by the fold before the gate counts it. A test that drives the gate on
such a form enters below the fold. The lowering's bound on its emitted tree
counts only what the lowering emits, so it refuses nothing the gate would build
([quasiquote fold §8.1](quasiquote-fold.md#81-two-bounds-what-the-walk-descends-and-what-it-emits)).

**One diagnostic.** The three walks report the refusal through one crate-private
constructor, as the `ParseError` each entry already returns for malformed input.
The message names the limit and its value, so a user cannot mistake it for the
macro expansion iteration limit (spec §9.3.3) or the trait instantiation depth
limit (spec §3.10). The binary's two walks word their own refusal from the
constant. A shared constructor would add a public item, which row NL-1 does not
include.

**Location.** A refusal names a written position. The reader refuses a form on
its opening byte, before reading it. The lowering and the gate refuse at the
innermost node on the refused path whose span is non-empty. The reader gives
every node it reads at least one byte, and synthetic spans are empty, so the
test needs no knowledge of the synthetic band. Lowered containers carry their written form's span, so
quoted data locates inside the quote. A form that a macro wrote whole has no
written node, and the binary re-anchors that refusal to its origin, as it
already does for the frontend's other errors on expansion output
([AST builder §9.3](ast-builder.md#93-where-a-refusal-is-located)).

**The frontend's other walks need no count.** `extract_module_declarations` and
the `defmacro` helpers recurse only into forms the reader or the binary's walks
have already bounded. The falsifier is a frontend walk that recurses on
something other than an input's nesting and exhausts a compile thread's stack
within the limit. That would be a defect of that walk, under NL-1's grade.

---

## 5. Quality attributes

**Simplicity and blast radius.** A hand-written recursive-descent reader is
simpler than a parser library for a grammar this small, and it gives full control
over error messages and span tracking. The crate's one remaining structural
tension is that `ast_builder.rs` is a single ~2,400-line file carrying top-level
dispatch, expression lowering, type expressions, patterns, and trait/impl
lowering. The cost is accretion locality rather than algorithmic complexity —
every new language form lands in the same file — so it is a blast-radius concern,
not a defect. See §7.

**Observability.** The frontend produces error values and never logs. Every
`CranelispError` it returns carries an `ErrorLocation` whose `span` is populated;
file, line/column and source context stay empty for the caller and formatter to
attach (Decision 39); the frontend never holds a file identity. The frontend
builds locations only through `ErrorLocation`'s constructors and reads only
`span`, so row EL-1, which moves the four optional facts behind one boxed value
with methods and leaves `span` and the constructors as they are, changes no
frontend source line. It does make the crate-wide
`allow(clippy::result_large_err)` in `lib.rs` false to its own comment: the
measured `CranelispError` falls to 112 bytes, under the lint's 128
([S130 review §3.2](../../sprints/s130-architecture-review.md#32-row-el-1-the-error-location)).
The frontend step of the migration removes the allowance. *Falsifier:*
`cargo clippy -p cranelisp-frontend` reports `result_large_err` after the
removal; that is a measurement for `arch`, not a reason to restore the
allowance silently. The crate has no
internal tracing surface and does not need one: debugging-time observability is
int's `CRANELISP_CODEGEN_TRACE` plus the REPL slash commands, whose only
requirement of the frontend is that its functions be callable in isolation and
return inspectable data.

**Concurrency.** The frontend has no internal concurrency and no shared mutable
state except the synthetic-span counter, which is a process-monotonic `AtomicU32`
based at 1,000,000 so synthetic spans never collide with real source offsets. All
public functions are pure transforms over owned or borrowed input, so any worker
may call them without synchronisation. The gate's nesting count is per thread,
so concurrent builds on different workers do not share it.

**Performance.** Cost is dominated by the reader's lexing and the AST builder's
tree walk, both linear in source size. Quoted data lowers to synthetic trees
with per-node allocation and no pooling, which is acceptable while the macro
footprint stays small. Their depth, not their size, is what the nesting limit
meets (§4; [quasiquote fold §8.3](quasiquote-fold.md#83-a-flatter-lowering-for-long-lists)). Re-parsing on REPL evaluation is int's
cost, not the frontend's — the frontend lexes once per source unit.

---

## 6. Decisions

Under Decision 30's form-by-form scheduler the frontend produces no gaps and
never blocks, because it is syntactic-only; macro recognition, execution and the
gap-orchestration retry belong to typecheck and int. Decisions 1, 2, 6, 21, 23,
32, 33, 38 and 39 are embodied in the boundary stated in §1–§2 and in
`modules.md` §4; the [decision label index](../arch/decisions/README.md) resolves
each label to its current home.

---

## 7. Potential extension

**Split `ast_builder.rs` by subsystem** into `ast/{top_level,expr,types,patterns,common}.rs`.
The trigger is accretion: every new language form lands in the same file, so the
blast radius of a form addition is the whole builder. The split removes existing
single-file policy concentration rather than budgeting for future complexity, and
it is bounded — the module seams already exist as function groups. It is
implementation work with no interface consequence; nothing in this design depends
on it landing, and no obligation schedules it.

---

## 8. Cross-references

- `design/arch/bounded-contexts.md` §1 — the bounded-context statement and invariants.
- `design/arch/interfaces.md` §"Reader Output" — the `Sexp` carrier, `Sexp::Annotated`, and the `QuoteHead`/`quote_head` classifier.
- `design/arch/macro-availability-model.md`, `design/arch/macro-expansion-ownership.md` — the recognition/execution split the frontend sits outside.
- `design/int/int.md` §6.2 — the cluster orchestration that drives `build_form`/`build_forms`.
- `design/arch/principles.md` — Principles 2, 3, 5, 6, 7, 15, 16, 18.
- `crates/cranelisp-frontend/AGENTS.md` — the crate-local conventions and seam map (`dev`-owned).
