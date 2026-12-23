# AST Builder

Interior design for `crates/cranelisp-frontend/src/ast_builder.rs` — the
`Sexp`-to-AST translation. It validates structural well-formedness, desugars
syntactic shapes, and produces the parsed AST values every downstream stage
consumes.

```
Vec<Sexp>  --[ast_builder]-->  Vec<TopLevel> / Vec<ParsedEntry> / Expr / TypeExpr
```

## 1. Entry points

Three public entries plus the type-expression entry, and they are the complete
set of AST-entry chokepoints:

| Entry | Shape | Driven by |
|---|---|---|
| `build_forms(&[Sexp]) -> Vec<TopLevel>` | the whole form sequence, including top-level annotated expressions | int's one form-build path (`src/worker.rs`) |
| `build_form(&Sexp) -> Vec<ParsedEntry>` | one top-level form | test helpers only; production reaches the same dispatch through `build_forms` |
| `build_expr(&Sexp) -> Expr` | one expression | the internal recursion primitive, and typecheck's §7.1 method-tail judgment |
| `parse_type_expr(&str) -> TypeExpr` | one type-expression string | the platform loader, REPL `/search`, and typecheck's §7.1 method-tail judgment (§4) |

`build_forms` and `build_form` are the two forms-entry chokepoints, and each
desugars the reader-quote family as its first step so no caller can forget it
(`quasiquote-fold.md` §1). `build_expr` does not fold: folding there would re-walk
each subtree once per level of depth, so it trusts its input and keeps the
surviving-quote-head backstop as the structural guard instead. Typecheck's
direct calls are safe under that contract because the method tail it builds is a
subtree of a form `build_forms` has already desugared.

The same entries are the gate of the compilation nesting limit: every tree they
build is counted, and a form that passes the limit is refused before typecheck
sees it (§9).

There is no batch-versus-REPL split at this boundary. One classifier decides what
a top-level head is, and the policy difference — the REPL accepts a bare
expression where batch does not — lives at the rim in int, not in two parallel
builders.

## 2. `build_form` — the per-form shape

### 2.1 Why a vector

`build_form` returns `Vec<ParsedEntry>` because some source shapes yield more
than one entry:

- `(deftype Name … (V₁ f₁) (V₂ f₂))` → one `TypeDef` **plus** one `Constructor`
  per variant, the `TypeDef` first and the constructors in declaration order. A
  three-constructor sum type yields four entries.
- `(defmacro name clause₁ clause₂ …)` → exactly one `Macro` carrying **all**
  clauses inside `DefmacroInfo`. Clause-level `Defn` synthesis is a separate
  later step (`defmacro-synthesis.md`), not a per-clause entry here.
- `(defn name [params] body)` → exactly one `Def`. Multiple `(params body)` arms
  are `DefnVariant`s inside that one entry.
- `(deftrait …)` → one `TraitDecl`; `(impl …)` → one `TraitImpl`.

`ParsedEntry` values are **transient**: they live in orchestrator-local memory for
one cluster, are consumed by signature checking and then body checking, and drop
with the frame. Nothing the frontend produces aliases into a symbol table, and
the values are deliberately not serialisable — the cache stores post-typecheck
shapes, never parsed ones.

### 2.2 Dispatch through one head classifier

`classify_head(head) -> HeadKind` is the single place that answers "what is this
top-level head". It yields `Def { base, visibility }` (folding the `-` private
suffix into a visibility bit rather than a second vocabulary), `Defmacro`,
`Impl`, `Begin`, `StructuralDecl(kind)`, or `Expr`. `build_form` dispatches on
that result to the per-shape parsers; `module_extract`'s peel and the `begin`
recognisers consume the same classification rather than re-listing the vocabulary
(Principle 7). A new top-level form is one classifier arm plus one parser.

### 2.3 What `build_form` does not accept

Three shapes are rejected with a located diagnostic rather than handled, because
each means an orchestration step was skipped:

- **`(begin …)`** — the orchestrator flattens a cluster at the REPL-input
  boundary via `flatten_begin` and calls `build_form` on each inner form
  independently. A `begin` reaching the builder is a caller bug.
- **Structural declarations** (`mod`/`mod-`/`import`/`export`/`platform`) — peeled
  by `extract_module_declarations` before per-form processing (BC §1 invariant 3).
- **Bare expressions** — top-level forms have a defined vocabulary; anything else
  is either an already-peeled declaration or an expression for `build_expr`.

Macro expansion is also a caller precondition, but the builder cannot enforce it:
it consults no symbol table, so it cannot tell a macro call from a function call.
An unexpanded macro call builds as an ordinary `Expr::Apply` and fails later in
typecheck. Keeping expansion ahead of building is int's orchestration contract.

### 2.4 Clusters are the orchestrator's, not the builder's

The frontend is cluster-blind. `is_begin` and `flatten_begin` are recognition
helpers the orchestrator uses to decide what one cluster is; `build_form` sees
only the individual forms. Two `begin` rules therefore live on the orchestrator
side and are named here only so the builder is not expected to validate them:
`begin` is invalid at batch top level (a file's forms are already one cluster),
and module-phase declarations may not appear nested inside a `begin`.

## 3. Head and binder policy

Every declaration head is a **binder**, not a reference: it introduces a new name
into the current module and must be bare. One shared reject enforces that at every
binder position, and `binder-head-reject.md` owns the rule, the predicate and the
site set.

The complementary rule for **reference** positions is the shared name splitter.
`type_ref_from_name` and `trait_ref_from_name` split a written name at the last
`/` into `(Some(module), name)` when both halves are non-empty, leaving a bare
name with `module: None` — the spec §8.5 canonicalisation rule. Every site that
builds a `TypeRef` or `TraitRef` from a written name routes through them. Hand-
rolling `TypeRef::new(None, TypeName::from(name))` instead is the defect shape
that re-roots `primitives/Int` under the current module as a phantom
`user/primitives/Int`; the splitters exist so that shape has one home rather than <!-- doc-check: literal reason="Illustrative language symbols" -->
one per position.

Dotted names are transported, not resolved. `Box.v`, `Option.Some` and `Num.+`
reach `Expr::Var` with the dot retained and un-split. Resolution — deciding
whether a dotted member is a constructor, a trait method or a field accessor — is
typecheck's, and the frontend crossing that line would mean the frontend
resolving names (Principle 17).

## 4. Type expressions

`build_type_expr` is the one builder for a `Sexp` in a type position: an
annotation, an `Fn` parameter or result, an applied type's argument, a field
type, and `parse_type_expr`'s one form.

| Written | Built |
|---|---|
| uppercase symbol, or any qualified symbol | `TypeExpr::Named` |
| bare lowercase symbol | `TypeExpr::TypeVar` |
| `self` | `TypeExpr::SelfType` |
| `(Fn [params] ret)` | `TypeExpr::FnType` |
| `(Name args…)` | `TypeExpr::Applied` |
| `:Bound … var`, an annotated form (row IV-1, §4.3) | `TypeExpr::BoundedVar` |

Each `TypeRef` and `TraitRef` the builder makes carries its symbol's
reference scope, except an applied head that is a type variable by spelling
([reference-scope.md](reference-scope.md) §2, §3.1).

A module-qualified lowercase name is **not** a type variable — a type
variable is a bare lowercase identifier — so it routes to `Named` through the
splitter rather than minting a `TypeVar` that carries a `/`. The decision is made
where type-variable-ness is decided, so no downstream capability inherits the
looseness.

`parse_type_expr(source)` is the named string entry: parse, require exactly one
form, build the type expression. It takes `&str` alone — no source id — matching
`parse`'s shape, because a type signature from a DLL descriptor has no meaningful
source file and its spans are byte offsets into the signature string like every
other frontend parse. It returns `TypeExpr` (syntactic) and never `Type`
(resolved): the int platform loader chains it into typecheck's resolution entry,
which does the second half. A bound type variable reaches typecheck through it
and is refused there, because a `Type` holds no bound.

Annotations arrive already folded into `Sexp::Annotated` by the reader
(`annotation-and-declaration-shape.md` §2). `build_expr` lowers the node to
`Expr::Annotate`, building its annotation half through `build_type_expr`.

**Status.** §4.1–§4.3 are in source: the frontend's part of row IV-1
([public-API record](../arch/interfaces.md#the-impl-fixed-trait-variable-row-iv-1),
points 4–7).

### 4.1 One conversion from an annotation to a bound

A **bound's place** is any annotation the grammar can only read as a trait
bound: each element of a parameter's stacked run (§4.2), each element of a bound
type variable's run (§4.3), and an impl target's constrained variable,
`(Box :Eq a)`. Every one is converted by one function,
`bound_from_annotation`, from the annotation's `Sexp` to a `BoundRef`:

| Annotation | `BoundRef` |
|---|---|
| a symbol other than `self` | `trait_ref` from the name through `trait_ref_from_name`; no arguments |
| a list headed by a symbol other than `Fn` | `trait_ref` from the head; each argument built by `build_type_expr`, as written |
| `self`, an `Fn` type, a vector, a list with a non-symbol head, a literal | a located parse error at the annotation: a bound names a trait, `:Trait` or `:(Trait arg)` |

- **Arguments are kept as written.** The frontend does not judge how many a
  trait takes, or whether its head is impl-fixed; typecheck judges that once, as
  it does for a single annotation that arrives as `Applied`
  ([traits §3.3.4](../typecheck/traits.md#334-bounds-with-a-binding-inference-and-settlement)).
  `(impl X (Box :(Lookup Int) t))` therefore keeps `Int`.
- **The refused shapes can never name a trait.** `self` is the implementing type
  (spec §2.4.3) and an `Fn` type is a type; passed on, they would reach
  typecheck as phantom trait names. A lowercase symbol is kept:
  a renamed import may bind a trait to any bare name (spec §8.3.5), and only
  resolution can tell.
- **The conversion reads the `Sexp`, not a built `TypeExpr`,** so it names a
  trait through the reference splitter directly, has the annotation's span for
  its refusal. Reshaping a built `TypeExpr` instead would lose both the span and
  an applied bound's arguments.

### 4.2 A parameter's stacked run

A parameter binder peels its run of annotations as one run, because `:` binds
the immediately following form.

- **A run of one stays the `TypeExpr` it builds to,** so typecheck tries the
  type reading before the trait reading (spec §3.9.3). `:(Lookup Int) s` stays
  `Applied`.
- **A run of two or more** can only be bounds and becomes
  `TypeExpr::Bounds` of `BoundRef`s, each converted by §4.1.

### 4.3 A bound type variable in a type position

`build_type_expr` has one arm for an annotated form, `build_bounded_var`, the bound type variable
of `(Fn [a :(user/Lookup a) b] Bool)`:

1. Peel the whole run, `:Eq :Show a` as one run.
2. Convert each element by §4.1.
3. Build the innermost subject with `build_type_expr` itself. It must come back
   a `TypeVar`; anything else is a located parse error at the subject, saying
   that a bound in a type applies to a type variable.
4. Build `TypeExpr::BoundedVar(bounds, var)`, a run of one included.

- **A run of one is a bound here, not a type.** In a type position an annotated
  form has no type reading, so the type-before-trait order of spec §3.9.3 does
  not arise.
- **The subject decision is single-sourced.** Step 3 reuses the type-variable
  decision point above, so `self`, an uppercase or qualified name, and an
  applied type are refused by the same rule that keeps them from being
  variables anywhere.
- **The frontend does not decide which positions admit a bound.** It builds
  `BoundedVar` wherever `build_type_expr` runs, including a field type and a
  platform signature, and typecheck refuses it where it is not admitted
  (`check_type_expr`, a `deftype` field). A field's bound variable is still an
  occurrence of a type variable for the declared-parameter check
  (`annotation-and-declaration-shape.md` §3.1).
- **Nesting.** The run is one built node: its levels are the reader's written
  nesting, already bounded, and each bound argument and the subject are built
  through `build_type_expr`, so the gate counts every node below it (§9.1). A
  parameter run is peeled the same way.

The language admits this form: a bound inside a type expression uses the
parameter vocabulary, its subject is a type variable only, and it follows the
bound rules of its surrounding position
([spec §2.4](../../spec/02-grammar.md#24-type-expressions),
[§3.9.4](../../spec/03-types.md#394-bounds-inside-type-expressions); the
question is closed as
[Appendix D S130-Q9](../../spec/appendix-d-open-questions.md#s130-q9-a-bound-type-variable-inside-a-type-expression)).
The arm's shape follows from those two rules. A type-variable-only subject is
what lets `BoundedVar` carry a variable rather than a type expression, and the
surrounding-position rule is the one the frontend leaves to typecheck.

### 4.4 Module tests

`ast_builder/tests.rs` holds these, through source text and
`parse_type_expr`:

- `[:Eq :(Lookup Int) x]` builds `Bounds` of two `BoundRef`s, the second
  holding `Int`; `[:(Lookup Int) s]` stays `Applied`.
- `[:fmt/Eq :Show x]` splits the first bound's module.
- `[:self :Eq x]` and `[:(Fn [] Int) :Eq x]` are refused at the first
  annotation.
- `(impl X (Box :(Lookup Int) t) …)` keeps `Int` in `type_constraints`.
- `(Fn [a :(Lookup a) b] Bool)` and `(Fn [:Eq :Show a] a)` build
  `BoundedVar`, through `parse_type_expr` and inside an annotated expression.
- `(Fn [:Eq Int] Int)`, `(Fn [:Eq self] Int)`, `(Fn [:Eq m/a] Int)` and
  `(Fn [:Eq (Box a)] Int)` are refused at the subject.

## 5. Operand positions and bodies

Every expression position is exactly one `Sexp`, because an annotated operand is
one node. Every single-body operand position — `let` body, impl-method body,
`trace` operand — routes through one `build_body_to_end` seam, which builds the
body and rejects any form left after it. A trait method's tail is preserved raw
for typecheck instead (`annotation-and-declaration-shape.md` §4). A body built
without that tail check silently drops trailing forms, so the routing is the
invariant, not a convention; `enforcement-matrices.md` §1 states it and the
acceptance criterion.

### 5.1 Module tests drive the production entries

Tests in `ast_builder/tests.rs` observe one of two things, and each goes through
the production entry that owns it:

- **a single form's shape** — call `build_form` or `build_expr` and assert the
  returned `ParsedEntry` or `Expr`;
- **sequence routing** — top-level annotation pairing, comment skipping, the
  bare-expression route, and dropping `Macro` and `Constructor` entries — call
  `build_forms` on the reader's output and assert the `TopLevel` values.

A test-local `ParsedEntry`-to-`TopLevel` conversion or per-form routing loop is a
second copy of `build_forms` that tests pass through instead of production (audit
R4). The helpers that remain only parse and call one of the entries above.

## 6. Docstrings

Docstrings are detected positionally: a `Sexp::Str` at the docstring slot of a
top-level form is consumed as documentation. This is unambiguous rather than
heuristic, because a string in *expression* position is only ever reached through
`build_expr`, which is never called for the docstring slot. A string-valued `let`
binding is an expression and is unaffected.

## 7. `deftype` lowering

`parse_deftype` normalises three body spellings to one constructor list:

1. **enum** — `(deftype Color Red Green Blue)` → one nullary constructor per
   variant;
2. **product** — `(deftype Point [:Int x :Int y])` → one constructor named for the
   type, with typed fields;
3. **sum** — `(deftype (Option a) None (Some [:a val]))` → several constructors,
   some with fields.

The head mode and every field type are explicit: a bare head declares a
monomorphic type, a parenthesized head declares the complete type-parameter list,
and every field is written `:Type name`. A missing field type, or a field type
variable the head does not declare, is a located error before any entry is
emitted — so an invalid declaration can never half-register its type,
constructors or accessors. `annotation-and-declaration-shape.md` §3.1 records the
enforcement design and §3.2 the constructor and field uniqueness rules.

## 8. Patterns

`build_pattern` mirrors the definition shapes: `_` → `Pattern::Wildcard`; an
uppercase symbol → a nullary `Pattern::Constructor`; a lowercase symbol →
`Pattern::Var`; `(Constructor bindings…)` → a constructor pattern with field
bindings. A nullary constructor pattern is bare, never `(Ctor)` — the pattern
vocabulary matches the definition vocabulary exactly, so a reader who can write a
`deftype` can write its patterns.

The constructor-pattern *head* is a reference, so a qualified or dotted spelling
there is legal and splits; the binding symbols are binders and reject. The head
carries its symbol's reference scope; the bindings ignore theirs
([reference-scope.md](reference-scope.md)).

## 9. The nesting gate

The AST build is the gate of spec appendix C §C.7
([NL-1](../arch/interfaces.md#the-compilation-nesting-limit-row-nl-1)). Every
form reaches typecheck and the backend through `build_forms`, `build_form` or
`build_expr`, after macro expansion and after the quote fold, so one count here
bounds written code, macro-written code and lowered quoted data alike. Typecheck
and the backend count nothing, because the tree they recurse on cannot be deeper
than the gate let through. The unit and the levels follow
[the master design](frontend.md#4-the-compilation-nesting-limit).

### 9.1 What the gate counts

The gate counts **built nesting**: the level of each `Expr`, `Pattern` and
`TypeExpr` it builds from a list, vector or annotated form. The count is taken at
the entry of the four recursion primitives — `build_form_inner` for a top-level
form, `build_expr`, `build_pattern` and `build_type_expr` — because every node
the builder produces passes through one of them. A builder arm added later that
recurses through a primitive is counted without doing anything, and that is why
the count sits at the primitives rather than in each arm (Principle 18). An arm
that recursed any other way would escape the count, so it must route through a
primitive. The builder has no arm that turns flat syntax into nested
nodes (a `let` keeps its bindings in one list), so the count at the primitives is
the built tree's depth.

On everything the gate builds, bracket nesting and built nesting are one number:
lowered quoted data arrives as the applications it will become, so its brackets
are its built levels. The fixed-shape brackets inside a form — a `let` binding
vector, a parameter list, a `Fn` parameter vector — are descended without a level
of their own, so there the built count is lower than the written bracket nesting.
The gate does not count those brackets again. The reader has already held
written bracket nesting to the limit, and the binary's walks have held
macro-written nesting to it, so a second bracket count at the gate would refuse
nothing new. Where a hand-built `Sexp` bypasses both, the uncounted brackets at
most double the builder's own recursion, which stays bounded.

### 9.2 The count is carried by the descent

The count lives in a thread-scoped counter. A guard at each primitive's entry
raises it, and the guard's end restores it, including on an early error return
or an unwind. The count is therefore a function of the current descent alone,
and every public entry called from rest starts at zero. The public `build_expr`
is also the builder's internal recursion primitive, so a nested call continues
the count, which is correct because it builds a subtree.

Threading a depth parameter through the builder's functions was rejected. The
public `build_expr` keeps its signature, so each of its internal calls (about
fifteen today) would have to switch to a depth-taking private twin, and every
helper between two primitives would have to pass the depth on. One missed site
would restart the count at zero, under-count silently, and leave the descent
below it unbounded. The thread-scoped guard makes that mistake unwritable. Its
cost is one piece of thread-local state, which every entry leaves as it found
it.

### 9.3 Where a refusal is located

The refusal is the error the entry already returns for a malformed form, with
the one nesting diagnostic the frontend shares between its three bounded walks
([master design §4](frontend.md#4-the-compilation-nesting-limit)). It is located
at the **innermost written node** on the path from the form's root to the node
whose level passes the limit, that node included. A node is written when its
span is non-empty. The reader gives every node it reads at least one byte, while
`next_synthetic_span` and `Span::SYNTHETIC` are empty, so the test needs no
knowledge of the synthetic band's base. The guard of §9.2 carries the innermost
written span on the current path beside the count.

- **Written code:** the refusal lands on the node itself.
- **Lowered quoted data:** the lowering gives each container it produces the
  span of the written list, vector or annotated form the container replaces
  ([quasiquote fold §8.2](quasiquote-fold.md#82-lowered-containers-carry-their-written-span)).
  The refusal lands on the innermost written list in the quoted form that holds
  the node past the limit, or on the quote itself.
- **Macro-written code:** every node of an expansion has an empty span, so the
  refusal lands on the innermost written node enclosing the macro call. If the
  whole form was written by a macro, the refusal carries the empty span of the
  node itself. The binary's build-site re-anchoring then relocates it to the
  written form the expansion came from
  ([macro-route re-anchoring §2](../int/macro-diagnostic-reanchoring.md#2-seam)).
  The frontend never holds that origin, so naming it is the binary's.

**Falsifier:** a refusal whose reported span is still empty after the binary's
re-anchoring, or one that names a written node not on the refused path. Either
would show a producer giving a non-empty span to a node it did not read, or a
build route the re-anchoring does not cover.

## Cross-references

- `design/arch/bounded-contexts.md` §1 — invariants 3, 9, 10.
- `crates/cranelisp-types/src/parsed.rs` — `ParsedEntry` and its variants.
- `design/frontend/annotation-and-declaration-shape.md` — annotation fold, `deftype` enforcement, the trait tail specified in [trait declarations](../../spec/07-traits.md#71-trait-declaration).
- `design/frontend/binder-head-reject.md` — the binder reject and its sites.
- `design/frontend/enforcement-matrices.md` — the body seam and the reader rejects.
- `design/frontend/trait-impl-head-parse.md` — `deftrait`/`impl` head shape.
- `design/typecheck/typecheck.md` — the resolution side of names this builder transports.
