# Reference Scope

The frontend carries a symbol's `ReferenceScope` from the `Sexp` onto the
reference node it builds from that symbol, writes one on each reference of the compiler's
own (§3.2), and reads the scope for nothing
else ([row MH-1](../arch/interfaces.md#a-macro-templates-references-row-mh-1)
owns the type, its meaning and the four carriers). A position is a reference
exactly when the builder builds `Expr::Var`, `SymbolRef`, `TypeRef` or
`TraitRef` there. Every other position drops the scope, and so does every
syntactic decision the frontend makes. The frontend never decides anything
from a scope's value.

This document covers where scopes come from (§1), the reference positions
(§2), the positions that ignore a scope (§3), the interior shape that keeps
the two apart (§4), assurance (§5) and the unit rows (§6).

## Requirement

A name that a macro's author writes in a template binds where the macro is
defined ([language §9.8](../../spec/09-macros.md#98-hygiene)). The binary
marks each template symbol of an expansion with `Module(defining module)`, and
typecheck reads a scoped reference at that module's top level. The
frontend's part is to pass the mark from the symbol to the node without
losing it at a reference and without letting it change any syntactic
decision. The public signatures of the frontend do not change, and its
baseline is +0.

## 1. Where scopes come from

- **The reader** produces every symbol with `Enclosing`. This includes the
  heads it desugars: `quote`, `quasiquote`, `unquote`, `unquote-splicing`
  and `anon-fn`.
- **The synthetic-`Sexp` kit** (`synth`) is the only other place the frontend
  mints a symbol. A local, a binder and a syntax head it writes are
  `Enclosing`. **A reference of the compiler's own is `Module(m)`, where m is
  the module it names** (§3.2).
- **Any other `Module(m)` comes from outside**, on a form the binary passes back
  after expansion: its macro-result conversion (`src/marshal.rs`) stamps a
  template's symbols. The unit rows in §6 build such symbols by hand.

## 2. Reference positions copy the scope

| Position | Node | Scope |
|---|---|---|
| A symbol in expression position, including a call's head and an operator | `Expr::Var` | the symbol's |
| A constructor pattern, bare (`None`) or as a list head (`(Some x)`) | `Pattern::Constructor`'s `SymbolRef` | the symbol's |
| A type name in any type position: annotation, `Fn` parameter or result, applied type and its arguments, field type, trait method signature, `impl` target and its type arguments | `TypeRef` | the symbol's |
| The trait named by an `impl` head, `(impl Show …)` or `(impl (fmt/Functor f) …)` | `TraitRef` | the head name's |
| A trait in a bound's place: a stacked run, a bound type variable's run, an `impl` target's constraint ([ast-builder.md §4.1](ast-builder.md#41-one-conversion-from-an-annotation-to-a-bound)) | `BoundRef`'s `TraitRef` | the trait name's |

- **A qualified spelling keeps its scope.** The splitter divides `h/seven`
  or `t/Box` into module and name, and the node carries both the
  written module and the scope. Typecheck reads the written module from the
  scoped module.
- **A bound's lowercase trait name is a reference.** The bound conversion
  keeps a lowercase symbol because a renamed import may bind a trait to any
  bare name (ast-builder.md §4.1), so it carries its scope like an uppercase
  one.

## 3. Positions that ignore the scope

| Kind | Positions | Why |
|---|---|---|
| Binder | `defn` and `defmacro` names and parameters, `let` and `fn` names, pattern variables, `deftype` head and type parameters, constructor and field names, `deftrait` name and method names, `impl` method names, a trait head's constructor variable | Each binds in the module being compiled. Its carrier holds no scope |
| Syntax head | `let`, `if`, `fn`, `match`, `quote`, `defn`, `deftype`, `deftrait`, `impl`, `trace` and every other head `classify_head` or the builder's keyword match recognises; `Fn` in a type; `_` in a pattern; `self` | A head is recognised by its spelling alone, whatever its scope. A template's `if` stays `if` |
| Type variable | A bare lowercase name in a type position, nullary (`a`) or as an applied head (`(f a)`), and a bound type variable's subject | Built as `TypeExpr::TypeVar`, which has no scope, or as an applied head with `Enclosing` (§3.1) |
| Quoted data | Every symbol under `quote` or `quasiquote` that is not unquoted | Lowered to a string inside data, so no reference is built. The constructor references around it are the compiler's own (§3.2) |
| Module declaration | `mod`, `import`, `export` and `platform` forms, whole | A macro cannot emit one (spec §8.12.1) and the binary refuses such output, so none reaches the extractor scoped. A specifier is read against the containing module ([modules.md §3.1](modules.md#31-the-specifier-parser-stores-the-reading)) |

Every syntactic check also reads the spelling and ignores the scope: the
binder reject, the reserved-name and ring-0 checks, the case gates and the
nesting count. A scoped `a/b` in a `let` binder is refused as an unscoped one
is.

### 3.1 A type variable is decided by spelling, once

Typecheck reads a `Module(m)` reference at `m`'s top level and skips the
local environment. A type variable read that way would miss its own
signature's binding, so a type variable must never carry `Module`.

The builder already decides type-variable-ness in one place: a bare
lowercase name in a type position is a type variable (spec §3.3), and a
qualified lowercase name is not. An applied type's head goes through the same
predicate, although it always builds a `TypeRef`, which is how a higher-kinded
variable `(f a)` arrives. A head that the predicate calls a type variable builds its
`TypeRef` with `Enclosing`, and any other head carries the symbol's scope.
The node has the same shape either way, so typecheck reads a higher-kinded
variable as it reads any applied head.

*Falsifier:* a template signature `(Fn [(f a)] (f a))` in a macro expansion,
scoped by the binary, that fails to unify `f` at typecheck.

### 3.2 Quoted data and macro synthesis

- **Quote lowering drops the scope with the symbol.** A quoted symbol
  becomes a string argument of a `macros/` constructor. The data a macro
  handles holds strings, as row MH-1 requires, and the binary stamps scopes
  when it reads an expansion back. A quasiquote that a template emits is
  therefore lowered like any other.
- **Clause synthesis copies, it does not stamp.** `defmacro`'s per-clause
  `defn` and `match` keep each written symbol, scope included.
- **The compiler's own references are read at the module they name.** They are
  the `macros/` constructors and `macros/sconcat`, `macros/SList` and
  `macros/Sexp`, `primitives/String` and `primitives/str-concat`. Each keeps its
  qualified spelling and carries `Module(macros)` or `Module(primitives)`.

**Why.** Read as `Enclosing`, `primitives/String` would go through the aliases of the
module being compiled. `(import [(lib primitives) [v]])` would make it `lib/String`, and
the module could define no macro. An alias named `macros` would break every macro and
every quote the same way. A program may use either alias, so the compiler's
reference must not depend on it. Read at `primitives` or `macros`, it meets that
module's aliases only, and neither has one.

- *No new meaning.* `Module(m)` already says "read as written at m's top level", and
  typecheck reads each kind of node that way for a macro's template: a value, a
  constructor pattern, a plain and an applied type. Access is judged from the module
  being compiled, and every one of these names is public.
- *One way to write one.* The kit has one function that takes the module and the
  name and gives both the spelling and the scope, so they cannot disagree. Its plain
  symbol function keeps `Enclosing` and is left to locals, binders and heads. The
  clause's `CALL` is a local and stays `Enclosing`.
- *The spelling stays qualified,* because messages show it.

**Rejected.** *Refusing the two aliases:* it takes legal names from programs.
*Another reserved spelling for the two modules:* the resolver would learn a second
name for each. *Scoping `primitives/` only:* the same sites and the same function
serve `macros/`, and an alias of that name would still break every quote.

**Reach.** The frontend only: +0 in every baseline, no schema or ABI step. A stored
clause or function was compiled in a module where the names resolved, so it stays
right.

## 4. Interior shape

- **One read at a reference site.** Where the builder builds a reference
  node, it reads the symbol's name, span and scope together. A binder or
  syntax site keeps reading name and span only. Dropping a scope at a
  reference is then a visible edit at the reference site, not a default.
- **The reference constructors take the scope as a required argument.** The
  frontend's `Expr::Var` arm, its two constructor-pattern sites, its type
  and trait reference helpers and the bound conversion each take a scope
  from their caller and pass it to the types-owned `new` or field. No helper
  has a default.
- **`Enclosing` is named in four places only:** the reader, the synthetic
  kit, the type-variable head of §3.1, and the module tests. **`Module` is named
  in one,** the kit's function for the compiler's own references. Every other
  scope reaching a node is copied from a symbol.

The crate's roughly 94 sites that name `Sexp::Symbol` fall into these
groups. The reader and the kit construct a symbol and name its scope. The
reference sites listed in §2 copy the scope. Every other site matches the
variant to read a spelling, and ignores the third field with a wildcard.

## 5. Assurance

- *Structural.* Neither a symbol nor a reference node can be built without
  naming a scope, because types requires it (row MH-1). A type variable
  cannot carry `Module`, because `TypeVar` has no field for it.
- *Measured.* The unit rows in §6, in particular the erasure row: a form
  built with every symbol scoped equals the form built from `Enclosing`
  symbols everywhere except its reference nodes.
- *Asserted, with a named falsifier.* `Enclosing` is named only where §4
  lists. *Falsifier:* a search of the frontend's non-test source for
  `ReferenceScope::Enclosing` finds another site, which would be a reference
  that drops its symbol's scope.
- *Measured,* by row RS1: every compiler-written reference is read at the module
  it names. *Falsifier:* a qualified name given to the kit's plain symbol function.

## 6. Unit rows for `dev`

The rows, in `ast_builder/scope_tests.rs`, build `Sexp` with `Module(m)` by hand, through `build_form`,
`build_expr` and `build_forms`. Each scoped
row has an `Enclosing` twin, as source text reads.

| Mechanism | Positive | Negative |
|---|---|---|
| Reader and kit | every symbol of a parsed source, and every local, binder and syntax head of a synthesised clause, is `Enclosing` | no node built from a written symbol carries `Module` |
| Expression reference | scoped `f`, `h/seven` and `+` build `Expr::Var` with `Module(m)`, alone and as a call head; the qualified one keeps its written module | — |
| Pattern reference | scoped `None` and the head of `(Some x)` build `SymbolRef` with `Module(m)` | the scoped binder `x` builds `Pattern::Var` as unscoped; scoped `_` is `Wildcard` |
| Type reference | scoped `Int`, `(Option Int)`, `t/Box` in an annotation, an `Fn` type, a field type and an `impl` target carry `Module(m)` on every `TypeRef` | scoped `a` is `TypeVar`; scoped `(f a)`'s head is `Enclosing`; scoped `self` is `SelfType`; scoped `Fn` is still the function type |
| Trait reference | a scoped `impl` head, an `impl` constraint and each bound of `[:Eq :(Lookup Int) x]` carry `Module(m)`; a scoped lowercase bound carries it | — |
| Syntax heads | scoped `if`, `let`, `match`, `defn`, `deftype` and `impl` heads build the same forms as unscoped | — |
| Erasure | a `defn` with a `let`, a `match` and an annotation, every symbol scoped `Module(m)`, equals the `Enclosing` build except in its reference nodes | a scoped qualified or dotted binder is refused as an unscoped one is |
| Quoted data | `(quote x)` and a quasiquote over scoped symbols lower to the same data as unscoped | — |
| `defmacro` | scoped symbols in a clause body keep their scopes through clause synthesis | — |

**The compiler's own references** (§3.2):

| Row | Observes | Plant |
|---|---|---|
| RS1, frontend | In a lowered quote and quasiquote holding every kind of datum, a splice and an annotation, and in a finished clause with fixed, bracket and rest parameters and an `x#`: every qualified symbol the compiler wrote carries `Module` of its own qualifier, and every bare one is `Enclosing`. A `macros/SexpInt` the program wrote in the body stays `Enclosing` | the function writing `Enclosing`; `CALL` given a scope |
| RS2, end to end, for `qa` | In a module with `(import [(lib primitives) [v]])`: a macro with no `x#`, one with an `x#`, and one with bracket and rest parameters each answer; `primitives/v` still reads `lib`'s. With `(import [(lib macros) [v]])`: the same, and a quote in a `defn`. Three modes, and a restart from the cache | the scope left out for `primitives`; for `macros` |

RS1 is `the_compilers_references_are_read_at_the_module_they_name`; the reader's row is
`reader_produces_enclosing_symbols_only`.

## Cross-references

- [Row MH-1](../arch/interfaces.md#a-macro-templates-references-row-mh-1),
  and the [S130 review §3.11](../../sprints/s130-architecture-review.md#311-row-mh-1-a-macro-templates-references)
  for the source reading.
- [Language §9.8](../../spec/09-macros.md#98-hygiene), and §3.3 for type
  variables.
- [ast-builder.md](ast-builder.md) §4 for type expressions and bounds, and
  §8 for patterns.
- [quasiquote-fold.md](quasiquote-fold.md) for the quote lowering, and
  [defmacro-synthesis.md](defmacro-synthesis.md) for clause synthesis.
- [modules.md §3](modules.md#3-a-specifiers-module-and-super) for the
  specifier, which reads no scope.
