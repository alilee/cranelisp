# Traits — typecheck interior

Owner: `design` narrow-deployed to typecheck. Subordinate to
[`typecheck.md`](typecheck.md) §9.1. It covers trait declarations, impls,
default methods, constrained polymorphism and method dispatch.

Required behaviour is `spec/07-traits.md`. This document uses the following
neighbouring authorities without restating them:

| Subject | Authority |
|---|---|
| Symbol-table declaration vocabulary (`Binding`, `Decl`) and lifecycle funnels | `design/arch/symbol-table-lifecycle.md` |
| Writer-side impl record, the record/shell bijection and enrolment | `design/arch/trait-impl-cache-carrier.md` |
| Canonical trait identity at `impl` slot 1 | [`qualified-trait-impl.md`](qualified-trait-impl.md) |
| Method-tail classification (required return or default body) | [`s116-method-signature-resolution.md`](s116-method-signature-resolution.md) |
| Higher-kinded declarations, the impl kind check and HKT dispatch | [`hkt.md`](hkt.md) |
| Monomorphisation of constrained templates | [`monomorphisation.md`](monomorphisation.md) |
| Selecting one declaration from a contested bare spelling | [`use-site-candidate-selection.md`](use-site-candidate-selection.md) |

---

## 1. Where trait state lives

### 1.1 No registries

The checker is `TypeCheckEnv` plus `CheckState` (`typecheck.md` §3.1, §7.1):

- `TypeCheckEnv` borrows shared state: the type-variable counter, the per-module
  tables, the cluster's staging, `ModuleAliases` and `PreludeFallback`.
- `CheckState` is per-cluster transient state.

Neither holds a trait or impl registry. Trait declarations, method declarations
and impl shells are declarations in the module tables, reached by per-symbol
chain-follow (Principle 17). Only the transient `active_constraints` (§1.5) rides
`CheckState`.

### 1.2 Trait declaration

`Decl::Trait(TraitRecord)` sits under the trait's name in its defining module.
The record carries the resolved `TraitDeclInfo` (name, head type parameters and
classified method signatures) and the docstring. The binding carries the trait's
visibility.

### 1.3 Impl shell at the trait's home (Decision 45)

- **Placement.** An impl's discovery shell, `Decl::ImplShell`, is written to the
  **trait's defining module**, not the writer's. The write target comes from the
  canonical trait identity resolved at slot 1.
- **Key.** The shell is stored under `trait_impl_key(impl_type, trait)`
  (`impl$<FQTypeName>$<FQTraitName>`). `trait_impl_key` is the only construction
  of that key, for both registration and the dispatch-side probe.
- **Contents.** The trait, the implementing type, `impl_module` (the writer, where
  the method definitions live) and the method storage keys.
- **Discovery.** To answer "does `(Trait, Type)` have an impl", take the trait's
  resolved home and the settled type's own identity, then probe that one key
  ([typecheck §9.1.1](typecheck.md#911-impl-existence-is-keyed-by-the-receivers-identity)).
  The home is not scanned, no bare-name match is used, and no closure is
  walked.
- **Visibility.** Shells are always public (spec §5.11.1). Impl coherence is
  global.

### 1.4 Method declarations

Each trait method is a `Decl::TraitMethod(TraitMethodRecord)` in the trait's
defining module. The record carries the method's constrained scheme, its
parameter names, its docstring and the owning `FQTraitName`, and it
names its receiver variable ([§3.3.1](#331-declaration)). It has the trait's
visibility, so a private trait does not export its operators through the prelude
fallback.

"Which trait owns `m`" means: resolve `m` and read the record's `trait_name`.
That name's module is the trait's home, so `method_to_trait_with_state` returns
the trait together with its home. When a bare spelling names several canonical
declarations, use-site selection settles it first, and
`try_resolve_selected_trait_method` dispatches from the selected record without
re-resolving the spelling.

### 1.5 `ActiveConstraints`

`CheckState.active_constraints` maps type variables to the traits they must
implement while a cluster is inferred:

- entries are added when a constrained scheme is instantiated
  (`instantiate_constrained`), when a written bound on a parameter of a `defn` or a
  `fn` is resolved (`resolve_param_annotation`;
  [inference §4.6](inference.md#46-a-fn-parameters-annotation)), and for an
  impl target's bound while that impl's bodies are checked (§3.4);
- an entry is a bound, `TraitBound`, with its binding and the
  span of the site that introduced it; bounds of one trait on one receiver keep
  one binding ([§3.3.4](#334-bounds-with-a-binding-inference-and-settlement));
- the span lives on the entry, beside the bound, not in `TraitBound`, which is
  the scheme's published form and carries no source location. `ActiveConstraints`
  is crate-private, so this needs no public line. Each `add` site passes the
  site it has:

  | Introduced by | Its span |
  |---|---|
  | instantiating a constrained scheme at a reference (`instantiate_constrained`, and the instance recheck in `traits/monomorphise.rs`) | the reference's `Var` span |
  | a written bound on a `defn` or `fn` parameter | the definition's or the lambda's span |
  | an impl target's bound (§3.4) | the `impl` form's span |
  | an implementation method's signature bound, instantiated for its body | the method's span |
  | a bound retained into a body from the cluster's Pass-1 constraints | the definition's span |

  Adding a bound already present keeps the first span.
- **Narrowed: a written parameter bound is located at its definition.** The
  syntax tree carries no span for a parameter or a type expression
  (`DefnVariant::params` is a name and a `TypeExpr`). Locating the bound itself
  would add a span to one of them, a public line of `cranelisp-types` under the
  inter-crate gate, for a diagnostic that no requirement places: spec §7.8
  requires the refusal at definition checking, not at a position. It is not
  proposed. The trigger to reopen is a requirement or usability ruling that
  places the diagnostic at the annotation;
- `generalize` reads it (§6);
- adding an existing `(variable, trait)` pair changes nothing;
- it lives exactly as long as its `CheckState`, which is one cluster. It is not
  cleared between forms, because a later generalisation needs earlier
  constraints.

The test-only `clear_transient_state` resets it after a synthetic world is set up.

### 1.6 The `traits/` module layout

The cut and its visibility rule are in [`typecheck.md` §3.1](typecheck.md#31-module-map).
Each submodule owns one concern:

| Submodule | Concern |
|---|---|
| `traits/mod.rs` | hub: submodule declarations, crate-internal re-exports, `mangle_trait_method` (§3.1) |
| `traits/registry.rs` | write side: a declaration becomes symbol-table state; `ActiveConstraints` |
| `traits/impl_check.rs` | impl recording and method-body checking, including HKT impl methods and default generation |
| `traits/dispatch.rs` | read side: which impl a call resolves to, including dispatch-argument selection for HKT and nullary return-type dispatch |
| `traits/monomorphise.rs` | the instance engine (`monomorphisation.md` §3.9) and `concrete_type_name` |
| `traits/type_resolve.rs` | impl-target, declaration-identity, occurrence and constructor-variable predicates |

Two cohesion rules keep future edits from scattering related logic:

- A dispatch-argument-selection helper lives in `traits/dispatch.rs` beside
  `try_resolve_trait_method`, its caller.
- The bulk trait-declaration scan `find_trait_method_decl` is the one place that
  applies the prelude fallback and its public-head filter to a method-name search.
  It answers "which visible trait declares this method", not a name resolution, so
  it is not folded into the scope resolver. Its result keeps "method absent"
  distinct from "method present with no HKT index".

Each submodule has its own sibling test module (`traits/<unit>/tests.rs`), and `traits/test_helpers.rs` holds the
shared test helpers. Maintainability watch items are in `typecheck.md` §3.2.

## 2. Trait declaration

```clojure
(deftrait Eq
  (= [a b] Bool)                           ;; required: the tail is the return type
  (!= [a b] Bool (not (= a b))))           ;; default: the tail is the body
```

`register_trait_decl` (Pass 1, `typecheck.md` §5.1) runs these steps in order:

1. **Same-module identity probe.** A raw probe of the current module's table, with
   no chain-follow and no prelude hop, asks whether this module already declares
   the trait. On a hit the incoming declaration is compared with the declared one
   by interface ([Interface identity](#interface-identity), below). An equivalent
   declaration found in the live table is staged, so the cluster's publication
   re-establishes the trait (REPL §18.6); one found in staging writes nothing. A
   different one is refused at the incoming declaration and changes nothing
   (spec §7.1.6). The probe answers identity only. A
   trait sharing a spelling with an import, export or prelude binding is a
   distinct candidate, not a conflict (`spec/08-modules.md` §8.6.4;
   `typecheck.md` §3.3).
2. **Method classification.** Each method's single unresolved tail is classified
   once, as a required return type or a default body (s116).
3. **Kind from the head, decided once.** A parenthesised head is higher-kinded if
   and only if its constructor variable is applied somewhere in the method
   signatures. A parenthesised head whose variable is never applied is rejected
   here, with a message naming the bare-head `self` form. A higher-kinded trait
   may not have a default body (spec §7.12.1). Higher-kinded traits continue in
   `register_hkt_trait` ([HKT kind derivation](hkt.md#51-kind-derivation-at-declaration-consumers-read-the-head)). Every later consumer reads the kind from
   the variant of the declaration's closed `TraitHead` alone (Principle 24;
   [§3.3.1](#331-declaration)).
4. **Occurrence rule** for conventional traits (below).
5. **Write.** One fresh variable stands for the implementing type, and every
   method shares it. Each method's scheme quantifies that variable, constrained to
   the trait. The trait binding is installed before its methods resolve, so a
   method's signature may bound a variable by the trait itself; a method that fails
   to resolve retracts it.

**Signature types.** Method signatures resolve through the one `TypeExpr`
resolver, via the trait-signature wrapper on `TypeCheckEnv`
(`type-expr-resolver-convergence.md`). `self` and every bare parameter map to the
shared implementing-type variable. A written variable that is not the trait's
parameter is a fresh method-local variable, co-referring within its signature.

### Occurrence-rule enforcement

Required by spec §7.1.1. In a conventional (bare-head) trait, every method
signature must mention the implementing type at least once. An occurrence is any
of:

- a bare parameter;
- a `:self`-annotated parameter;
- `self` as the return type.

The frontend lowers all three to `TypeExpr::SelfType`, so the single predicate is
`type_resolve::method_mentions_self`. It runs per method in the conventional
branch of `register_trait_decl`, before anything is written. The HKT branch has
already returned by then, so the §7.2 exemption is structural rather than a flag.

- **Reject only the conjunction:** no parameter occurrence and no `self` return.
  Neither a concrete return type nor an empty parameter list is a reason to
  reject. `(size [x] Int)` and `(zed [] self)` are accepted;
  `(cvt [:String s] Int)` and `(zed [] Int)` are rejected.
- **Declaration versus use.** A well-formed method's dispatch and no-impl errors
  are raised at use (§7). Only the no-occurrence form is rejected at declaration.
  That also stops such a method from ever reaching codegen as an undefined
  function.
- **Diagnostic.** The message names "no occurrence of the implementing type to
  dispatch on". It is distinct from the HKT "not a type constructor" rejection
  and from the never-applied-head rejection in step 3.
- **Unit tier.** Tests vary the definition along each axis: parameter versus
  return occurrence, required versus default, nullary versus non-nullary, nested
  type expressions, and conventional versus HKT.

### Interface identity

Required by spec §7.1.6 and REPL §18.6: a committed trait's interface is
immutable, and renaming its bound type variables is permitted. Two declarations
of one trait are the same interface when they agree, modulo that renaming, on:

- visibility;
- the head's kind, which is the `TraitHead` variant and never its binder's
  spelling;
- the method set by name, and each method's required-or-default classification
  and arity;
- each method's resolved scheme, its bounds and their bindings included.

Docstrings and default bodies are not part of the interface and are not
compared. The type inferred from a default body is part of it, and has its own
comparison: [A default keeps its inferred type](#a-default-keeps-its-inferred-type).

**Compared resolved, not as written.** On a probe hit (step 1), the incoming
declaration's method schemes are built by the code that builds the records
(steps 2–5: `build_trait_method_entry`, and `register_hkt_trait` for a
`Constructor` head), with nothing written, and compared with the declared
method records' schemes. Written type expressions would count spellings:
`Int` and `primitives/Int` name one type, and a later turn's imports can change
what one spelling names. A failure while building the incoming declaration is
reported as it would be for a first declaration.

**Alpha-equivalence over the whole interface, not per method.** The
implementing variable and the binder are shared by every method, so their
correspondence must hold across methods. Each method's scheme is canonicalised
with its receiver (`TraitMethodRecord::receiver`, §3.3.1) numbered first, the
binder (the binding of the receiver's bound by its own trait) second, and its
other variables in order of first occurrence. Bounds compare as a set of
canonical variable, trait and canonical binding. The interfaces are equivalent
if and only if, method by method, the canonical forms are equal. Numbering from
each record's own receiver and binder, rather than from variable identities,
keeps the comparison correct for a record restored from the cache, whose
variables are not this session's. Considered: per-method alpha-equivalence
through `signature_match`. Rejected, because it accepts a redeclaration of
`(Lookup [a])` whose `(first [s] a)` becomes `(first [s] c)`: each method is
equivalent alone, but the result is no longer the binder.

**Heads are compared by role, never as written.** `TraitHead` states what was
written and derives no equality (row IV-1), so a comparison of heads that
would count the binder's spelling does not compile. Typecheck reads the
variant for the head's role; where the binder stands is already in each
method's scheme. The canonical form is typecheck's own: it uses no types-crate
comparison, so it needs no public line.

**Outcome.** An equivalent declaration is re-established (below); its impls and
their dispatch are unchanged. A different one is a located refusal at the incoming declaration that names the trait; the
cluster fails and the prior trait stays live (REPL §18.6).
`type_resolve::trait_decl_matches` is only the first filter: it compares names,
head variants and arities. `registry.rs::same_interface` then decides, so a
renamed binder or constructor variable is accepted and a changed parameter or
result type of the same arity is refused. `qa`'s e2e cells are W1–W6
([S130 evidence delta §6.15](../../tests/plan/s130-evidence-delta.md#615-condition-93-c-trait-redeclaration)).

**Grade.** *An accepted re-declaration has the committed interface:*
**measured** by the module cells below, whose refused legs discriminate the
compared parts. The comparison and the record build share one scheme builder,
so a new interface fact the builder records is compared without a second
reader.

**Re-establishment is a staged write (row RT-1).** Where the probe found the
declared trait decides the write:

- *In the live table*, an equivalent declaration is staged with the two calls a
  first declaration makes: the trait record, then each method record through
  `install_trait_method`. Staging holds no prior entry under those keys, so
  neither call meets its retry rule. At the cluster's commit,
  `SymbolTable::publish_staged` replaces the live trait record and each live
  method record with the staged ones
  ([row RT-1](../arch/interfaces.md#a-re-established-trait-publishes-row-rt-1)).
  The trait record carries the head as written, the written signatures, the
  docstrings and the default bodies, so the live documentation and the template
  of each default method update (REPL §18.6; `qa`'s W4 and W5). An impl clones a
  default template when it registers (§4), so impls registered later inherit the
  new body and existing impls keep the ones they materialised.
- *In staging*, the trait was declared earlier in this cluster's unpublished
  table, as on a retry from the top or a second declaration in one input. The
  equivalent declaration writes nothing.

A failed cluster discards its staging, so nothing is re-established and the
prior trait stays live.

**An accepted declaration cannot fail at publication.** The table admits a
staged method record over a live one when visibility and `trait_name` are equal
and the schemes are equal under one renaming taking receiver to receiver,
bindings included, and a staged trait record over a live one with the same
visibility and method-name set. The interface comparison implies both: it
compares visibility and the method set by name, the trait's name and home are
the probe's key, and its single renaming over the whole interface, with the
receiver numbered first, restricts to each method as a renaming that takes
receiver to receiver. The converse does not hold: the table judges per method
and would admit a moved binder, which is why typecheck judges the whole
interface first. A refusal at publication would be a defect in this
comparison, not a user error.

**Module cells** (`traits/registry/tests.rs`, a second cluster re-declaring the
trait through `check_forms`):

- `an_equivalent_redeclaration_of_a_live_trait_stages_its_records`: a renamed
  `ImplFixed` binder, renamed constructor and method-local variables, and `Int`
  respelled `primitives/Int`;
- `a_republished_trait_carries_the_second_documentation_and_default_body`;
- `a_second_equivalent_declaration_in_one_cluster_writes_nothing`;
- refused, with the prior trait live:
  `a_renamed_binder_is_the_same_interface_and_a_moved_one_is_not`,
  `a_redeclaration_that_moves_the_receiver_is_refused`,
  `a_constructor_head_redeclaration_is_compared_by_its_schemes` and
  `a_redeclaration_that_changes_visibility_is_refused`.

No module cell compares against a record restored from the cache; the restart
leg is `qa`'s W6.

### The trait determines what a default returns

**In source, and to be replaced in Sprint 131.** The user's ruling on
[Q-0106](../../sprints/questions/ruled/Q-0106-must-a-trait-default-state-its-result-type.md) gives a
simpler inference, outlined [below](#planned-for-sprint-131-the-ruled-inference); this section
describes the present one (`qa`'s cell DT1). Its authority: the user's rulings of
2026-12-17 on Q-0076 and Q-0082 ([S130 user rulings](../../sprints/archive/sprint-130.md)), as written in
[language §7.1.5](../../spec/07-traits.md#715-default-method-implementations).

**The rule.** An unannotated default's result must follow from the trait's own text. Otherwise
its `deftrait` is refused, in every mode, whether or not an implementation exists. It is
*determined* when every part of it is one of these:

- a concrete type;
- the implementing type, `(let [k 1] self)`;
- the type of a parameter, written variables included;
- the trait's declared parameter, its *binder*.

An annotated default is judged by its annotation, and a required method by its declaration. So
`(deftrait (E [a]) (el [self] a))` stays legal, as the user confirmed.

**One reading.** *The type a default fixes* is one function. It infers the body once, with
the implementing type, the binder and the written variables held rigid. What the body
requires of them belongs to an implementation that inherits it, and is dropped:

- *A mismatch that involves a held type is dropped* where it is a requirement on a value: at
  an argument of an application, at a `match` scrutinee, and at an annotation on a value. A
  missing bound is dropped as well.
- *What the dropped pair would have decided is then unknown:* the callee's own variables in
  that parameter, and the pattern's variables in that scrutinee. An unknown part stays unknown.
  Like a held type, it drops what is required of it. So the order of the arguments cannot
  change a verdict: `(same self 5)` and `(same 5 self)`, with `same` of the type
  `(Fn [a a] a)`, are both refused.
- *A partial application is the same call* (S130 evidence delta §13.177). What a dropped pair makes
  unknown is a variable of the callee, and it stays unknown in the type of the partial
  application, so the call's later arguments meet it as they would in one step. A call has one
  verdict however its arguments are split: `(let [f (same self)] (f 5))` is refused as
  `(same self 5)` is, and so is `(let [f (same 5)] (f self))`. In the other direction,
  `(take-second self)` makes unknown only `take-second`'s first parameter, so
  `(let [f (take-second self)] (f 3))` is an `Int` and accepted, as `(take-second self 3)` is (PA1).
  Reading it step by step, binding the variable to the held type at the first step, is the
  fault that RD4's plant "a dropped pair leaves the callee's variable bound" names.
- *A partial application that another function completes is that function's call.* In
  `(app (same self) 5)` and `(app (same 5) self)`, with `(defn app [f x] (f x))`, the call read is
  `app`'s, and the rule above applies to `app`'s parameters: its first argument fixes `app`'s
  variables, and the other argument meeting them is a dropped pair of `app`'s. `(app (same 5) self)` is an
  `Int`; `(app (same self) 5)` is the implementing type, since `(same self)` fixes them to it. Both are
  accepted. The
  unknown is a variable of one callee, and it does not travel through what unification has made equal
  with another's (S130 evidence delta §13.178 asks the full call's verdict; this replaces it).
  - *It is sound.* Inherited at a target `T`, the body is checked with `self` a `T`. In both forms `5` must
    meet `T`, so for `Int` the copy types and its result is the one read (`Int`, and the implementing type,
    which is `Int` there); for any other `T` the copy does not type and the `impl` that inherits it is
    refused (§3.6). An `impl` at another `T` that overrides the method is held to the type read, as any is.
    The same holds of `(same self 5)`, which is refused only so that the order of one call's arguments
    cannot change its verdict, a property of one call. Falsifier: an implementation that inherits such a
    default and gets another result than the one read.
  - *Not chosen: the same call through another function.* The unknown would have to survive
    unification, a new kind of type in `unify_reading` that every rule of the reading meets: large, for
    programs that are sound either way.
- *What a bound requires of the binder is not dropped yet:* `(w1 self "s")`, with `w1` as
  `[self :a y]`, is falsely refused (AD1,
  [below](#what-a-default-requires-of-the-binding)).
- *Any other mismatch that involves a held type,* as between the branches of
  `(if true self 5)`, makes the whole result unknown.
- *An error that involves none,* as `(primitives/add-i64 "s" 1)`, is the body's own. Nothing
  can inherit such a default, so its result is not determined: refused with that error.

**The verdict** is then one question: does the result contain a variable other than the held
ones?

| Default | Result | Verdict |
|---|---|---|
| `7`; `(primitives/add-i64 self 1)` | `Int` | accepted |
| `(let [k (primitives/add-i64 self 1)] self)` | the implementing type, at every target | accepted (Q-0076 A) |
| `(zz [self :a y] (Bx y))`, `a` the binder or not | `(Box a)` | accepted |
| `(show self)`, `(sh 3)`; the method declares `String` | `String` | accepted, with or without an implementation |
| `(size x)`, an ordinary function of one result type | that type | accepted |
| **The trait's own methods:** required, `(el self)` | what it declares; the binder | accepted |
| `(yy self)`, `yy` an unannotated default, of this trait or another | what `yy`'s default determines | as `yy`; in a trait already accepted, always determined |
| **Another trait's parameter:** `(el 3)`; `(el self)` where `E` is not this trait | unknown: `E`'s implementation decides | **refused** |
| `(el y)`, with `:(E primitives/Int) y` | `Int`: the bound says it | accepted |
| `(c2)`, where `(defn c2 [] (el 3))` is a definition with a settled type | that type: it is now `c2`'s | accepted |
| **An overloaded call whose clause `self`'s type would choose:** `(pj self)`, every clause returning `Int`; `(pk self)`, clauses returning `Int` and `String` | ambiguous: the trait cannot choose the clause | **refused,** whatever the clauses return (Q-0088, items 1 and 2) |
| `(pk 3)`, `(pk (c2))`: the argument is known | the chosen clause's | accepted |
| `(pa self)`, `pa` with clauses of one and of two parameters: the arity chooses; `(pq self 3)`, the clauses differing only in a parameter the `3` fits | the chosen clause's | accepted |
| **Defaults that call each other:** `(q1 self)` as `q2`'s default, `(q2 self)` as `q1`'s; `(yy self)` as its own | unknown: nothing breaks the cycle | **refused,** each at its own body, the first reported |
| the same with `(if false 7 (q1 self))` in one | `Int` for both | accepted |
| `(match self [(Bx v) v])`, `(deftype (Box a) (Bx [:a v]))` | unknown: part of the implementing type | **refused** |
| `(match self [(Circle r) r])`, the field an `Int`; `(match self [(Bx v) 3])`; `(match y [(Bx v) v])`, `y` written `(Box a)` | `Int`; `Int`; `a` | accepted |
| `(match self [(Mk x) x])`, `Mk` not in scope and reached only through the type of `self` | unknown: the implementing type chooses the constructor, and so the field's type | **refused** |
| `(match self [(Mk x) 1])`; `(match self [(S.Mk x) x])`, the field an `Int` | `Int`: the field is not in the result; the dotted name names one constructor | accepted |
| `[]`, `None`; a call that never returns | a variable that nothing fixes | **refused** |

*An overloaded call* keeps every clause whose mismatches are all dropped ones. A clause that
does not fit a known argument, or has another number of parameters, is out, as in any call. One
clause left: its result. More than one: the call is **ambiguous,** and the default is refused at
once, with its own message below. The clauses' results are not compared. An argument that is an
unknown part counts as a held type does. Only an unannotated default is read so; an annotated
one is judged by its annotation, and its clause is chosen in each implementation, as today.

**The cases the text decides** (language §7.1.5, written 2026-12-17, and the user's answer to
Q-0088 of 2026-12-18, whose wording for §7.1.5 is with the user; each is a leg of RD1): a clause
that `self`'s type would choose, refused, whatever the clauses return; `[]`, `None`, a part of `self`, and defaults that only call each
other, refused. `:(Vec a) []` repairs `[]` where `a` is the trait's. Four rows of the table
are not named there, and their legs are *asserted* and say so: `(same self 5)`, `(if true self 5)`,
a call that never returns, and a body with a type error of its own.

**A constructor reached only through the type of `self`.** With `S` and `T` imported and not
their constructors, each with its own `Mk`, of an `Int` and of a `String`, the default
`(match self [(Mk x) x])` is an `Int` for `S` and a `String` for `T` (both inherited and
answered, `cranelisp-c36`, 2026-12-17). So the trait does not determine it, by §7.1.5's rule
for a part of the implementing type. No new rule is needed:

- The name is *defined,* as now: language §6.2.1 selects it by the scrutinee's type, and the
  definedness check accepts it. In the reading the scrutinee is held, so the pattern settles
  to no constructor, its variables are unknown, and that is no error.
- *What it covers:* a bare constructor name that does **not** resolve as a name in the trait's
  module, at a held scrutinee. It is found only through the scrutinee's type, so its fields are
  unknown, however many types in scope have a constructor of that name: one such type is treated
  as two are, or an import of a second type would change the verdict. A name that resolves,
  `Circle` defined or imported in the home, or a dotted `S.Mk`, names one constructor and its
  fields have their types: `(match self [(Circle r) r])` stays accepted.
- `(match self [(Mk x) x _ 1])` joins an unknown part with an `Int`. It is refused as
  `(if true self 5)` is, and follows that case if the user answers it otherwise
  ([Q-0088](../../sprints/questions/ruled/Q-0088-consequences-of-two-rulings.md), item 6).
- *Repairs:* the annotation, or the dotted name `(S.Mk x)`.

**The message,** at the default's body:

> trait `R`: nothing in the trait determines what its default `pr` returns: it is the result
> of `el`, which each implementation of `E` decides. Write the type before the body, as
> `(pr [self] :primitives/String …)`, or give the trait a parameter and write that

- *An ambiguous overloaded call* has its own text, at the call:

  > trait `R`: its default `pr` calls `pk`, whose clause would be chosen by the implementing
  > type, so the trait cannot choose it. Write the type of the argument, as
  > `(pk :primitives/Int …)`, or qualify a clause's function

  It names the method and the overloaded function. A written result does not cure it, since
  the call stays ambiguous; that text is offered only to the other reasons.
- The other reasons are: the result of another trait's method; "it is part of the implementing type"; "it is the result of `q2`, whose
  default returns what `q1` returns"; "nothing in the body fixes it".
- The type in the example is always `primitives/String`; the message does not guess. A trait
  that has a parameter is told "or write its parameter `:a`".
- *Another error can be reported first* where the same cluster also inherits or uses the
  default, as `no impl of E` at an `(impl R primitives/Int)`. The cluster is refused
  either way. With the trait alone, or with implementations that override, it is this text.

**Where.** In `finalize_check_result_inner`, with §3.6's check and before it: each
`deftrait` form of the cluster, in declaration order. There the cluster's definitions have
their final types. An undefined name is reported earlier, as today. The cluster fails, so a
first trait is undeclared and a live one unchanged. A gap is the cluster's gap.

**A later cluster can undo it.** With `(zz [self] (h self))` and `h` written again in the same
input as its callers, the live default may become undetermined or change its type. The
saved file would then be refused. So the live search of
[§3.6](#36-a-method-conforms-to-the-type-its-default-fixes) judges a trait's default again
when the cluster writes a declaration that it names, **also when the trait has no
implementation.** An overloaded family's clauses cannot be changed at the prompt, and a live
implementation's types cannot change (§3.5).

**What it refuses that compiled before.** All 1,544 `deftrait` forms in the tree were read,
2026-12-17, by a scan of their text; a trait that a macro or a test's format string makes may
be missed.

| Place | Refused |
|---|---|
| `stdlib/`, `exemplar/` | none: every default there is annotated |
| `examples/`, `user/`, `spec/` | none: 7, 3 and the specification's own are all determined |
| End-to-end tests | `tests/repl_redefinition.rs` DF9's three shapes; `tests/spec_07_traits.rs`: DO15's open half `(pk self)` and its control `(q1 self)`, TK1's true-replacement cell (its new programs are in [§3.1](#the-key-names-the-traits-module)), and the `[]` and `None` defaults of two or three S127 tests; `tests/impl_redefinition_dispatch.rs`: `(yy [self] (yy self))` |
| Module tests | worlds built on `(pk self)`: `program/dispatch_test_support.rs`, `program/callees/refinement_tests.rs`, `program/finalize/group_shared_tests.rs`, `traits/default_type/tests.rs`, `traits/replacement/tests.rs`; and the `[]` defaults of `traits/impl_check/tests.rs` |
| The re-entry matrix | the shapes `binding`, `narrowed-binding` and `open-default` of its last dimension. The order matrix: none |

*The repair of a test's world* keeps its subject: where each implementation is to have
its own result type, the trait declares it, `(deftrait (Z [r]) (zz [self] r))`.

**§3.8 is built in the same change-set** (`qa`'s condition,
[S130 evidence delta §13.83](../../tests/plan/s130-evidence-delta.md)). Without it
`(defn relay [:Z x] (zz x))`, over `zz`'s default `7`, publishes an open result, and a default
`(relay self)` would be refused wrongly.

**Size: medium,** in typecheck alone, without §3.8's part. Public API +0. A cached module may now be refused;
schema step 50, not yet committed, covers it.

**Grade.** *Every live unannotated default has a closed type:* **measured,** by the rows.
Falsifiers: a trait accepted in one order of entry and refused in another, or at a
restart; an accepted default for which two implementations that inherit it have results
unequal under the one reading.

| Row | Observes (`dev`, `traits/default_type/tests.rs`, through `check_forms`) |
|---|---|
| RD1 | Each row of the verdict table, with no implementation, and a default `(relay self)` over a generic helper of a trait whose default is `7`, in this cluster and in an earlier one: accepted. The refused ones leave no trait and no method. The message is asserted whole: its reason, its place and the annotation that repairs it |
| RD2 | Each refused row with its repair, `:T` and, where it fits, a trait parameter: accepted |
| RD3 | `(el 3)`, `(sh 3)` and `(el self)` with the called trait's implementation absent, in the same cluster, in an earlier one, and in another module: one verdict each |
| RD4 | `same` in both orders, each in full and in two steps, `(let [f (same self)] (f 5))`: refused; `(take-second self)` in two steps: `Int`, accepted (PA1); `(app (same 5) self)`: `Int`, and `(app (same self) 5)`: the implementing type, both accepted; a chain through an unknown part, `(let [k (same self 5)] (primitives/add-i64 k 1))`: accepted as `Int`, and `(let [j (primitives/add-i64 k 1)] k)`: refused |
| RD5 | The cycle in one trait and across two in one cluster, in each order; its broken twin |
| RD6 | A live trait with no implementation: its helper written again, with its callers, to a generic result, refused; to another body of one type, accepted. The trait in this module and in another |
| RD7 | A helper defined after the trait in the cluster, plain and overloaded, the overloaded one called at a known argument and at `self`; a default in another module with a private helper |
| RD8 | A trait with two undetermined defaults: the first is named. An undefined name in the same body is what is reported |

| Fault, each alone | Fails |
|---|---|
| The check removed | RD1 |
| The implementing type flexible | RD1's `self` after the narrowing |
| A dropped pair leaves the callee's variable bound to the other argument | RD4 |
| An unknown part bound by a later use | RD4's last leg |
| A known receiver read from its implementation | RD3 |
| The first fitting clause taken | RD1's `(pk self)` |
| Clauses with one result accepted | RD1's `(pj self)` |
| Every overloaded call refused | RD1's `(pa self)` and `(pq self 3)` |
| The cycle read as determined | RD5 |
| The search only for traits with implementations | RD6 |
| Run before the last settlement | RD7 |

Each of the eleven runs alone, and its output is kept.

**What became of the rows of the other sections.** A plant that aimed at removed code is
retired with it.

| Row, plant | Now |
|---|---|
| DF9, DF10 | Gone. No subject: the default that only an implementation fixes is refused; RD1 and RD3 hold the refusal |
| DF1's `(match self [(Bx v) v])`, `(match self [(Pr l r) …])`, `[]`, `(pk self)` and `(same self y)` legs | Gone. No subject: each default is refused, a leg of RD1 or RD4 |
| DF1's `(el 3)` and `(yy 3)` with an open default | Gone. No subject, as DF9; replaced for `el` by DF1's row for this trait's own `(el self)` |
| DF5's sequence from `(pk self)` to `7` | Gone. No subject: the first trait is refused. Its edit from one fixed type to another is TD1's |
| Plants of §3.6: the walk's four, the walk used for the lifted result, open parts held rigid | Retired: nothing is matched. The targets a default cannot take are held by the four plants that replace them there |
| RM1's `Int` to `String` over `(pk self)` | Replaced by RM1's `[1]` and `[]`, at each of its four uses. A change between two unrelated types is now the trait's to refuse, DF7, or the binding's, RM5 |
| RM2's open default | Replaced by RM2 over `[1]` |
| RM6, RM7, RM8 | Same subject; their worlds use `[1]` and `[]` |
| TD1's undecided row, `(match self …)` rows and `(pk self)` | Gone. No subject: the declared default cannot be live. `(pa self)` is added |
| TD3, `(pk self)` to `7` | Replaced by its reverse, `7` to `(pk self)`, refused |
| TD5's ill-typed declared body | Gone. No subject: it cannot be live |
| Plants of §2: equality for matching, steps 2 and 3, the anchors' three | Retired. Replaced by the two that read the implementing type flexibly, or a narrowed default as open |
| TI7, `(pk self)` to another family | Replaced by `(pa self)`, the clause chosen by arity. *Two types at one target:* no subject |
| The part "schemes not compared" of TI7's plant | Held by TI2 |
| BC2's open legs | Gone. No subject. Replaced by the results that are the receiver's type, and by the default over a caller |
| BC5's `(match self …)` leg, and the plant "open parts held rigid" | Gone, retired. No subject |
| GS10's open result, the direct call and the two siblings | Replaced by the refusal of the trait, RD1's `(pk self)`. Its subject, a use at another instance, stays in GS10's *binding* legs |

#### What a default requires of the binding

**A known fault, carried to Sprint 131** (AD1, grade C, made by S130 step 1; its failing cell is
`s130_ad1_default_fixing_the_associated_type_is_judged_at_each_impl`;
[S130 evidence delta §13.215](../../tests/plan/s130-evidence-delta.md)). Authority: language
§7.1.5, where a default is a template judged for each `impl`, and §7.3.6, where every inherited
default shares the `impl`'s binding.

```clojure
(deftrait (P [a]) (w1 [self :a y] primitives/Int) (w2 [self] (w1 self "s")))
```

is to be accepted: `w2` returns an `Int`, and only an implementation whose binding is `String` can
inherit it.

**The current state.** The reading drops a requirement on a held type where a *value* meets it. A
bound's requirement on the binder reaches `unify_bindings` (`traits/dispatch.rs`) instead, which
unifies as it does outside a reading. So the binder against a concrete type is refused, and the
binder against another held type is **merged** with it, which makes the type read wrong. Observed on
`cranelisp-step12-c`, with `w1` as above:

| Default | Result |
|---|---|
| `(w2 [self] (w1 self "s"))` | falsely refused at the trait: "fixed to two types for one argument" |
| `(w2 [self :c z] (let [k (w1 self z)] z))` | an override that returns `z` is falsely refused; one that returns `7` is falsely accepted, with no wrong value in any caller run |

**Writing the result type gets past each,** `:primitives/Int` and `:c` here: an annotated
default has no reading. Each `impl` is judged on its own path, which is not at fault.

##### Planned for Sprint 131: the ruled inference

**Outline; not in source, and not run.** Authority: the user's ruling on
[Q-0106](../../sprints/questions/ruled/Q-0106-must-a-trait-default-state-its-result-type.md), with
`sprint`'s reading there. Only the **result type** is inferred, from the default's own body and from
types fixed outside it. One answer is the result; two, or none, put the `deftrait` in error, and
the message asks for the type. A stated type is never second-guessed.

**How it is read.** A walk down the body's result position. It checks nothing, unifies nothing and
keeps no state; an expression has a type or *no answer*.

| Expression | Its type |
|---|---|
| A literal; an annotated expression | its type; the written type |
| A parameter; a `let` name | its declared type, `self`, `a` or as written; what its bound expression reads as |
| `let`; `if`, `match` | the body's; the one type that every branch gives. Two types are two answers, and a branch with no answer gives none |
| A pattern variable | the field's declared type, where the constructor's name resolves. A type variable in it comes from the scrutinee's type |
| A call of a method of **this trait** on `self` | the declared result, with `self` and `a` as they stand. A default that states none gives no answer |
| A method of any trait on a parameter with a written bound of that trait | the declared result, with the binding as the bound writes it |
| Another call of a trait's method | the declared result, where it does not mention that trait's parameter; otherwise no answer |
| A call of a function or constructor | its result. A type variable in the result is matched against the arguments' types, one way: two different matches are two answers, none is no answer. Its bounds are not read |
| A call with fewer arguments | the function type that remains |
| Anything else | no answer |

**What becomes of the type read.** It is used as if the programmer had written it before the body.
So callers, overrides and inherited copies all take the path that an annotated default takes today,
and each `impl` checks the whole body against it. A type read wrongly could refuse a program; it
could not give a wrong value, because no one uses another type.

| Default | Verdict |
|---|---|
| `(m [self] self)` | `self`. By language §7.1 this form is a required method and not a default; the result is the same |
| `(m [self] (el self))`; `(ne [a b] (if (eq a b) false true))` | `a`; `Bool` |
| AD1, `(w2 [self] (w1 self "s"))` | `Int`; an `impl` whose `a` is not `String` is refused if it inherits |
| `(m2 [self] (m1 self))`, `m1` stating no type; two defaults that only call each other | in error: no answer |
| `(m [self] (if true self 5))` | in error: two answers |
| `(ss self)`, `(defn ss [x] (let [k (w1 x x)] x))` | `self`, right: its one variable is matched by the argument |
| `(w2 [self :(P primitives/Int) z] (let [k (el z) j (same k self)] k))` | `Int`, right: the bound is written, and `j` is not in the result |
| `(let [k (qd self self)] (qd self 4))`, `qd` another trait's `(qd [self :a y] y)` | in error: no answer, since it would be that trait's parameter at `self` |
| `(mx z self)` and `(mx self z)`, `mx` on `[:(P (Box c)) t :(P c) s]` returning `c` | in error, both: only bounds mention `c` |
| `(let [k (w1 self self)] self)` | `self`. A caller through `:(P b)` then has nothing for the drain to decide |
| `(w2 [self :c z] (let [k (w1 self z)] z))` | `c`; an override that returns `7` is refused, and one that returns `z` accepted |

**What goes.** The present reading and its marks:

- in `traits/default_type.rs` (1,216 lines), the inference of the body, its unknown parts, the reading of
  waiting uses, and the later fixing of callers' results (§3.8): by estimate 700 to 800 lines;
- the branches on `state.reading` in `checker.rs`, `infer.rs`, `traits/dispatch.rs` and
  `traits/target.rs`, with `unify_reading` and the difference between `unify_required` and
  `unify`;
- most of its 1,777 lines of module rows, replaced by one row for each line of the two tables, a
  stated twin for each one in error, and a bounded caller for each one accepted.

*What stays:* the refusal and its message; the comparison of a re-entered default's type, now of
two walks; the search for a live default that a later cluster changes; and the check of a new
default against its live inheritors (§3.10).

**Not decided by the ruling's words.** Each needs an answer before the build:

- an unannotated default of **another** trait, already accepted, as `(yy self)`: may its inferred type be used?
- a function whose result type was itself inferred, as `(defn size [x] 4)`: is that a "declared result"? The
  walk as outlined says yes;
- `(via2 self "s")` with `(defn via2 [:(P b) s :b y] y)`: the argument gives `String`, the bound gives `a`.
  Is that one answer or two? The walk as outlined reads `String`;
- an overloaded function whose known arguments choose one clause, as `(pk 3)`: is that "simple"?
- a function made in the body, as `(let [f (fn [x] 5)] (f self))`: no answer as outlined.

**Confidence and size.** The walk is simple enough to build with confidence: it has no order, no
state and no partly known types, which is where every fault of the present reading arose. *One part is
not settled:* when it runs. A default may name a function of its own cluster, whose type is known only
once its body is checked, and that function may use the default. The intended answer is a place in the
checking order (`program/order.rs`), after what the result names and before what uses it, with a
cycle in error. The Sprint 131 design settles that first. **Size:** medium, mostly deletion; the walk
itself is about 200 to 300 lines, by estimate. **Public API:** +0 expected. **Cache:** to judge with the
place, since a method's stored result may become closed.

### A default keeps its inferred type

**Designed S130; not in source** (`qa`'s cell RT1, grade B, older than S130;
[S130 evidence delta §13.40](../../tests/plan/s130-evidence-delta.md#1340-a-re-entered-deftrait-may-change-a-defaults-inferred-type-a-matrix-for-re-entry)).
Authority: `spec`'s reading of 2026-12-17. A default's type is inferred from its body in
the context of its parameters (language §7.1.5), result types are interface, and only a
same-interface body may replace a body (REPL §18.6). A refused turn leaves the saved file
unchanged (REPL §15.6).

**Why the comparison misses it.** `same_interface` compares method records. A record's
result comes from what is written. `build_method_type` gives an unannotated default a
fresh variable, because each implementation decides its own result. `7` and `"abc"`
therefore give one record, `(Fn [a] b)`. The comparison also runs in Pass 1, before any
body has a type.

**The rule.** A re-entered `deftrait` is refused when the declarations show that a
default's type changes. The cluster fails, so the trait, its methods and its
implementations stay as they were. No caller or implementation is consulted.

**What is compared.** The two types of
[the one reading](#the-trait-determines-what-a-default-returns). Both are closed, so the
comparison is equality, after the implementing type, the binder and the written variables of
the one are renamed to those of the other, parameter by parameter. Equal means the same result at
**every** implementing type. What a body requires of its anchors is not part of the type;
[§3.10](#310-a-new-default-is-refused-when-a-live-implementation-could-not-inherit-it) asks
the live inheritors.

A new body that is not determined is refused first, by its own rule. The declared body is
determined, or it would not be live.

| Declared | New | Verdict |
|---|---|---|
| `7` | `40`, or `(let [k 1] k)` | accepted |
| `7` | `"abc"` | refused |
| `(let [k 1] self)` | `7`, or `(primitives/add-i64 self 1)` | refused: an override at `Bool` returns a `Bool` |
| `(let [k 1] self)` | `(let [k (primitives/add-i64 self 1)] self)` | accepted: the implementing type in both. A live inheritor is §3.10's |
| `(primitives/add-i64 self 1)` | `7`, or `(primitives/str-len self)` | accepted: `Int` for every type |
| `(Yep self)` | `(Yep 7)` | refused |
| `7` | `(size self)`, `size` declared `Int` | accepted; the new bound is each implementation's |
| `(yy self)`, where `yy` is a default `7` | `7` / `"abc"` | accepted / refused |
| `(pa self)`, the clause chosen by arity, returning `Int` | `7` / `"abc"` | accepted / refused |
| `7` | `(pj self)` | refused, by the rule above |

**One inference, three users.** This comparison, §3.6's and §3.8's. It runs at most once for
a default in a cluster.

**Both types are computed now, neither is stored.** The declared body is in the live trait
record. Both are read against the same definitions, so a helper that changed since the
first declaration counts on both sides and never causes a refusal. An unchanged cached
start compares a body with itself.

**Where it sits.**

- *In* `finalize_check_result_inner`, after `regeneralize_only_polymorphic`. A default may
  use a definition of its own cluster, and that is the first point where every such
  definition has its final scheme. Pass 1 is too early.
- *For* each `deftrait` form whose trait the live table declares. A trait that only the
  staging table declares is a retry or a repeat in one input, and is not compared with
  itself. With no staging table there is nothing to compare.
- *In a fresh `CheckState`* for the module, as `body_order` and the demand replay make
  one, given the cluster's overload families. It is dropped afterwards, so no binding,
  obligation, resolution, warning or callee reaches the cluster. The bodies are respanned
  copies (§4.2). The drain's rounds and discharges run; `close_drain`, `release`, the
  mint and the ambiguity verdicts do not. What still waits is unknown.
- *The comparison* is `check_reentered_defaults` in `traits/default_type.rs`, and uses `registry::Renaming`.
- It runs before §3.6 and §3.5, so a changed default is reported at the trait. A caller
  that no longer fits may be reported first. Every order refuses the whole cluster.

**A default added or removed is refused already,** by `same_interface`, with or without a
written result (observed 2026-12-17). One form is not: a higher-kinded trait re-entered
with a default **panics the turn's compile thread**, "HKT methods are required". The session
survives. A first declaration is refused properly, but the identity comparison runs before
that check and builds the records. *Fix:* `same_interface` compares the
required-or-default classification of every method before it reads the head.

**The message:**

> trait `Z` already defined: its default `zz` has the type `(Fn [a] primitives/Int)`, and
> this one has `(Fn [a] primitives/String)`. Keep that type, use a new trait and method
> name, or edit the trait and its callers in the source file

- Each type is printed by its own `message_types` call. The place is the new default's
  body. The first method in declaration order is reported.
- A change of the written interface keeps its text, "trait Z already defined".

**Public API:** +0. **Cache:** no step: no stored shape changes, and one file's verdict on
its own is unchanged.

**What remains.** A default of the same type can still refuse an implementation that
inherits it: [§3.10](#310-a-new-default-is-refused-when-a-live-implementation-could-not-inherit-it).

**A bare `self` is not a default.** It resolves as a type, so `(zz [self] self)` declares a
required method. The tables write `(let [k 1] self)`.

**Grade.** *A re-entered default keeps its type where the declarations decide it:*
**measured,** by the rows. Falsifier: an accepted re-entry after which a method's use has
another type.

| Row | Observes (`dev`, in `traits/registry/tests.rs`; two clusters **with a staging table**) |
|---|---|
| TD1 | Each row of the verdict table, in both directions where it is refused, with no implementation, with an inheriting one, and with one that overrides. After a refusal the live trait, methods and documentation are the first ones |
| TD2 | An impl-fixed trait: `(el self)`, whose result is the binder, replaced by `7` is refused; replaced by `(let [k 1] (el self))` is accepted |
| TD3 | A default replaced by one that is not determined, `(pk self)`: refused with that rule's text |
| TD4 | Helpers: a helper whose type changed in an earlier turn, then the trait entered again with the same text: accepted. A helper defined in the same cluster, before and after the trait, plain and through an overloaded call: each refused when it changes the result |
| TD5 | An ill-typed new body is refused with its error |
| TD6 | Two changed defaults: the first is named. An unannotated default given a written result, `:Int`, is refused as a change of the written interface, as today |
| TD7 | Classification: a default added and removed, with and without a written result, and added to a higher-kinded trait: refused, no panic |
| TD8 | After an accepted comparison the cluster's result, its warnings, its published callees and its instances equal those of the same cluster as a first declaration |

**Detection proof,** each alone:

| Fault | Fails |
|---|---|
| The comparison removed | TD1, TD2, TD4. Not TD5: step 1's rule refuses its body before the comparison runs |
| A trait method's own default not read | TD1's `(yy self)` to `"abc"`; in §3.6, DF1's `(yy self)` over `"abc"`; in §3.8, BC1's `echo` leg |
| The search of §3.6 not followed through another default | DF5's third sequence |
| The implementing type flexible | TD1's `(let [k 1] self)` to `(primitives/add-i64 self 1)` |
| A default that cannot take one type compared as open | TD1's `(let [k 1] self)` to its narrowing twin, then to `7` |
| Run in Pass 1, or before the re-settlement | TD4's same-cluster legs |
| The declared type taken from the live method of an implementation | TD1 with no implementation |
| Inferred in the cluster's own state | TD8 |
| The classification compared after the head | TD7's higher-kinded leg |

## 3. Trait implementation

Slot 1 of `impl` is a trait reference. It resolves once to a canonical
`FQTraitName` and `TraitDeclInfo`, and every later step consumes that product
(`qualified-trait-impl.md`). No step mints from the written spelling or
re-resolves the bare name.

### Registration pipeline

Registration and body checking are two phases (ACT-0985, spec §5.13.1).
`program/register.rs::register_cluster` is the one cluster driver:

- Steps 1–7 run in Pass 1 for every `impl` form of the cluster, in form order, and stage
  its shell.
- Steps 8–9 run in Pass 2, when the implementation's binding group comes
  ([typecheck §5.4](typecheck.md#54-dependency-order-and-binding-groups-condition-54)):
  after the definitions its bodies use, and before every body that names its trait's
  methods. An implementation body can use any implementation of its cluster. This keeps `typecheck.md` §5.2 invariant 1 for
  implementations; no lookup waits for a later shell.

1. **Resolve the trait** from slot 1 (above). The not-found class (the resolver's
   `*NotFound` variants, whatever entry kind they name) becomes `unknown trait: <as
   written>`, and so, unchanged, does an unloaded qualifier's module (the open item in
   `typecheck.md` §11). An `Ambiguous` result propagates as the resolver's error, which names every
   surviving canonical candidate ([spec 8.6.5](../../spec/08-modules.md#865-use-site-selection-and-ambiguity)), as `PrivateInaccessible` already does
   (ACT-1001 P-3).
2. **Kind check** (`hkt.md` §5.4). Slot 1 must have the declared head's shape; a
   higher-kinded trait's variable may be spelled differently
   ([`hkt.md` §5.4.1](hkt.md#541-the-constructor-variable-may-be-spelled-differently), not in source). For a
   conventional trait over an ADT, the target must be applied to exactly the
   type's declared arity. Under- and over-application each have their own
   diagnostic.
   - **The target head resolves once and is classified by its declaration**
     (S127, T-0985). `checker.rs::resolve_type_head`, qualifier-aware, read at
     the head's own scope (§3.10 of the master) and filtered to type candidates
     (spec §8.6.5 rule 2), yields the head's declaration. An intrinsic type record is "not a type constructor"; a
     defined type compares its declared `type_params` against the
     application. The higher-kinded gate and the conventional arity gate read
     that one result, and `type_head_identity` takes the target's
     `FQTypeName` from it. Preparation carries that identity into method
     checking, and `concrete_type_for_impl_target` reads the declaration at
     the identity, never resolving the spelling again (Principle 24). So
     `(deftype Target A)` beside `(deftype Other Target)` implements for the
     type `Target`, and the constructor `Other.Target` is never a rival. No
     gate matches a spelling: a user type named `Float` is its own type,
     qualified or not (Principle 19).
   - **The built-in `Vec` declares one type parameter** (S127, defect 1104;
     [row VS-1](../arch/interfaces.md#approved-changes-not-yet-in-source-s124)).
     The declared arity is the single fact (Principle 07): the `src/bootstrap.rs`
     seed declares `(Vec a)`, so `(impl Tr (Vec Int) …)` and
     `(impl (Functor f) (Functor Vec) …)` pass the ordinary gates and
     annotations resolve through the ordinary arity check. No gate has a
     `Vec`-specific branch, and the `builtins.rs` test mirror declares the same
     parameter.
3. **Field-accessor overlap.** Spec §7.3.1 permits an impl method whose name
   equals a field accessor of the target type. The method and the accessor stay
   distinct canonical declarations
   ([`fixme-0365-field-accessor-dotted.md`](fixme-0365-field-accessor-dotted.md) §2).
4. **Completeness.** Every method without a default must be provided
   (`check_impl_methods_present`).
5. **Target identity, resolved once.** The effective target resolves to one
   `FQTypeName`, which every impl-method symbol below uses. For a higher-kinded
   impl this is the bare constructor.
6. **Default methods** (§4).
7. **Stage the carriers** (§3.0.1). The shell is what makes the implementation visible
   to every body's dispatch (§7 step 4), so staging it here, before any body, is what
   lets an earlier implementation's body use a later one.
   - **Two forms of one `(trait, type)` in one cluster refuse the cluster**
     (spec §5.4.5, S125-Q2). When a later form's key equals a pending one, step 7
     returns a located error at the later form that names the pair and the earlier
     form's position. Where the two targets' arguments differ, the text is
     [§3.7](#37-one-target-for-a-trait-and-type-constructor-for-now)'s and not this one. Nothing of either form is checked or committed; the Pass-1
     failure path restores every staged shell. The pending set's key is the one
     duplicate test: no second detector exists. Replacement remains a cross-cluster
     operation only (a later turn's re-entry, §5.4.5). This retires the former
     in-cluster supersession, in which the earlier form ran steps 8–9 at the later
     form's position and committed; that commit was the only Pass-1 path that wrote
     past a staged shell.
   - **Coherence across modules is decided in `cranelisp-types`, not here**
     (`spec/07-traits.md` §7.3, "Impl coherence and declaring module", user ruling 3 (b)).
     A later turn may replace an implementation only in the module that declared it,
     and two different implementations of one pair that meet in a program are refused.
     `arch` placed that decision in one crate-private predicate at the pair's shell key,
     inside `SymbolTable::stage_trait_impl_shell` (and `enrol_written_trait_impl`, which
     typecheck does not call): it refuses when the prior shell names a different
     `impl_module`, and its message names the declaring module. Typecheck makes no
     coherence decision (§3.7 only reads the prior target, before staging), compares no
     `impl_module`, and keeps no second detector; the
     cluster-local duplicate test above is a different rule (one cluster, one form per
     pair).
   - **Typecheck adds only the location.** The types refusal carries no location.
     `stage_trait_impl` (`traits/impl_check.rs`) sets the `impl` form's span on a
     refusal from `stage_trait_impl_shell` whose location is unknown, and keeps its
     variant and message, so the binary reports it at the `impl` form, never at
     `0..0`
     (`crates/cranelisp-typecheck/src/traits/impl_check/tests.rs::a_pair_held_by_another_module_is_refused_at_the_impl_form`).
   - **Rollback stays correct.** A refused stage returns no token, so the refused form
     has nothing to roll back; `stage_pending_trait_impl` pushes only on success.
     `register_cluster`'s error exit abandons every implementation already staged in
     the cluster, latest first, through the `ImplShellFrame`, and the frame's `Err`
     exit deposits no token, so the live table is unchanged. This holds only if the
     predicate refuses before `stage_trait_impl_shell` writes or reserves anything at
     the key; that ordering is `cranelisp-types`' obligation, and its falsifier is the
     prior shell, or a reservation, left changed after a refused stage.
8. **Check method bodies.** An implementation's bodies are checked with its binding
   group, before the group's definitions (`typecheck.md` §5.4); its method definitions
   are registered after the last group (`typecheck.md` §5.2 item 2). Each implementation
   starts from the post-Pass-1 constraint snapshot, so one body's instantiation residue
   cannot reach the next (`typecheck.md` §5.2 item 3).
   - The implementation's method entries are retained here, at the start of its own
     step 8, not at step 7. Nothing writes the method entries before their own body
     check.
   - Each trait reference in the target's constraint slot (`(Box :Disp a)`)
     resolves through `resolve_trait_as_written`. An unknown trait is `TraitNotFound`, for
     every impl kind. The resolved bound joins its variable's bounds for each
     body (§3.4).
   - `Self` is seeded to the concrete target and each signature resolves against
     it. Arguments of a polymorphic target bind as variables (§3.2).
   - The body is checked by `check_defn_body_with_types` (`inference.md` §4.3),
     in the implementation-method frame of [§3.3.2](#332-determination-at-the-impl),
     with the cluster's deferring settlement scope, as a Pass-2 body is (S127,
     defect 1074). Its overload and auto-curry work joins the cluster's existing
     finalize drain, after `resolve_multi_sig_overloads` has settled every
     multi-signature family, so a body may call a same-cluster multi-signature
     function in either order. The isolated scope, which drains at once, remains
     only for monomorphisation rechecks; the caller passes the scope.
   - **A method whose body has drain work is settled once, from the drained
     substitution, before monomorphisation** (defect 1074; Principle 26). This
     is one rule for every receiver, result and consumer; it replaces any
     prediction at writeback of whether the drain will decide the type.
     1. **Pending items are closed or open.** A pending overload or auto-curry
        item of the body is *closed* when its types, under the current
        substitution, share no variable with the method's parameter types: the
        cluster's drain decides it. Otherwise it is *open*: it depends on the
        receiver. The open/closed split decides only what writeback withholds;
        the cluster drain (`crates/cranelisp-typecheck/src/program/register/multi_sig.rs::resolve_pending_overloads`)
        still visits every pending item, open ones included. An open item whose
        clause is selectable without the receiver's type, by arity for example,
        is settled there. An open item that needs the receiver's type to choose
        a clause is refused there, at the implementation, as the language
        requires ([spec §7.1.5](../../spec/07-traits.md#715-default-method-implementations)):
        a generic implementation's default is checked once, at its target type,
        and is never deferred to an instance's recheck.
        [§7.0.7](#707-what-the-drain-discharges-and-when-it-mints) removes the
        split: an overloaded call's whole reach is withheld, less the
        rigid variables, because an open item can bind a parameter after its
        scheme is published.
     2. **Writeback withholds what closed items reach.** The free variables of
        the closed items join the cluster's withheld set `W`
        ([inference §3](inference.md#3-generalisation-and-instantiation)), one
        set for definitions and methods. The declared scheme generalises the
        method's type over every free variable not in `fv(apply(subst, W))`, exactly as a variable
        free in the environment is not generalised. A receiver variable stays
        quantified, so same-cluster uses instantiate it freshly; a variable in
        `W` is copied into each use, with an obligation discharged against the
        method's settled type after the drain. Definitions take
        the same rule at their binding group's close
        ([inference §3](inference.md#3-generalisation-and-instantiation)).
     3. **Hold, then settle at one point.** Any method with drain work, open or
        closed, is declared with that scheme and held in
        `CheckState::pending_impl_views`, by mangled name, with its checked body
        and callees; nothing settles it at writeback. So is a method with no
        drain work of its own whose type, under the current substitution,
        reaches a variable of the cluster's withheld set
        ([inference §3](inference.md#3-generalisation-and-instantiation)), as a
        method that calls a definition whose result the drain decides does
        (`impl_check.rs::reaches_drain_withheld`). Its type depends on the drain
        as much as a queued item's would: settled at writeback it would be a
        template whose free variable is neither quantified nor concrete, and its
        instance would be refused as not concrete. Every other method settles
        at writeback, as a concrete view or a template.
     4. **The settlement point** is immediately after the final auto-curry drain
        ([monomorphisation §3.3](monomorphisation.md#33-the-driver-and-its-settlement-windows)
        step 3) and before step 4 and both harvest windows. Each held method's
        scheme becomes `generalize(apply(subst, declared type))`; a concrete
        result builds its strict view and settles concrete, anything still open
        settles as a template. That settled scheme is the one published:
        publication never re-publishes the writeback scheme of a held method.
        This holds only because every use instantiates the declared scheme,
        the selected-implementation refinement included
        ([§7.0.2](#702-every-dispatch-is-refined-where-it-settles)).
        Its callee harvest takes the late resolutions, as the checked bodies'
        does.

     | Receiver | Result | Same-cluster consumer | Later-cluster consumer |
     |---|---|---|---|
     | concrete | independent of drain work | instantiates the declared scheme; concrete view at the settlement point | reads the settled concrete scheme |
     | concrete | decided by a closed item | takes a copy of the `W` variable, bound to `Int` when its obligation is discharged | reads the settled concrete scheme |
     | generic | independent | instantiates the receiver freshly; template settled before window 1, so its demands are minted | reads the settled template |
     | generic | decided by a closed item (`(impl T (Opt a))` inheriting `(value [self] (pick 1))`) | receiver fresh, result copied and bound to `Int` at discharge | reads `∀a. (Fn [(Opt a)] Int)`, so `(value (Some 1))` derives its instance |
     | generic | decided by an open item selectable without the receiver's type (`(h self)`, clauses of different arity) | receiver fresh, result fresh per use | reads the template; the cluster drain chose the clause |
     | generic | decided by an open item that needs the receiver's type (`(match self [None 0 (Some x) (pick x)])`, `pick` over `Int` and `Bool`) | refused at the implementation, by the language ([spec §7.1.5](../../spec/07-traits.md#715-default-method-implementations)): an ambiguous call to `pick`, reported with the implementation and method it occurs in | — |

     No settlement window is added; the held set moves earlier in finalize, not
     later. So `(impl T primitives/Int (defn f [x] (h x)))` beside a later
     multi-signature `h` is accepted in either order.

     **Falsifier.** At the end of finalize, a published implementation method
     whose scheme differs from `generalize(apply(subst, declared type))`: one
     that quantifies a variable the drain bound, or that was settled after
     harvest window 1. Either shows as a later-cluster consumer that cannot
     derive its instance, or a same-cluster consumer with no instance.

     **Module test matrix for `dev`** (`traits/impl_check/tests.rs`, each driven
     through `check_forms`): the first five rows of the table, each with a
     same-cluster consumer and with a later-cluster consumer, ten cells; plus
     an annotated-result control for the generic, closed-item row; plus the
     existing S127 §19.49 (concrete receiver, default calling a family) and
     §19.53 (generic receiver, independent result) cells kept green. The
     generic closed-item row with a later-cluster consumer is the red-first
     cell against the current build.
   - **One predicate answers "already checked".** `program/support.rs::impl_method_checked`
     is true for a mangled implementation method that is pending or settled
     with a body; Pass 2 and the Pass-1 re-registration of generated
     definitions both read it, so neither re-checks a method body.
   - A dispatch in the body to this same implementation, to any member, at another
     instantiation is an ordinary dispatch; the sweep runs no recursion judgment.
     Non-termination is refused when instantiated (spec §3.10, S124-Q7;
     [monomorphisation §3.10.3](monomorphisation.md#3103-recursion-through-dispatch)).
   - The mangled method definition is written back through
     `finalize_impl_method_writeback`, the tail shared by the conventional and
     HKT paths.
   - **Shells are published with the cluster, never committed by typecheck** (S127,
     defect 1073; [row SH-1](../arch/interfaces.md#an-impl-shell-is-published-with-its-cluster-row-sh-1),
     approved). A shell is written in the trait's home table (§1.3), outside staging,
     even for a cluster's own trait. Every shell token staged in step 7 is held by the
     cluster frame until `check_forms` returns, and the frame has two exits:
     - **`Ok`:** each token is deposited, in staging order, in the staging table of the
       module checked (`SymbolTable::hold_staged_impl_shell`). Typecheck commits none.
       The binary takes the tokens where it consumes or drops that table, commits them
       with the cluster's publication and rolls them back on a discard, so a cluster
       that typechecks and then fails at codegen leaves no shell.
     - **`Err`, a gap return included:** the frame rolls back every shell itself,
       latest first, through `SymbolTable::rollback_trait_impl_shell` on the token's
       trait home, and the staging table holds no token. The live table is unchanged,
       as the facade promises.

     Rollback is always that table call. A token dropped without commit or rollback
     only releases its reservation and leaves its shell live, so every path out of the
     frame must reach one of the two exits. The frame is the crate-private
     `traits/impl_check.rs::ImplShellFrame`, closed once on the entry's exit. Every
     rollback is attempted, and the first refusal any cleanup meets is the one
     reported. Without the frame, a later implementation's failure, a Pass-2 or
     finalize error, or a gap retry would leave an earlier shell whose methods were
     discarded with staging, and the next call would be a codegen error naming an
     internal symbol.
9. **Return** the checked explicit and generated definitions to the accumulator, which
   registers them after the last group
   (`typecheck.md` §5.2 item 2; [qualified trait impl §3](qualified-trait-impl.md#3-canonical-identity-consumption)).

The split keeps every identity decision in Pass 1 and adds no lookup: step 8 reads only
what steps 1–7 resolved. `int` discards a failed cluster's staging; the shells are the one
write outside staging, which is why the cluster frame owns their commit.
`register_trait_impl` runs all nine steps for one form; only the per-form `Register`
entry reaches it, and only in-crate tests call that entry for an `impl` (`typecheck.md`
§5.1). Evidence: the committed ACT-0985 cell, and in `traits/impl_check/tests.rs`
`impl_body_dispatches_to_impl_declared_later_in_either_order`,
`impl_body_calls_definition_declared_later_in_either_order` and the control
`impl_body_dispatch_with_no_impl_in_cluster_is_still_refused`.

### 3.0.1 The writer-side record

The cross-crate contract is `design/arch/trait-impl-cache-carrier.md` §§3–4. This
crate decides only where the record is staged: exactly where the shell is.

- **Values.** The record clones the trait, target, writer module and method names
  that the shell is built from. They are resolved once and nothing is re-parsed:
  one derivation feeds two carriers (Principle 24).
- **Authored label.** The record also carries its form's authored label
  (`WrittenTraitImpl::authored_label`, filled by `TraitImpl::authored_label`). It is an
  opaque association key back to that form, never an identity source, and the shell does
  not carry it. The live turn, backing-file rehydration and save must label one
  implementation identically under a renamed import
  ([int §6.13](../int/int.md#613-import-and-export-entries-and-export-mounts-s124)). The
  record survives a cold restart, so rehydration on a cache-restored table reads the
  label without a second resolution ([Principle 24](../arch/principles/24-resolve-once.md)).
  Considered: a per-form pair on `CheckResult`; rejected because rehydration runs where
  no cluster is checked, so it would have no result to read.
  - **The label** is a function of the `impl` form alone: slot 1's trait reference as
    written, `.`, then the effective target's head reference as written. Each reference
    keeps its written spelling and qualifier (`fmt/Show`, `l/Box`, a renamed local `B`).
    The conventional target contributes its head only (`(Box a)` gives `Box`), the grain
    of `trait_impl_key`. A higher-kinded impl contributes its pairing's constructor
    argument (`(Functor lib/Opt)` gives `lib/Opt`); the pairing head is omitted, since
    registration step 2 has already required it to name slot 1's trait. A target with no
    head reference contributes `_`.
  - **Why the qualifier stays.** A label without qualifiers would give
    `(impl Show a/Box …)` and `(impl Show b/Box …)` in one module the same label for two
    records, and the keyed read would be ambiguous. With written qualifiers, two forms of
    one writer share a label only if one spelling resolved to two identities within that
    module, which a fixed file scope cannot produce. Trait and type names, renamed import
    locals included, contain no `.` (spec §5, binder positions), so the joined spelling
    is unambiguous.
  - **The label is opaque.** It is compared for equality and never split, parsed,
    resolved or displayed; display labels come from the record's settled `trait_name`
    and `impl_type`. Module paths may contain `.`.
  - **Uniqueness is not enforced here.** Typecheck does not prevent two of a writer's
    records sharing a label, and the label is not part of a record's key. The consumer
    matches a form only when exactly one record carries its label; none or several is
    no match, never a pick.
  - **Producer.** `prepare_trait_impl` (registration steps 1–6, reached by every `impl`
    path) is the only non-test constructor of `WrittenTraitImpl`. It takes the label
    from the form as received, before step 2's higher-kinded normalisation; the
    normalised form yields the same label, but reading the received form keeps the
    derivation independent of the rewrite. The record reaches the writer's table only
    on success (Transaction, below), so a failed form's label never lands and a same-key
    re-impl replaces the label with its own. Restore enrolment's conflict comparison
    reads the shell, which carries no label.
- **Tables.** The shell lands in the trait's home; the record lands in the
  writer's own table (`state.current_module` at that point).
- **Transaction.** The shell is staged at step 7 and the method entries are retained at
  the start of step 8, each keeping its prior value. The record is upserted only after
  every method body has settled, at the settlement point of held methods, because the
  record carries the settled binding ([§3.3.3](#333-publication-the-impls-binding-row-iv-1-part-4)).
  On a body error the shell and method entries are restored and the
  prior record is untouched. A record without its shell
  breaks the bijection that enrolment hard-errors on (Principle 26).
- **Identity.** A re-impl of the same `(type, trait)` (spec §5.4.5) replaces its
  record and never appends a second one.
- **Funnels.** Staging and restoration use the lifecycle funnel vocabulary
  (`design/arch/symbol-table-lifecycle.md`), never raw table writes.

### 3.1 Mangling — `mangle_trait_method`

```
{TraitName}.{method}${FQTypeName}        e.g. Num.+$primitives/Int, Describe.describe$a/Widget
```

- **Home-qualified type.** The suffix is the home-qualified type head. Two
  same-named types from different modules are distinct (spec §3.8.4), and a bare
  head would collapse them onto one linker symbol (Principle 20).
- **One mint on both sides.** Dispatch (`try_resolve_trait_method`) and every
  definition site (explicit, HKT and default methods) mint through
  `mangle_trait_method` against the same `FQTypeName`. The definition side uses
  the target resolved once at registration. The dispatch side takes the type from
  the resolved argument's own type (`receiver_identity`) and never
  re-resolves a bare head in the caller's module.
- **Grain is the receiver head.** Type arguments are not part of the suffix, which
  matches impl registration's grain. `Vec Int` and `Vec String` share a head.

#### The key names the trait's module

**Built, 2026-12-17; not yet accepted** (cell TK1, grade B, green, older than S130;
[S130 evidence delta §13.73](../../tests/plan/s130-evidence-delta.md)). Approved by `arch`,
2026-12-17: [row TK-1](../arch/interfaces.md#an-implementation-methods-key-names-its-traits-module-row-tk-1).

**The fault.** The key holds the trait's short name alone. `a/Z` and `b/Z`, both implemented
for `Int` in one module, have one key, `Z.zz$primitives/Int`, so the second is refused, in a
file and at the prompt. Language §7.3 permits the pair, and their shells are already apart.
Observed on `before` and `cranelisp-c36`: "illegal callable origin/lifecycle pairing". On
`c36`, at the prompt and with unlike results, it is §3.5's text, which is false: nothing is
replaced.

*In two modules* each pair is accepted, and both answer. But the method is stored as a public
name, so a third module that imports both by wildcard is refused: "`Z.zz$primitives/Int` names
two declarations whose types overlap" (observed on both binaries, 2026-12-17). Importing named
functions is accepted. The repair below ends this too, since the two names then differ.

**The smallest change,** for §3.5 alone: `settled_methods` takes a prior only where its
`CallableOrigin::TraitMethod` names this trait and this type. One condition and one row.
Every case then gets the older text. **The valid program is still refused,** so TK1 stays red.

**The repair.**

```
{TraitName}.{method}${FQTypeName}${trait's module}     e.g. Z.zz$primitives/Int$a
```

- *Why at the end.* Every reader of the text splits at the first `.` or the first `$`, and
  what is before them does not change: `is_trait_impl_mangled_name`, `depth_refusal`, the
  binary's `base_fq` and `is_internal_listing_name`, the backend's `bare_name`. Written in
  front, as `a/Z.zz…`, the module would change what `base_fq` and `depth_refusal` return.
- *Injective, although a module path can hold a `$`.* The entry module is named by its file, and
  that name is not checked: an entry file `a$b.cl` is the module `a$b`, and its stored keys are
  already `Z.zz$a$b/Box` (observed on `cranelisp-c36`, 2026-12-17). The search index names
  modules by their paths in the same way. A directory above the entry file is in no module
  path. The key still reads back in one way for every name the reader accepts. A trait, type or
  method name then holds no `$`, so the first `$` ends the method; no module path holds a `/`, so the next `/` ends the type's module;
  and the next `$` ends the type's name. The rest is the trait's module. The readers above split
  before any module path, so they are unaffected.
- `mangle_trait_method` takes the `FQTraitName` in place of a string, so all eight callers, in
  `dispatch.rs`, `default_type.rs`, `impl_check.rs` (five) and `monomorphise.rs`, and the one in
  `program/dispatch_test_support.rs` must give the identity to compile. Each has it.
  No other code builds the key.
- *With it the smallest change is not needed.* One key then belongs to one trait and one type.

| Reaches | Effect |
|---|---|
| Public API | +0 items. The text of a stored key, and of `ResolvedCall::TraitMethod`'s `mangled_name`, changes. Backend and binary read it as an opaque key but for the splits above |
| Symbols | The linker-visible name of every implementation method and of its instances' template. Both sides of a call come from the one mint |
| Cache | A step. A stored module holds old keys and its object old names. The constant's own text asks for a step when the mint of a name changes. It joins the step of §7.0.8, to 50, only while that step is uncommitted; otherwise it steps again. Evidence starts from no cache |
| Display | `/clif` and the code generation dump name a method by the key. `base_fq` still joins `a/Z.zz` and `b/Z.zz` in one module as one base, so a change of one may check the other's callers again: more work, no wrong verdict (by reading) |
| Existing tests | About a hundred literal keys, most in this crate's module tests, the rest in `src/worker/tests.rs` and two end-to-end files. A mechanical change |
| Documents | `arch`'s keyed-consumer table and register row R4, and language §7.4.2, give the form `Trait.method$Type`. The language's form is [Q-0083](../../sprints/questions/ruled/Q-0083-internal-names-in-the-specification.md), which this does not wait for |

**A macro can define a name that holds a `$`,** which the reader refuses. Then two keys can meet,
before this change and after it. `T$a` and `zz$p` below are made by a macro (observed on
`cranelisp-c36`, 2026-12-17; the third column is by reading):

| Program, all in one module | Today | With this key |
|---|---|---|
| In the entry file `a$b.cl`, with its own types `T` and `T$a` and trait `Z`: `(impl Z T …)` and `(impl b/Z T$a …)` | Two method keys; both answer. **The two record keys meet,** below | One key, `Z.zz$a$b/T$a$b`: the second is refused |
| In `p$user.cl`, one trait `Z` with the methods `zz` and `zz$p`, for its own `T` and for the `T` of module `user` | One key, `Z.zz$p$user/T`: the second is refused, by §3.5's text | As today |

- *No wrong method is ever called.* Two keys that meet differ in trait or type. The lifecycle
  compares both in full (`same_publishable_origin`, `same_redeclarable_origin`) and refuses.
- *So this change does not wait for a closure.* It refuses one more program, of the first row's
  kind, and nothing it accepts is wrong.
- *The record key is worse, and older.* `trait_impl_key` gives both pairs of the first row
  `impl$a$b/T$a$b/Z`. The writer's table finds a record by that text
  (`upsert_written_trait_impl`), so the second replaces the first with no message: the saved file
  lost `(impl Z T …)`, and the next start has no implementation. With `T$c` for `T$a` both are
  kept. *Closure:* compare `impl_type` and `trait_name` there, and not the text. It is in
  `cranelisp-types`, so `arch`'s.
- *The overload key* `k$Int` can meet a function `k$Int` made by a macro. At the prompt each
  answers its own. In one file the module is refused: "checked-body publication target `k$Int`
  already has an owner". No wrong result was found.
- *Closure for all keys:* refuse a name that the reader could not read where a definition's
  head is checked, `reject_qualified_binder_head` in the frontend, which also sees what a macro
  made. It is a language rule, so the user's. Parts that cannot run together would close this key
  alone.

**Size: small in code, wide in expected text.**

**Grade.** *One key, one trait, type and method:* **structural** in the mint, by its
parameters and the two separators, for names the reader accepts. Falsifiers: a trait, type or
method name that may hold `$`, **met through a macro,** above; a module path that may hold `/`.
*Two keys that meet never give a wrong method:* **asserted.** Falsifier: such a pair accepted.

| Row | Observes (`dev`) |
|---|---|
| TM1 | The mint: two traits of one name in two modules, and two types of one name, give four keys. The same with `$` in a module path: the type's module `a$b`, the trait's module `a$b`, and both |
| TM2 | `a/Z` and `b/Z` for `Int` in one cluster and in two, results alike and unlike, written and inherited: each accepted, and a call of each through its own trait names its own method. Inherited: both by default, and one by its default with the other written. The two `impl` forms in two modules, and a third that imports both by wildcard: accepted |
| TM3 | A true re-entry of `a/Z` beside a live `b/Z`: compared with `a/Z`'s method only, by §3.5. The programs are below |
| TM4 | The depth refusal still names the method alone, and the binary's base name of a key is unchanged (`src/`) |
| TM5 | `src/`: a stored table, with its object, that holds an implementation's method under the old key, which the leg requires before it goes on. It is marked **version 49, written as the number** and not computed from `CACHE_SCHEMA_VERSION`; if the key lands after 50 is committed, the number is 50. It is refused as stale, its module is compiled again, and a call of the method from another module answers. *Control:* the same table marked `CACHE_SCHEMA_VERSION` is read, and that call does not answer |

**A true replacement, with every default determined** (TK1's second cell and TM3). §3.5's
comparison is still reached, and no code goes. Two programs, each refused on `cranelisp-c36`
and `cranelisp-src-md1` with "the implementation this one replaces", the first method kept, also
after a restart (observed 2026-12-17):

| Live | Entered again |
|---|---|
| `(deftrait Z (zz [self] primitives/Int))`, `(impl Z (Box a) (defn zz [x] 7))` | `(impl Z (Box :V a) (defn zz [x] 8))`: a bound is added. No default, so no ruling on defaults reaches it |
| `(deftrait Z (zz [self] [1]))`, `(impl Z primitives/Int (defn zz [x] [7 8]))` | `(impl Z primitives/Int (defn zz [x] []))`: more general. Its twin `[9]` is accepted |

For TM3 a second trait `Z`, of another module, is live for the same type.

*Detection proof:* the module left out of the mint fails TM1, TM2 and TM3; written in front, it
fails TM4. The cache step undone fails TM5.

### 3.2 Polymorphic conventional targets

A conventional impl over a polymorphic target such as `(Option a)` or
`(Option :Disp a)` is admissible (spec §7.3.5 Case 1, §7.3.3). It registers one
polymorphic impl, and dispatch on a concrete `(Some 3)` finds it.

- The target's **arguments** resolve through the shared annotation resolver,
  using the same variable map as the method signatures. So a target `a` is a type
  variable that co-refers with a like-named signature variable (spec §3.3.1), and
  a concrete argument resolves as usual.
- The target's **head** keeps `concrete_type_for_impl_target`. That path carries
  the §7.3.5 Case-3 rejections (a primitive as an HKT target, arity mismatch),
  which routing the whole target through the general resolver could loosen.

### 3.3 The impl-fixed binding and bounds with an argument (row IV-1)

Status: **in source (S130).** The ten cells of `tests/s127_impl_fixed.rs` are
the acceptance. Required behaviour: spec §2.4, §7.1, §7.3.6, §7.4.1, §7.8,
§3.3.2, §3.4, §3.5.1, §3.9.2–§3.9.4, and REPL §1.4 and §18.7. The public lines
are [row IV-1 in the public-API record](../arch/interfaces.md#the-impl-fixed-trait-variable-row-iv-1);
this section is how typecheck produces and reads them. Bounds on caller-chosen
method variables (ruling "A" on ACT-0985) use the same bound representation
(§3.3.5). A bare bound on a trait declared with a parameter is refused (§3.3.9).

**The design in brief.** `(deftrait (Lookup [a]) …)` gives each implementing
type one binding for `a`. Three stages each own one form of that fact:

- a **bound** in a scheme carries its binding as a type, `TraitBound.binding`,
  and inference keeps one binding per receiver and trait (§3.3.4);
- an **impl** determines its binding while its bodies are checked, in one
  inference variable that all its methods share (§3.3.2);
- the **settled binding** is published once, on the writer-side record, from
  the settlement point (§3.3.3).

Every reader instantiates the published binding at a receiver; inference
unifies the result and settlement judges it.

#### 3.3.1 Declaration

- **The head is read once.** `TraitHead::Constructor` is higher-kinded and takes
  `register_hkt_trait`; `Plain` and `ImplFixed` are conventional (§2 step 3 and
  [hkt §5.1](hkt.md#51-kind-derivation-at-declaration-consumers-read-the-head)
  read the variant, not a list's emptiness). The never-applied rejection of §2
  step 3 applies to `Constructor` heads only.
- **One trait-wide variable for the binder.** `register_trait_decl` resolves every
  method signature with two shared variables: the implementing type (§2 step 5)
  and the binder. Each method record's scheme gives `self` the bound
  `TraitBound { trait, binding: Some(Var α) }` and quantifies `α`, so
  `contains?` is `∀α σ. {σ: Lookup(α)} => (Fn [α σ] Bool)` and displays as
  `(Fn [a :(user/Lookup a) b] primitives/Bool)` (spec §7.10.2). Every other
  written variable stays fresh per signature (§2, "Signature types").
- **Each method record names its receiver.** `TraitMethodRecord::receiver()`
  reads the variable of the record's scheme that dispatch binds (§7 step 2).
  The field is private and set only through
  `TraitMethodRecord::new(…, receiver)`, which returns `None` unless the scheme
  quantifies the receiver and bounds it by the record's own trait; a restored
  record passes through the same constructor. Its two producers are in
  `traits/registry.rs`, each already holds the variable it passes, and no
  declaration can make either receive `None`:
  - `build_trait_method_entry`, for `Plain` and `ImplFixed` heads, passes the
    implementing-type variable that every method of the trait shares (§2
    step 5). The scheme bounds it by the trait unconditionally, and quantifies
    the free variables of the method's type. That type contains the variable
    because the occurrence rule has already refused every method with no
    `self` occurrence (`register_trait_decl`, before any record is built), and
    resolution substitutes the variable at each occurrence.
  - `register_hkt_trait`, for a `Constructor` head, passes the constructor
    variable, the one entry of its constructor-variable map. The scheme
    quantifies and bounds every constructor variable whether or not it occurs.

  A `None` at either producer is therefore a located internal error at the
  method, not a user refusal: it means the occurrence check and resolution
  disagree about where `self` is. No other site mints a record; the two test
  fixtures that build one by hand (`resolve/tests.rs`, `checker/tests.rs`) pass
  the variable their scheme bounds.
- **The occurrence rule is unchanged.** The binder is not an occurrence of the
  implementing type (spec §7.1.1), so `(deftrait (Missing [a]) (bad [:a x] Bool))`
  is refused for the occurrence reason. Nor is `self` written as a bound's
  argument, as in `:(Lookup self) b`: it types no value, so it cannot identify
  the receiver. `method_mentions_self` reads a bound type variable's subject,
  which is a variable, and not its arguments.
- **Identity.** The same-module redeclaration probe (§2 step 1) compares the
  head's role by its variant, and each method's scheme under one renaming of
  bound variables, bindings included, for all three head kinds
  ([Interface identity](#interface-identity); spec §7.1.6, REPL §18.6). A
  renamed binder is the same interface; a binder moved to another position is
  not.
- **Slot 1 of an `impl`** of a `Plain` or `ImplFixed` trait is the bare trait
  reference (spec §7.3.6). The parser refuses the bracketed slot 1,
  `(impl (Lookup [a]) primitives/Int …)`, before typecheck sees it
  ([frontend trait-impl head parse](../frontend/trait-impl-head-parse.md)). The
  kind check (§3 step 2) refuses any other slot-1 shape that reaches it, such as
  `(impl (Lookup a) primitives/Int …)`.

#### 3.3.2 Determination at the impl

**One binding variable per impl.** Preparation (§3 steps 5–6) mints one fresh
flexible variable `β` for an `ImplFixed` trait. Every signature the impl checks,
its written methods and every inherited default copy, resolves the binder to
`β`.

**The implementation-method frame.** `check_defn_body_with_types` installs a
frame for an implementation body
([inference §4.3](inference.md#43-realisation)):

- *Written variables.* An explicit method's scope is the target's variable map
  (§3.2), so `:t` in `(impl Lookup (Wrap t) (defn contains? [:t needle stack] …))`
  is the target's `t`. An inherited copy's body is written in the trait's scope,
  where `a` is the binder, so its scope maps `a` to `β`. The trait's `a` and an
  impl's `t` are separate binders (spec §7.3.6).
- *The method's written parameter annotations are checked.* Each resolves
  through the one parameter-annotation path
  ([inference §4.6](inference.md#46-a-fn-parameters-annotation)) in the
  writer's scope through that frame, with the checked policy (§3.3.4), and its
  type unifies with the signature's parameter type, the signature as expected
  and the annotation as actual. So `[:primitives/String needle stack]`
  determines `β`, or contradicts it. A bound the annotation writes is judged,
  never added: it holds when its subject is a nominal type that implements the
  trait, or a signature variable that already carries that bound; otherwise the
  method is nonconforming, naming the trait and the parameter (spec §5.4.5;
  defect I1, [S130 evidence delta §3.10](../../tests/plan/s130-evidence-delta.md#310-an-impl-methods-written-parameter-annotation-is-ignored)).
  So `(impl Sizeable Box (defn size [:primitives/String x] 12))` fails to unify
  `Box` with `String` and is refused through `impl_conformance_error`.
- *Rigidity.* Every method-local variable of the signature is rigid, written
  bare or bounded ([inference §4.3](inference.md#43-realisation)), and so is
  every variable of the impl's target, bare or constrained (user ruling
  Q-0059; "Target variables are held abstract", below). `β` is not: the
  impl's bodies determine it (spec §7.3.6).

**One instantiation of the target per impl.** Preparation resolves the
target's arguments once, into one impl variable map, and every method of the
impl is checked against that one target. A map per method would re-create the
target's variables, and the undetermined check below could not name "the
target". It holds for every implementation, not only `ImplFixed` ones.

- *What preparation holds.* §3 steps 5–6 resolve the target arguments through
  the shared annotation resolver (§3.2) into the impl map, and for an
  `ImplFixed` trait mint `β` (`impl_check.rs::ImplTarget`). The pending entry
  (§3.3.3) holds the target arguments, `β` and the target's variables by
  written name, for every impl.
- *A written method.* Its signature resolution starts from a copy of the impl
  map, so a written `:t` is the impl's `t` in every method. Any other variable
  the method writes is fresh to that method and rigid in its body
  ([inference §4.3](inference.md#43-realisation)). The binder is not in a
  written method's scope (spec §7.3.6): `β` enters through the trait method's
  signature, instantiated with the implementing type as the impl's target and
  the binder as `β`.
- *An inherited default copy.* Its scope maps the trait's implementing type
  to the impl's target and the binder to `β`.
- *Rigid in every body, by ruling.* The target's variables are held abstract
  in every method of the impl, so sharing them cannot narrow one method's
  target through another. `β` stays flexible.

Sharing one target changes no accepted program, because a target variable is
held abstract and so never bound (below): the target a settled impl publishes is
the one it was staged under.

**Target variables are held abstract** (spec §7.3.5; user
ruling Q-0059). `(impl Show (Opt a) (defn show [o] (match o [(Som v) v
Non 0])))` claims `Show` for every `(Opt a)` but works only for `(Opt Int)`,
and is refused. The parameter rule of spec §3.3 row 2 is unchanged: a bare
variable written on a `defn` parameter may still be narrowed.

- *What is rigid.* Every variable of the impl map (the target's variables,
  bare or constrained) is rigid in every body the impl checks: its written
  methods and every inherited default copy, from preparation until the impl
  settles. Each body's frame seeds them into its rigid set. They stay rigid
  in every unification the
  cluster makes after a body is checked, not only in the drain and the
  discharge of obligations (inference §3) but also in a candidate trial and
  its replay at settlement (`candidate_selection.rs`), where a contested name
  would otherwise merge two of them. The rigid set
  every unification reads is therefore one source: the current body's frame
  together with every pending impl's target variables, which the pending
  entries name: `checker.rs::Rigidity`, read through `unify_in`. A site that builds
  its own rigid set is the falsifier. A caller never meets
  them: every reader renames the target's variables fresh (§3.3.3).
- *What a body may still do.* Use a target variable abstractly; use a
  constrained one through its bound's interface, as `(show v)` does under
  `(Opt :Show a)`; pass it to a generic function, which binds that function's
  flexible variable to it and leaves it itself. `β` stays flexible.
- *The refusal.* Unifying a target variable with a type, with another target
  variable, or with another body's rigid variable is the rigid-variable
  escape that spec §3.3 MUST (b) names for a parameter. It is reported where
  the unification happens, naming the variable and the type it was forced to,
  and the existing wrappers attribute it to the impl and method
  (`impl_conformance_error` in a body; the drain's attribution of a refusal in
  an impl body). A pin through the drain is located at the queued call, such
  as `(mk 1)`; a pin through a discharged obligation at the use, such as
  `(r)`.
- *Consequence.* A bound on a target variable is never judged at the impl
  (§3.4).

Rows, in `traits/impl_check/held_target_tests.rs` unless named, each driven through
`check_forms`:

| Row | Program | Observes |
|---|---|---|
| H1 | `(impl Show (Opt a) (defn show [o] (match o [(Som v) v Non 0])))` | refused at `v` in the arm, naming `a` and `primitives/Int`, attributed to `Show` for `Opt` and method `show`; the same with `(Opt :Show a)` |
| H2 | a trait default `(dflt [o] (match o [(Som v) (primitives/add-i64 v 1) Non 0]))` inherited by `(impl T (Opt a))` | refused at the default copy's `add-i64` call, attributed to the impl and `dflt` |
| H3 | `applicability_tests.rs::a_target_variable_the_drain_pins_is_refused_at_the_call`, both legs | refused at `(mk 1)` as an escape, not as a missing `Show` |
| H4 | `(defn r [] (pick 1))` and `(impl Show (Opt a) (defn show [o] (match o [(Som v) (same v (r)) Non 0])))` | refused at `(r)` when its obligation is discharged |
| H5 | `(impl Eq2 (Pair a b) (defn eq2 [p] (match p [(P x y) (same x y)])))` | refused: `a` and `b` are not merged; the same when `same` is a contested name, so the merge would come from a candidate trial or its replay |
| H6 | controls: `(defn show [o] 7)`, `(match o [(Som v) (show v) Non 0])` under `(Opt :Show a)`, and a body that passes `v` to `(defn id [x] x)` | accepted |
| H7 | an impl-fixed binding determined by a body, as in §3.3.7 | accepted: `β` stays flexible |

Detection proof: with the target's variables removed from the rigid set, H1 to
H5 are accepted and H6 and H7 stay green.

**Conflict.** `β` is shared, so a second method that determines it differently
fails unification inside its own body, and is reported as that method's
nonconformance by the existing wrapper (`impl_conformance_error`).

**Undetermined, at the impl.** When step 8 has checked the impl's bodies, the
impl's binding must satisfy
`fv(apply(subst, β)) ⊆ fv(apply(subst, target arguments)) ∪ fv(apply(subst, W))`,
where `W` is the cluster's withheld set
([inference §3](inference.md#3-generalisation-and-instantiation)), not only the
variables this impl's own methods withhold. A binding that the drain will
decide through a definition the method calls, as in
`(impl Pk IntBox (defn val [s] (r)))` with `(defn r [] (pick 1))`, is therefore
not refused here. The variables it excuses are decided
at the settlement point, where `ImplBinding::new` is the final judge (below).
The impl's own uses at its own target, and the definitions of its group, can fix `β`
too ([§7.0.11](#7011-what-a-binding-group-shares-stays-undecided-while-it-is-open)).
Otherwise the impl is refused at its form, naming the trait, the target and the
binder. The check precedes every body that names the trait's methods
(dependency order,
[typecheck §5.4](typecheck.md#54-dependency-order-and-binding-groups-condition-54)),
so no caller has been checked yet.

*A binding only a caller would determine is refused, in every mode.* A caller
of the impl's methods, or of a
definition the impl calls, never shares a withheld variable: it takes a copy
with an obligation, discharged after the drain
([inference §3](inference.md#3-generalisation-and-instantiation), "Uses copy a
withheld variable"). The impl's own use of such a definition is a use like any
other, so `β` is bound at discharge to a fresh instantiation of the
definition's settled type, and nothing but the impl's bodies and the drain
reaches it. The settlement check below then judges the binding the impl and
the drain determined.

Rows, in `traits/impl_check/binding_tests.rs`, on one program: `pick2`
(both clauses return `(fn [y] y)`), `(defn r2 [] (pick2 1))`,
`(deftrait (Pk [a]) (val [s] a))`, `(impl Pk IntBox (defn val [s] (r2)))`:

- with the caller `(defn c [] ((val (IB 0)) 5))`, refused at settlement,
  "does not determine the trait's variable `a`", located at the impl;
- without the caller, the same refusal;
- with `(defn z [] ((r2) 5))` placed before the impl and no caller of `val`,
  the same refusal;
- the control, `pick` over `Int` in place of `pick2`, with the caller
  `(defn c [] (primitives/add-i64 (val (IB 0)) 1))`, accepted with the binding
  `primitives/Int`.

Detection proof: with uses sharing the withheld variable, the
first and third rows are accepted.

**Settlement.** At the settlement point of held implementation methods
([monomorphisation §3.3](monomorphisation.md#33-the-driver-and-its-settlement-windows)
step 3), the binding is built from `apply(subst, target arguments)` and
`apply(subst, β)` through `ImplBinding::new` (§3.3.3). It returns `None` for a
variable outside the target arguments, which can arise only when the drain
leaves a withheld variable free. Typecheck reports `None` as the same located
refusal, naming the trait, the target and the binder: facts the constructor does
not hold, which is why it has no error type.

**Agreement with the committed implementation of the pair.** Spec §7.3.6 requires
overlapping targets to agree, and REPL §18.7 requires a re-`impl` to keep the
binding. Shells key on the target's head (§1.3), so both cases are a replacement of
one pair. Coherence guarantees the replacement's writer module is the same one
(§3 step 7).

- *What is compared.* The prior record of the pair, read from that module's
  live table before this cluster's record replaces it.
- *The rule.* Rename the two target-argument lists apart and take their most
  general unifier on a scratch substitution. The bindings agree if and only if
  that unifier makes them identical; no further binding is allowed.
  `(Wrap t) ↦ t` agrees with `(Wrap primitives/Int) ↦ primitives/Int` and not with
  `(Wrap primitives/Int) ↦ primitives/String`, and `(Wrap t) ↦ t` does not agree
  with `(Wrap u) ↦ primitives/Int`. Targets that do not unify share no type, and
  impose nothing.
- *Where it runs.* At the settlement point, before the upsert. The comparison
  belongs with the scheme comparison in `overlap.rs`, which already unifies on a
  scratch substitution with no side effect
  ([typecheck §5.3](typecheck.md#53-overlap-at-registration-row-ov-1)).
- *The refusal.* It is located at the `impl` form and names both bindings. The
  cluster fails, so the prior implementation keeps dispatching.
- *Agreement is not enough.* A replacement whose binding agrees must also keep each
  method's type ([§3.5](#35-a-re-impl-keeps-every-methods-type)).
- *Only one target reaches it today.* Another target on the constructor is refused at
  step 7 (§3.7), so the two targets compared here are equal. The rule for overlapping
  targets stays stated and unit-tested for the capability §3.7 sizes.

The candidate determines its own binding first, exactly as a first impl does,
since first impl and re-impl share one conformance path
([s116](s116-method-signature-resolution.md)). Considered: seeding `β` with the
prior binding. Rejected, because it would accept a re-impl that determines
nothing and would add a redefinition-only path.

#### 3.3.3 Publication: the impl's binding (row IV-1 part 4)

**The binding is published on `WrittenTraitImpl`, the writer-side record, and
only there, never on `ImplShell`.** The lines are `arch`'s
([row IV-1](../arch/interfaces.md#the-impl-fixed-trait-variable-row-iv-1)):

- `WrittenTraitImpl::binding: Option<ImplBinding>`, present exactly when the
  trait's head is `ImplFixed`;
- `ImplBinding::new(target_args: Vec<Type>, binding: Type) -> Option<Self>`,
  with `target_args()` and `binding()`. It refuses a variable of the binding
  that no target argument holds, and numbers the variables in order of first
  occurrence in the target arguments, so equal bindings compare equal and
  persist independently of the session;
- `SymbolTable::written_trait_impl(&FQTypeName, &FQTraitName)`, the keyed read
  of a writer's record by the key `trait_impl_key` mints.

`WrittenTraitImpl::new` keeps its six parameters and leaves `binding` as
`None`. The target's head is not repeated in `ImplBinding`: `impl_type` already
holds it (Principle 07). Deserialisation goes through `new`, so a restored record
cannot hold an undetermined binding (Principle 20).

**How typecheck builds the record.** Preparation (§3 steps 1–6) builds the record
with `new` and stages the shell from it at step 7; staging reads only
the shell's four fields. The record is not upserted at the end of step 8. It
moves into the cluster's pending entry for the impl (below), and at the
settlement point typecheck sets `binding` on that record, from
`ImplBinding::new` for an `ImplFixed` trait, runs the agreement check
(§3.3.2), and upserts it once. A `None` from `ImplBinding::new` is the located
refusal of §3.3.2. No published record is ever written before its binding
settles, and none is repaired after
([Principle 26](../arch/principles/26-record-from-settled-state.md)).

**Why stored, not derived from the published method schemes.** A derivation is
total only if every impl-fixed trait names its binder in some method signature.
The spec does not require that: the binder is in scope in default templates
(spec §7.1), so a binding can be determined by a default body alone and appear in
no published scheme. Making derivation total would need a new declaration rule,
which is `spec`'s. A derivation would also redo a unification at every read, where
[Principle 24](../arch/principles/24-resolve-once.md) wants a resolution product to
travel as its value.

**Why the record, not the shell.** The shell is staged at §3 step 7, before any
body is checked, and the binding settles at the settlement point. Storing it on the
shell needs either a rewrite of the staged shell after settlement, which is a new
public mutation path, or a provisional value repaired later, which
[Principle 26](../arch/principles/26-record-from-settled-state.md) rules
inadmissible. The record is the persisted carrier that restore reads, and it is
written once per implementation. The shell is derived from it at restore and needs
no binding for discovery, so enrolment does not change. One carrier is Principle 07.
The cost is a second keyed read for a reader that needs the binding: the shell
probe gives `impl_module`, and `written_trait_impl(impl_type, trait)` on that
module's table gives the record. Only impl-fixed traits pay it. Considered: a find
over the public `written_trait_impls` list. Rejected, because each reader would
repeat the key comparison that `trait_impl_key` owns
([Principle 02](../arch/principles/02-narrow-interfaces.md)).

**The upsert is at the settlement point.** Every implementation's record is
upserted there (`publish_pending_impls`), after its held methods settle and
after the agreement check, from settled state. That is one site for every
implementation, and the last fallible act before the cluster's tokens commit
(§3.0.1).

**The four readers**, each through one keyed read:

| Reader | Reads |
|---|---|
| Overlap agreement and re-`impl` preservation (§3.3.2) | `written_trait_impl` for the pair on the writer's live table, before this cluster's upsert |
| A call's satisfaction check (§3.3.4) | the shell at the receiver's key, then `written_trait_impl` on its writer's table |
| Restore from the cache | the record, restored as written; the shell is enrolled from it, with no re-derivation |
| A reader inside the cluster | the pending entry, below |

**Inside the cluster: the pending entry.** A caller in the implementation's own
cluster runs before the record is upserted. `CheckState` keeps one pending entry
per impl whose bodies have checked: the record built at preparation, its target
arguments and variables and, for an `ImplFixed` trait, `β`. It is the one
carrier of the
impl between staging and the upsert, so the record the settlement point
publishes is the one preparation built. The binding reader consults the pending
entry before the published record. One instantiation rule serves both sources:
every variable of the binding is renamed fresh, the target arguments' and every
other, so a reader shares nothing with the impl. For a pending binding, a
renamed variable that is in the cluster's withheld set `W` also records an
obligation, discharged after the drain through the one instantiation step
([inference §3](inference.md#3-generalisation-and-instantiation)), as a use of
a held method's result does (§3 step 8 item 2). A variable of a pending binding
that is neither a target variable nor withheld is one no body has determined:
a reader that shared it could fix it, and settlement refuses it anyway. The
entry
lives as long as its `CheckState`; a failed cluster discards it with its staging,
so no record of a failed impl is published (§3.0.1, "Transaction").

#### 3.3.4 Bounds with a binding: inference and settlement

**Representation inside the crate.** `ActiveConstraints` maps a variable to its
`TraitBound`s, each with the span of the site that introduced it, so a binding
failure is located there (§1.5).

**One bound resolver.** Every written bound reaches typecheck as a `BoundRef`
(the trait reference and its arguments as written) and is resolved by one
function, in the written-variable scope of the site, to a `TraitBound`:

1. the trait reference resolves through the one trait resolver, honouring
   qualification;
2. the trait's head decides what may be written. A `Plain` head takes no
   argument. An `ImplFixed` head takes exactly one, which resolves as an
   annotation in the same scope, so `a` in `:(Lookup a)` co-refers with a written
   `a` beside it. A `Constructor` head has no written bound (§3.3.9);
3. anything else is a located refusal at the bound's site that names the trait
   and what its head admits.

The frontend keeps what was written and judges no count, so this is the one
judge ([row IV-1, `BoundRef`](../arch/interfaces.md#the-impl-fixed-trait-variable-row-iv-1)).

**Sources of a bound.**

- *Instantiation* of a scheme copies its bounds onto the fresh variables,
  bindings freshened with the type (spec §3.5.1).
- *A written parameter bound.* `checker.rs::resolve_param_annotation` takes the
  signature's written-variable scope and resolves each `BoundRef` of a
  parameter's run onto the parameter's fresh variable, through
  `resolve_bound`:
  - `:(Lookup a) s`, with no other `a` written, gives `Lookup(a)` with `a`
    flexible, so uses determine the binding (spec §7.8);
  - `:(Lookup primitives/Int) s` gives `Lookup(Int)`;
  - in `[:a needle :(Lookup a) stack]`, `Lookup(a)` co-refers with the
    needle's `a`;
  - a stacked run is a `Bounds` of `BoundRef`s.

  A run of one is not a `Bounds`: it arrives as the type expression written.
  The type-then-trait order of spec §3.9.3 is unchanged, so `:(Lookup Int)`, an
  `Applied`, tries a type first. When no type exists and the head resolves as a
  trait, the trait reading builds the `BoundRef` from the same head and
  arguments and goes through the one resolver, so the single annotation and the
  run are judged alike.
- *A bound type variable* inside a type, `TypeExpr::BoundedVar` (below).
- *An impl target's bound.* `TraitImpl::type_constraints` holds a `BoundRef`
  for each bound variable of the target, `(Box :(Lookup Int) t)` included. It
  goes through the one resolver in the target's variable map (§3 step 8), so
  the arguments are resolved and judged as a parameter's are. The
  resolved bound then joins the target variable's bounds (§3.4). An applied
  bound is allowed there (user ruling Q-0014 A).
- *Dispatch* adds nothing new: the call's instantiated method scheme already
  carries `self`'s bound.

**A bound inside a type (`TypeExpr::BoundedVar`).** Required behaviour: spec
[§2.4](../../spec/02-grammar.md#24-type-expressions),
[§3.9.4](../../spec/03-types.md#394-bounds-inside-type-expressions) and
[REPL §1.4](../../repl/spec/01-display-format.md#14-type-display), from the
user's ruling of alternative A
([Appendix D S130-Q9](../../spec/appendix-d-open-questions.md#s130-q9-a-bound-type-variable-inside-a-type-expression)).
A bound is admitted wherever a type is written, with the bound rules of the
surrounding position; its subject is a type variable other than `self`, and
nesting it inside a function type adds no quantification boundary (spec §3.10).
The frontend builds a `BoundedVar` wherever a type is written, from
an annotated form whose innermost subject is a bare type variable, a run of one
included: `:(Fn [:user/Disp a] primitives/Int) f`, or
`(Fn [a :(user/Lookup a) b] primitives/Bool)`. Its subject is a variable by
construction. A bound attaches to a variable, not to a place in the type (spec
§3.4), so typecheck resolves the subject as that variable in the site's
written-variable scope and hands each `BoundRef` to the site's *bound policy*.
The policy is a required part of the resolver's context, as the free-variable
mint and the self type already are
([resolver convergence](type-expr-resolver-convergence.md)); every resolver
entry states it, and the bound means at each site what a written `:C v` means
there:

| Site | Policy | What the bound does |
|---|---|---|
| A `defn` parameter annotation, in each signature of a multi-signature definition | declared | Joins the subject variable's bounds in `ActiveConstraints` with its span, as a bound on a parameter's own variable does. It is a declared bound for settlement's declared-bound check, and it is held rigid in the body ([inference §4.2](inference.md#42-a-constraint-at-a-parameter-position-is-rigid)) |
| A trait method signature, parameters and required result alike | declared | Joins the method record's scheme on the subject variable (§3.3.5). The method's scheme quantifies every variable of the signature, so the result tail is a quantified position too |
| An implementation method's parameter annotation | checked | It conforms to the signature (§3.3.2). A bound on a type that has it for some instances only is refused too ([§3.11](#a-written-parameters-bound-that-the-signature-does-not-guarantee)). A bound on a signature variable adds nothing: the frame already holds that variable to the signature's own bounds, so a bound the signature lacks is refused as nonconformance, and one it has is accepted |
| A value-position annotation (`infer_annotate`), including a REPL annotation of a name | checked | The annotation's type unifies with the expression's, each bound type variable standing as its bare variable. Then each bound is a satisfaction check on its subject's resolved type, by the three cases of a value-position constraint ([inference §4.5](inference.md#45-value-position-annotations)), and for an impl-fixed bound the binding is judged as in normalisation step 2. Nothing joins `ActiveConstraints`, so the annotation changes no type (spec §3.3.3 MUST (c)) |
| A `deftype` field | refused | A type definition declares no constraint. The frontend builds the `BoundedVar` and leaves this refusal to typecheck ([ast builder §4](../frontend/ast-builder.md)); the field's variable still counts as an occurrence for the declared-parameter check |
| `check_type_expr` | refused | It returns a `Type`, which holds no bound, so a platform signature or a REPL search pattern carries none |
| An impl target's argument | refused | The frontend never builds one there: a target argument is a symbol or one annotated variable, whose bound goes to `type_constraints` |
| A `fn` parameter annotation | declared, for the lambda's body | As for a `defn` parameter, except that it is held rigid only while the lambda's body is inferred, and the declared-bound check reads it from the cluster's lambda-bound list ([inference §4.6](inference.md#46-a-fn-parameters-annotation)) |

A refusal is located at the site's span and names the bound's trait, its
subject and the kind of position. A resolver entry that names no admitting
policy refuses, so a new caller cannot silently drop a bound: dropping one
would need a policy written to do it.

- *Rigidity of a declared bound type variable.* Body entry seeds the rigid set
  from every variable of the signature's written scope that carries a declared
  bound, not only from a parameter's own variable
  ([inference §4.3](inference.md#43-realisation)), so `a` in
  `(defn f [:(Fn [:Disp a] primitives/Int) g :a x] (g x))` is held abstract
  over `Disp` as `:Disp x` would be.
- *A declared bound names its subject.* For `:C x` the subject is the
  parameter's variable; for a bound type variable it is the written variable.
  The declared-bound check reads the subject's settled type either way, and its
  diagnostic names the parameter or the written variable accordingly.

**Normalisation, one function.** For each bound variable, resolved through the
substitution:

1. *One binding per receiver and trait* (spec §3.4). All bounds of one trait on
   one receiver have their bindings unified. `contradictory?`'s
   `Lookup(Int)` and `Lookup(String)` on `s` fail here, located at the span of
   the bound unified second, which is the second call (spec §7.8; §1.5 for
   the spans).
2. *A nominal receiver meets its impl.* Each impl-fixed bound on a receiver that
   has resolved to a nominal type has its binding unified with the impl's binding
   instantiated at that receiver (§3.3.3). A mismatch is the located error at the
   bound's introduction span (§1.5), naming the trait, the receiver and both bindings: `(has-zero? (SB "x"))`
   names `String` and `Int`, with no codegen involvement. A receiver with no impl
   is left to the existing no-impl routes (§7 step 4, the mint), so no second
   no-impl detector exists.

It runs at three points:

- at each binding group's generalisation, before quantifying, which is the
  definition-time refusal of spec §7.8;
- in dispatch, when the receiver becomes nominal (§7 step 4), so the receiver
  determines the needle: `(contains? n (SB "x"))` types `n` as `String`;
- once after finalize's top-level drain, before the post-drain
  regeneralisation (`regeneralize_only_polymorphic`) and before any instance
  is minted. A receiver that only the drain makes nominal, such as one an
  overloaded call decides at the end of the cluster, meets its impl here: its
  binding is unified into the substitution, so the regeneralised scheme
  carries it, and a mismatch is normalisation's refusal naming both bindings.
  Like every normalisation refusal, it is located at the bound's introduction
  span (§1.5): for a bound a reference introduced, that reference.

**Why after the drain, not before.** Before the drain the point could not fire
on its own: every receiver nominal by then was already nominal at its group's
generalisation. A receiver the drain decides would instead reach the mint, where
the satisfaction step's message names only the bound's binding and the scheme
keeps a free binding variable. The mint's `BindingDiffers` arm is the settlement
judge's backstop (§9.2.1 judges every bound), which no cell is expected to
reach; its unit cell `the_satisfaction_step_judges_an_impl_fixed_binding` calls
the step directly.

**Generalisation and instantiation.** Generalisation quantifies a binding's
variables with the type's, excluding those free in the environment, so the
equations between a receiver's binding and the other types survive (spec §3.5.1).
A binding variable that occurs nowhere else is quantified like any other, and
the REPL prints it, `:(user/Lookup a) b` (user ruling Q-0005 A), so a displayed
impl-fixed bound is always one a user may write.

**Settlement judges; it does not infer.** The shared satisfaction step
([typecheck §9.2.1](typecheck.md#921-declared-bounds-are-discharged-at-settlement))
takes the bound, not the trait name. For an impl-fixed bound, a nominal head
satisfies it when the shell exists and the impl's binding at that receiver equals
the bound's binding. Its callers stay the declared-bound check and
`verify_constraints`, so the mint and a recursive-group pin judge bindings too.

**Instance identity is unchanged.** A binding is a function of its receiver,
because one implementing type has one binding. So two demands with one settled
signature cannot need different bindings, and the instance key
([monomorphisation §3.5](monomorphisation.md#35-instance-identity--complete-generic-substitution))
needs no binding component. A constraint-only binding variable is concrete
whenever its receiver is, so demand admission is unaffected. The backend reads no
bound.

**The template marker carries no copy of the bounds.** `TemplateKind::Constrained`
is a unit variant. A reader that needs the bounds reads the scheme (Principle
07); the variant says that the scheme has them (§6, "Detection").

#### 3.3.5 Bounds on caller-chosen method variables (ACT-0985, ruling "A")

- **One parameter-annotation path.** A trait method's parameters resolve through
  the path a `defn` parameter takes (`resolve_param_annotation`): type-then-trait,
  stacked runs, and applied bounds. A spelling is legal on a trait method
  parameter exactly when it
  is legal on a `defn` parameter, and means the same thing. `:Disp y` and
  `:main/Disp y` are accepted. `:(Disp a) y` on a plain `Disp` is refused like
  any argument on a non-impl-fixed trait. `:Disp :a y` is whatever it is on a
  `defn`.
- **The bound is part of the method's contract.** It joins the method record's
  scheme on that variable. Callers instantiate it like any constrained scheme,
  and a call at a type without the bound's impl is refused at the call by the
  existing routes.
- **Rigidity in implementation and default bodies** is
  [inference §4.3](inference.md#43-realisation): the variable is held abstract and
  usable only through its bound's interface.
- **The receiver is read, not derived from the bounds.** A method may bound two
  variables by its own trait: `(deftrait Eq2 (eq-with [:Eq2 y x] Bool))`
  constrains `y` by `Eq2` as well as `x`. `self_binding` (§7 step 2) therefore
  reads `TraitMethodRecord::receiver()`, set once through the checked
  constructor (§3.3.1), and matches that variable against the call. A
  higher-kinded method selects its argument by `hkt_param_index`.

#### 3.3.6 Grades and residuals

- *One binding per receiver and trait in an inferred scheme:* **measured** by the
  normalisation, through the ten cells and the module cells of §3.3.7.
- *A published binding has no variable outside its target:* **structural**,
  through `ImplBinding::new` and deserialisation through it.
- *A binding is present exactly for an `ImplFixed` trait* (on `TraitBound` and on
  the record): **asserted**, with this falsifier: a bound or record whose
  presence differs from its trait's head. Typecheck constructs both from the head
  read once (§3.3.1).
- *A method record's receiver is a variable its scheme quantifies and bounds by
  the record's own trait:* **structural** at construction and restoration,
  through `TraitMethodRecord::new`
  ([arch's grade](../arch/interfaces.md#the-receiver-is-recorded-not-derived-at-each-call)).
  The residual is a holder of an owned record assigning its public `scheme` or
  `trait_name` afterwards; typecheck assigns neither after construction.
- *The receiver is the variable the declaration's `self` occurrences resolve
  to*, and not another variable bounded by the same trait under ruling "A":
  **measured** by the dispatch cells of each head kind and cell 3 of ruling "A"
  (§3.3.7). The constructor cannot tell the two apart; a wrong choice is a call
  that dispatches on another argument. Each producer passes the variable it
  substituted for `self` (§3.3.1).
- *No site drops a bound type variable:* **structural** for the resolver's
  entries, since each names a policy and the default refuses (§3.3.4). The
  residual is a policy written to admit a bound where the site's meaning is
  wrong; the position cells of §3.3.7 observe each site.
- *Caller-chosen variables are rigid in implementation bodies, written bare or
  bounded* (spec §7.3.6): **measured** by the `binding_tests.rs` cells that
  narrow a bounded, a bare and an inherited method variable, and by `qa`'s A4,
  A5 and A8 (§3.3.7).

#### 3.3.7 Evidence

- **Acceptance:** the ten cells of `tests/s127_impl_fixed.rs`.
- **Module cells**, each driven through `check_forms`:

  | Home | Observes |
  |---|---|
  | `traits/registry/tests.rs` | The binder shared across method records; each head kind's recorded receiver; `:(Lookup self) b` is no occurrence; a bound in a result tail joins the record's scheme; a method variable's bound is part of the contract; dispatch on the receiver of a method bounded by its own trait; interface identity, with R7's moved receiver |
  | `traits/impl_check/binding_tests.rs` | One target per impl; the binding determined by a body, an annotation, an inherited default or the drain; conflict, undetermined and caller-only bindings refused; re-impl agreement; the canonical record; written parameter annotations and bounds judged; method variables held abstract |
  | `traits/impl_check/held_target_tests.rs` | H1, H2 and H4–H7 (§3.3.2); H3 is in `applicability_tests.rs` |
  | `traits/impl_check/applicability_tests.rs` | §3.4 |
  | `traits/dispatch/normalise_tests.rs` | Merged and contradicted bindings, each at its introduction site; a nominal receiver meeting a published and a pending impl; co-reference of `:(Lookup a)`; the post-drain point; the satisfaction step; a bound type variable declared and rigid in a `defn`; the declared-bound check naming a written variable |
  | `infer/tests.rs`, `form/tests.rs` | A bound in a value annotation; `check_type_expr` refusing a bound |

  `TraitMethodRecord::new`'s cells R1 to R6 are the types crate's
  ([S130 evidence delta §7.1](../../tests/plan/s130-evidence-delta.md#71-the-method-records-receiver-row-iv-1)),
  as are `ImplBinding::new`'s and `written_trait_impl`'s.
- **E2e cells** are `qa`'s: A1–A8 for ruling "A"
  ([condition 79](../../tests/plan/s130-evidence-delta.md#67-condition-79-c-method-variable-bound-ruling-1-act-0985)),
  the bound type variable
  ([condition 84](../../tests/plan/s130-evidence-delta.md#68-condition-84-c-bound-type-variable-and-condition-55-re-pointed)),
  and I1
  ([§6.14](../../tests/plan/s130-evidence-delta.md#614-conditions-86-to-92-and-94-the-second-intakes-cells)).

#### 3.3.8 Open questions and alternatives

None is open. The two questions this section carried are ruled as the compiler
behaves: an applied bound is allowed on an impl's target (Q-0014 A), and the
display names a binding variable that occurs nowhere else (Q-0005 A).

#### 3.3.9 A bare bound on a trait declared with a parameter is refused

**Built, not yet accepted (2026-12-17),** in `checker.rs::resolve_bound`. User ruling, 2026-12-16: a trait whose head declares a parameter cannot be used
bare as a bound.

| Written bound | Head | Outcome |
|---|---|---|
| `:Display x` | `Plain` | Accepted, unchanged |
| `:(Display a) x` | `Plain` | Refused, unchanged |
| `:(Lookup a) s`, `:(Lookup primitives/Int) s` | `(Lookup [a])` | Accepted, unchanged |
| `:Lookup s` | `(Lookup [a])` | **Refused.** Accepted before, with a fresh binding |
| `:Functor x` | `(Functor f)` | **Refused.** Accepted before |
| `:(Functor f) x` | `(Functor f)` | Refused, unchanged; its message changes |

**One judge.** The refusal is in `checker.rs::resolve_bound`, the one bound
resolver (§3.3.4), as the head's verdict on the arguments written. Every
position that admits a bound reaches a `TraitBound` only through it:

| Position | Reaches the resolver through | Located at |
|---|---|---|
| A `defn` parameter, each clause of a family, alone or in a stacked run | `resolve_param_annotation` | the definition or clause |
| A `fn` parameter | `resolve_param_annotation` | the lambda |
| A trait method's parameter | `resolve_param_annotation` | the trait declaration |
| A trait method's result | `build_method_type`, from the tail's bounds | the trait declaration |
| An implementation method's parameter | `check_impl_param_annotations` | the method |
| A value annotation, `:Lookup e` | `infer_annotate` | the annotation node |
| An impl target's variable, `(Box :Lookup t)` | `resolve_target_bounds`, for a conventional and a higher-kinded impl | the `impl` form |
| A bound type variable inside a type, `(Fn [:Lookup a] …)` | the site's admitted bounds, in each row above that writes a type | as that row |

The location is the one each site passes today (§1.5). No position gains a check
of its own, and no caller can accept a bare bound by omission.

- **Positions that admit no bound keep their own refusal:** a `deftype` field,
  `check_type_expr`, and a higher-kinded trait method's signature (§3.3.4).
- **The type reading still comes first** (spec §3.9.3). Where a type `Lookup` is
  in scope, `:Lookup s` is that type and no bound is written.
- **A trait reference that is not a bound is untouched:** an `impl` head or its
  pairing, an import, a lookup at the prompt. None of them builds a `BoundRef`.
- **Order.** The trait reference resolves first, so an unknown or private trait
  keeps its own error. A stacked run reports its first failing bound in written
  order. A signature's bare bound is refused in Pass 1, before any body is
  checked; an impl target's, an implementation parameter's, a `fn` parameter's
  and a value annotation's where its body is checked.

**The head comes with the resolution.** `resolve_trait_as_written` returns the
head with the identity. A second lookup that took a miss for `Plain` would accept
a bare bound silently, so there is none (Principle 24).

**Message.** A located `TypeError`, naming the canonical trait and its head as
declared, and stating the remedy with the trait's written spelling:

- `ImplFixed`: the bound must name the parameter. It shows `:(Lookup a)` and says
  that a type may stand in its place. One text serves zero arguments and more
  than one.
- `Constructor`: the trait has no written bound, and its requirement is inferred
  from use, so the annotation is to be removed. One text serves `:Functor x` and
  `:(Functor f) x`; "takes no argument" would point the second at the refused
  first.

The wording is `dev`'s.

**Inferred constraints never need the bare form.** An inferred bound is copied
from a scheme by instantiation and holds its binding as a type; it never passes
through a `BoundRef` or this judge. So `(defn f [n s] (contains? n s))` and a
wrapper of `fmap` infer their requirements as before, schemes are unchanged, and
so are normalisation, generalisation and settlement.

**Display.** An impl-fixed bound always prints its binding, so it pastes back
under this rule. A requirement on a constructor variable is not printed today;
whether and how to print it is `spec`'s open Q-0016, and either answer is a
display and not an input form.

**What a user loses.** `:(Lookup a) s` says what `:Lookup s` said when `a` is
written nowhere else in the definition. Two independent requirements need two
letters: `[:(Lookup a) s :(Lookup b) t]`. One letter makes their bindings equal.
In an implementation method, a letter of the impl's target is that held variable
(§3.3.2), so an independent binding there needs another letter too. A written
`Functor` requirement has no replacement.

**Public API:** +0. The rustdoc of `cranelisp_types::BoundRef`, which gives "none
for `:Display`", stays true.

**Cache.** No stored shape changes. A module cached before the change can hold a
definition this now refuses, so the change takes a `CACHE_SCHEMA_VERSION` step,
a backend constant: 49 to 50, shared with the rest of its build
([§7.0.8](#708-one-cache-step-for-the-build)).

**Grade.** *No written bound on a parameterised trait is accepted without its
parameter:* **structural** for every position, since a `TraitBound` is built from
a written bound in one function; **measured** by the rows below. Falsifier: a
`TraitBound` built from written syntax outside `resolve_bound`.

**Module rows** (`dev`; BB1–BB3 and BB5–BB7 in `checker/tests.rs`, through
`check_forms`). The world has `(deftrait (Lookup [a]) …)` with an impl for
`IntBox`, `(deftrait (Functor f) …)` with an impl for `Opt`, and a plain `Disp`.

| Row | Observes |
|---|---|
| BB1 | `:Lookup` is refused in each position of the table above, at that position's location, naming `Lookup`, its declared head and the applied form: a `defn` parameter, a family clause, a `fn` parameter, a trait method's parameter and result, an implementation parameter, a value annotation, an impl target, and a bound type variable inside a `defn` parameter's type |
| BB2 | The same positions with `:(Lookup a)` are accepted, one by one |
| BB3 | `:Functor x` and `:(Functor f) x` are each refused, saying the requirement is inferred; neither text offers the other form. The positions are a `defn` parameter, a value annotation on `(Som 1)`, and an impl target |
| BB4 | Beside the normalisation cells (`traits/dispatch/normalise_tests.rs`): `[:(Lookup a) s :(Lookup b) t]` takes receivers whose bindings differ; with `a` written twice it does not |
| BB5 | A stacked run is refused whichever place the bare bound takes: `[:Disp :Lookup s]` and `[:Lookup :Disp s]`. Control: `[:Disp :(Lookup a) s]` |
| BB6 | Unwritten requirements: `(defn f [n s] (contains? n s))` and `(defn lift [g x] (fmap g x))` are accepted, and `f`'s scheme holds `Lookup` with its binding |
| BB7 | Not bounds, or not these traits: `(impl Lookup StrBox …)` and `(impl (Functor f) (Functor Opt) …)` are accepted, as is `:Disp` in each position of BB1; with a type `Lookup` in scope and no trait of that name, `:Lookup s` is the type |

**Detection proof**, in the same change-set:

- with the `ImplFixed` no-argument arm restored, BB1 and BB5 fail;
- with the `Constructor` no-argument arm restored, BB3's bare legs fail;
- with the refusal moved from `resolve_bound` into `resolve_param_annotation`,
  BB1's result, value-annotation and impl-target legs fail, so the rows tell one
  judge from a per-site check;
- with every bare bound refused, BB7's `Disp` legs fail.

**Module cells that changed.** Each wrote `:Lookup`, now `:(Lookup a)`:

| Cell | Change |
|---|---|
| `normalise_tests.rs`, the shared `REQUIREMENTS` | `has-zero?`; every cell of the file that builds the world needs it |
| `normalise_tests.rs::two_bindings_on_one_receiver_are_merged` | Respelled; still accepted |
| `normalise_tests.rs::a_contradiction_is_refused_at_the_definition` | Respelled. **As written it would pass for the wrong reason**, because the new refusal also names `Lookup`; it must assert both bindings, `Int` and `String` |
| `normalise_tests.rs::normalisation_reports_at_the_bounds_site` | `contradictory?` respelled |
| `normalise_tests.rs::a_binding_only_variable_of_a_trait_method_is_quantified` | `Use`'s parameter respelled; the binding variable is then written and still occurs in no type |
| `crates/cranelisp-typecheck/src/traits/impl_check/binding_tests.rs::a_written_binding_on_an_impl_parameter_meets_the_signatures_binding` | The bare leg is respelled and stays accepted; BB1 holds the refusal |

**For `qa`.** In `tests/s127_impl_fixed.rs`, `has-zero?` and `wrapped?` in
`REQUIREMENTS` are respelled, or every cell that uses the fixture fails.
`impl_fixed_contradiction_refused_at_definition_neg` is respelled and must name
both bindings: it asserts only that an error appears, so the bare-bound refusal
would satisfy it. New e2e cells, under `--run` and at the REPL: `:Lookup s` and
`:Functor x` refused with no codegen diagnostic, and the displayed type of
`(defn g [:(Lookup a) s] true)` accepted back as an annotation's type.

#### 3.3.10 Types in messages

**Built, not yet accepted (2026-12-17), except the sites marked "to convert"** (grade D). One crate-private
module, `message_types.rs`, renders every type a typecheck message prints, so no
message shows an internal variable:

- It takes **all the types of one message together** and returns their text, with
  qualified primitives and letters for variables. One letter map covers them, in
  order of first occurrence, so "infinite type: a occurs in (Fn [a] b)" uses `a`
  for one variable throughout.
- It builds the map with `collect_var_ids_ordered` and prints through
  `render_type`, both already public in `cranelisp-types`. It does not take
  `type_var_names`, which falls back to `t{id}` after 26 variables; it goes on to
  `a1`, `b1`.
- The letters are the message's own, as the REPL's display letters are. They are
  not the letters the source wrote.

**The sites.** Each passes substituted types and keeps its wording and location:

| File | Message |
|---|---|
| `unify.rs` | Type mismatch; the rigid-variable and held-variable escapes; the infinite type, which must print its type **after** substitution, since the variable can be visible only there |
| `program/register/multi_sig.rs` | "no matching signature", all argument types together |
| `traits/dispatch.rs`, `unify_bindings` | The contradiction, below |
| `traits/monomorphise.rs` | `binding_differs`; "no impl" for an applied type; the instantiation depth refusal, its two signatures together |
| `traits/monomorphise.rs`, `implementing_type_at` | **To convert:** the internal error for an unreadable implementation, its signature and its declared type |
| `traits/impl_check.rs` | The two parameter-annotation refusals |
| `traits/impl_check.rs`, `undetermined_binding` and the §7.3.6 pair disagreement | **To convert:** exact texts below |
| `infer.rs` | The value-position constraint on a function type; "constructor has unexpected type" |
| `program/finalize.rs`, `judge_declared_bound` | "no impl" for a declared bound's settled type |
| `program/callees.rs`, `refine_use` | The internal error for a dispatch with no function type, both types together |
| `overlap.rs` | The overlap refusal: one call per declaration, because the two types share no variable |

Two texts in `program/support.rs` print a variable's id and no type, "residual
Var(17)" and "residual type variable t17". They drop the id. The `__expr` subject
of the first is FIXME 0915's and stays. The "declined stale monomorphisation
demand" warning prints concrete types only, and stays.

*The two to convert, observed 2026-12-17.* `(impl Lookup (Box t) …)` whose method
fixes no binding is refused as "impl of trait `main/Lookup` for `(main/Box t12)`
does not determine …". Replacing an impl at the prompt by one with another binding
prints "fixes `a` to (main/Box t0)". The first version of this table missed both.
A scan of every `format!` in the crate for a type argument found no other.

Letters alone would not repair them: each names the trait's own variable, `a`, so a
letter `a` beside it would read as that variable. The texts become:

| Refusal | Text |
|---|---|
| Undetermined binding | "impl of trait `main/Lookup` for `main/Box` does not determine the trait's variable `a`: its methods must fix `a` from the target's type". The target is its type's name, with no arguments; the location is the `impl` form, which shows them |
| Pair disagreement (§7.3.6) | "impl of trait `main/Lookup` for `(main/Box a)` fixes the trait's variable to (main/Box a), which disagrees with the implementation it replaces, which fixes it to a for `(main/Box a)` (spec §7.3.6)". Each implementation's target and binding are rendered in one call, `ImplBinding`'s target arguments with its binding |

**A contradiction on a type variable does not name the receiver.** A lone letter
tells the reader nothing about which argument it is. The message says that the
trait is fixed to two types for one argument, and gives both. A nominal receiver
is named, as today.

**A type that nothing here may fix is described, not lettered** (built and accepted,
2026-12-17; cell DO10). A
contradiction's side can be one rigid variable and nothing more: `x` in
`(defn f [:D x] (cv (ov 3) x))`. Its letter is one the reader did not write and
nothing else shows. The message prints in its place:

| The rigid variable | Printed, with no backquotes around the phrase |
|---|---|
| An impl's target variable (`RigidVars::held` names it) | the impl's target variable `t` |
| Any other: a bounded parameter's, a method's own | a type chosen only by the caller |

| Text | Either side may be |
|---|---|
| `unify_bindings`, nominal receiver | The use: "trait `main/Conv` on `primitives/Int` is fixed to primitives/Int, but this use fixes it to a type chosen only by the caller (spec §7.8)" |
| `unify_bindings`, variable receiver | Both, in either order: "trait `main/Conv` is fixed to two types for one argument: a type chosen only by the caller and primitives/Int (spec §7.8)" |
| `judge_impl_param_bound`, binding refusal | Both: "… bound to the impl's target variable `t`, but the signature binds it to primitives/Int here (spec §7.8)" |

- **The condition** is a side whose substituted type is one rigid variable that
  occurs in no other type the message prints. A variable that another printed type
  holds keeps its letter, since the letter then says which part is meant: "on
  `(main/Box a)` is fixed to a".
- **A variable inside a type keeps its letter,** `(main/Box a)`. It shows a shape.
- Every other message keeps its letters. A type mismatch and an infinite type have
  no such side: one rigid variable alone there is the rigid or held escape, which has
  its own text.
- A flexible variable alone on a side would have been bound, unless the other side
  holds it; its letter is then shared, and stays.

**Grade.** *No typecheck message prints an internal variable:* **measured** by the
rows, and **asserted with a falsifier** beyond them: a message built with
`VarNaming::Numbered` or `Type`'s `Display`, which remain the debug form. The
falsifier has been met, by the sites to convert, so **the claim is false until they
are converted.** It is measured once they are, legs o to r are in, and each has failed
with the numbered form restored. Public API +0; no cache step.

| Row | Observes (`dev`); no message matches `t` or `Var(` followed by a digit |
|---|---|
| CM1 | In `normalise_tests.rs`: the four contradictions on a variable receiver (a written binding variable, none, a nested use, and a binding that holds a variable, `:(Lookup (primitives/Option a))`) and one on a nominal receiver each name the trait and both types. Each with the phrase and with no lone letter: a bounded parameter as the use's side on a nominal receiver; the same as the first and as the second side on a variable receiver, `(if true (cv y x) (cv y 3))` and its reverse; an impl's target variable, `(cv 3 v)` in a method for `(Box t)`; and a control that keeps its letter, `(cv 3 (Bx x))` |
| CM2 | One leg per other site, named below |
| CM3 | One map: a mismatch whose two types share a variable and hold another prints two letters, the shared one the same on both sides. Overlapping declarations each start at `a` |
| CM4 | The renderer alone: 27 variables give 27 distinct names, none of the form `t` and a digit |

**CM2's legs.** A leg that no source program reaches calls the function that
builds the message. Where the site admits only a concrete type, the leg requires
the qualified spelling instead of a letter.

| Leg | Site | Observes |
|---|---|---|
| a | `unify.rs`, type mismatch | `(defn u [x] (if (Bx x) 1 2))`: expected `primitives/Bool`, got `(user/Bx a)` |
| b | `unify.rs`, rigid-variable escape | A bounded parameter forced to a type that holds a variable |
| c | `unify.rs`, held-variable escape | An impl target's variable forced to a type that holds a variable |
| d | `unify.rs`, infinite type | `(defn lp [x] (x x))`: "infinite type: a occurs in (Fn [a] b)" |
| e | `unify.rs`, infinite type after substitution | A variable that the printed type reaches only through the substitution |
| f | `multi_sig.rs`, no matching signature | `(fn [x] (ov (Bx x)))`: `(user/Bx a)` |
| g | `monomorphise.rs`, `binding_differs` | A binding that holds a variable |
| h | `monomorphise.rs`, "no impl" for an applied type | The applied type, primitives qualified |
| i | `impl_check.rs`, a trait not known to hold here | A parameter type that holds a variable |
| j | `impl_check.rs`, a binding that differs from the signature's | A binding that holds a variable; the target variable alone, `:(Conv t)`, as the written side; and the signature's own variable as the other |
| k | `infer.rs`, a constraint on a function type | The function type, primitives qualified |
| l | `overlap.rs`, the overlap refusal | **A trait method against another module's function:** `a/Z.zz`, an unannotated default, and `b/zz` with one parameter and the result 8, both imported: `(Fn [a] b)` and `(Fn [a] primitives/Int)` |
| m | `support.rs`, the residual after defaulting | The text, with no variable id |
| n | `support.rs`, a constrained residual | The text, with no variable id |
| o | `impl_check.rs`, an undetermined binding | **To write.** `(impl Lookup (Box t) …)` whose method fixes no binding: names `test/Box` and `a` in the text above, and holds no `(test/Box` |
| p | `impl_check.rs`, the pair disagreement | **To write.** An impl for `(Box t)` fixed to `t`, replaced in a later turn by one fixed to `(Box t)`: the text above, whole |
| q | `finalize.rs`, a declared bound | **To write.** A bounded parameter pinned through its recursive group to `(Box Int)`, for which there is no implementation: `(test/Box primitives/Int)` |
| r | `monomorphise.rs`, the depth refusal | **To write.** A growing re-entry (`successor_tests.rs` has the program): both signatures, primitives qualified |

No program reaches "constructor has unexpected type" or the two internal errors.
They have no leg and rest on the falsifier, `implementing_type_at` after its
conversion included.

**Detection proof:** the old text at any one site fails that site's leg; one
map per type fails CM3; `type_var_names` in place of the walk fails CM4; the
infinite type printed before substitution fails leg e, a cell of its own in
`unify/` tests. Legs o to r are owed the same proof.

### 3.4 An impl target's bound is an applicability condition

Required by spec §7.3.3, §7.3.6 and §7.4.1 ("including the impl's applicability
bounds"): `(impl Show (Opt :Show a) …)` implements `Show` for `(Opt a)` only
where `a` implements `Show`, whether or not a body uses `a`. So with the body
`7`, the call `(show (Som NS))` at a type `NS` with no `Show` is refused (defect
I2, [S130 evidence delta §3.11](../../tests/plan/s130-evidence-delta.md#311-an-impls-applicability-bound-is-enforced-only-when-a-body-uses-it)).

**The bound joins each method's scheme.** At step 8 each `type_constraints`
entry resolves through the one bound resolver (§3.3.4) in the target's variable
map (§3.2), and its subject is the variable that map holds for it. Each method
body of the impl, written or an inherited default copy, starts from the Pass-1
constraint snapshot (step 8), so the bound joins that variable's bounds in
`ActiveConstraints` at the start of each body, with the target's span.
Generalisation lifts it into the method's scheme like any bound on a quantified
variable, so every method of a bounded generic impl settles as a constrained
template.

**Judged where every constrained template's bound is.** A call dispatches
normally (§7). Its demand for the method's instance is verified at the mint against
the method's scheme (`verify_constraints`, through the shared satisfaction step,
[typecheck §9.2.1](typecheck.md#921-declared-bounds-are-discharged-at-settlement)),
so `(show (Som NS))` is refused at the call, naming `Show` and `NS`, before code
generation. That is the route that already refuses `(defn viafn [:Show x] 7)`
at `NS`. No second detector is added, and selection does not change: a bound
refuses a call and never selects another impl (spec §7.4.1).

**The bound lifts onto a variable that stays abstract.** An impl's target
variables are held abstract in its bodies (§3.3.2, "Target variables are held
abstract"), so a body can never pin one, and the bound always lifts onto the
quantified variable. A body that would pin `a` is refused as an escape where
it narrows it. Every
check of the bound against a type is therefore the mint's, at the call.

**Where it resolves.** In the impl map that preparation builds (§3.3.2), so its
subject is the one variable every method of the impl sees
(`impl_check.rs::resolve_target_bounds`). An impl-fixed target bound,
`(Box :(Lookup primitives/Int) t)`, joins the same way and is normalised like
any other bound (§3.3.4).

**Grade.** *An impl's applicability bound holds at every type a program gives
its variable:* **measured**, by the mint's verification of every instance, through
the cells below.
Falsifier: an instance of a bounded impl's method produced without the mint's
verification.

**Evidence.** `traits/impl_check/applicability_tests.rs`: the bound joins each
method's scheme, inherited copies included; a call at a type without the bound's
impl is refused at the call; a body or the drain that pins the variable is
refused as an escape; an impl-fixed target bound is normalised. `qa`'s cell I2 is
`tests/spec_07_traits.rs::impl_applicability_bound_unused_by_the_body_is_enforced_neg`.
Detection proof: with the resolved bound discarded, the first two fail and the
I2 call is accepted.

### 3.5 A re-`impl` keeps every method's type

**Built and accepted, 2026-12-17** (defect RI1, grade A, older than S130;
[S130 evidence delta §13.38](../../tests/plan/s130-evidence-delta.md#1338-a-re-entered-impl-may-change-a-methods-type-an-inherited-defaults-place)).
Authority: REPL
[§18.7](../../repl/spec/18-redefinition.md#187-impl-redefinition--re-entering-an-impl):
a re-`impl` preserves every materialized method's language type, whether or not a
caller exists.

**The fault.** A candidate is checked against the trait's signature. Where the signature
leaves a type open, the first implementation fixes it, and nothing compared the second
with the first. A compiled caller then reads a string pointer as an integer, or the reverse, and the process aborts.

**What this rule is still needed for.** A default whose type is decided now fixes it for
every implementation ([§3.6](#36-a-method-conforms-to-the-type-its-default-fixes)), and
another target is not a replacement
([§3.7](#37-one-target-for-a-trait-and-type-constructor-for-now)). Two changes remain
that only the live pair shows. (A third, a result the default leaves open, is gone once
[a trait determines its defaults' results](#the-trait-determines-what-a-default-returns).)

- a result made less general: `[1]` for `[]`, or the reverse, where the default is `[1]`;
- a bound of the target added or removed.

**The rule.** Let a pair have a live implementation, and let a later cluster implement
it again. Each method's settled scheme must equal the live method's scheme. Otherwise
the candidate is nonconforming and its cluster is refused. The live implementation is
unchanged.

**What is compared.** The method's published scheme: its whole type and its bounds. That
one fact decides every shape:

| Shape | Why the rule covers it |
|---|---|
| The method held as a value; a generic bounded caller; no caller | No caller is consulted |
| Re-entry inside `begin` | The prior is the live one, from before the cluster |
| A default replaced by a written method, or the reverse | Both are published under one key |
| An omitted method whose default now has another type | The inherited copy is a candidate like any other. What still reaches it is below |
| A target bound added or removed, `(Box :V a)` for `(Box a)` | One target, and the bound is part of the scheme |

The last was accepted before the change. Observed 2026-12-17: with a caller at
`(Box String)`, adding the bound `:V` was accepted and the next session was locked.
Removing a bound would harm no caller, but it changes the method's type, and §18.7 makes
no exception for it.

**Equality** is equality under one renaming of variables:

- The two types correspond position by position, with the renaming one-to-one. Each
  variable reached then has the same bounds, a bound's binding included.
- Typecheck has this comparison: `registry.rs`'s `Renaming`, which decides interface
  identity (§2). Its body after the receivers are bound becomes
  `Renaming::schemes(&Scheme, &Scheme)`. `records` binds the receivers and calls it, and
  this check calls it alone. There is no second comparison.
- Variable identities, the order of `type_vars` and the names in the source play no
  part. A body alone therefore never causes a refusal: `(impl G (Box q) …)` in place of
  `(impl G (Box a) …)`, with any other body of the same type, is equal.
- A bounded variable that the type does not reach compares unequal. No settled method
  has one, since it would be ambiguous
  ([§7.0.9](#709-an-ambiguous-body-is-refused-in-every-position)).
- Inferred ownership modes are not part of the scheme and are not compared.

**Not one comparison with the binding's.** The binding check asks whether two targets
agree *where they overlap*, by unification (§3.3.2), and §7.3.6 states that rule and its
text. This one asks for identity. Unification would accept `[1]` for `[]`, whose callers
may hold the result at `String`. The binding is checked first, so that a changed binding
keeps its own message.

**Where it sits.**

- *The prior is read* in `check_staged_trait_impl`, before `retain_callables`, for each
  of the trait's methods in declaration order: a settled callable in the writer's table
  under the method's mangled key. It goes on `PendingImpl` as (method, key, scheme).
  Reading it before the bodies are checked serves a check with no staging table too,
  where the candidate overwrites the live entry.
- *It is compared* in `finalize_check_result_inner`, after `regeneralize_only_polymorphic`
  and after §3.6's check of the same implementation, so a type the trait itself forbids is
  reported against the trait. `publish_pending_impls` passes on each pending
  implementation after its upsert. Every scheme is final there. A refusal after the
  upsert is safe as an overlap's is: the cluster's staging is dropped. The first method
  that differs is reported.
- The binary's redefinition guard is not used. It exempts a change with no caller, which
  §18.7 withholds here, and it runs on ordinary callables only. **No part of this is in
  `src/`.**

**When there is no prior.** The check compares only with a live implementation, so it
never refuses a file for what an earlier version of it said:

| Entry | What the table holds | Result |
|---|---|---|
| First implementation | nothing | accepted |
| Start without a valid cache, including after the file or a dependency changed | nothing: the preload requires the source and its dependencies to match | accepted; a caller that no longer fits is an ordinary error |
| Cached start, unchanged | the same methods, restored | equal |
| Reload under the watcher, of the file or of a dependency | nothing: `reload_module` swaps in an empty table first | as the second row |
| `/search`'s private tables | nothing | accepted |

The binding check reads the same table. Observed 2026-12-17
with a binding and a method type fixed by a library: the cached start loads; with the
library changed, a restart and a watcher reload both load the new types. So editing the
file is a working way to change a type, with or without a restart.

The cached row needs one property: the compiler infers the same types as the one that
wrote the cache. A change to inferred types therefore steps the cache schema, as §7.0.8
does.

**The message.**

> impl of trait `Z` for `primitives/Int`: method `zz` does not conform: its type is
> `(Fn [primitives/Int] primitives/String)`, but the implementation this one replaces has
> `(Fn [primitives/Int] primitives/Int)`. Keep that type, use a new trait and method
> name, or edit the implementation and its callers in the source file

- The prefix is `impl_conformance_error`'s. Types are printed by `message_types`, one
  call for each, so equal parts print alike.
- Where a scheme has bounds, they follow its type: "with `a` bounded by `main/V`", or
  "with no bounds" when only the other has some. A bound is printed with its binding.
- For an inherited copy, "Keep that type" becomes "Write `zz` in this `impl` with that
  type": the trait's default is what changed.
- *Place:* the written method's definition; for an inherited copy, the `impl` form.

**Public API:** +0. **Cache:** no step: no stored shape changes, and a file's own
compilation gives the verdict it gave.

**What reaches the inherited case.** Only a written method more general than the default,
`[]` over `[1]`, replaced by the copy. Another such family put in the trait over a live inheritor is refused
there, by §3.10, with this comparison.

**Grade.** *A live method's type never changes by a re-`impl`:* **measured,** by the
rows. One comparison, at the one point where an implementation's record is written.
Falsifiers: a re-`impl` accepted after which `/type` of a method's use, or a compiled
caller, disagrees with the one before; a refusal at a start or a reload that names a
replaced implementation; a same-type re-`impl` refused.

| Row | Observes (`dev`; two clusters through `check_forms` **with a staging table,** the first published) |
|---|---|
| RM1 | The default `[1]`: `[1]` for `[]` and the reverse, refused, with no caller, with a direct caller, with the method as a value and with a generic bounded caller. The live method and record are unchanged |
| RM2 | Over the default `[1]`, the inherited copy to a written `[]`, and the reverse: refused, the second with the inherited wording and at the `impl` form |
| RM3 | Accepted with another body: a concrete target; a generic one with its variable renamed and with the body's variables allocated in another order; a bounded target; an impl-fixed trait with a bound that has a binding; a higher-kinded trait; a body whose method is held to the drain |
| RM4 | An added and a removed target bound: refused, and the bounds are printed |
| RM5 | A changed binding with one target keeps §7.3.6's text |
| RM6 | Two methods changed: the first in the trait's order is named, whatever the order in the `impl` |
| RM7 | The candidate in one cluster with a definition that uses the new type: refused |
| RM8 | No live implementation: each candidate of RM1 is accepted. A table restored from its serialized form, then the same source: accepted |

**Detection proof,** each alone:

| Fault | Fails |
|---|---|
| The comparison removed | RM1, RM2, RM4, RM6, RM7 |
| Variables compared by identity | RM3's generic legs |
| Types compared without bounds | RM4's bound legs |
| Agreement by unification, instead of equality | RM1's `[1]` for `[]` |
| Only written methods compared | RM2's inherited leg |
| The prior read after the bodies are checked | RM1, in a check with no staging table (one leg runs so) |
| Compared before the held methods settle | RM3's held leg |
| Run before the binding check | RM5 |

### 3.6 A method conforms to the type its default fixes

**Built, not accepted** (cells CI1 and DF8, grade B, older than S130; `qa` withdrew the
acceptance, [S130 evidence delta §13.73](../../tests/plan/s130-evidence-delta.md)). **One
repair is to build:** the default's type by
[the one reading](#the-trait-determines-what-a-default-returns), with the refusal there. It
closes both cells, so a later `impl` can no longer lock the saved session. First graded in
[S130 evidence delta §13.41](../../tests/plan/s130-evidence-delta.md#1341-re-entry-one-batch-across-modules-first-conformance-coexisting-targets-a-higher-kinded-default-and-the-matrix)).
Authority: language §7.1.5's example and §5.4.5. Under `(deftrait Z (zz [self] 7))`,
`(impl Z primitives/Int (defn zz [x] "abc"))` fails conformance, also as the first
implementation.

**Why it is accepted today.** An unannotated default gives the method's record a fresh
result variable (§2), and a written method is checked against the record.

**The rule.** A written method whose trait gives it an unannotated default must have the
type that default fixes at the implementation's target. An annotated default and a
required method already have a declared result.

**How it is decided.** The default's type is closed: it has no variable but the
implementing type, the binder and the written ones.

1. Substitute in its result: the implementation's target for the implementing type, its
   binding for the binder, and the method's variables for the written ones.
2. The method's result must be that type, or more general in variables that occur only in its
   result, as `[]` over `[1]`. Otherwise the implementation is **refused**.

*No parameter is paired and no case is left* for a target that the default cannot take: the
result never depended on it. *As built,* the body is inferred with the implementing type
flexible, and the result is then read by matching the parameters. Where the first pair that
differs ends that match, `"s"` is accepted for `(zz [self :a y] (let [k (primitives/add-i64 self 1)] y))`
at `Bool` (CI1). A correction of the matching, designed on 2026-12-17, is withdrawn: with the
rulings on Q-0076 and Q-0082 nothing is matched.

So an override owes nothing to what the body requires of its arguments, and always keeps
the result (user ruling, 2026-12-17,
[S130 user rulings](../../sprints/archive/sprint-130.md); language §7.1.5).

| Default | Written method | Verdict |
|---|---|---|
| `7` | at `Int` or `Bool`: `8` | accepted |
| `7` | `"abc"`; at `(Box a)`: the content | refused |
| `(show self)`, `show` declared `String`; target without `Show` | `"w"` / `42` | accepted / refused: a missing trait is the template's constraint, the result is fixed all the same. The second is accepted today and answers 42 (observed on `cranelisp-src229`, as `(present true)` with `5`) |
| `(sh 3)`, or `(let [k (primitives/add-i64 self 1)] (sh self))`, `sh` declared `String`, with or without an `Sh` for `Int` | at `Bool`: `"w"` / `5` | accepted / refused (to build: without one, `5` is accepted today) |
| `(let [k (primitives/add-i64 self 1)] (el self))`, `el` this trait's, of the binder | at `Bool` with the binding `Int`: `6` / `"t"` | accepted / refused (to build), whatever the binding for `Int` |
| `(let [k 1] self)` | at `Int`: `x`; at `String`: `x` | accepted |
| `(let [k 1] self)` | at `Int`: `"abc"` | refused |
| `(primitives/add-i64 self 1)` | at `Int` or `Bool`: `8` / `"abc"` | accepted / refused: `Int` is fixed although the body cannot take `Bool` |
| `(let [k (primitives/add-i64 self 1)] self)` | at `Bool`: `x` / `8` | accepted / refused (to build): the result is the implementing type |
| `(zz [self :a y] (let [k (primitives/add-i64 self 1)] y))` | at `Bool`: `y` / `"s"` | accepted / refused (to build) |
| the same with `a` the binder, at `Bool` with the binding `String` | `y` / `5` | accepted / refused (to build) |
| `(zz [self :a y] (let [k (primitives/add-i64 y 1)] self))`, `a` the binder, the same target | `x` / `5` | accepted / refused (to build) |
| `(yy self)`, where `yy` is a default `7`, of this trait or another | `8` / `"abc"` | accepted / refused |
| `[1]` | `[]` | accepted |

- **A default that fixes the binder.** With
  `(deftrait (E [a]) (el [self] a) (ez [self :a y] (primitives/add-i64 y 1)))`, an
  implementation with the binding `String` may override `ez`, since `y` at `Int` is a
  requirement on an argument, and its `ez` returns an `Int`. *Not decided by the text:*
  `(ez [self] (primitives/add-i64 (el self) 1))`, which requires the **binding** to be
  `Int` through no argument. Whether `(impl E Bool (defn el [x] "s") (defn ez [x] 5))`
  conforms is [Q-0075](../../sprints/questions/ruled/Q-0075-default-requires-an-associated-type.md). It is accepted today, nothing here refuses it, and no row waits for the answer.
  With `(defn ez [x] "t")` it is refused under either answer: the result is `Int`.
- **An inherited copy is not compared** when its `impl` is checked. It is the template.

**The live implementations.** The new rule would otherwise add a way to lock a session.
These sequences were accepted before this check, and loaded again (observed 2026-12-17, the
second by reading):

| At the prompt, then a restart | Without this step |
|---|---|
| `(zz [self] (h self))` with `h` an `Int`; every `impl` overrides with an `Int`; then `h` redefined to a `String` | accepted; the file is refused at its `impl` |
| `(zz [self] (yy self))`, `yy` a default `(h self)`; `h` redefined from an `Int` to a `String`; `zz` overridden with an `Int` | the same, through `yy` (by reading) |

So a cluster is also refused when it leaves a live implementation that does not conform:

- *When.* The cluster re-enters a live `deftrait`, or it writes a declaration that is
  already live and that a loaded trait's unannotated default names
  (`free_references`, resolved in the trait's home). A first load replaces nothing, so
  it does no search. A helper's own helper needs no search: changing its type is
  refused while the helper uses it, unless the helper is written again too. A trait method
  that a default names is followed, since its type is not refused in that way: the search
  includes each trait whose default names, through other unannotated defaults, the
  declaration written. Such a default is judged again for being determined, also where the
  trait has no implementation. A `deftrait` entered again with another type is §2's, which
  makes the question of an edit that a live override breaks, Q-0077, empty: no live
  default leaves its result open.
- *What.* Every live implementation of that trait, read from the shells in the trait's
  home, less those this cluster implements again. Each method with that default is
  compared by the steps above. An inherited copy is compared too: it holds the old
  type, and a start would give it the new one.

**Where it sits.** In `finalize_check_result_inner`, just after `check_cluster_overlaps`.
*That place does not matter, and none is claimed:* moved to before the last
re-settlement, no verdict and no row changed. One order is claimed: this check comes before
§3.5's comparison, so that a type the trait forbids is reported against the trait (DF7).
§2's comparison, when built, comes before this check.

- A default may use its own cluster's definitions.
- A trait of another module is inferred in its home (§4, decision D1) with that module's
  overload families, from its live table. The cluster's own families are given only for
  its own module.
- The declaration compared is the one the implementation was checked against.
- The comparison is one function, beside §2's `check_reentered_defaults` (`traits/default_type.rs`), used for a written method
  and for a live one.

**Messages.** The types are printed by one `message_types` call.

> impl of trait `Z` for `primitives/Int`: method `zz` does not conform: its type is
> `(Fn [primitives/Int] primitives/String)`, but the trait's default fixes
> `(Fn [primitives/Int] primitives/Int)`

Placed at the written method's definition. For a live implementation:

> the default `zz` of trait `Z` would have the type `(Fn [primitives/Int] primitives/String)`,
> but the implementation for `primitives/Int` has `(Fn [primitives/Int] primitives/Int)`

Placed at the definition that replaces `h`, or at the new default's body.

**What a file sees.** A file that overrides an unannotated default with another type
compiled before and is now refused, in every mode. A use that contradicts the written
method may be reported first. Searched 2026-12-17: no such program in `stdlib/`,
`examples/`, `exemplar/`, `user/` or the sources under `tests/`. The search matched
written `impl` forms in one file with their traits, so it can miss a trait imported from
another file and a program a test assembles from pieces. Module fixtures do conflict:

- `program/dispatch_test_support.rs`: `STRING_IMPLS` and `BOX_OVERRIDES`, used by RR3 and
  both RR4 tests in `program/callees/refinement_tests.rs`. They need a trait whose parameter is
  the result, `(deftrait (Z [r]) (zz [self] r))`. The open default `(pk self)`, which the
  build gave them, is to be refused.
- RR7 in the same file: its first `impl` returns a `String` over the default `7`, and its
  second changes the type, which §3.5 refuses. It becomes a test of the refusal and of
  an accepted re-entry of one type.

**Public API:** +0. **Cache:** a cached module may now be refused, so it needs a step. It
is in the same build as [§7.0.8](#708-one-cache-step-for-the-build)'s, which covers it.

**Grade.** *No implementation differs from a type its default fixes:* **measured,** by the
rows. Falsifiers: such a file accepted; a session locked by this text. **The second has been
met, by an `impl` added later, so the claim is false until DF8 is green.**

| Row | Observes (`dev`; `traits/impl_check/tests.rs`, through `check_forms`) |
|---|---|
| DF1 | Each row of the verdict table as a first implementation, with the refused ones leaving no method, shell or record |
| DF2 | The trait in this cluster, in an earlier one and in another module, there with a private helper and with an overloaded helper. A helper defined after the `impl` in the cluster, plain and overloaded |
| DF3 | An impl-fixed trait: the default `(el self)` with a method returning the binding, accepted, and another type, refused; the default `(primitives/add-i64 y 1)` with `:a y`, at a binding `String`: a method returning an `Int` accepted, one returning a `String` refused |
| DF4 | A method held to the drain, whose result is settled there: refused and accepted |
| DF5 | The two lock sequences, each refused with the live trait, helper and methods unchanged, with the implementation in this module and in another. Their twins: the helper changed to another body of one type, and changed with no implementation live: accepted |
| DF6 | The helper changed and the trait implemented again in one cluster: judged on the new implementation, not the live one |
| DF7 | A re-`impl` that breaks the trait's type names the trait's default, not the replaced pair |
| DF1, to add | The rows "to build" of the verdict table, each with its accepted twin and with the target that the default can take. A generic caller of `zz` over the narrowing default whose use is at a known type still reads `y`'s type |
| DF8 (to write) | `(sh 3)`, `(sh self)` after the narrowing, `(sh (Bx self))`, `(yy 3)` with `yy` a default `7`, and a bounded helper `(relay 3)`. Over each, an override of another type is refused and one of the fixed type is accepted, with the called trait's implementation absent, in the same cluster, in an earlier one and in another module. Where it is accepted, the implementation entered after it, in this module or in another, is accepted, and the whole text then checks in one cluster. `src/`: the same in two modules, a turn at a time, **then a restart** that loads and answers. An inherited copy with the implementation missing is still refused |

**Detection proof,** each alone:

| Fault | Fails |
|---|---|
| The comparison removed | DF1, DF2, DF3, DF4, DF7 |
| The implementing type flexible in the reading | DF1's `x` at `Bool` over the narrowing default that returns `self` |
| A target that the default cannot take is accepted whatever its method returns | DF1's `"abc"` at `Bool`, DF3's refused binder leg, and the legs to add |
| The same target refused whatever its method returns | DF1's `8` at `Bool`, DF3's accepted binder leg |
| The binding for the narrowed type used in place of the target's own | DF1's `(el self)` row |
| The method's result-only variables held rigid | DF1's `[]` over `[1]` |
| The default's bounds required of the target | DF1's accepted `show` leg |
| The default resolved in the writer's module | DF2's private helper |
| The live check removed | DF5 |
| The live check includes what the cluster implements again | DF6 |
| Run after §3.5 | DF7 |
| The mark dropped at any one of its three readers | DF8, a leg for each reader |
| A use at a known type left unknown without reading its declaration and default | DF8's `sh` and `yy` `7` legs |

#### No implementation is consulted

**To build, as a part of [the one reading](#the-trait-determines-what-a-default-returns).**
What a default fixes is read from declarations alone: signatures, other defaults,
settled definitions and types. No implementation's presence, binding or method type is read.
An implementation is the one thing that a later cluster may add without the search above, so a
verdict that reads one can turn against a live override. Observed 2026-12-17 on
`cranelisp-c36`, and not on the build before it: `(deftrait R (pr [self] (sh 3)))`, then
`(impl R Bool (defn pr [x] 5))`, then `(impl Sh Int …)`, each accepted; the restart locks.

- *Where a use at a known type is decided:* by what the method declares, or by its own
  default. Where neither does, the trait is refused, so no second case is left and no
  caller can be told an undecided result.
- *How.* A mark on the state that `default_state` makes. Three readers ask it, and answer "not
  yet decided": the dispatch of a trait method, which then waits; `judge_bound`, which since
  §3.11 answers both for a bound and for a choice among candidates, and gives *undetermined*
  before it reads the implementation; and the binding at a receiver. What this state records to be judged
  again (`recorded_bounds`) goes with the state: each inherited copy judges it.
  `read_waiting_defaults` then takes a use at any receiver. Since the implementing type is now
  held rigid, only a type the body itself writes, as the `3` of `(sh 3)`, reaches them.
- *The instance an inherited copy makes is untouched:* there the implementations are read, and
  a missing one is refused at the `impl`.

**What the two rulings removed from this section:** the second inference with a flexible
implementing type, the matching of parameters, the cases left open and their list, the rows
DF9 and DF10, and one of the lock sequences.

### 3.7 One target for a trait and type constructor, for now

**Built, 2026-12-17; not yet accepted** (cell CX1, grade B, green; `traits/target.rs`;
[S130 evidence delta §13.41](../../tests/plan/s130-evidence-delta.md#1341-re-entry-one-batch-across-modules-first-conformance-coexisting-targets-a-higher-kinded-default-and-the-matrix)).
Language §7.4.3: `(Box a)` and `(Box primitives/Int)` are two targets and coexist. The
compiler keeps one implementation for a trait and a type *constructor*
(`trait_impl_key`). Until that changes, the second target is refused, by a text that says
so, and the first is kept.

**Before.** In a file the second was called a duplicate. At the prompt it silently
replaced the first, and the saved file lost it. From another module it was called a
conflict between modules.

**Three cases, told apart by the target's arguments alone.** Compare the two argument
lists position by position, with variables renamed one-to-one (`Renaming`, §3.5).

| Second form, after `(Box a)` | Arguments | What happens |
|---|---|---|
| `(Box q)` | equal | the same target: a duplicate in one cluster (step 7), a replacement in a later one (§3.5), a conflict from another module (step 7, coherence) |
| `(Box :V a)` | equal; the bounds differ | the same target, as above. Language §5.4.5's pair is the trait and the target type, and a bound is a condition on it. §3.5 then refuses the changed bound |
| `(Box primitives/Int)` | different | **another target: refused here** |

*A nested type is not a target's argument.* By language §7.3 and the grammar of §2, an
argument is a type name, a variable or a bounded variable, so `(Box (Vec b))` is not a target,
and the frontend is right to refuse it. This comparison is over whole types all the same.

`(P a a)` and `(P a b)` are different, by the one-to-one rule. A target without arguments,
and a higher-kinded one, always has an equal list.

**Where it sits.** In `stage_pending_trait_impl`, before the shell is staged and so before
types' coherence test, which knows no arguments.

- *In the cluster:* the two `ImplTarget.args`.
- *Against a live pair:* the shell at the key gives the writer's module and a method. That
  method's live scheme is matched with the trait's record of it, and the record's
  `receiver()` variable then stands for the prior target. Every method mentions it
  (§7.1.1), and a trait has at least one method, so nothing new is stored.
- *If the prior method cannot be read,* there is no prior target, and staging decides as
  today. A reload does not leave this state
  ([§3.11](#where-the-target-is-read)); a parked rollback can, for a moment. Two modules checked at one time may
  therefore still get the coherence text. Both texts refuse.

**The message,** at the `impl` form:

> only one implementation per trait and type constructor is supported for now: trait `G`
> is already implemented for `(Box a)`, and `(Box primitives/Int)` is another target on
> `Box`. The implementation for `(Box a)` is kept

In one cluster the last sentence is "The other is at 70..102", since neither is kept. From
another module it names that module. The word "duplicate" does not occur.

**A use at a type the one target does not cover** says so (grade D, wording only). With
`E` implemented for `(Box primitives/Int)` alone, `(ee (Bx true))` is rightly refused, by
"expected primitives/Int, got primitives/Bool": the lookup finds the constructor's
implementation and the two types then fail to unify. The text becomes:

> no impl of trait `main/E` for type `(main/Box primitives/Bool)`: it is implemented for
> `(main/Box primitives/Int)`

- *Where:* at selection, once the shell is found. The receiver is matched with the live or
  pending target, read as above. If they cannot unify, this is the error, at the use. A
  receiver that still has variables and can unify goes on as today.
- It serves a call, a value and a bound alike, and stays true when targets coexist.
- *It changes no verdict,* so it may be left out of the increment on its own.

**What changes for existing tests.** In
`crates/cranelisp-typecheck/src/traits/impl_check/binding_tests.rs::a_reimpl_must_agree_with_the_binding_it_replaces`,
the `Int` half re-enters `(Wrap t)` as `(Wrap Int)`. §3.5 refuses it today, by its own
text, and it takes this section's text here. The `String` half is also refused by this text; it needs a
pair with one target and another binding to keep its subject.

**Public API:** +0. **Cache:** none beyond §7.0.8's step.

**Grade.** *A second target never replaces or removes the first:* **measured,** by the
rows; the comparison stands before the one staging call. Falsifier: a live method whose
receiver changed without a reload.

| Row | Observes (`dev`, `traits/impl_check/tests.rs`) |
|---|---|
| OT1 | `(Box a)` and `(Box Int)`, `(Box Int)` and `(Box String)`, `(Box a)` and `(Box (Vec b))` (its form made in the test, since the reader refuses it), each in both orders, in one cluster and in two: refused with this text. In two, the first's shell, record, binding and method are unchanged |
| OT2 | `(Box q)` for `(Box a)`: a duplicate in one cluster, accepted in a later one. `(Box :V a)`: a duplicate in one cluster, §3.5's text in a later one |
| OT3 | `(P a a)` and `(P a b)`: this text. `(P a b)` and `(P b a)`: one target |
| OT4 | The first implementation in another module: this text, naming it. One target from another module: the coherence text |
| OT5 | A trait whose method has the implementing type only in its result, and only inside another type; an impl-fixed trait |
| OT6 | The writer's table emptied, then another target: accepted |
| OT7 | `ee` at `(Box Bool)` as a call, as a value, in a branch never taken and under a bound, the implementation in this cluster and in another module: refused with the no-impl text. At `(Box t)` with `t` later `Int`: accepted |

**Detection proof,** each alone: the live comparison removed (OT1 in two clusters, OT4);
the cluster comparison removed (OT1 in one); heads compared only (OT1); variables compared
by identity (OT2); the renaming not one-to-one (OT3); bounds compared here (OT2's bound
legs); placed after staging (OT4); the target read from the first parameter (OT5).

#### The capability, sized

Not a design. **It is not small,** and it is carried with the failing cell CX2. It needs a
public-API batch, a cache schema step and work in four crates.

| Part | What it takes |
|---|---|
| Identity | `trait_impl_key`, `ImplShell`, `WrittenTraitImpl` and `CallableOrigin::TraitMethod` hold a constructor name. Each needs the target: arguments in a canonical form, variables numbered, and bounds. `trait_impl_key` has about a dozen call sites in three crates |
| Method names | `mangle_trait_method` ends in the constructor, with seven call sites. The method of `(Box Int)` must differ from that of `(Box a)` **and** from the latter's instance at `Int` |
| Search | Today dispatch is one keyed read, at eight sites. It becomes: exact, then the bare constructor, then polymorphic with its bounds satisfied |
| Open receivers | **The largest part.** With one implementation, a use at `(Box t)` takes its method's type at once, and all of §7.0 relies on it. With two, the use must wait until `t` is known or no other target can match, and a template's use is selected again in each instance. A generic caller can no longer assume the polymorphic result type |
| Bounds | "`(Box Int)` implements `G`" asks the search, not the key |
| Overlap | The binding rule exists (`impl_bindings_agree`). It must run against every overlapping target, in both directions, across modules |
| Instances | An exact target added later must take over calls already compiled at `(Box Int)`. That is `src/`'s instance replacement, the machinery of RG1 and XM1 |
| Replacement, saving, display | REPL §18.7, the saved form, `/info`, `/list` and the redefinition guard are keyed by pair and become keyed by target |
| Cache | The stored record, shells, method names and origins change: one schema step, and the restore validation with it |

*From `arch`:* the representation of a target in `cranelisp-types` and its canonical key;
whether a constructor has one shell listing targets or a shell for each, which decides
whether lookup is a keyed read or a scan; coherence for overlapping targets in different
modules, and what a module sees of them by its import closure; the linker-visible method
name; the public-API batch. *From `spec`:* which of two polymorphic targets is taken where
both match, as `(P a Int)` and `(P Int b)`; §7.4.3 orders exact before polymorphic only.

### 3.8 A caller that does not know the receiver reads what the default fixes

**Designed S130; not in source.** Grade C, older than S130. Authority: language §7.8's
example and the reading in
[S130 evidence delta §13.46 and §13.47](../../tests/plan/s130-evidence-delta.md), cell BD1.

**The fault.** With `(deftrait Z (zz [self] 7))` and `(defn b [:Z x] (zz x))`, `(b 3)` is
refused as ambiguous. The same holds for an inferred bound, and for a default `y` of the
binding's type under `:(P primitives/Int)`. A use that fixes the type answers:
`(primitives/add-i64 0 (b 3))` is 7. The method's record gives an unannotated default a
fresh result (§2), so `b` publishes a result that its caller may choose. 456 rows of the
order matrix are this one fault.

**The rule.** A use of a method with an unannotated default, whose receiver is still a
variable when nothing else can decide it, has the type that the default fixes. That is
*the type a default fixes*, the one function of
[§2](#the-trait-determines-what-a-default-returns). That type is always closed, so nothing
stays open: the caller's result is concrete, the receiver's type, an argument's, or the
binding that the bound holds.

- **A default that narrows `self` counts too:** the use has its result all the same, so
  `(defn relay [:Z x] (zz x))` over `(primitives/add-i64 self 1)` returns an `Int` for every
  `Z`, as language §7.1.5 says. The receiver is never bound by it.
- **It rests on §3.6.** Reading `Int` for every receiver is right only when no
  implementation may differ. Before §3.6 an override returning a `String` is accepted, and
  `b` at that type would be refused inside its instance.
- **Through a sibling,** as `(echo self y)`, the result is fixed when the sibling's default
  fixes it by the same rule; a cycle of defaults that fixes nothing is refused at its trait.
  Confirmed by `spec`, 2026-12-17: 72 of the rows, which answer 4. §2 and §3.6 read
  `(yy self)` the same way.

**Where.** In the drain, after step 1 of
[§7.0.7](#707-what-the-drain-discharges-and-when-it-mints) decides nothing more and before
step 2.

- At a group's close such a use withholds its result, as an overloaded call does.
  Otherwise the caller quantifies it first. A required method or an annotated default
  withholds nothing.
- All waiting uses are taken together. One whose default names a definition still undecided
  waits for the next round. What is open at the end is released, and quantified as today.
- A receiver that the drain decides selects its implementation as now. By §3.6 both give
  one result, so the order cannot change a verdict.

**Considered, and the natural form later:** write the determined type into the trait method's
record, so that such a method is as if annotated. §2's comparison, §3.6's check and this section
would then all be the ordinary ones. At the prompt that works for the next turn. Inside
one cluster the callers are checked before the default's type is known, so the waiting item
below is needed all the same, and a file and a session would differ without it.

**Size: medium.** One waiting item and one step in the drain, over a function §2 and §3.6
build anyway. Every generic caller of such a method is then withheld until the drain;
`dev` reports the standard library's check time. **Public API:** +0. **Cache:** a stored
caller can hold the old scheme. §7.0.8's step covers it in the same build; later, it
needs its own.

**Place: in step 1 of the order** ([typecheck §12](typecheck.md#12-designed-changes-not-yet-in-source)),
with the refusal of §2, which would otherwise refuse a default that calls such a caller. It is
no longer one that may be carried.

**Grade:** *a bounded caller's result is open only where the implementation decides it:*
**measured,** by the rows. Falsifier: a bounded call refused as ambiguous whose result is
the same for every conforming implementation.

| Row | Observes (`dev`, through `check_forms`) |
|---|---|
| BC1 | `b` over `7`, over `y`, over `(match (Bx y) [(Bx v) v])` and over `(echo self y)`, `echo` a sibling default `y`, with a written and an inferred bound, at `Int`, `(Box t)` and through a second caller: the published result is `Int`. Its twin `(use-str (b 3))` is a mismatch |
| BC2 | A required method `self`, a default that returns `self`, and the narrowing one that does: the result is the receiver's type. A default `(relay self)` over such a caller is determined, where it was refused before |
| BC3 | The default names a definition that the drain decides, before and after it in the text: `Int` |
| BC4 | The trait in this cluster, in an earlier one, and in another module with a private helper |
| BC5 | `relay` over `(primitives/add-i64 self 1)`: `(Fn [a] Int)` with the bound alone, accepted at `Bool` with an override and at `Int`; `(use-str (relay true))` is a mismatch. The receiver stays a variable |

*Retired, S130 evidence delta §13.175: the plant "taken before step 1".* No program can tell it
apart. A use whose default names a definition still undecided waits for the next round either
way, so nothing is read early; and a use whose receiver step 1 would decide gives one result
whether its default or its implementation decides it, by §3.6. The plant changes only which of two
equal answers is written first. *Grade of "the step's place changes no verdict":* asserted, with the
falsifier: a BC3 leg that differs with the step before and after step 1.

**Detection proof:** the use not withheld fails BC1; the step removed fails BC1, BC3 and
BC4; taken without waiting for the definition fails BC3; the default
resolved in the caller's module fails BC4; the implementing type read as the body narrows it fails
BC2 and BC5.

### 3.9 An instance does not know its template's written variables

**Replaced by [monomorphisation §3.7.1](monomorphisation.md#371-an-instances-body-is-checked-in-its-templates-written-scope-pv1),** with no stored field. Grade C, older than S130; cell GL1
([S130 evidence delta §13.47](../../tests/plan/s130-evidence-delta.md)). The fault is this
crate's, in the check of an instance, and not a trait's.

**The fault.** A type variable written in a signature is in scope in the body. The check of
the generic body knows it. The check of an instance does not (`ExplicitTypesFrame::MonoRecheck`
installs an empty scope), so a body annotation that names it gets a fresh variable. Where
no value ties that variable down, the instance is refused as ambiguous. Every binary
refuses these:

| Program, called at `Int` or `(Box Int)` | The variable |
|---|---|
| `(defn g [:a y] (let [f (fn [:a z] z)] 11))`; the same with `(let [k :(Opt t) Nn] 5)`; the same in a clause | The definition's |
| `(impl Q (Box t) (defn q1 [x] (let [f (fn [:t z] z)] 5)))` | The target's |
| The default `(pv [self] (let [f (fn [:a z] z)] 5))`, on `(Box t)` | The trait's binder |

The last is the 16 rows, and the part of the value-only rows that go through a bounded
caller. A concrete target answers since §7.0.11: it has no instance. A wrong type is not
accepted, since the generic check judges the body first.

**The rule.** An instance's body is checked in its template's scope, each written variable
standing for its type in that instance.

**What it needs.** A published template does not hold its scope. A definition's could be
read again from its parameters' annotations. A target's `t` and a default's `a` cannot: an
implementation method's parameters are usually bare, and the record keeps the target's
spelling only as an opaque label. So the template needs one stored fact: each written name
and its type over the scheme's variables. That is a field in `cranelisp-types`, and a cache
step. Both go to `arch`. With the field, the change here is small: fill it where the
template is published, and install it under the instance's renaming.

**Considered and not chosen:** giving such a variable the default type `Int`. The program
says what it is.

**Place:** outside the correction's order, when `arch` has answered; it may be carried.
**Rows** when designed: each program above, at two instances, from a later cluster and from
the cache, with a twin whose annotation contradicts the value. A variable written only in
the body, as `(defn pn [x] (let [f (fn [:u z] z)] 5))`, stays ambiguous.

### 3.10 A new default is refused when a live implementation could not inherit it

**Designed; not in source.** To be built in S130, after row WI-1, by the user's ruling
([S130 user rulings](../../sprints/archive/sprint-130.md)) (cell RT2, grade B, older than S130;
[S130 evidence delta §13.52](../../tests/plan/s130-evidence-delta.md)). Authority: REPL
[§18.6](../../repl/spec/18-redefinition.md#186-trait-declaration-re-establishment), after the
user's ruling of 2026-12-17 ([S130 user rulings](../../sprints/archive/sprint-130.md)).

**The fault.** The edit is accepted, live copies answer from the old body, the trait is
saved, and the next start cannot load the file and locks. Five ways, each observed on
`cranelisp-src229`, 2026-12-17:

| Declared | New | The next start refuses |
|---|---|---|
| `7` | `(primitives/add-i64 self 1)`, `Bool` inheriting, in this module or another | the `impl`: a mismatch |
| `"opaque"` | `(sh self)`, no `Sh` for `Bool` | the `impl`: no impl of `Sh` |
| `7` | `(let [k (amb)] 7)`, `amb` returning `[]` | the `impl`: an ambiguous type |
| `7` | `(gg (Bx self))`, `gg` on `(Box t)` calling itself at `(Box (Box t))` | the `impl`: the depth limit |
| `"o"`, inherited by `(Box t)` | `(sh self)`, with `Sh` for `(Box :Sh t)` | a **caller,** at `(Box Int)`: the method now requires `Sh` of `t` |

**The rule.** When a cluster re-enters a live `deftrait`, each live implementation that
inherits one of its defaults must be able to inherit the new one, with the type its method
has now. Otherwise the cluster is refused. All requirements are alike: a concrete type,
another trait, an unambiguous body, instances that end.

- The last row of the table is §18.7's: a re-`impl` keeps every method's type, and its
  bounds are part of that ([§3.5](#35-a-re-impl-keeps-every-methods-type)). An `impl`
  entered again would be refused for it, so it could not inherit.
- An override does not block: §2 keeps the default's type, so it still conforms.
- The *type* of an inherited copy cannot change either, for the same reason. Only its bounds
  can, which is what step 3 finds.
- An implementation that this cluster enters again is judged by that entry, not here.

**How.** *Make the copy again and check it as its `impl` would.* For each inheritor:

1. Read the target from the live method's scheme and the trait's record, as §3.7 does, and
   the binding from the implementation's record. Target variables are rigid with the live
   method's bounds.
2. Make the copies of the inherited defaults with `generate_default_methods`, and check them
   by the ordinary steps for an inherited body: step 8 (§3), the drain, the settlement, the
   ambiguity verdict **and the mints**. Nothing is a second checker.
3. Compare each settled scheme with the live method's, by §3.5's comparison.

It stages no shell and writes no record: the live shell already answers a dispatch to the
pair. A sibling method is read from the live implementation, whose type cannot change.

**Nothing is published.** The trial runs in a fresh `CheckState`, with a copy of the
cluster's staging table as its write target. That copy is dropped. Its current module is the
**trait's home** for every inheritor, also one in another module: an inherited body's names
resolve there (§4), types are canonical, and shells are global. So instances go to the
dropped copy and never to another module's live table.

**Where.** *Typecheck alone; nothing in `src/`.* In `check_forms`, after
`finalize_check_result` succeeds and before the shell frame closes. The cluster's own
helpers and instances are complete there, and a refusal still takes the one error exit: the
binary then publishes and saves nothing. §2, §3.6 and §3.5 have run, so a changed type keeps
their messages. The live check of §3.6 gives the list of implementations, the shells in the
trait's home; one walk serves both. With no staging table there is nothing to check.

- A first load, a restart and a watcher reload find no live trait, and do nothing here.
- A gap inside the trial is the cluster's gap: the module loads and the cluster is retried.
- The first failure is reported, by module path, then target, then method order.

**What must be stored.** Nothing live says whether a method was written or inherited.
`WrittenTraitImpl::methods` and the shell list both alike, and spans do not tell: a
macro-written method has synthetic ones too. One fact is needed.

- *In `cranelisp-types`,* approved by `arch` as row
  [WI-1](../arch/interfaces.md#an-implementations-record-says-which-methods-it-inherits-row-wi-1),
  not built: `WrittenTraitImpl::methods` becomes a list of `ImplMethod { name, source }`,
  with `ImplMethodSource::{Written, Inherited}`. One list, so a name outside the method list
  cannot be written. Typecheck's one producer is `prepare_trait_impl`, and this check is the
  one reader of `source`. A macro-written method is `Written`.
- *Cache:* the record is serialized, so the schema steps. Within this build §7.0.8's step
  covers it; later, it needs its own.
- *Considered:* asking the binary, which holds the source form. Typecheck would then depend
  on authored text for a fact it decided itself.

**The message,** at the place in the new default's body where the error is:

> trait `R` cannot take this default: the implementation for `primitives/Bool` inherits
> `present` and could not inherit this one: no impl of trait `main/Sh` for type
> `primitives/Bool`. The trait and its implementations are unchanged. Write `present` in that
> implementation first, or keep a default that it can inherit

- An implementation in another module is named with it: "for `primitives/Bool` in module
  `m`".
- For step 3 the reason is "its type would be `T`, and it has `U`", with the bounds, as §3.5
  prints them.

**Size: medium, not small.** About the size of §3.6: the trial and its scratch table are
new; the check, the drain, the comparison and the walk are there. It needs row WI-1,
which lands first. Cost at run time: only a re-entered trait with live inheritors
pays, one method body for each.

**Grade.** *An accepted trait edit leaves every loaded inheritor able to load:* **measured,**
by the rows. Falsifiers: an accepted edit after which a fresh start refuses an `impl` that
inherits it, or a caller of one; a refused edit whose file, written by hand, loads with the
same method types. *The home stands for the writer:* **asserted.** Falsifier: a body that
checks in the trial and not in the implementation's own module, or the reverse.

| Row | Observes (`dev`, through `check_forms` **with a staging table;** the trait and the implementation published) |
|---|---|
| TI1 | The first four programs of the table: refused, naming the target and the method; the live trait, documentation, method and record unchanged |
| TI2 | The fifth, with and without a caller: refused with both types and the bound. Its twin, a target already `(Box :Sh t)`: accepted |
| TI3 | The implementation in another module: refused, naming it. A default that calls a private helper of the home: accepted |
| TI4 | Twins: every inheritor can take the body; the method is overridden; no implementation: accepted |
| TI5 | Two defaults, one inherited and one overridden: the edit of the overridden one is accepted, of the inherited one refused |
| TI6 | The trait and the `impl` again in one cluster: an override added there, accepted; the bare `impl` again, refused with the `impl`'s own text |
| TI7 | `(pa self)` to another family `(pb self)`, each clause chosen by arity and returning `Int`: accepted where a clause takes the target, refused where none does |
| TI8 | After an accepted edit, the staging table, the other modules' tables, the result, the warnings and the instances equal those of the same edit with no inheritor |
| TI9 | An impl-fixed trait: a default that needs the binding to be `Int`, with a live binding `String` inheriting: refused |
| TI10 | The fact after a restore: not a module row, since a round-trip here would need a new dev-dependency. The backend's serialize test holds the stored form only; no route is known on which a restored record reaches the trial ([below](#a-restored-record-reaches-the-trial)), and the question is with `arch` |
| TI11 | A default that uses a definition of its own cluster, before and after it in the text: accepted |

**Detection proof,** each alone:

| Fault | Fails |
|---|---|
| The check removed | TI1, TI2, TI3, TI7, TI9 |
| Inference alone, without the discharge of bounds | TI1's `Sh` leg |
| Without the ambiguity verdict / without the mints | TI1's third / fourth leg |
| Schemes not compared, or compared without bounds | TI2 |
| Only this module's implementations read | TI3 |
| The writer's module used for resolution | TI3's private helper |
| Every method taken as inherited | TI4's override, TI5 |
| The fact not restored | No leg: no known route reaches the trial with a restored record; with `arch` (WI-1) |
| What the cluster enters again included | TI6's override |
| The trial writes to the cluster's own table | TI8 |
| Run before the last settlement | TI11 |

#### A restored record reaches the trial

S130 evidence delta §13.192 asks whether a writer's record restored from the cache ever reaches the
trial without being rebuilt from source. **No route is known** (S130 evidence delta §13.198, `test`
batch 74).

- *What reading the code suggested.* The trial reads the writer's live table
  (`traits/inheritance.rs::live_inheritors`), and a cache hit installs that table as stored, records
  included (`src/process_form/cache_restore.rs`: `extract_cached_specs`, then
  `enrol_cached_written_impls`). So a writer in a module other than the trait's home, with the edit a
  cluster of the home, looked like a route.
- *What batch 74 found.* `/mod t` recompiles the cache-installed home with its dependents, so `w` is
  rebuilt from source before the edit. The fallback, starting on `t.cl` and importing `w` at the
  prompt, is refused as a circular dependency. The proposed route's falsifier has fired.

| Claim | Grade |
|---|---|
| A cached restart refuses the edit the first session refused | **Measured,** by RT2's cached leg; it holds because `w` is rebuilt |
| A restored record, where it is the one the trial reads, carries the fact | **Asserted, no route known.** Falsifier: a route on which a restored writer record reaches the trial with no rebuild, and an edit refused in the first session is accepted there |

The plant "the fact not restored" has no leg that can redden it. Whether the stored field has a
reader after a restore, and whether it stays, is with `arch` as row WI-1.

*`arch`'s answer:* pending.

**A file reload runs no trial** (S130 evidence delta §13.197, leg k2, green on both binaries). When
`t.cl` is replaced, the watcher re-enters `w` and the entry with `t`, so no live inheritor is left
and the trial does not run; each `impl` is judged by its own entry again. *Grade:* **asserted.**
Falsifier: a replaced file after which a loaded inheritor, in a module that was not re-entered,
holds a body it could not have inherited.

**No module holds an inheritor without an edge to the trait's home,** so a reload of the home
always re-enters it. Writing the `impl` names the trait, and the name resolves in the home whether it
is imported, written qualified, or reached through a module that re-exports it. Each of these records
an edge, and the reload plan follows recorded edges transitively
(`src/session_v4/lifecycle.rs::reload_plan`). No leg follows from this.

### 3.11 A bound is satisfied only where the implementation applies

**In source (S130), not yet accepted** (cell BN1, grade B; older than S130), with
[a written parameter's bound](#a-written-parameters-bound-that-the-signature-does-not-guarantee) (BN2) and
[the cost of one judgement](#the-cost-of-one-judgement) (BN3), which were built after it.
Authority: language §7.3.6, "applicability condition", and §7.8: a selected implementing type
satisfies a bound "including the impl's applicability bounds".

**The fault, as it was.** A bound was judged by the type's constructor alone. Neither the target's
arguments, nor the target's own bounds, nor a binding beside a target that does not fit were
asked. Every row was accepted on `before`, `cranelisp-c36` and `cranelisp-step234`
(2026-12-17), the last two run on `cranelisp-step234` only. `E` is implemented for
`(Box primitives/Int)`, or where the row says so for `(Box :V a)`, with `V` for `Int`:

| Wrongly accepted | Why |
|---|---|
| `(g (Bx true))`, `(defn g [:E x] 5)`; the same for a `fn`, through a generic caller, and in an inherited default | the argument |
| `:E (Bx true)`; a written method's parameter `:E x`, at `(Box Bool)` | the argument |
| `(g (Bx true))`, `g`'s bound `:(E primitives/String)`, the binding being `Int` | the argument does not fit, so the binding is never read |
| `(g (Bx true))` over the target `(Box :V a)`; `(ff (Bx (Bx true)))` over `(impl F (Box :E t) …)` | the target's bound |
| `(g (Pr 1 true))` over `(impl E (P a a) …)` | a repeated variable |
| `(let [f (fn [z] (let [k :V z] 5))] (f "s"))`; `:V (ov 3)`, decided later as a `String` | **a value's bound is judged once, where it stands.** A type still a variable there is never judged again. `V` has no implementation for `String` at all |

*What runs.* A body that calls the bound's method at the failing type is refused: the two types
fail to unify, or the instance meets the missing implementation. So no value of a wrong type
was found. **But a body can run where its implementation does not apply:** over
`(impl E (Box :E a) (defn ee [x] 8))`, with `E` for `Int`, `(ee (Bx (Bx true)))` answers 8 and has no
answer in the language. The target's bound fails one level down, and the mint of `ee` judges it
by the constructor. With a body that uses the bound, `(match x [(Bx v) (ee v)])`, it is refused.
Falsifier of the first sentence: a program of these shapes whose result has the wrong type.

**Where it was.** One step in `traits/dispatch.rs` read the shell and stopped, and three other
sites read the shell by themselves: a value's bound, a candidate's trial and a written method
parameter's bound.

**The repair: one function,** `bound_satisfaction` (`traits/target.rs`), asked by all. A choice
between candidates asks it through `bound_removes_candidate`, which reads only what the order
guarantees.

1. *The implementation,* by the constructor, as now. None, or one the asking module does not see
   ([§3.12](#312-an-implementation-counts-only-where-its-writer-is-imported)): unsatisfied.
2. *The target.* A scalar, a type without parameters and a higher-kinded trait have none to
   read: the key is the whole target, and only the binding is left to judge. Any other target is read as
   [below](#where-the-target-is-read). Its variables are renamed, and it is unified with the
   receiver on a copy of the substitution. It does not fit, or none can be read: unsatisfied.
   **No answer is given by the constructor of a type that has parameters.**
3. *The target's bounds,* each judged by this function at what its variable became. The
   recursion ends, since each step takes a part of the receiver.
4. *The binding,* as now, at the receiver that fits.

- *Undetermined* is the fourth answer, beside satisfied, unsatisfied and another binding. It is
  given where the receiver fits only if one of its own variables is decided:
  `(g (Bx y))`. A caller that skips a variable today skips this too, and the instance judges it.
- *A value's bound that is undetermined where it stands* is recorded with its place, as a
  `fn`'s declared bound is (`CheckState::lambda_bounds`), and judged with those at the end: in
  `check_declared_bounds`, and at the end of an instance's recheck. It still changes no type.
  So is one accepted through an implementation that has not settled, and a written method's
  parameter bound accepted so.
- *Step 1's mark* ("no implementation is consulted", §3.6) then has three readers in place of
  four: bounds and candidate choice are one.

#### Where the target is read

- *An implementation of this cluster:* from one list, `CheckState::cluster_targets`. It holds
  the trait, the constructor, the target and the target's written bounds. An entry is made as
  the shell is staged, and stays until the cluster ends. The written bounds are resolved for
  every entry before the first body is checked, in place of as each group opens
  (`resolve_target_bounds`). When two errors exist, the one reported first may change.
- *Once that implementation has settled* (`settle_held_impl_methods`), the bounds of its
  methods' schemes join the written ones. A body can add a bound to a target's variable, and
  each method then has it: with `(defn ee [x] (match x [(Bx v) (vv v)]))` over `(Box a)`, a
  call of another method of the same implementation at `(Box Bool)` is refused today.
- *A live implementation:* `live_target`, the reading that step 4 built (§3.7), which returns
  with the type the bounds of all the methods' schemes on the target's variables.

*Why a list, and not `PendingImpl`.* A pending record exists only from the end of the
implementation's own bodies. A bound is judged before that too, in one file with no session: in
every body checked before the implementation's. There `live_target` gives nothing, because the
methods are `Life::Declared` or absent.

*Why the entry stays after the publication.* It is not needed there. `settle_held_impl_methods`
has run, so every method of the cluster's implementations is readable, and `live_target`
gives the same target and bounds. (An earlier text said that the methods stay unreadable until the
cluster is published. That is true of definitions and false of these.) Nothing in source drops the
entry. Dropping it would be a step more, with the same verdicts. So the plant "dropped when
the record is published" changes nothing that can be observed; it is withdrawn, and no code goes.

*An acceptance before settlement is provisional; a refusal is final.* Bounds are only added.
So an answer given early is judged again at the end: a value's bound by its record, and a
chosen candidate's by the mint of its use. A contested name cannot be judged again, so its body
waits for the implementation ([typecheck §5.4](typecheck.md#a-contested-name-waits-for-an-implementation-and-joins-no-group)),
and the choice then reads the binding and the bounds of methods already written back.

*After a reload.* **No session reaches an implementation whose target cannot be read.** A
rebuild that empties a writer's table also removes each shell the writer left in another
module (`reset_module_session_state` in `src/session_v4/lifecycle.rs`), and a shell in its
own table goes with the table. The writer may be any module, since there are no orphan rules
(language §7.12). With §3.12 an implementation that counts is in a module that the asking one
imports or depends on, so its writer is settled first. *Without §3.12* this is false: an
unrelated writer can be in the middle of its check, with its shell live and its methods not
yet published, and the answer then depends on time, as IB1's does today. §3.12 removes that. A
failed rebuild locks the prompt. Run on `cranelisp-step234`, 2026-12-17, with the writer as
the trait's home and as the type's: after a save that removes the implementation,
`(g (Bx 1))` is refused; after one that does not compile, `g` is not defined. One
shell can stand without its methods for a moment, that of a refused cluster whose rollback is parked
(row SH-2). It is no implementation, and "unsatisfied" is right for it. So the case is closed
by the function's shape, and not by the argument alone. §3.7's comparison keeps its own reading of
"no prior target", for the same states.

#### The cost of one judgement

**In source (S130), not yet accepted** (cell BN3, grade B, new with BN1's build; S130 evidence delta §13.114).

**The cause.** A target's bounds are judged at its parts, and each asks the bounds of the next
implementation. Nothing remembers an answer. So the work is multiplied at each level by the number
of bounds that fall on *one* part, and grows only where that is two or more at every level.

| Implementations | Bounds on the payload | Growth |
|---|---|---|
| `E` on `(Box :E a)` | `E` | none |
| `E` on `(Box :F a)` and `F` on `(Box :E a)` | one each | none |
| `E` and `F` on `(Box :E a)`, each body calling `ff` on the payload | `E` written and `F` added by the body, in both | doubles |
| `F` on `(Box :F a)` whose body calls `kk`, `K` on `(Box :(K r) a)` whose body calls `ff` | two in `F`; three in `K` while it is in the cluster, where `K` is counted twice, as written and as the method's scheme repeats it with its own `r`; two when it is live | times 2.6; doubles when live |

A target writes one bound for a variable, so the second on one payload comes from a body.
Observed on `cranelisp-bn1`: the third row by a declared bound, by a direct call, by a value's
bound and at a contested name (1.9 s at depth 15 against 0.02 s); the same over a type with two
parameters, 1.0 s at depth 15; the fourth row 3.2 s at depth 12 and more than 60 s at 15. Waiting edges add nothing of their
own: a choice asks the same function, once for each bound of each trial.

**The correction: one judgement keeps what it has accepted.** `judge_bound` and
`target_satisfaction` take one private record, `Judgement`, in place of the bare `Reading`. It is
made by `bound_satisfaction` and by `bound_removes_candidate`, and dropped when they return. It
holds the reading and, for each trait, the types already judged with the verdict of the
*covering*: that the target fits and its bounds hold.

- *The key is the trait and the type, and not the binding.* What a target requires depends on
  the receiver alone. The binding is compared afterwards, on every asking, kept or not; it does not
  recurse. A key with the binding would miss, since a free `r` is a new variable each time.
- *Only "satisfied" and "undetermined" are kept.* Any refusal of a part refuses the whole and ends
  the judgement, so it is never asked twice. **The messages are therefore the same by
  construction:** the order of asking does not change, the first refusal is the same one, and the
  record holds no text.
- *Only a type with arguments is kept.* For any other there is nothing to match.
- The types are compared as they are (`Type` has no hash, and needs none here: a trait's list is as long as
  the type is deep). Public API +0.

**What would make an answer stale, and why nothing does.** An open variable decided, an
implementation of the cluster written back, the group being checked, and the other reading each
change a verdict. The first three are in `CheckState`, which one judgement borrows unchanged; the
reading is one for the whole judgement. A type with an open variable is kept as it
stands after the target has met it, and the verdict depends on nothing else of that meeting.
Another module that publishes during the judgement is now read once for a pair and not many times.

**It does not live longer.** Between two judgements each of the four can change, and an acceptance
before settlement is provisional. Keeping it longer would need a key with all of them. It would save a
factor of the depth in a direct call, below, which no program needs.

**The bound claimed.** For a receiver with `p` different parts that have arguments, and `T` traits
reached, one judgement matches at most `T × p` targets and asks at most `1 + T × p × b` bounds, `b`
being the most bounds of one target. It is linear in the depth. Comparing types makes the time a small power of it.
Where a repeated variable, `(P a a)`, meets open variables, the meeting can make a type that
is not a part of the receiver; it ends, since each such step decides a variable, and no count is
claimed there. *A direct call* mints one instance for each level, and each bound of it is
one judgement, so the whole is quadratic in the depth. Its figures are below.

**The numbers,** for `review`'s program at depth *n*: one judgement of `E` at `(Bx … 3)`.

| Depth | Targets matched, `2n − 1` | Bounds asked, `4n − 1` | Matched before, `2ⁿ − 1` |
|---|---|---|---|
| 4 | 7 | 15 | 15 |
| 8 | 15 | 31 | 255 |
| 16 | 31 | 63 | 65,535 |
| 32 | 63 | 127 | 4,294,967,295 |

The two controls that do not grow match `n` targets and ask `n + 1` bounds, before and after. The program with two parameters,
`E` and `F` each on `(P :E a :E b)` with `ff` called on both payloads, nested on the left over scalars,
matches `2n − 1` and asks `8n − 3`.

*The fourth row of the causes,* one judgement of `F`: `2n − 1` targets matched, wherever the
implementations are. The bounds asked depend on where a target is read. In the cluster, `K`'s target has
its written bound and its method's copy of it, three bounds in all, and `5n − 2` are asked. A live
target is read from its methods alone, so `K` has two, and `4n − 1` are asked. Both are right: a bound asked again
costs one lookup and one comparison of the binding.

| Depth | Matched | Asked, in the cluster | Asked, live | Asked before, in the cluster |
|---|---|---|---|---|
| 4 | 7 | 18 | 15 | 55 |
| 8 | 15 | 38 | 31 | 2,584 |
| 16 | 31 | 78 | 63 | about 5.7 million |
| 32 | 63 | 158 | 127 | about 2.8 × 10¹³ |

*A direct call,* `(ee (Bx … 3))` in `review`'s program: `2n` judgements, before and after, since the record
changes the work of each and not their number. Over all of them, `2(n − 1)²` targets are matched and
`(n − 1)(4n − 2) + 2` bounds asked.

| Depth | Judgements | Matched in all | Asked in all |
|---|---|---|---|
| 8 | 16 | 98 | 212 |
| 32 | 64 | 1,922 | 3,908 |

*Source of the figures.* The numbers "before" and the number of judgements were counted on `cranelisp-bn1`
with a debugger, by calls of `judge_bound`, `target_satisfaction` and `bound_satisfaction`, up to depth 8, and
follow the formulas; those "after" are computed. A whole program with `(g …)` makes one judgement more, of
a scalar, which the tables leave out.

*Not chosen: refuse the shape at the `impl`.* Whether the language does is
[open](#a-body-that-needs-a-bound-the-target-does-not-write), and the correction does not depend on it.

*Grade.* Linear: **measured,** by BS11. No stale answer: **structural,** by the borrow and the
record's life. Same text: **structural** as above, and measured by BS12.

#### A body that needs a bound the target does not write

`(impl W (Box :E a) (defn ww [x] (match x [(Bx v) (ff v)])))` is accepted, and `(ww (Bx true))` is refused
at the call when `Bool` has no `F`. The same holds for a bare `(Box a)`. A definition behaves so
too: `(defn f [:E x] (ff x))` takes the second bound from its body. **Which place is right, the `impl` or the call, is
for the user** ([Q-0094](../../sprints/questions/ruled/Q-0094-a-method-body-that-needs-more-than-its-target-says.md)); this section builds on the present behaviour and settles nothing.

- *For the `impl`:* language §7.3.5 says of a target's variable that "the body must work for every type
  admitted by the target and its constraints". `(Box :E a)` admits a type without `F`. §3.3.2 says that a body
  may use only the interface its written bound provides.
- *For the call:* the one MUST in that paragraph of §7.3.5 refuses a body that *forces the variable to a particular
  type*, which a bound does not. §7.3.6 speaks of "a bound required while checking the
  implementation's bodies", and lets it determine a binding. §7.8.2 gives inferred and written
  constraints one result. §7.1.5 charges what a default's body needs to each implementation.
- *§5.4.5 and §3.3.4 do not decide it.* They judge what a method's signature claims, which is BS10.
- *Refusing at the `impl` would refuse valid programs of today,* and some could not be rewritten: a target
  writes one bound for a variable (`(Box :E :F a)` is a parse error), so an implementation that needs two
  traits of its payload has no spelling. The grammar would have to grow first. In `stdlib/`,
  `examples/` and `user/`, read by eye, each body needs only the bound its target writes.
- *The growing shape would go with it,* for one payload and one written bound. It would return with
  several written bounds. So the record is needed under either answer.

#### The message

Where a shell exists, after §3.7's wording for a use:

> no impl of trait `main/E` for type `(main/Box primitives/Bool)`: it is implemented for
> `(main/Box primitives/Int)`

and for a target's bound: "no impl of trait `main/V` for type `primitives/Bool`, which the
implementation of `main/E` for `(main/Box a)` requires". Each site keeps its place and its own
ending, as "(declared bound of `x` of `g`)".

#### Which verdicts change

The rule for `dev`'s list. A *judged bound* is a bound on a trait, with the type it is judged at
once everything that decides that type is decided. It **fails** when the type is

- F1: a type with parameters, whose implementation's target does not unify with it: an argument
  differs, or a repeated variable would be two types;
- F2: one that fits the target, where a bound of the target fails (by F1, F2, F3 or F4) at
  what its variable became;
- F3: one with no implementation of the trait, or a function type;
- F4: one that fits, where the bound's written binding differs from the implementation's.

| Class | A row is in it exactly when |
|---|---|
| **Accepted, now refused** | It was accepted, and a judged bound fails in one of three ways. **(a)** By F1 or F2, wherever it stands. A bound that the mint of a directly called method judges is one. **(b)** By any of the four, for a *value's* bound whose type was still a variable where it stands. **(c)** By F4, for a *value's* bound or that of a *written method's parameter,* where the implementation is in the same cluster and had not settled when the bound was judged |
| **Ambiguous, now decided** | It was refused as ambiguous at a contested name. Exactly one of the candidates that were viable is left. For each of the others a bound fails by F1, F2 or F4, at the types that candidate gives: one of its own, or one the body already held |
| **Refused, with another text or place** | It was refused, and a bound is now reported first or in §3.11's words; or the one candidate for a contested name is removed by its bound, so that the text says that no candidate matches. Not a changed verdict, and listed apart |

- *Every other F3 and F4 was refused before:* F3 wherever the type is known, since the shells of a
  cluster are staged before any body; F4 at a declared bound, which is judged at the end.
- *(c), an example,* probed with a scalar: `(let [k :(E primitives/String) 3] 5)` is refused below
  `(impl E primitives/Int (defn ee [x] x))` and accepted above it. The binding is not yet decided there,
  and nothing asked again.
- *F4 at a contested name.* The choice reads only the trait today, so `pk` with
  `[:(E primitives/String) x]` is viable at `3` beside another `pk`, and the name is ambiguous (probed). The
  one function asks the binding too. The candidate's binding is instantiated with its trial
  variables first; one that is still a variable removes nothing.
- *No answer becomes another answer.* The function only removes candidates from the viable set. So a
  use with one viable candidate keeps it or is refused, and only an ambiguous use gains an
  answer. A row whose value differs is outside the rule.
- *A contested name may also move to the first class:* its one viable candidate is removed, and
  it is refused with no candidate left.
- *Never in a class:* a program whose bounds are all judged at scalars, at types without
  parameters, or over targets whose arguments are different variables with no bound, written
  or added by a body, where no bound is of shape (b) or (c) or has a binding at a contested name.
- *A direct call of the method* changes only by (a), through a target's bound that itself fails by
  F1 or F2. One whose argument does not fit the target, or whose element has no implementation, is
  refused today, and only its text can change.
- *Programs:* every parameterized target in `stdlib/`, `examples/` and `user/` has variables
  with bounds, `(Option :Display a)`. A use at an element without the bound is refused
  already where the method is called. `dev` runs these trees; none is expected to change.
- *A boundary, unchanged:* `(g x)` in a method of `(impl W (Box t) …)`, where `x` is `(Box t)`, is
  accepted at the `impl` and judged in each instance. So is a value's bound, `(let [k :E x] 5)`. A
  direct `(ee x)` there is refused at the `impl`. A *written parameter's* bound is neither: see next.

#### A written parameter's bound that the signature does not guarantee

**In source (S130), not yet accepted.** Cell BN2, grade C, older than S130 (S130 evidence delta §13.113).

`(impl W (Box t) (defn ww [:E x] 5))`, with `E` for `(Box primitives/Int)` only, was accepted, and
`(ww (Bx true))` answered 5. The annotation is false at that call and no step said so: the `impl` took
*undetermined* for an acceptance, and an instance does not judge a written parameter again. The same
held with `E2` for `(Box :E a)` and the target `(Box t)`, where `E2` gets its bound from the form or
from a body (probed on `cranelisp-step234` and `cranelisp-bn1`). No wrong answer follows: `W` does
apply there, and a body that uses the bound is judged at its use.

*The rule is already [§3.3.4](#334-bounds-with-a-binding-inference-and-settlement)'s:* a bound on
a method's parameter must be one that the signature guarantees, and one that it lacks is
nonconformance. A bare variable without the bound, and a type with no implementation at all, are
refused so today. A type that has the bound only for some of its instances is the third case. It
is refused **at the `impl`**, in the present words, exactly:

> parameter `x` is annotated with trait `main/E`, which its type (main/Box a) is not known to implement here

with the trait by its full name in backticks, and the type as a message prints it, **without**
backticks. That is the text a type with no implementation already has. *Not chosen: judge it in each
instance.* The call would be refused for a target that the implementation claims whole (language §7.3.5).

*A small repair is owed: the prefix.* A refusal at the form begins "impl of trait `W` for `main/Box`: method
`ww` does not conform: ". One at settlement does not, so one program has two texts: at `(Box Bool)`,
with `E` for a `(Box a)` whose body adds `:V`, the prefix is there when `E`'s `impl` stands first and
missing when it stands last (run on `cranelisp-bn3`). That is not intended, and older than BN2, since BN1
judges a parameter at the end too. `RecordedBound::MethodParameter` is to carry the method's `ImplMethodIdentity`, and
its refusal to go through `impl_conformance_error`. About ten lines, text only, grade D, in step 11 of the
[order](typecheck.md#12-designed-changes-not-yet-in-source). Until then a test of this refusal compares the text from
"parameter" on, so that the repair does not redden it; afterwards the whole text, the prefix included.

*Mechanism.*

1. The judgement at the form refuses what is unsatisfied, as now. It records everything else as
   `RecordedBound::MethodParameter`, with the bounds that the signature's variables hold at that
   moment.
2. At settlement the recorded bounds are in force for that one judgement, and a variable that
   holds the bound satisfies it, with an equal binding where there is one. So `(impl W (Box :E t) …)`
   with `[:E2 x]` stays accepted.
3. What is still undetermined there is refused. It cannot be refused at the form: the
   type may hold the binding that the bodies are still to fix, and a body may still add a bound.

In `traits/impl_check.rs`, `program/finalize.rs` and `bound_is_guaranteed` in `traits/target.rs`. Public API +0; no
cache step beyond §3.11's. No program in the repository's trees has the shape. The verdict
class is *accepted, now refused*, a fourth shape **(d)**: undetermined, for a written method's
parameter. No row of `dev`'s list or of the supplement has it.

**Sessions.** A stored module may now be refused, so it needs a cache step: 50 covers it while
uncommitted (§7.0.8). 50 does not separate two uncommitted builds, whose `BUILD_ID` is one, so a
cache written by `cranelisp-step234` **is** restored by the new binary. The cache cell's stored cache is
therefore made by `cranelisp-before` (schema 48), which has the same fault. No new lock at
the prompt: a later `impl` only adds, and §3.5 keeps the type and the bounds of a live one.

**Size, as built.** `traits/target.rs` has the function, the readings of a target and `impl_shell`.
The waiting edges are 142 added lines in `program/order.rs`, 30 of them comment or blank, and 75 in
`program/register.rs`. The sixty lines first given here were an estimate that counted the edges alone; the rest is
the split of a component, the record of which implementations a group may read, and the question a
contested spelling is asked. Each is in the design of typecheck §5.4, and none is excess. Public API +0.

**Place: before step 1** of the [order](typecheck.md#12-designed-changes-not-yet-in-source). It
rests on step 4 and gives step 1 one reader fewer. It was built
before §3.12, which waits for Q-0093: until then its step 1 finds any enrolled implementation.

**Grade.** *A bound holds only where an implementation applies:* **measured,** by the rows.

*Every site asks the one function:* **structural outside `traits/`.** `impl_shell` becomes
private to `traits/target.rs`, beside `live_target` and `bound_satisfaction`, which moves there.
The cost is small: after the repair no reader outside `traits/` is left, since `infer.rs` and
`candidate_selection.rs` call the function. Two questions leave the module, both visible in
`traits/` only:

| Question | Answer | Who asks |
|---|---|---|
| `prior_target` | the live target and its writer | §3.7's comparison |
| `implementation_writer` | the module that holds the methods, if the implementation counts (§3.12) | the selection of a method (`try_resolve_trait_method`), `impl_binding_in` |
| `enrolled_writer` | the same, without asking whether it counts | `implementation_method_type`, which compares a given implementation with its trait's default |

Each of the last three goes on to read the method or the record there, and a use at a type that
does not fit is refused by that. *Inside `traits/` it is* **asserted,** for those three:
a caller could take the presence of a writer for satisfaction. Falsifier: another caller of
either. A read of the trait's home by a hand-written key compiles too, and is a defect by
typecheck §9.1.1. `get_implementing_types_in_module` and its variants name implementing types for messages and tests;
a verdict taken from one is the same falsifier.

| Row | Observes (`traits/target/tests.rs`) |
|---|---|
| BS1 | Each row of the table, with the implementation in this cluster before and after the use, in an earlier cluster and in another module: refused, with the whole message and the place. Its twin at a type that fits: accepted |
| BS2 | The sites: a definition, a clause, a `fn`, a value, a written method's parameter, a mint from a generic caller, an inherited default |
| BS3 | Target bounds: one level, two levels, `(Box (Box Int))` accepted and `(Box (Box Bool))` refused; two bounds on one variable, one written and one that a body adds, since the grammar has one written bound for a variable, each failing alone; a bound that only one method's body adds, judged at another method's use, with the implementation in this cluster and live; a bound with a binding, `(Box :(K primitives/Int) a)`. A direct call, `(ee (Bx (Bx true)))` with a constant body, through `E` itself and through another trait: refused; `(ee (Bx (Bx 3)))`: accepted |
| BS4 | Bindings: `(E primitives/Int)` at `(Box Bool)`, refused for the target; `(E primitives/String)` at `(Box Int)`, refused for the binding, with its present text. A value's bound and a written parameter's, with the implementation before and after in the cluster, over `(Box a)` and over a scalar: one verdict |
| BS5 | Undetermined: `(defn k [y] (g (Bx y)))` accepted, `(k 3)` accepted, `(k true)` refused; `(P a a)` at `(P y z)` |
| BS6 | A value's bound: decided later in the body, in the drain, and in an instance: refused, and its twin accepted. One never decided stays with the ambiguity verdict |
| BS7 | Two imported functions of one name whose **results** differ, `(defn pk [:E x] 1)` and `(defn pk [x] "two")`, since two that differ in bounds alone overlap and are refused at the import. Their use fits both results, as `(which (pk …))` over a family `which`, so that the bound alone decides. `E` fails: the second's value. Both hold: ambiguous. Both bounded, and one fails, each way round: the other's value. Both fail: refused, with no candidate. The failure by F1, F2 and F4. The implementation in another module, and in this cluster before and after the use: one verdict, by the waiting edge of typecheck §5.4 (rows WE1 to WE7). With an undetermined receiver both stay |
| BS8 | Controls, as before: a target `(Box a)`, a scalar, a type without parameters, a higher-kinded trait. Not a control: the writer's table emptied by hand and its shell left, which is refused |
| BS9 | The three moments of a cluster, each with the implementation in it: a value's bound in a body checked before the implementation's, between its bodies and the publication, and at `check_declared_bounds` and a mint: refused, and the twin accepted. The same where only a body adds the failing bound |
| BS10 (BN2; `traits/target/tests/parameter.rs`) | A written parameter's bound at a target that does not guarantee it: `[:E x]` at `(Box t)` with `E` for `(Box Int)`, and `[:E2 x]` with `E2` for `(Box :E a)` and for a `(Box a)` whose body adds `E`, the `impl` of `E2` before and after: refused at the parameter's `impl`, used or not. Accepted: `E2` for any `(Box a)`; the target `(Box :E t)` in each order; a bound with a binding that the target's own bound gives. With another binding: refused |
| BS11 (BN3; `traits/target/tests/cost.rs`) | The numbers of [the table](#the-cost-of-one-judgement), matched and asked, at depths 4, 8, 16 and 32 in rising order, so that a plant stops at 4: `review`'s program, with the implementations live and in this cluster, and in the choice's reading; the two controls; two parameters; the fourth row of the causes. The number of judgements of a direct call, at depths 8 and 32. The other counts are of one judgement, kept in its `Judgement` under `cfg(test)` |
| BS12 (BN3; the same file) | Through a part judged before: `true` innermost refused at depths 4 and 16, with today's whole text; a part that has `E` and lacks `F`, and two different parts under one trait, the second failing: refused; one part asked for `K` with two bindings, the second another: refused for the binding; an open part asked twice: undetermined |

*Detection proof,* each alone: the target not matched (BS1, BS2); its bounds not judged (BS3); the
bounds of the first method alone (BS3's one-method leg); the recursion by constructor (BS3's two
levels); the binding read before the target (BS4); undetermined taken as unsatisfied (BS6 and
BS7, as run by `dev`), and as satisfied (BS5's refused leg); an entry of the cluster's list made only when the
record is (BS9); a provisional acceptance not judged again (BS9's last leg; BS4's late legs); the mint of a
direct call left on the constructor (BS3's direct call); a candidate's binding not asked, and
asked without its trial variables (BS7); an unreadable target
answered by the constructor (BS8); the recorded value bound dropped at either place (BS6); each of the three readers put back
to the shell (BS2, BS7); variables compared without renaming (BS5's `(P a a)`). For BS10: undetermined accepted at settlement;
the held bounds not recorded (its `(Box :E t)` leg).
For the record: never read (BS11 alone); keyed without the trait, and without the type (BS12); the
binding not compared when a part is already kept (BS12); "undetermined" kept as satisfied (BS12); kept in
`CheckState` past its judgement (BS9's leg where a body adds the bound).

### 3.12 An implementation counts only where its writer is imported

**Designed S130; not in source** (cell IB1, grade B; older than S130). Cause, rule and the
binary's half: [binary design §37](../int/s130-src-defects.md#37-a-call-sees-every-implementation-that-is-loaded-ib1).
Authority: language §8.6.7. **The rule is with the user as Q-0093;** this is the design for
answer A. Under B every writer is the trait's or the type's home, so this section goes and
§3.11 stands.

**The fault.** The key of an implementation is its trait and its type, so whatever is loaded is
found. On `cranelisp-step234`, 2026-12-17, with the implementation in `p` and the use in `q`, which does
not import `p`, each of these is accepted when the entry imports `p` first, and refused when it
imports `q` first:

- a call; a generic function's bound; a value's bound;
- **a value's bound that only an instance decides,** `(defn f [z] (let [a :T z] 5))` at `(f 3)`,
  with `f` in `q` or in a third module;
- an inherited default, `(deftrait W (ww [self] (tt self)))`.

**The one place.** One private read in `traits/target.rs`, the shell of an implementation *that
counts*. As built, `judge_bound` and `implementation_writer` each call `impl_shell`; both call the new read
instead. The selection of a method and the reading of a binding go through `implementation_writer`. `prior_target`
and `enrolled_writer` (new, for `implementation_method_type`) stay on `impl_shell`. So the
sites are §3.11's sites, with no list of their own. One judgement asks one set throughout, so its
record of accepted parts (§3.11) needs no new key.

1. The writer is `N`, the trait's home or the type's home: it counts. `N` is the module being
   checked (`CheckState::write_module`, not `current_module`, which a body from elsewhere
   switches).
2. Otherwise it counts when the passed set holds it: `ImportClosure::holds`
   ([row IB-1](../arch/interfaces.md#a-check-is-told-its-modules-import-closure-row-ib-1)), the
   import closure of `N`.

`check_forms` and `instantiate_demands` both take the set, as `arch` amended the row, and put it in the
environment. No case admits every writer, so no path can be without a set. What is not judged, below, is a mark that
the check of an instance sets on its `CheckState`.

| Text | Judged |
|---|---|
| `N`'s own source, with the mint of each use written there | yes |
| The copy of an inherited default, in an implementation of `N` | **yes, by `N`'s set.** No implementation is consulted at the `deftrait` (§3.6), so the copy is the first place. A module that imports the trait has the closure of the trait's home in its own |
| The body of an instance, and the mints it asks for | **no.** Its home need not import the implementation, and the use has judged the bounds |
| A *value's* bound that only an instance decides | **yes, by `N`'s set.** It is no bound of the function, so the use has not judged it |

*How the last two rows are told apart.* An instance is checked from its template's tree, where a
value annotation looks the same in both. The template's check left a type on the annotated expression
(`Expr::inferred_type`). Closed there, as in `:T 3`, the template's own module judged the bound, and the instance does
not ask the set. With a variable there, or with none recorded, it asks. `dev` confirmed by reading, 2026-12-18, that the stored
tree has the type for a definition compiled now, restored or typed. IV3's third leg and IV4 hold the two sides.

- *The present substitution is not applied to that type:* its variables are the template's, and a
  number may mean another variable here.
- *In one cluster* a template is read before its annotations are final, so a type may still be missing.
  Then the instance asks, harmlessly: the template's module is `N` itself.
- *A type that is open in a part only,* `(let [a :T (Bx z)] 5)`, asks too, even where the template's module
  accepted it for every `z` through an `(impl T (Bx a) …)`. Accepted as part of the first boundary below. *Not
  chosen: keep the verdict of the template's check* and ask only where it was undetermined. That needs a stored
  fact for each annotation, for a program that one import cures.

*The last row* is the bound "that only an instance discovers", and the probe shows it order-dependent.
The type comes from the use, so it is judged as a declared bound is: with `(defn g [:T x] 5)`, `N` must
also see the implementation to call `(g 3)`. It changes the verdict on the use and never the
instance's body, so each module still gets the same body. A choice between candidates is not left to an
instance: `(defn u [x] (pk x))` over two candidates of different types is refused at the
definition, and `(pk (Bx x))` is decided there by type (probed).

*Two boundaries of rule A,* each refused in every order, with the import as the cure. In both `N`
reaches the other module by a written path alone, and that module imports the writer:
`(f/f 3)`, where `f` holds a value's bound whose type has a variable in `f`'s own check, the whole type
or a part of it (accepted in both orders today); and
`(impl t/T …)`, where an inherited default uses an implementation from a third module.

*When one instance is held by no module* (planned for S131), a second module would reuse the
instance and not judge the last row; that design must keep such bounds as a fact of the template.

*Not judged:* coherence and §3.7's comparison, publication, §3.5, §3.6 and §3.10, which concern
implementations as such.

**The message** is one fixed text, in place of "no impl of trait t/T for type Int":

> no impl of trait t/T for type Int in `q` or in what it imports

- `q` is `N`. Every site with that phrase has the new one, and so has a value's bound in its own
  wording. §3.11's texts are for an implementation that counts, and never show another.
- **It does not name the module to import.** The compiler knows `p` only if something else has
  loaded it, so the text of one program would change with the order of loading, which IB1's cell
  refuses ("with one text"). The text is the same when no module has an implementation.

**Which verdicts change.** §3.11's rule gains one failure, **F5**: an implementation is enrolled
and its writer does not count.

- *Accepted, now refused:* a bound, a call or a binding meets F5. Most such programs were
  refused in another order.
- *Ambiguous, now decided:* as in §3.11, with F5 beside F1, F2 and F4. Candidates are only removed,
  so no answer becomes another.
- *Another text:* every refusal with "no impl of trait".
- *Never:* a program whose implementations are each in the trait's or the type's home or in the
  module that uses them.

`dev` lists the modules under `tests/` that have an implementation in a third module before the build;
binary design found none in `stdlib/`, `examples/` and `exemplar/`.

**Size.** On top of §3.11 as built, about 70 to 100 lines, with the type `ImportClosure`. Public API:
typecheck +3 and 2 changed, as approved. One build with the binary's half; its baseline is the binary with BN2 and BN3. No cache step of its own (§7.0.8).

**Grade.** *A verdict does not depend on the order of loading:* **measured,** by the rows.
*Every judged read asks:* as in §3.11, structural outside `traits/`. *No caller leaves the
set out:* structural, by the argument. Falsifiers: a program whose verdict or text
changes when its imports are exchanged; a valid use refused in an instance.

| Row | Observes (`dev`; each with the writer loaded and not loaded, which gives one verdict and one text) |
|---|---|
| IV1 | A call, a method chosen by its result, a declared bound, a `fn`'s, a value's, a written method's parameter, a binding: refused. Twin, the import added: accepted |
| IV2 | The writer is `N`, the trait's home, the type's home: accepted with an empty set |
| IV3 | The instance: `(f 3)` whose home imports the trait only, and `N` sees the writer: accepted. Through a second generic function: accepted. A body whose own text uses an implementation that its home imports, reached by `N` by a path only: accepted |
| IV4 | A value's bound decided in an instance, with `f` in `N` and in a third module: the writer outside the set, refused; inside, accepted. `N` reaching `f` by a path only: refused, for `:T z` and for `:T (Bx z)` with an implementation on `(Bx a)`; with the import of the writer: accepted |
| IV5 | An inherited default, `(tt self)` and `(tt 3)`: the writer outside the set, refused, at the place §4.2 gives; inside, accepted |
| IV6 | BS7's two candidates, one bound failing by F5: the other is chosen |
| IV7 | A target's bound whose implementation has a writer that does not count: refused, and the twin accepted |
| IV8 | Coherence, a duplicate and §3.10 with a writer that does not count: as before |
| IV9 | `instantiate_demands` after a redefinition: the instances of IV3 are made again. A redefined generic that gains a value's bound, with the writer outside the set: refused for the saved use; inside, accepted |

*Detection proof,* each alone: the set not asked (IV1); asked in `try_resolve_trait_method` only
(IV1's bounds); the writer compared with `current_module` (IV2, in a default's copy); an instance's body judged
(IV3's third leg); its late value bounds not judged (IV4); a default's copy not judged (IV5); a
mint of own source not judged (IV1's declared bound); the recursion unjudged (IV7); coherence judged (IV8).

## 4. Default methods

- A default body is the declaration's parsed body (`TraitMethodKind::Default`).
- For each default the impl omits, `generate_default_methods` mints the mangled
  name (§3.1) and returns a `Defn` with a copy of that body. A method the impl
  provides wins.
- **Each copy is a new set of nodes** ([§4.2](#42-an-inherited-copy-has-its-own-node-identity)).
- A default's body is checked in its implementation's step 8 (§3), and the generated
  definition is registered after the last binding group with the written methods
  (`typecheck.md` §5.2 item 2). After that they are ordinary definitions.
- **An inherited body's names resolve in the trait's home** (`spec/07-traits.md`
  §7.1.5, `spec/08-modules.md` §8.6): the
  body is written there, whichever module implements the trait. It is checked with
  the home as its resolution scope and the implementing module as its write target,
  the split a cross-module recheck uses
  ([monomorphisation §3.7](monomorphisation.md#37-cross-module-body-recheck-scoping)
  fact 1). So a default calling its home's `pick` reaches the home's `pick` whether
  or not the implementing module imports it, and never captures, or is captured
  by, a `pick` the implementing module defines: an overload is keyed by its
  canonical identity under the scope switch (`infer.rs::scoped_overload_key`).
- **Its calls demand instances like any body's.** The monomorphisation harvest scans
  the single-signature implementation-method bodies, written and inherited, beside
  the source program's definitions (`program/finalize.rs`), so a default calling a
  generic definition of its home mints that instance in the implementing module.
- Higher-kinded traits have no default methods (§2 step 3).

### 4.1 Undefined names in a default body are refused at the declaration

**Requirement.** `spec/07-traits.md` §7.1.5 as ruled at S127-Q6: an undefined name
in a default body is an error at the declaration, reported once the trait's module or
REPL turn completes, whether the default is inherited, overridden or never
implemented. Later definitions of the same cluster count; a later REPL turn's do not.

**Where it runs.** `traits/default_names.rs::check_default_body_names`, called by
`program/register.rs::register_cluster` after Pass 1's tier 4, when every registration
of the cluster is complete and before any body is checked (`typecheck.md` §5 item 1,
tier 5). It checks definedness only: typing stays per implementation, in step 8 (§3).
Because it runs inside registration, its refusal takes Pass 1's error exit, which
abandons every staged shell through the cluster frame (§3 step 8, SH-1).

**What it reads.**

- The default bodies of the cluster's own trait declarations, from their installed
  records, in form order and then method order. The cluster's module is the trait's
  home, so names resolve where the body is written (§4).
- Each body's module-scope references, from `program/order.rs::free_references`, the
  walk the dependency order uses, so binders scope identically in both: parameters,
  `let` and `ParBind` in sequence, lambda parameters, match-arm binders. A reference
  is a free value (`Reference::Value`) or the constructor a pattern names
  (`Reference::Constructor`), which is a reference and never a binder (spec §6.2.1).
- A value reference is classified by `infer.rs::classify_free_value`, which returns a
  `FreeValue`: a dotted member, a contested spelling, a declared scheme, an overload
  family, a refusal, undefined, or a load gap. `infer_var` acts on the same call, so
  the decision is made once and inference and this check cannot disagree on it
  (Principle 24).
- A constructor reference is classified by `infer.rs::classify_pattern_constructor`,
  which returns defined, undefined or a gap. It decides before any scrutinee is
  typed, by `check_constructor_pattern`'s rules: a dotted or qualified name resolves
  alone; a bare name is defined when it resolves to a constructor, has constructor
  candidates, or names a constructor of some type in scope, which a scrutinee of that
  type would select. That last arm reads `scrutinee_constructor`, the lookup
  inference uses once the scrutinee is typed.

**Outcome.**

- The first undefined name is a located `TypeError` at the name's own span, naming
  the name, the trait and the method. It is reported once, at the declaration; an
  inheriting `impl` is never checked before it, so no second report arises.
- A gap from either classifier is recorded on `state.pending_gap`, so the error lifts
  to `CheckError::Gap` and the cluster retries after the load (`typecheck.md` §7.3),
  rather than refusing.
- A contested spelling, a refusal (a rejected dotted parent, a private name) and a
  found name are not undefined here; inference reports them where it meets them.

**The constructor classification over-approximates "defined".** Without a scrutinee
type, a bare constructor name counts as defined if any type in scope has a
constructor of that name. A pattern whose scrutinee is of another type is therefore
passed here and refused by inference when an `impl` inherits the default: reported
at the impl, not at the declaration. It never refuses a name inference would accept.
Grade: asserted. Falsifier: a constructor name this check refuses that inference
resolves at an inheriting impl.

**Known limitation: the constructor's span is derived.** The types AST's
`Pattern::Constructor` carries the pattern's span, not its name's. `free_references`
derives the name's span: the pattern's start for a bare nullary pattern, one past the
`(` for a parenthesised one (which the parser builds only with at least one binder),
and the written length. Whitespace or a comment after the `(` shifts the reported
column; the message and the refusal are unaffected.

- **Exact fix, for `arch`:** `cranelisp_types::Pattern::Constructor` gains a
  `name_span: Span` field, filled by the frontend's AST builder from the name's
  token, and `free_references` reads it. That adds a field to a public variant of
  `cranelisp-types` and changes `cranelisp-frontend`'s producer, so it crosses the
  inter-crate public-API gate. Typecheck's side is one line.

### 4.2 An inherited copy has its own node identity

**The fault (S127 evidence delta §19.68).** Two impls in one cluster that both
inherit a default each receive a copy of the template body. The copies kept the
template's source spans, and inside a cluster a span is a node's identity: every
check-time record is keyed by it — `MethodResolutions` (`resolved_calls`,
`var_refs`, `apply_refs`, `pattern_ctors`), `expr_types`, the pending overload
and auto-curry items, and the late-callee harvest that filters by a body's spans.
Two copies therefore shared one record, and the last writer won: an earlier
concrete copy called the later impl's sibling, failing at codegen or answering
wrongly. A parametric copy is rechecked per instance in isolated tables, which is
why none was a victim.

**The rule: a producer that copies nodes into a cluster gives every copy fresh
identity.** This is the project's existing rule for synthesised nodes (frontend
invariant 4, `next_synthetic_span`; `tests/AGENTS.md` class `node-span-collision`
is classed at the node producer). So the fix is at the producer, not in the
tables:

- `generate_default_methods` re-spans each copy as it makes it: every span in
  the copied body — every expression node, pattern, match arm, binding and
  annotation — takes a fresh span from `cranelisp_frontend::next_synthetic_span`,
  the one session allocator. No second allocator is added.
- The re-span walk destructures every `Expr` and `Pattern` variant without `..`,
  so a span-bearing field added later fails to compile until the walk covers it.
  Completeness is then structural, not reviewed.
- Binder provenance needs nothing extra: inference derives each `VarRef::Local`'s
  binding span from the copy it checks, so references and binders stay paired.

**Every span-keyed table is separated by the same act.** Because the copies no
longer share any span, `expr_types` (qa's untested hazard), the resolution
carriers, the pending drain items, the ownership sites and the late-callee
filter all hold one fact per copy, with no per-table change and no change of key.
Changing the key instead — `(body, span)` — was considered and not chosen: it
touches every table, and `MethodResolutions` is `cranelisp-types`' public
struct, so it would cross the public-API gate for a fault one producer causes.

**Diagnostics keep the template's position.** A copy's spans mean nothing in the
source. `generate_default_methods` records each fresh span against the template
span it replaced, in a crate-private map on `CheckState`. At `check_forms`' error
exit (`form.rs::lift_error`, and the test driver's exit), a located error or
warning whose span is a copy span is relocated to its template span, so a
type error inside an inherited default is still reported where the default is
written, with the implementation and method named as §7.1.5 requires. The
S127-Q6 declaration check (§4.1) and the dependency order read the template,
not the copies, and are unaffected.

**A default from another text is placed at the `impl`.** *Designed S130; not in source*
(cell TL2, grade D, older than S130). The template span belongs to the text that holds the
trait. When that is not this cluster's, the span is read against the wrong text, as in
[§7.0.10](#7010-a-refusal-in-a-body-from-another-text).

- *Rule.* `generate_default_methods` records each fresh span against the template span if
  the cluster's written table declares the trait, and otherwise against the `impl` form's
  span. The test is §7.0.10's, asked of the trait's home and name. The relocation at the
  exit is unchanged, so errors and warnings are both placed.
- The message already names the trait, the target and the method.
- *Rows* (`dev`): DC1, an imported trait's default, and one from an earlier turn **with a
  staging table,** refused at the `impl` form, where the default's offsets fall inside
  another form. DC2, control: a trait of this cluster, at its default. DC3: a warning in
  an inherited copy from an imported trait, at the `impl` form.
- *Proof:* the template span always recorded fails DC1 and DC3; the `impl` form always
  recorded fails DC2; modules compared instead of the table fails DC1's earlier turn.
- *Grade:* measured. Public API +0; no cache step.

**What else a user can meet.** The published body of an inherited method carries
copy spans, as a macro expansion's does; a consumer that locates by span (a
backend error) shows a synthetic position. No consumer treats these spans as
`Span::SYNTHETIC`: that value is `0..0`, and the allocator never issues it, so
the strict builder's all-local verdict for a synthetic span is not granted
(`design/typecheck/non-concrete-producer-obligations.md` §3.2 is unchanged).

**A concrete impl's inherited copy is a real caller.** With its own nodes, the
copy in a concrete implementation is checked, harvested and minted like any
concrete body, so the calls it makes demand instances. Before, a collision could
hide those demands. A default that calls another method at a growing type, such as
`(deep [x] (size (Yep x)))`, inherited by `Int`, now instantiates `size` at
`(Opt Int)`. Through a growing re-entry that meets the instantiation depth limit
of `spec/03-types.md` §3.10, which is the language's answer for a reached
non-terminating instantiation. The module fixture
`crates/cranelisp-typecheck/src/traits/impl_check/tests.rs::reentry_shapes_check_at_template_time_without_a_caller`
tests template-time checking with no caller, so its `Int` impl writes its own
`deep`; with an inherited copy it would have a caller.

**Not changed.** Public API: +0; `next_synthetic_span` is already public and
typecheck already depends on `cranelisp-frontend`. No cross-crate contract moves.

**For `sprint` and `arch`: the cache.** A module cached before the fix may hold
the wrong callee in compiled code, and the cache has no way to know. The fix must
ride a `CACHE_SCHEMA_VERSION` step (S127's one backend step, if it lands after
this fix; otherwise its own), as OV-1's does.

**Falsifier and evidence.** Falsifier: two nodes of one cluster's checked bodies
with one span. `dev`'s module test, red first, in `traits/impl_check/tests.rs`:
two concrete impls inheriting one default in one cluster, whose callee records at
the call differ (each names its own impl's sibling), and whose copies share no
span. A second module cell for `expr_types`: a default whose local's type
differs by impl (`Int`, `String`), each copy's recorded type its own. A
relocation cell: a type error inside an inherited copy is located at the
template's span. `qa`'s e2e cells are §19.68's; probes 1, 3 and 4 must turn, or
the mechanism is wrong (§19.68's refutation).

## 5. Core traits

- **Ordinary source.** The core traits and their primitive impls (`Num`, `Eq`,
  `Ord`, `Display` and others) are standard-library source under `stdlib/`. They
  are checked through `check_forms` like any user module, with no special
  registration path. The optional-prelude principle holds: typecheck needs no
  trait to exist, and no decision reads a trait's or method's spelling or home
  to treat it specially (§7 step 5).
- **Test world.** In-crate tests build a synthetic world through the same
  `register_trait_decl` seam and the `register_cluster` path for `impl`
  (`checker/test_support.rs`, `program/test_support.rs`). `builtins.rs` is
  test-only.

## 6. Constrained polymorphism

A function is constrained-polymorphic when its generalised scheme carries
constraints: `(defn add [x y] (+ x y))` has the scheme
`∀a:Num. (Fn [a a] a)`. It is a template, and its concrete bodies come from
monomorphisation (`typecheck.md` §9.2–§9.3).

`Scheme.constraints` maps quantified variable ids to the traits they must
implement. Constraints propagate in three stages:

- **Instantiation.** `instantiate_constrained` maps each quantified variable to a
  fresh one and records the fresh variable's traits in `active_constraints`.
- **Unification** binds variables in the substitution. It does not move
  constraints.
- **Generalisation.** `generalize` resolves each `active_constraints` entry
  through the substitution. A constraint recorded on `X`, where `X` resolves to a
  quantified `Y`, attaches to `Y`. The per-trait lists are deduplicated, because
  several variables can resolve onto one.

### Detection

- **Eager.** When a binding group closes, its generalisation decides each
  member's state, and every scheme, constrained or not, is written back
  (`inference.md` §3). A constrained definition is also recorded as constrained, and `detect_constrained_fns`
  later reads its `Life::Template { kind: TemplateKind::Constrained }` state
  from the table rather than a parallel marker. The variant holds no copy of the
  bounds ([§3.3.4](#334-bounds-with-a-binding-inference-and-settlement)).
- **Final.** Finalize regeneralises every definition after all bodies. A
  definition whose final scheme has no constraints, because later call sites
  pinned its variables, settles concrete (`monomorphisation.md` §3.3 step 1).
- **Re-resolution.** The cluster's drain retries the uses that their own body
  left unresolved ([§7.0.3](#703-a-dispatch-that-waits-on-the-drain-is-settled-by-it)).

## 7. Method resolution

`try_resolve_trait_method` runs in `infer_apply`. It returns a `PendingDispatch`:
either a resolved `ResolvedCall` recorded at the `Apply` span, or nothing, in
which case resolution is deferred.

1. **Owning trait and home.** Resolve the method's record (§1.4). A name that is
   not a trait method is not dispatched here.
2. **Dispatch type** (S127, defect 1076; spec §7.1.1, §7.1.4).
   - **Conventional method.** The dispatch type is what the method's own
     scheme binds its receiver to at this call. The receiver is the variable the
     record names ([§3.3.1](#331-declaration)), never the variable found by its
     bound, because a method may bound a second variable by its own trait
     ([§3.3.5](#335-bounds-on-caller-chosen-method-variables-act-0985-ruling-a)).
     The occurrence rule (§2) guarantees it occurs. Match the scheme
     against the settled call: the argument types present, paired position
     by position, plus the call's recorded result type. Read the binding of
     the receiver. One rule covers `self` in any parameter, nested
     inside a parameter (`(Option self)`), and in the result only. Pairing
     only the arguments present keeps an auto-curried partial call correct.
     If the receiver is still unbound, the call defers.
   - **Higher-kinded method.** The index is the canonical declaration's
     `hkt_param_index`, which every stored higher-kinded method carries
     (`hkt.md` §4 item 4).
   - Nothing else selects the position: there is no default to argument 0,
     no separate return-type arm, and no bare-name scan of visible
     declarations. `hkt_param_idx_for_method` and the declaration scan behind
     it are deleted, which closes ACT-1001 P-2.
   - **One reader.** `traits/dispatch.rs::self_binding` returns the binding.
     Dispatch reads it, and so does the ambiguity backstop's return-dispatch
     reading (`method_return_dispatch_type`), which matches `self` in the
     recorded result wherever it occurs: for `(make [] (Fn [self] primitives/Int))`,
     a call annotated `:(Fn [primitives/Bool] primitives/Int)` dispatches to the
     `Bool` implementation and the backstop agrees.
   - Considered: the first parameter written exactly `self`. Rejected; it
     still dispatches wrongly when `self` occurs only nested or only in the
     result.
3. **Receiver identity.** Take the identity of the resolved dispatch type
   (typecheck §9.1.1). A scalar or an ADT has one; if the type is a variable
   or a function type, the call defers.
4. **Impl lookup at the trait's home.** Probe the shell key for that identity
   (§1.3). A concrete type with no impl produces the located error
   `no impl of trait <FQ trait> for type <FQ type>`.
5. **No primitive short-circuit** (S127, defect 1103). Every trait method
   dispatches to its implementation's body. No trait is known to the
   compiler (§5; spec §7.5, §7.7), so no table may replace an implementation
   with a primitive by any key: a key on spellings captured a user's own
   `Num`, and a key on the standard library's canonical home would privilege
   a module by name (Principle 19). `primitive_for_trait_method` and its
   caller are deleted. The standard library's implementations call the
   primitives in their bodies, so results are unchanged; the cost is one call
   per operator. `PendingDispatch::Builtin` remains for direct primitive references.
   - **The cost is measured and accepted.** `dev` measured operator dispatch at
     about three times slower on a 50-million-iteration loop: a constant
     factor. `arch` records it, with its re-entry trigger and the recovery (a
     lowering at the boundary that inlines an implementation method whose body
     is a single primitive call, chosen by the body's shape and never by a
     name), in the [performance backlog §6](../arch/backlog/performance.md#6--trait-method-dispatch-to-a-primitives-impl)
     (Principle 27).
   - A warm cache holds code compiled with the old substitution, so this
     change rides S127's one step of `cranelisp_backend::cache::CACHE_SCHEMA_VERSION`,
     a backend constant.
6. **Otherwise** build `ResolvedCall::TraitMethod`:
   - the trait: its canonical name at its home;
   - the implementing type: the receiver identity from step 3;
   - the mangled symbol (§3.1);
   - `impl_module`, read from the shell that step 4 returned. Consumers read it
     and never re-derive it.

**Result refinement from the selected implementation.** A default method with an
unannotated result leaves only a fresh variable on the trait's carrier, so the
selected implementation is the one source of its type (spec §7.1.5). Every use
that selects an implementation is refined from the selected method's scheme,
whichever path selects it
([§7.0.2](#702-every-dispatch-is-refined-where-it-settles)).

**Deferred resolution.** A use whose dispatch type is still a variable has no
entry. `unresolved_trait_uses` finds each one in a body, as a saturated call or a
value, and `retry_trait_uses` retries it at its reference's recorded type,
without inferring again. `settle_body_work` does this until the body settles.
What still waits joins `CheckState::waiting_trait_uses`, which the cluster's
drain settles (§7.0.3). A use left in a template body resolves when an instance
is rechecked.

### 7.0.1 Dispatch roots at the method's home (spec §7.11.2)

Importing a method without its trait is enough to dispatch it. A method
reference carries its trait's canonical identity, and that identity names the
trait's home, so every step above roots at that home and none re-resolves a
bare trait name in the caller's scope:

- the impl lookup (the keyed probe, typecheck §9.1.1);
- the `FQTraitName` in the resolved call;
- the dispatch type, read from the resolved method's own scheme and
  declaration (§7 step 2);
- constraint verification during monomorphisation (`verify_constraints`).

The dispatch type follows the same rule: its identity comes from the type and
is never re-resolved in any scope. An ADT argument supplies its own
`FQTypeName`, so a same-named type elsewhere cannot capture its dispatch. A
scalar's identity is in `primitives` (typecheck §9.1.1).

The same rule has three consequences:

- **Diagnostics name the owning trait** even when it is out of scope (spec
  §7.11.2(c)), because the trait is on the record.
- **Declaring an impl still needs a resolvable trait reference** (spec
  §7.11.2(d)). Slot-1 resolution (§3) is a different seam, and importing a
  method does not license a bare `(impl T …)`.
- **Two same-named imported methods are candidates** (spec §7.11.2(b)). Use-site
  selection settles which one a use denotes before dispatch (§1.4). Import order
  never selects a method.

A resolution product that carries FQ identity must not be narrowed to a bare
name past its seam: resolve once, then carry the identity (Principle 24).

### 7.0.2 Every dispatch is refined where it settles

In source (defect PA1, [S130 evidence delta §13.3](../../tests/plan/s130-evidence-delta.md#133-intake-two-leads-from-typecheck-design)).
Selection and refinement are one step: `program/callees.rs::settle_dispatch` takes
the trait method's type at the use and unifies it with the selected method's,
before it yields a resolution. A use cannot then hold a resolution and an
unrelated result type.

**What goes wrong without it.** With `(deftrait Z (zz [self] 7))` and
`(impl Z primitives/Int)`, an unrefined result is a free variable that the
context fills. Where nothing fills it, a valid program is refused as ambiguous.
Where the context fills it wrongly, **the program is accepted and reads an
integer as a string pointer**: it aborts. Observed with `--run` before the change,
2026-12-16, with `use-str` taking a `:primitives/String`:

| Use | Seam that selects | Result unconstrained | Passed to `use-str` |
|---|---|---|---|
| `(zz 3)` | `infer_apply`, saturated | Accepted | Refused, correctly |
| `((m 3) 4)`, or `(m 3)` bound by `let` | `infer_apply`, auto-curry branch | Refused | **Aborts** |
| `((z2 1) 3)`, receiver supplied later | `resolve_auto_curry` | Refused | **Aborts** |
| `(let [r (zz x)] …)`, `x` fixed later in the body | The body's retry | Refused | **Aborts** |
| `(let [g m] (g 3 4))`, `(ap zz 3)` | The body's retry | Refused | **Aborts** |
| A contested name, receiver fixed after the replay | The body's retry | Refused | **Aborts** |
| `(b1 self)` in a default, `b1` a default declared after it | `infer_apply`, saturated; the selected method has no scheme yet | Refused at the caller | **Aborts** |

A method whose trait declares the result is correct in every row, because its
carrier already holds the type.

**The step.** `settle_dispatch(state, use, callee type, dispatch)` is fallible:

1. Find the selected method's type (below).
2. Compare parameter counts. **Unequal counts are a located internal error.** An
   implementation method with another count is refused at the implementation
   before its body is checked (`check_impl_method_with_sig`), so no program
   reaches it, and a silent skip would hide one that did. Falsifier: an
   implementation accepted with a parameter count other than its trait method's.
3. Unify the whole function type with the trait method's type at the use: every
   parameter, then the result. A failure is an ordinary type error at the use.
4. Record the carrier and return the resolution, as today.

Each seam passes the type it already holds:

| Seam | The trait method's type at the use |
|---|---|
| `infer_apply`, saturated | The callee's type, after the call unified with it |
| `infer_apply`, auto-curry branch | The callee's type, after the applied arguments unified; the entry then holds the settled resolution |
| `resolve_auto_curry` | The entry's callee type. The drain is fallible and propagates a dispatch error |
| `retry_trait_uses`, a call or a value | The reference's recorded type |
| `replay_selected_candidate` | The candidate's instantiated type |

- **The partial call needs its full type.** Its own type,
  `(Fn [remaining…] r)`, omits the applied parameters. The entry's callee type
  shares `r` and the remaining parameters, so refining it refines the closure.
- **When.** At the first seam that can select. `settle_body_work` runs the late
  seams before the body is generalised and repeats while the substitution
  changes, so a refined result can select the next dispatch and no refined
  variable has been quantified. A closed curry left for the finalize drain has
  its whole callee type withheld ([inference §3](inference.md#3-generalisation-and-instantiation)),
  result included; the drain refines it before the withheld set clears and the
  obligations discharge.
- **The drain selects from the recorded carrier,** through
  `try_resolve_trait_method_from_carrier`, as the other late seams do, not by the
  written name in the current module (Principle 24). Its builtin fallback for a
  name that is no trait method stays.
- **The selected scheme is a use, so it is instantiated** (`instantiate_use`).
  The use never binds the method's own variables. Step 8 (§3) settles a held
  method as `generalize(apply(subst, declared type))` and relies on this: a use
  that unified the stored scheme directly would settle the method at the caller's
  type. A withheld variable of a held method is copied, with its obligation.
- **A use inside a generic definition** selects nothing until an instance is
  rechecked. The recheck runs the same seams and refines there.

**A selected method always has a type.** The selected method may have no checked
scheme yet, when it is in the binding group being checked: a sibling default declared later,
a cycle of methods, or the method itself.

- **An implementation's bodies are checked callee-first.** The edges are the ones
  [typecheck §5.4](typecheck.md#54-dependency-order-and-binding-groups-condition-54)
  already reads, from a body to the methods of its own trait that it names,
  ordered by the same algorithm; ties keep declaration order. So an acyclic
  sibling is settled before it is used, and `(a1 [self] (b1 self))` before
  `(b1 [self] 7)` answers as it does in the other order.
- **A cycle reads the declared type.** When a group opens, every method of its
  implementations has its declared type recorded on `CheckState`: its signature at
  the target, with a fresh result variable where none is written. The entry goes
  when the method's scheme is written back. A use of an unchecked method reads
  this record: the receiver and the method's own variables are renamed, and an
  undecided result variable is copied. At the method's own instance the copy rejoins the
  result, so the body that decides it and every use agree
  ([§7.0.11](#7011-what-a-binding-group-shares-stays-undecided-while-it-is-open)
  rule 6).
- **An undecided result is not quantified.** The variable joins the cluster's
  withheld set, so a method whose type reaches it is held for the settlement
  point by step 8 item 3, unchanged.
- **The record is read before the table.** When an implementation is entered
  again at the REPL, the table still holds the method being replaced, and its
  scheme must not refine a use of the new one.
- **Neither present is a located internal error,** not a skip.

**Considered and not chosen.**

- *Refining in the drain alone.* It answers `((m 3) 4)` and leaves the deferred
  call, the value use and the sibling default accepted at a wrong type.
- *Inferring the default's result once, at the trait,* in place of this step. When this was
  designed a result could depend on the implementation. Now that it cannot, §3.8 reads it for a bounded caller.
- *Requiring an annotated result.* Normative. The user has since ruled it for a default whose
  result the trait does not determine
  ([§2](#the-trait-determines-what-a-default-returns)).
- *Copying, with an obligation, for a use in the method's own cycle.* Not chosen then:
  `(a1 [self] (Some (a1 self)))` would pass, its copy never meeting the infinite type.
  **Now chosen** (§7.0.11 rule 6): an own use at the same target unifies its copy, which
  meets it.

**Boundary: a generic caller's result.** `(defn gen [x] (zz x))` has the scheme
`(Fn [a] b)` with `Z` on `a`. A scheme cannot say that `b` follows the
implementation, so `(gen 3)` alone is refused as ambiguous, and
`(primitives/add-i64 1 (gen 3))` is accepted. Where `zz`'s **default** fixes the result,
that refusal is wrong
([§3.8](#38-a-caller-that-does-not-know-the-receiver-reads-what-the-default-fixes)). Accepting a wrong type is not
possible: the instance's recheck refuses `(use-str (gen 3))`. This design does
not change it.

**Grade.** *No use holds a resolution without its refinement:* **structural**:
`PendingDispatch`'s contents are private to `program/callees.rs`, which defines
`settle_dispatch`, so no seam can unpack one itself; **measured** by the
rows. Falsifier: a `ResolvedCall::TraitMethod` recorded for a use by any other
route.

**Public API:** +0; `ResolvedCall` is unchanged. **Cache:** no stored shape
changes, but a module cached before can hold a wrongly typed use, so the change
took `CACHE_SCHEMA_VERSION` 49 (§7.0.5).

**Module rows** (`dev`, through `check_forms`, beside the `infer.rs` and
`traits/impl_check` cells). The world has `T` and `Z` above, `z2` with an
`Int` parameter before its receiver, `use-str`, and an override of `zz` at
`String` that returns its receiver. `T`'s second parameter is annotated
(`(m [self :primitives/Int y] …)`): a bare one would be another `self`
(spec §7.1).

| Row | Observes |
|---|---|
| RR1 | Each seam of the table settles: a definition of each use has the result `Int` in its **published scheme**, with nothing else constraining it. The partial call's closure is `(Fn [primitives/Int] primitives/Int)` |
| RR2 | Each seam of the table with the result passed to `use-str` is refused at the use, as a mismatch of `String` and `Int` |
| RR3 | The override: each seam at a `String` receiver gives `String`. So the type comes from the selected implementation, not the default |
| RR4 | Generic receiver: an inherited default and an override that returns the content of `(Box a)`, at every seam (§7.0.5), give `Int` at `(Box Int)`; two uses at two receivers in one body do not narrow each other or the method's published scheme |
| RR5 | Siblings: the calling default declared first and declared last give one answer; `(use-str (b1 self))` is refused in both orders, naming the implementation and the method |
| RR6 | Cycles: two defaults that call each other, with and without a conflicting use, and a default that calls itself. The conflict is refused; the others settle at `Int` |
| RR7 | A second turn that enters the implementation again with another result type refines from the new method, in a cycle and outside one |
| RR8 | A use in a generic definition: its instance at `Int` is refused when the context needs `String`, for a saturated call, a value use and a partial call |
| RR9 | Controls: a declared-result trait at every seam, a curried plain function, a curried builtin and a local that shadows the method are unchanged |
| RR10 | `settle_dispatch` driven with a selected method of another parameter count, and with none, is a located internal error for each |

**Detection proof**, in the same change-set. Each removal must fail the rows
named, and RR9 must stay green throughout:

- the unification removed from `settle_dispatch`: RR1 and RR2 at every seam;
- any one seam restored to its own unpacking: that seam's legs only;
- declaration order restored inside an implementation: RR5's first-declared leg;
- the declared-type record not read: RR6's conflict leg;
- the table read before the record: RR7's cycle leg;
- `instantiate_use` replaced by the stored scheme: RR4's two-receiver leg.

**For `qa`.** Cell PA1 holds the valid partial call. The wrong acceptances need
cells of their own under `--run`, `--link` and at the REPL, one per row of the
first table: refused, with no abort. A refusal cell is not satisfied by an
"ambiguous" error, which is the other failure without the refinement.

### 7.0.3 A dispatch that waits on the drain is settled by it

In source (IE1, [S130 evidence delta §13.11](../../tests/plan/s130-evidence-delta.md#1311-an-unannotated-defaults-result-is-unchecked-away-from-a-direct-call)).
The cluster's drain is one fixed point over every kind of waiting work:
overloaded calls, trait-method uses, partial calls and use obligations. A
receiver that an overloaded call decides is therefore known before the drain
ends, and its method is selected there. The faults of the drain as built, with
their correction, are [§7.0.7](#707-what-the-drain-discharges-and-when-it-mints).

**What goes wrong without it.** Suppose finalize retries waiting trait calls once,
before `ov`'s clause is selected. `(dd (ov 3))`, with `ov` a two-clause function,
then types correctly and is never dispatched. The `Apply` keeps
`ApplyRef::ViaCallee`, and the callee reference still names the trait's declaration, which is not a function. Probes that fix
the mechanism, under `--run` before the change, 2026-12-16:

| Program | Result | What it shows |
|---|---|---|
| `(dd (ov 3))`, `(dd (g))` with `g` returning `(ov 3)`, `(if false (ov 3) (zed))` with a result-dispatched `zed` | Internal error | The retry is too early for a saturated call |
| `(ap dd (ov 3))`, `(let [g dd] (g (ov 3)))` | Internal error | The same for a value use |
| `((ee 1) (ov 3))` | 3 | The auto-curry drain runs after the overloads, and retries |
| `(defn f [x] (dd (ov 3)))`, then `(f true)` | 3 | An instance's recheck repeats its passes until nothing changes |
| The same use inside an implementation method or a family clause | Internal error | The one retry also skips implementation bodies |
| `(ov (zz (ov 3)))` | "ambiguous call" | One overload pass cannot wait for a dispatch |
| `(defn h [] (zz (ov 3)))` at the REPL | Displayed `(Fn [] a)` | The undecided result was quantified |

The last row is unsound with an unannotated default: a caller may take that `a`
as a `String`, and `(use-str (h))` then aborts (exit 134). §7.0.2's refinement refuses it in
the instance's recheck; withholding the result (below) gives `h` its type.

**The waiting uses are recorded.** When a body settles, each trait-method use in
it that has no resolution joins one list on `CheckState`,
`waiting_trait_uses`: its name, its reference's span and its *site*, where the
resolution is recorded. The site is the `Apply` of a call, or the reference
itself of a value, so no separate kind is kept and no step asks for one. Its
carrier and type are the ones recorded at the reference. A partial call is
already recorded as a pending curry. Every body kind records through the same
seam, so a definition, a clause, an inherited default and a written method are
alike. There is no other retry after a body settles.

**The drain.** `drain_and_discharge` repeats one round while it makes progress:

1. Each overloaded call whose clause is selectable is selected, self-calls first
   as today ([monomorphisation §11.3.1](monomorphisation.md#1131-two-drain-passes)).
   A call that more than one clause can still take waits. A call that no clause
   can take is refused at once, since more information cannot help it.
2. Each waiting trait-method use and partial call is retried through
   `settle_dispatch`, which refines it (§7.0.2). "No impl" is a located error.
3. When a round decides nothing, the next use obligation is discharged, callee
   first ([inference §3](inference.md#3-generalisation-and-instantiation)), and
   the rounds resume: a copy's discharge can be what fixes a receiver.

When nothing is left to do, an overloaded call still waiting is the ambiguity it
is today. A trait-method use still waiting belongs to a generic template, or to
the ambiguity scan and the unresolved-dispatch signal
([monomorphisation §4](monomorphisation.md#4-the-ambiguity-backstop)); both run
after the drain already. The withheld set clears after the last discharge. Each
productive step removes an item, so the drain ends.

- **An instance's recheck runs the same rounds.** `settle_body_work` under the
  isolated scope calls them instead of its own sequence, so a nested
  `(ov (zz (ov 3)))` settles in both places. No body kind has a private order.
- **What the drain decides is withheld.** `queued_drain_work` also admits a
  waiting trait-method use whose type reaches a withheld variable: its variables,
  less the body's parameter variables, join the set, repeated until none is
  added. Reaching a withheld variable is the condition, so
  `(defn make [] (zed))`, whose result is the caller's choice, stays polymorphic.
- **A method holding such a use is held** for the settlement point, because the
  overloaded call that it waits on is already drain work (§3 step 8).
- **A failure in an implementation's body** is that method's nonconformance, as
  an overload failure there is.
- **No monomorphisation window moves or is added.** Both still follow the drain.

**Not chosen:** a second retry after the overloads. It answers `(dd (ov 3))` and
leaves `(ov (zz (ov 3)))`, `(dd (g))` and the quantified result.

**Grade.** *No trait-method use that the cluster determines reaches code
generation unselected:* **measured** by the rows. Falsifier: an `Apply` or value
reference in a published concrete body whose carrier names a trait's method
declaration.

| Row | Observes (`dev`, through `check_forms`) |
|---|---|
| DR1 | Each failing program of the table settles: the use's carrier names the implementation, and the definition's published scheme is concrete |
| DR2 | The use in a definition, a clause, a written method, an inherited default and an instance; each alone, so one skipped body kind fails one leg |
| DR3 | Chains in both directions: overload to dispatch to overload, and through one and two intermediate definitions, forms in either order |
| DR4 | `(defn h [] (zz (ov 3)))` publishes `(Fn [] primitives/Int)`; a caller passing `(h)` to `use-str` is refused at the use. The refusal is the type mismatch of `String` and `Int`, and is not "ambiguous" |
| DR5 | `(defn make [] (zed))` stays polymorphic beside an unrelated overloaded call in its cluster, and beside one in its own body |
| DR6 | An overloaded result with no implementation is refused as "no impl", at the call; a truly ambiguous overloaded call keeps its message and location |
| DR7 | Controls: the two programs of the table that answer 3 |

**Detection proof:** one overload pass without the rounds fails DR3; one retry before the overloads,
in place of the list, fails DR2's method legs; obligations discharged only at the
end fail DR3's intermediate-definition legs; the withheld addition removed fails
DR4; every waiting use withheld fails DR5.

### 7.0.4 A dispatched template used as a function

In source (IE2, same record). A generic implementation's method is a template
with no slot. A use of it as a value, or as a partial call, must reach a concrete
instance. The two fail for different reasons, and both are typecheck's:

| Use | Without the change | Evidence |
|---|---|---|
| `(ap dd (Bx 3))`, `(let [g dd] (g (Bx 3)))` | **No instance is demanded.** The value collectors read the reference's `var_refs` verdict, which names the trait's declaration. The selected template is in the dispatch verdict at the same span, which they do not read | No instance of `dd` for `Box` appears in the code dump. A direct `(dd (Bx 3))` beside it, which mints that instance, does not help |
| `((ee 1) (Bx 3))` | **The instance is made and not used.** `record_instance_dispatch` points the curry's target at it but copies the inner resolution, which still names the template; the wrapper calls the inner one | The instance is in the code dump, and the program still fails |

**The value use.** One reader answers "which template does this function value
name": the dispatch verdict at the reference if there is one, else its `var_refs`
verdict. The cluster's collector (`try_collect_parametric_fn_value`) and the
instance's (`function_value_successors`) both use it, with the
`dispatch_template` predicate the saturated call uses. The demand, the minting
and the instance's home are then those of any generic function value.

**The redirect.** Once minted, the reference is an ordinary function value: its
`var_refs` verdict names the instance, and its trait resolution and dispatch
verdict are **removed, from the maps and from the node**. The node matters.
Annotation only ever adds a resolution, and a body annotated earlier, a cloned
template's included, already carries the old one, which the backend reads first.
The cluster scan and the instance step use one value-redirect writer, as calls
use `record_instance_dispatch`.

**The partial call.** `record_instance_dispatch` replaces a curry's inner
resolution, when there is one, by the same instance `SigDispatch` it writes for a
saturated call. The backend's wrapper then takes the curry's own keyed target,
as it does for a curried constrained function today. An absent inner resolution
stays absent.

- **No backend change,** and no change to what a `ResolvedCall` variant means:
  `TraitMethod` still names the implementation's own method.
- **A concrete implementation's method** is not a template, so nothing is
  demanded and its resolution is untouched.
- **Bounds are judged at the mint,** as for a saturated call, so
  `(ap dd (Some NS))` is refused where `(dd (Some NS))` is.

**Grade.** *No published concrete body uses a template as a function:*
**measured** by the rows. The backend's refusal remains the backstop. Falsifier:
a concrete view holding a resolution or verdict whose target is a
`Life::Template`.

| Row | Observes (`dev`, through `check_forms`) |
|---|---|
| TV1 | Value use: an argument, a `let`, an `if` branch, and a function that takes the method as its parameter. Each reference names the concrete instance and holds no trait resolution |
| TV2 | Partial use, immediate and with the receiver supplied later: target, dispatch verdict and inner resolution name one instance |
| TV3 | TV1 and TV2 in a clause, a written method, an inherited default, and inside an instance whose template resolved the method before it was cloned (`(defn lift [x] (ap dd (Bx x)))`) and after (`(defn lift [x] (ap dd x))`) |
| TV4 | A direct call, a value use and a partial call of one method at one type share one instance |
| TV5 | An implementation in another module; a bounded implementation target, accepted, and refused as "no impl" located at the value reference, or at the partial call, as a saturated call is refused at the call; a higher-kinded method as a value and partially applied |
| TV6 | Two value uses of one method at two content types reach two instances |
| TV7 | Controls: a concrete implementation's method as a value and partially applied, a generic function value, and a curried constrained function are unchanged |

**Detection proof:** the collectors reading `var_refs` alone fail TV1; either
collector alone left so fails its TV3 leg; the resolution removed from the maps
and not the node fails TV3's clone leg; the inner resolution copied fails TV2.

### 7.0.5 Shared effects

§7.0.2, §7.0.3 and §7.0.4 depend on each other.

- §7.0.2 makes the drain fallible, and §7.0.3's rounds let one refined result fix
  the next receiver. §7.0.3's fourth failing row needs §7.0.2.
- §7.0.2 sends every value and partial use through one step, and with §7.0.4 in
  place **RR4 runs at every seam**, not at saturated calls only.
- The three took one `CACHE_SCHEMA_VERSION` step, 49: an entry written before can
  hold a scheme such as `h`'s. The public API is +0 for each.

### 7.0.6 Selection reads the method's type at the use

**Built, not yet accepted (2026-12-17),** in `traits/dispatch.rs` and
`program/finalize/ambiguity.rs`. Every seam gives selection the same type that it gives
`settle_dispatch` (§7.0.2): the trait method's type at the use. `self_binding`
matches the whole declared scheme against that type, parameters and result
together, and reads the receiver. It takes no argument list and looks up no
result by span.

**What goes wrong without it.** `self_binding` pairs the arguments with the
parameters, then pairs the declared result with the type recorded at the use's
**span**. That type is the result only for a saturated call. For a value it is
the whole function type, and for a partial call it is the closure's. Observed
with `--run` before the build, 2026-12-16, with `(zed [] self)`,
`(kk [:primitives/Int a :primitives/Int b] self)` and
`(pp [:primitives/Int n] (Fn [self] primitives/Int))`, each implemented for `Int`
and `String`:

| Use | Result | Cause |
|---|---|---|
| `(let [f zed] (add-i64 (f) 1))`; `(call0 zed)`; `zed` annotated `:(Fn [] primitives/Int)` | Internal error, no GOT slot | `self` is paired with `(Fn [] Int)`, which is no receiver |
| `(add-i64 ((kk 1) 2) 1)`, or `(kk 1)` bound by `let` | Internal error, carrier contradiction | `self` is paired with `(Fn [Int] Int)` |
| `((ap pp 3) "abcd")` | **A valid program is refused**: `String` against `Int` | The declared `(Fn [self] Int)` is paired with the method's own type `(Fn [Int] …)`, so `self` is read as the **argument's** `Int` and the wrong implementation is selected |
| `(let [f pp] (let [g (f 3)] 1))` | Accepted, at `Int` | The same misreading fixes a receiver that nothing determines |

Before §7.0.2, the third row ran `Int`'s method on a string. The refinement
turned that into a refusal; it does not make the selection right.

**The change.**

- **One input.** `try_resolve_trait_method` and its selected and carrier forms
  take the callee type of the `DispatchUse`. The saturated call, the partial
  call, the candidate replay, the retry and the auto-curry drain already hold it.
- **One match.** `bind_var(receiver, declared scheme, type at the use)` gives the
  receiver. A use has instantiated the scheme once, so every occurrence of
  `self` agrees and the first decides. A receiver that is still a variable
  waits, as now.
- **A partial call** reads the parameters not yet supplied and the result too, so
  a receiver fixed by either is found at once or by the drain.
- **A higher-kinded method** takes the parameter at its recorded index from the
  same type.
- **The ambiguity scan** (`method_return_dispatch_type`) reads the type recorded
  at the callee reference, through the same function. Dispatch and the scan
  cannot then disagree, and neither reads a result by span.

**A wrongly typed use is refused.** The receiver is now what the use's own type
puts at `self`, so the selected implementation is that type's: "no impl" if there
is none. `settle_dispatch` then unifies the whole type, so a use that fixes its
result twice is an ordinary mismatch at the use. `(use-str (call0 zed))` with
only an `Int` implementation is "no impl of trait … for type
`primitives/String`". A receiver that nothing fixes is refused as ambiguous.

**Not chosen:** recording the result separately for a value use. It repairs two
rows and leaves two readers that each seam must keep in step.

**Grade.** *Selection cannot read a type that is not the method's at the use:*
**structural**, since selection has no span to look one up with; **measured** by
the rows. Falsifier: a receiver read from any type but the callee's.
**Public API:** +0. **Cache:** §7.0.8.

| Row | Observes (`dev`, through `check_forms`) |
|---|---|
| RS1 | `zed` as a value: bound, passed, in an `if` branch, annotated, and inside an instance. The reference names the `Int` implementation, and the definition publishes `Int` |
| RS2 | `zed`, `kk` and `(opt [:primitives/Int n] (primitives/Option self))` at `String`: the same uses name the `String` implementation, so the type decides and not the only implementation |
| RS3 | `kk` applied to one argument: immediate, bound, and passed to a function |
| RS4 | `pp` as a value at `String` and at `Int`, each naming its own implementation; the wrong-selection program of the table is accepted |
| RS5 | Refusals, for a value and a partial call: no implementation is "no impl"; a result used as `String` and as `Int` is their mismatch; each is located at the use and is neither "ambiguous" nor internal |
| RS6 | A receiver that nothing fixes, for `zed`, `kk` and `pp`, is refused as ambiguous |
| RS7 | A receiver that the drain decides: `(let [f zed] (if false (ov 3) (f)))`, and the same for `kk` |
| RS8 | A generic implementation, `(impl R (Box a))`: the value and the partial use name its instance (§7.0.4) |
| RS9 | Controls: receivers in a parameter, nested in one, and in the result of a saturated call; a higher-kinded method as a call, a value and a partial call |

**Wrongly typed twins.** Each accepting leg of RS1 to RS4, RS7 and RS8 has a twin:
the same program with its result used at another type. The twin is refused at the
use, naming both types. It is not accepted, not "ambiguous" and not internal.

**Detection proof.** Red first: RS1 to RS4, RS6's `pp` leg, RS7 and RS8. Run on
the built tree:

| Fault | Fails |
|---|---|
| The result read from the use's span | RS1 to RS8 |
| The receiver read from the parameters alone | Every row but RS6 |
| The ambiguity scan left on the span | The scan's own cells: `pinned_return_dispatch_is_admitted_for_every_spelling`, `backstop_reads_the_self_binding_nested_in_the_result` |
| A value's implementation selected and not settled | RS4, RS7, RS8 and RS9 |
| A value's dispatch settled without refining its type | The refinement rows of §7.0.2: RR1 to RR4, RR8 and RR10 |

RS5 is not evidence for `settle_dispatch`. Its refusals come before settlement:
"no impl" from selection, and two result types from ordinary inference.

### 7.0.7 What the drain discharges, and when it mints

**Built, not yet accepted (2026-12-17),** in `program/drain.rs`, `unify.rs`,
`register/multi_sig.rs` and `traits/monomorphise.rs`. The section corrects §7.0.3 as
first built. Two rules replace every choice by position:

- **A settled variable is never bound.** Once a scheme quantifies a variable, or
  a discharge renames it, unification treats it as rigid. A decision taken too
  early can then only refuse a program, never accept a wrong one.
- **Every step takes a set chosen by a property,** never the first of a list.

#### The faults

Under `--run`, 2026-12-16, before the build. The world has `Z` with `(zz [self] 7)`, `B` with
`(bb [self] (Bx (zed)))`, `D` with a declared `Int` result, each implemented for
`Int`; `ov` over `Int` and `Bool`; `ov1` with the clauses `([:(Box Int) x] 1)` and
`([:String x] "s")`; `pick` with the clauses `([:Int x] x)` and
`([:Int x :Int y] y)`; and `look`, a function whose parameter is bounded by
`:(Lookup e)`, with `Lookup` implemented for `Int` and fixed to `Int`.

| | Program | Result | Before §7.0.3 |
|---|---|---|---|
| 1 | `(defn c2 [] (bb (ov 3)))`, `(defn d [] (ov1 (c2)))`, `(use-str (d))` | **Accepted; aborts, exit 134** | Refused, "ambiguous call" |
| 2 | `(defn ovz ([:Int n] (bb (ov 3))) ([:Bool n] 4))`, with `(ovz 1)` matched as a `(Box Int)` | Internal error | 5 |
| 3 | `ovz` with `(zz (ov 3))`, `(defn ovg ([:Int n x] (add-i64 (ovz 1) 1)) …)`, `(ovg 1 5)` | Refused as ambiguous | 8 |
| 4 | `(defn f [x] (pick x))`, `(use-str (f 3))` | **Accepted; aborts, exit 134** | The same |
| 5 | `(defn f [x] (let [a (pick x)] (Bx x)))`, with `(f "abc")` matched as a `(Box String)` | **Accepted**, though `f` takes an `Int` | The same |
| 6 | A written method whose own variable `b` is `y`'s type, and whose body holds `(pick y)`, used at `String` | **Accepted**; the direct `(add-i64 y 0)` is refused | The same |
| 7 | `(defn h [] (dd (look (ov 3))))`; `(look (ov 3))` as `h`'s result | Refused as ambiguous; `(dd (look 3))` is accepted | The same |

- **Row 1: an obligation is discharged by list order.** `d`'s result waits with
  `(c2)`'s copy in one overloaded call, and dispatching `bb` adds a third
  obligation behind that copy. When a waiting item reaches every owner,
  `discharge_next_obligation` takes the first in the list, `d`'s. Its users get a
  fresh variable, and `d`'s result is decided afterwards.
- **Rows 2 and 3: an instance is made never, or too early.** A clause call waits
  while the clause's type holds a variable that it does not quantify, and is
  dropped if the drain leaves that variable free. A clause that is ready is
  minted at once, while a clause that its body calls is undecided.
- **Rows 4 to 6: a parameter is quantified before the drain decides it.**
  [Inference §3](inference.md#3-generalisation-and-instantiation) withholds only
  what a *closed* item reaches. An *open* item, one that shares a variable with
  the parameters, can bind that variable in the drain, after the scheme was
  published. This is older than §7.0.3.
- **Row 7: a bound is normalised after the drain.** An impl-fixed bound decides its
  binding when its receiver is decided. `normalise_bounds` runs when a dispatch
  succeeds and once after the drain, so its decision reaches no waiting item and
  no copy.

#### What is undecided

**The withheld set holds whatever an overloaded call can still decide,** the
body's parameters included. The closed and open distinction goes.

- *Reach* connects variables. Two variables are connected when one waiting item
  holds both, or one impl-fixed bound joins them as receiver and binding. A
  waiting item is an overloaded call, typed or not, a trait-method use, or a held
  curry. Reach is the closure of that relation.
- At each group's close, and at each method's, the reach of every overloaded call
  in its body joins the set. So does the reach of a closed curry and of a variable
  already in the set, as now. A bound or a trait-method use alone adds nothing, so
  `(defn make [] (zed))` and `look` stay polymorphic.
- **A self-call also holds the variables of each clause that it can still select,**
  because it unifies with the clause and does not copy it (spec §5.1.2). A clause's
  variables are therefore settled only when the drain first types an external call
  with it. A later clause may still pin an earlier one.
- **A rigid variable is not withheld.** An implementation's target variables and a
  method's own variables cannot be decided. They stay rigid for the rest of the
  cluster, not only while their body is checked, so row 6 is that method's
  nonconformance, as the direct form is. **No use is needed:** the drain of the
  cluster that holds the implementation refuses it, so an implementation alone in
  its turn is refused in that turn. Rigidity is judged before the settled rule, so
  the error is the rigid variable's and not the internal one.
- **A bounded parameter of a definition or a lambda is rigid for its own items.**
  `(defn f [:D x] (add-i64 x 0))` is refused (spec §3.3.2), and so is
  `(defn f [:D x] (pick x))`. Otherwise `pick` narrows `x` to `Int` in the drain, and
  a use at `String` settled together with `f` reads the string as an integer: a wrong
  result. Each waiting item therefore keeps the rigid variables in force where it was
  written (`CheckState::rigid_at`), and is decided under them too. *Item* covers all
  the drain's work: an overloaded call, a trait-method use, a partial call, an
  obligation and a bound. Two shapes have no overloaded call on `x` itself:
  `(defn f [:D x] (keep x (late)))`, where `keep` gives both parameters one type and
  `late`'s copied result becomes `Int`; and `(defn f [:D x] (cv (ov 3) x))`, where the
  receiver's implementation fixes the binding that `x` has. They are not kept rigid for the whole cluster, as a method's are:
  applying a lambda in place, or a use in the same recursive group, may fix them.
  Such a variable is not withheld on that item's account.
- An ambiguous overloaded call on a parameter is refused at the call, as now.
- **What the bodies of an open group share is undecided too:** an impl-fixed binding,
  and the variables of a definition in a cycle with an implementation. As built, the set
  omits them; [§7.0.11](#7011-what-a-binding-group-shares-stays-undecided-while-it-is-open) adds them.

#### Settled variables

**One private type holds the cluster's substitution and its settled variables
together,** so neither can be used without the other. `cranelisp_types::Subst` is a
map that anyone may insert into, so `CheckState::subst` becomes a crate-private
`ClusterSubst`, defined in `unify.rs`, with both fields private to that module:

| Operation | Visibility and effect |
|---|---|
| Read | `Deref` to `Subst`, for `apply`. There is no `DerefMut` and no accessor that returns `&mut` |
| Unify | The one way to bind. It refuses to bind a settled variable, beside the rigid ones its caller passes. The `insert` stays private to `bind_var` |
| Quantify | Generalises a type, and settles the variables it quantifies, before it returns the scheme. `generalize_withholding` calls it. `quantify_bindings` extends a scheme by the variables that only its bindings hold, and settles them |
| Rename for a discharge | Returns the fresh renaming of the owner's variables, and settles them, in one call |
| Trial and restore | A trial is a clone, which carries its settled set. A state is replaced only by such a value. Nothing builds one from a plain `Subst`. A clause's mint restores the value it started from, so what it settled of its own goes with it |

- No caller fills the settled set, and no function takes one variable out.
- A flexible variable still binds **to** a settled one.
- **A clause is not quantified while a later clause of its family is unchecked:** its
  variables are withheld from its own generalisation, since a later self-call may
  pin them. Only the drain reads a clause's scheme, so nothing is lost.

An attempt to bind a settled variable is a located **internal** error at the item
that tried, with one fixed text: "internal: a settled type would change".
**No valid program should reach it.** One that does has shown an order dependence:
the repair is to withhold the variable, never to relax this rule.

#### A discharged bound is renamed whole

**Built S130** (SR1, grade B, made by S130; one neighbour is open, [below](#a-bound-that-arrives-late);
[S130 evidence delta §13.216](../../tests/plan/s130-evidence-delta.md)). It needs no trait default:

```clojure
(deftrait (P [a]) (w1 [self] a))
(impl P primitives/Int (defn w1 [x] 5))
(defn id2 ([x] x) ([x y] x))
(defn g [:(P b) x] (id2 x))
(defn u [] (primitives/add-i64 (g 3) 1))
```

was refused in one file, "internal: a settled type would change". Typed as turns, `(u)` answered 4 and
the next start was locked. It entered with `cranelisp-step3` (2026-12-16). A default that returns
`self` joined it in typecheck step 1, because §3.8 gave such a call's result to the drain. It now
answers 4 in every mode.

**The cause,** read from the source and matched by the 23 programs run, not traced in a run:

1. `x` has a written bound, so its variable `v` is rigid while `g` is written back. Only the call's
   result `r` is withheld; `v` and `b` are quantified, and so settled.
2. The drain decides that `r` is `v`. The use of `g` is then discharged: `discharge_together` renamed
   the variables of `r`'s image, `v` alone, and carried `v`'s bounds to the use.
3. The bound is `P` with the binding `b`, and `b` was not in that renaming. The use's receiver then had
   `P` twice, once with its own copy of `b` and once with `g`'s. Making the two equal bound `g`'s
   settled `b`.

So it needs a result that the drain decides to be a parameter with a **second** variable in its bound.
A bound that fixes the binding, a result that is `b` or another parameter, and an inferred bound with
nothing else on `x` all answered. A plain trait's default failed where `x` also has `:(P b)`.

**The repair.** A bound that goes to a use is renamed by the use's whole renaming,
`UseObligation::renaming`, for what the discharge's own does not name. A `shared` variable of a cycle
stays as it is, and nothing more is settled. The settled rule is not relaxed. **What it covers:** a
binding that the use copied when it was made, so a bound that the function already had then.

- *Seam:* `program/drain.rs::discharge_together`, where it instantiates the bounds. **Size:** eight
  lines in one function. **Public API:** +0. **Cache:** no step.
- *Risk to step 12: low.* It changes only a bound whose binding was left with its owner's variable.
  Such a use ends in the internal error once anything meets that binding, and no program that answers
  relies on it. No obligation, order or withheld set changes.
- *Considered:* withhold `v` and `b` with `r`. It changes which definitions are held, and so more.

| Row | Observes (`dev`, through `check_forms`, each form order) |
|---|---|
| SR1a | The program above, with `id2` and with the default `(let [k 1] self)`; the result inside `(Bx …)`; the result dropped; `x` with `:Z :(P b)` and a default of the plain `Z`: accepted, and `u` is an `Int` |
| SR1b | `g` used at two types whose bindings differ, in one cluster: accepted, each with its own. A result that holds the argument and the binding together keeps the two linked |
| SR1c | A bounded caller, `(defn h [:(P c) y] (g y))`, with no other use: accepted, and its published bound holds its own variable |
| SR1d | Twins: `(primitives/str-len (g 3))` is a mismatch; a use that fixes the binding to another type is refused with §7.8's text. Never the internal text |
| SR1e | On a built state: the carried bound names the use's own copy; in a cycle, the shared variable |

*Plant:* the bound renamed by the discharge's own renaming, as now: SR1a, SR1b and SR1c fail.

**Grade.** *A bound that a function has when a use copies it reaches that use with the use's own
binding:* **measured,** by the rows. Falsifier: with every bound of the function present before the
use is copied, one file that is refused, with **any** text, where the same forms typed as turns
answer; or two uses of one function of which the first fixes the other's binding.

##### A bound that arrives late

**Built S130; one condition is missing** (LV1, grade B, made by S130;
[S130 evidence delta §13.218](../../tests/plan/s130-evidence-delta.md)). The program below answers 4 and
`qa`'s 26, in every mode and across modules. As built it also **refuses a program that was accepted**
("The missing condition", below). It comes out unless that is repaired, or if any other verdict moves.

```clojure
(deftrait (P [a]) (w1 [self] a))
(impl P primitives/Int (defn w1 [x] 5))
(impl P primitives/Bool (defn w1 [x] "abcd"))
(defn id2 ([x] x) ([x y] x))
(defn f ([x] (let [k (w1 x)] (id2 x))) ([x y] x))
(defn g [x] (f x))
(defn u [] (primitives/add-i64 (g 3) (if (g true) 1 0)))
```

was refused in one file with §7.8's text: `P` on `Bool` "is fixed to primitives/String, but this use
fixes it to primitives/Int". Typed as turns, `(u)` answered 4 and the next start was locked. `qa`'s
`report` over `total`, in §13.218, is the ordinary form of it. `cranelisp-before` and
`cranelisp-build1` answer; `cranelisp-build2` (2026-12-16 22:49) is the first saved build that refuses.

**The cause,** read from the source, not traced in a run. `g` gets its bound on `x` only when the drain
selects `f`'s clause, after both uses of `g` were copied. The bound's binding `b` is then in no copy,
and the discharge leaves it with `g`. Both uses share it, and the first to meet an implementation fixes
it for the other. In a library, one use fixes the published type for every importer.

**The rule.** A discharge renames, with the image, each variable of a binding of a bound on an image
variable `x`, when one of these holds:

- it is settled; or
- it is open; `x` is open and has **no written bound** (no `rigid_at` set holds it); **and no bound on a
  settled or written receiver has a binding in its class.** The last part is not built yet.

Such a variable is followed in its turn, until nothing is added. It takes the use's own copy where
there is one, and otherwise one fresh variable, the same in every bound of that use. The owner's
variable is settled. A cycle's shared variable, and a copy of the use itself, are not renamed. Any
other binding stays with its owner, as now.

**When the discharge waits: exactly as now.** No test of [the order](#the-order) changes. An
earlier form of this design had the discharge judge a larger image. That is not needed for an open
`x`, and is not enough for a written one:

- *Open `x`.* Reach already joins `x` and `b`, since a bound joins its receiver and its binding. So
  steps 2 to 4 already judge `b` whenever they judge `x`.
- *Written `x`.* It is settled, so reach joins nothing to it. A waiting call that takes `x` is then not
  seen, and can still bring a second bound that fixes `b`. LB2's program does so. Its binding
  therefore stays shared.

**The join is needed.** Reach joins a receiver to its bound's binding, and nothing else may. In LB2b's
`g2` with `fp`, the call `(fp x)` stays queued after it is typed, until its instance is made, and it holds
`x` and the binding itself. So the join is not needed there. Through a function of one form,
`(defn fw [x] (fp x))`, no queued call holds both, and the use would be judged on `x` alone while `sel3`
still decides the binding. Plant 4 shows it. *The first example was too weak; the join is not redundant.*

**The missing condition: the join is not enough beside a written parameter.** Two parameters can share
a binding, and the written one is outside reach:

```clojure
(defn same [:a p :a q] 1)
(defn g3 [x :Z y]
  (match (fw x) [(Pr l r) (match (fw y) [(Pr l2 r2) (let [k (same r r2) m (sel y (lk3 7))] l)])]))
```

with the forms of LB2 and LB2b, and `(defn lk [y] (id2 (lt3 y)))`, `(defn lk2 [y] (id2 (lk y)))` and
`(defn lk3 [y] (id2 (lk2 y)))`. `same` gives `x` and `y` one binding. `x` is open, so a use of `g3` renames and
settles it. `sel` waits, and holds only `y`, which reach does not see. It then fixes the binding to
`Int`, and that is refused with the internal text. `(g3 3 4)` is refused so by the build of 2026-12-23
03:14; `cranelisp-step12-c` answers 3. Both were run, with a chain of the same kind.

- *Repair:* the last part of the rule. The binding stays shared, as before LV1, and the program answers
  again. The exclusion is by class, since what fixes one member of a class can fix another.
- *Seam:* `owed` takes the pass's `Reach`, and `renamed` leaves out an open binding whose class holds an
  open binding of a receiver that is settled, rigid or written. **Size:** about ten lines more.
- *What it costs:* two uses of such a function at different bindings stay refused, as LV2 is.
- *No wrong type* comes of it: the late decision is refused, since the owner's binding is settled.

**What ends the wait.** The use waits while a waiting item, or another use's undischarged copy, is in
the class of `x` and `b`. It ends when the item is decided (step 1) or that other use is discharged. If
only items remain that nothing can decide, step 3 takes the use, and step 5 refuses or records the
items.

**Why it always ends.** A discharge adds no item and no obligation. Selecting a call can add an
obligation, but the calls are finite and each is typed once. When
steps 1 to 3 do nothing and an obligation is left, "reaches another's copy" is a finite graph, and
such a graph has a component that reaches no other. Step 4 takes it. So each pass removes an item or an
obligation, or binds a variable. Following the bindings ends too: it adds only variables that exist,
each once.

**Why `b` is not decided afterwards.** For an open `x`, only four things can fix `b` or bring `x` a
bound: an item that holds one of them, a copy that reaches one of them, an implementation met by `x`,
or a bound on **another** receiver that shares the binding. The first two are in the class that was
judged. The third needs `x` to be bound, which needs one of the first two. The fourth is in the class
if that receiver is open, and is excluded by the rule if it is not. If this is wrong somewhere, `b` is settled, so the late decision is **refused**, with
the internal text. It is not accepted.

**A binding that nothing decides.** The owner's is quantified in its published type, with its bound.
Each use's own variable is fixed by the implementation when that use's receiver becomes concrete. If
the receiver is a parameter of the caller, both are quantified in the caller's type. If the receiver is
never decided, the use is ambiguous for its receiver, as now.

- *Seam:* `program/drain.rs`. `Owed` gets the set of those bindings, computed in `owed`, so before any
  discharge of the pass; the tests do not read it. `discharge_cycles` takes the shared ones from it by
  class, as it does from the image. `discharge_together` adds the rest to what it renames. SR1's
  `carried` map goes, since one renaming then holds everything.
- **Size:** 32 lines net as built, and about ten for the missing condition. **Public API:** +0. **Cache:** no step.
- **Risk: low to moderate.** No use is discharged earlier or later than now. What changes is a
  binding that two uses share today.

**LV2, left refused: the late bound on a parameter with a different written bound** (grade B, made by
S130; [§13.218](../../tests/plan/s130-evidence-delta.md), item 5). **It is carried only if the user
accepts it by name.** `qa`'s program, with an unannotated function in between:

```clojure
(defn mid [xs] (total xs))
(defn report [:Named xs] (primitives/add-i64 (primitives/str-len (label xs)) (mid xs)))
```

`report` used at two types with different bindings is refused in one file; `cranelisp-before` answers
33. Typed as turns it answers, and the next start is locked. With no `mid` it answers today. So does
writing the other bound too, `[:Named :(Coll b) xs]`. The cause is LV1's, and the rule above leaves this
binding shared on purpose. A repair must make the discharge see each item and each copy that mentions
a settled `x`, which changes when uses are discharged. If the program answers after LV1's repair, LV2
closes, and this design is wrong about the second condition.

**OB1, seen beside it: a chosen form's requirement is lost** (grade C, older than S130; item 6).

```clojure
(defn s2 ([a] (primitives/add-i64 (w1 a) 1)) ([a b] b))
(defn g [x] (s2 x))
(defn h [:(P primitives/String) y] (g y))
```

`g` is published with no bound, so `h` is accepted. A use of `g` at a wrong type is refused when its
instance is checked. The locus is `crates/cranelisp-typecheck/src/program/register/multi_sig.rs::instantiate_clause`: it copies the
form's type and not its bounds, and leaves them to the mint. A bound reaches the caller only with a
variable of the form's type that the drain had still to decide, by that variable's discharge. A form
that returns its parameter directly loses the bound as well. LV1's repair does not change this.

| Row | Observes (`dev`, each form order) |
|---|---|
| LB1 | The program above, with `Bool` first, and `qa`'s program with one use and with two: accepted. After one use of `report`, its **published** type still quantifies the binding; a second module then uses it at the other type. `(defn g [:a x] (f x))`, a bare written variable, used at both types: accepted, 4. `qa`'s `first-of` twins, alone and with both uses in one definition, `(primitives/add-i64 (first-of (IntBag 3 4)) (first-of (Name "abcd")))`; and `g` at a type with no `impl`: refused |
| LB2 | A second bound, which arrives after the first and fixes its binding (`g`, below). For `[:Z x]` and `[x]`: `g` is published with `(P Int)`; `(g 3)` is accepted; `(g true)` is refused with §7.8's text; `h`, used by nothing, is refused |
| LB2b | The waiting call takes the binding itself (`g2`, below). The same legs, for `[:Z x]` and `[x]`. For `[:Z x]`, the text of the two refusals may blame `sel3`. The same again through a function: `(fw x)` for `(fp x)`, and `lk3` for `lt3` |
| LB2c, to add | `g3`, above: published with `(P Int)` on both parameters; `(g3 3 4)` accepted; `(g3 true false)` refused; `(defn h3 [:(P primitives/String) v] (g3 v 4))`, used by nothing, refused |
| LB3 | Two late bounds on one receiver; the late bound through two functions, `(defn g [x] (f (g2 x)))` with `(defn g2 [x] (f x))`; `f` called from two mutually recursive functions, each used at one type: accepted. On a built state, as SR1e: in a cycle the binding stays the shared variable |

The programs of LB2 and LB2b, with `P`, `f` and `id2` as above:

```clojure
(deftrait Z (zed [self] primitives/Int))
(impl Z primitives/Int (defn zed [x] 1))
(impl Z primitives/Bool (defn zed [x] 1))
(defn lt [y] (id2 y))
(defn lt2 [y] (lt y))
(defn lt3 [y] (lt2 y))

(defn sel ([a :primitives/Int b] (let [k (primitives/add-i64 (w1 a) b)] (id2 a)))
          ([a :primitives/String b] (let [k (w1 a)] (id2 a))))
(defn g [:Z x] (let [m (sel x (lt3 7))] (f x)))
(defn h [:(P primitives/String) y] (g y))

(deftype (Pair a b) (Pr [:a l :b r]))
(defn fp ([x] (Pr (id2 x) (w1 x))) ([x y] (Pr x y)))
(defn sel3 ([:primitives/Int a :primitives/Int b] b) ([:primitives/Int a :primitives/String b] 1))
(defn g2 [:Z x] (match (fp x) [(Pr l r) (let [m (sel3 r (lt3 7))] l)]))
(defn h2 [:(P primitives/String) y] (g2 y))
```

- *`h` and `h2` are the guard against a wrong type.* They have no instance, so only typecheck can
  refuse them. `(g true)` has a second net, the check of its instance.
- *`lt3` and not `lt`:* each function in the chain is one more discharge. `sel` and `sel3` must still
  wait when `x` has its bound and the use of `g` is judged. With `lt` alone they may be decided first,
  and then no plant would show.
- *`sel` returns `(id2 a)`:* a form that returns `a` or `b` loses its bound (OB1), and then `sel`
  fixes nothing.

*Plants, each alone:*

1. The binding left with its owner: LB1 and the first two legs of LB3 fail.
2. The written-bound condition dropped: `(g 3)` of LB2 and `(g2 3)` of LB2b, for `[:Z x]`, are refused
   with the internal text.
3. That condition dropped **and** the owner's binding not settled: for `[:Z x]`, `h` and `h2` are
   accepted. This is the plant that accepts a wrong type. It needs both faults, because each condition
   alone still refuses.
4. Reach does not join a receiver to its bound's binding: for `[x]`, `(g2 3)` through `fw` is refused with
   the internal text, and LB3's built state fails. The legs with `fp` stay green, as explained above.
5. The shared variable renamed: LB3's last leg fails.
6. *With LB2c:* the class condition dropped. `(g3 3 4)` is refused with the internal text.

Plants 1 to 5 were run by `dev` and behave so; plant 3 turned both `h` and `h2` to accepted, and plant 4
accepted nothing wrong. LB2 and LB2b were green before the repair, so only the plants show that they
detect.

**Rustdoc.** That of `discharge_together` is right as it stands. That of `renamed` says that reach has judged
the class of an open binding. With the condition added it should say: *"each binding that is settled, or
is open on an open receiver with no written bound, in a class that no settled or written receiver's
binding is in. Any other stays its owner's, since a waiting item can still fix it unseen."*

**Seen beside it, and older than LV1's repair.** With the same forms,
`(defn g [:Z y] (let [k (w1 y) m (sel y (lt 7))] 1))` is refused in a file, "internal: a settled type would
change". Typed as turns it is accepted, and the next start is locked. The binding of `y` is quantified when
`g` closes, because `sel` holds only the written `y`; `sel` then fixes it. `cranelisp-build2` and
`cranelisp-step1` accept it at both; `cranelisp-step3` is the first saved build run that refuses it so.
`cranelisp-before` refuses the file as an ambiguous call to `sel`, and also locks. `[y]` and
`[:Z :(P primitives/Int) y]` answer. For `qa` to grade.

**Grade.** *A use has its own binding for each late bound on a parameter with no written bound:*
**measured,** by LB1 to LB3 and plants 1 to 5. *No program accepted before is refused by it:* **false as
built,** by `g3`; measured once LB2c and plant 6 have run. Falsifier: two uses of such a function
of which the first fixes the other's binding; the internal text in any program; or, as an A, a use read
at another use's binding that runs.

#### One reader of an undecided type

A use of an undecided type copies it and owes an obligation, through the one
function `copy_undecided`. A variable already settled is renamed with no obligation.
No instance is being made while anything is undecided, so the function has no case
for a mint.

#### When an instance is made

**Every queued clause call is minted at one point: after the close, when nothing is
undecided.** Its mint decides nothing for the cluster:

- A demand is made only when every variable its clause quantifies is concrete,
  those of the result included (`derive_mono_demand`). The instance's type is
  therefore already the call's, and no waiting item can learn from it.
- **A clause's mint restores the substitution it started from,** always, as
  `settle_successor` does for a successor. The recheck's bindings are the
  instance's own.
- **The mint is needed.** The later mint windows collect calls through a callee that
  names a definition, and an overloaded callee names a family. A clause call that
  the drain does not mint reaches code generation with no target.
- **A sibling clause's call is queued like any other,** in an instance's recheck too.
  Settled at once where its arguments are concrete, it would be a second mint point:
  it would read the clause's own result variable, not a copy, and not see an instance
  still being made. Only a call at the instance's own types is settled in
  `infer_apply`: it is monomorphic recursion
  ([monomorphisation §11.3.4](monomorphisation.md#1134-recursion-inside-a-monomorphised-clause)).

**Two checks guard every mint,** in `prepare_mint`, the one function that each passes
through. Each is a located internal error in every build, with one fixed text, and no
valid program reaches it:

| Check | Error when | Text |
|---|---|---|
| Nothing is undecided | The withheld set or the list of obligations is not empty | "internal: an instance was asked for before the drain closed" |
| No instance is made inside itself | The demand's key is on `mono_chain` | "internal: an instance was asked for while it was being made" |

A caller redirects to a key on the chain before it asks, so the second check fires
only where one does not.

*Measured.* Minting in the loop, with an abandoned mint retried, was built first and
removed. `dev` compared the two trees on 12,814 programs, 2026-12-17: no published
scheme or instance key differs where both answer, no program is accepted by one only
except those that a fixed fault had stopped, and none of the fixed texts appears on
the built tree.

#### The order

Each step is taken only when no earlier one can progress. Each acts on **every**
item that qualifies, judged before any of them is changed.

1. **Select, type and normalise.** Overloaded calls, trait-method uses and partial
   calls as in §7.0.3, and `normalise_bounds`, repeated until none decides
   anything. `normalise_bounds` itself repeats until it unifies nothing, since one
   binding can make two receivers equal. Nothing is minted.
2. **Discharge what is settled:** each obligation whose owner's image reaches no
   waiting item and no other undischarged copy.
3. **Discharge what only generic work reaches:** each obligation whose owner's
   image reaches no other undischarged copy. No remaining step can decide it.
4. **Discharge a cycle together.** Where every obligation reaches another's copy,
   take each strongly connected component that reaches no other. All its
   obligations are discharged, and the variables that its copies reach are
   **shared**, not renamed: uses in a cycle are monomorphic, as in a recursive
   group (spec §3.10).
5. **Close.** Ambiguous overloads are refused and held curries recorded, as now.
6. **Release.** The withheld set clears. Each definition, clause and held method
   whose stored scheme names a released variable is generalised again from its
   checked type, so the variable is quantified there. A recheck then never meets a
   variable that is neither quantified nor still to be decided.
7. **Mint each clause call still waiting.** If the clause's type is now concrete, the
   call dispatched to the clause itself and nothing is minted: window 1 mints what
   its body uses. *Held methods are templates too:* the window that this step reads
   holds each held implementation method, with its checked body and current scheme.

- **A discharge renames exactly** the owner's variables that reach no undischarged
  copy. Steps 2 and 3 are the cases in which that is all of them.
- **An instance's recheck** takes steps 1, 5 and 7 for its own calls. It has no
  obligations.
- **The normalisation after the drain is removed.** A bound it could still decide
  would be a missed step 1.
- **Termination.** Each step removes an item or an obligation, types a call once,
  or binds a variable. Step 7 is taken once.
- **No settlement window moves,** and there is no new driver invocation.

#### Every decision point, read for order

| Point | Chooses by | Order can change |
|---|---|---|
| Contested names and patterns (`settle_pending_name_uses`, `settle_pending_pattern_uses`) | One survivor, each judged on the shared substitution, to a fixed point | The wording of a refusal. More information only removes survivors |
| Clause selection | One matching clause | The wording. The same reason |
| Trait-method uses and partial calls | A nominal receiver | Nothing |
| Self-calls before external calls | A list partition | Nothing, once a clause's variables are withheld until typed |
| Generalisation at a group's or method's close | The withheld set | **Verdict** before the build (rows 4 to 6); withheld by the rule above. **Verdict** still for what a group shares, until §7.0.11 |
| `discharge_next_obligation` | List order when nothing is preferred | **Verdict** before the build (row 1); steps 2 to 4 |
| Clause mint | Queue order, at once | **Verdict** before the build (rows 2 and 3); step 7, which decides nothing |
| `normalise_bounds` | Source order, one pass, after the drain | **Verdict** before the build (row 7, and by reading its single pass); step 1 |
| Held methods and implementation records | Name order, each from the same substitution | Nothing |
| Bodies: groups and implementation methods | The call graph, then declaration order; a cycle is monomorphic | **Verdict,** as built: the settled rule or the ambiguity scan refuses a valid program. §7.0.11 |

A contested name that only the drain could decide is refused as ambiguous when its
body settles. That holds in every order, so it is a limit, not a dependence.

#### Grades

- *A settled variable is never bound:* **structural** outside `unify.rs`:
  both fields of `ClusterSubst` are private to it, so a second writer does not
  compile. Inside, `bind_var` holds the one insertion, and OD6 measures it. It covers orders and steps that nobody has listed.
- *Every variable that a scheme quantifies or a discharge renames is settled:*
  **measured,** by OD6, OD8 and the twins. Both functions settle what they take, but
  `Scheme` is a public struct, so code in this crate can still build one by hand.
  `DeclaredImplMethod::scheme` does, over variables that are already rigid; the
  others are built from a declaration's own written variables. Falsifier: a
  hand-built scheme over a variable that this cluster can still bind.
- *So no program is accepted at a type that a later decision contradicts:*
  **measured,** the lower of the two.
- **Scope: one cluster's substitution.** The claims say nothing of a scheme restored
  from the cache, of a later turn, or of what an instance's recheck decides about its
  own body.
- *No instance is made from an undecided type:* **measured,** by the first check, on
  every mint of every run. Nothing in the types prevents an early mint. The
  abandoned mint used to carry this claim; the order of the steps and the check
  carry it now. Detection: the mint put back in the loop fails OD4 with the check's
  text. It rests on the withheld set holding every undecided variable, which OD8 and
  the twins measure, and on the next claim. Falsifier: an undecided variable outside
  the set.
- *Every mint passes through `prepare_mint`:* **structural for the mint engine;
  asserted with a falsifier for the crate.** The engine's steps, and the prepared mint
  that `recheck_mint` and `complete_mint` take, are private to
  `traits/monomorphise.rs`; only `prepare_mint` builds one, so no other module can
  enter the engine part-way. Two things the privacy does not prevent: another
  function in that file can call `monomorphise_synth` or build a `MintInProgress`;
  and another module can write a second engine, since `recheck_body_for_mono` is
  crate-visible and the table's `install_instance` is public. Neither exists.
  Falsifier: a call of `install_instance` in this crate outside
  `register_mono_entry`, or a caller of `register_mono_entry` that `prepare_mint`
  did not precede. **Row OD18 makes it measured.**
- *No instance is made inside itself:* **measured,** by the second check, and by OD14. It
  rests on the same claim.
- *A mint decides nothing for the cluster:* **asserted with a falsifier, until OD17
  measures it.** Its scope is the drain's mints, step 7, and their successors: each
  caller restores the substitution on success and on failure, and nothing in the types
  requires it. The settlement windows' mints keep their bindings. They run after the
  release, when nothing is undecided, and bind the recheck's own variables. Falsifier:
  for the first, a binding or an obligation that outlives a mint; for the second, a
  variable that was free before a window's mint and has another image after it.
- *No valid program is refused because of order:* **falsified as built,** by DO13.
  **Measured** once [§7.0.11](#7011-what-a-binding-group-shares-stays-undecided-while-it-is-open)'s
  rows are green with those here, in every form order. The argument is that no step reads a position and that information
  only narrows a choice. Nothing in the types prevents a new step that takes the
  first of a list; the settled rule turns such a mistake into a refusal.

**Further falsifiers,** from `qa`, and what answers each:

| Falsifier | Answer |
|---|---|
| A result copied back from a scratch substitution | It cannot be installed, since no plain `Subst` becomes a `ClusterSubst`. A type read from a scratch reaches the cluster only by unification, which the rule judges |
| A type read from the table, or by span, before its scheme is written | It still holds the owner's variables, shared and not copied, so a later decision reaches it. It would falsify the claim only if copied with no obligation, which the one reader prevents for a withheld variable |
| A restored scheme published before the rule | Out of scope here. The cache step (§7.0.8) discards every such module |
| A program that was refused and is now accepted, whose wrongly typed twin is not refused | Measured, by the twins and by `qa`'s verdict matrix |

**Considered and not chosen.**

- *Settling each binding group as it closes,* so that no use ever sees an undecided
  type. It would make the claim about valid programs structural, and is what one form per
  turn does. Family registration, held methods and publication all follow the
  cluster's bodies today, so it rebuilds finalize. Reopen it if the settled rule
  fires on a valid program that withholding cannot repair. DO13 fired it; withholding
  repairs it, so the choice stands (§7.0.11).
- *Obligations callee first by list order:* row 1.
- *A debug assertion that each copy still equals its owner:* it reports in a debug
  build what the settled rule prevents in every build.
- *Minting in window 1 only:* that window collects no overloaded call.
- *Minting as soon as a clause is ready,* with an abandoned mint retried. It needs a second reader of an undecided type and gives the drain nothing.

**Cost.** More definitions owe obligations, because a parameter can now be withheld.
Reach is computed once per step, not once per obligation. `dev` reports the standard
library's check time before and after, as an order of magnitude.

**Public API:** +0. **Cache:** §7.0.8.

#### The world of the rows, once a trait determines its defaults

Step 1 refuses two defaults of the shared world, `(bb [self] (Bx (zed)))` and
`(qq [self] Nn)`. Replacements were run on `cranelisp-build1`, which has the faults of
programs 1 and 2, and on `cranelisp-c36`, which has neither (2026-12-17):

| World | Program 1, as `String`, on `build1` | Program 2 on `build1` |
|---|---|---|
| The old one | **aborts** | **internal error** |
| `bb` required, `(bb [self] (Box :R b))`, its body written | refused rightly: **the fault is not seen.** The `Box` is known at the call, so nothing waits | internal error |
| `bb` with the trait's parameter as its result, or with a determined default | not seen | not seen |
| **`bb` a family:** `(defn bb ([:primitives/Int x] (gen2 (Bx (zed)))) ([:primitives/Bool x] 4))` | **aborts** | **internal error** |

- **The world:** `bb` is that family, in the place of `IMPL_B`, and `gen2` joins the shared
  forms. `c2`, and every leg that uses `bb` or `c2`, keeps its text and verdict. The inner `gen2` call is
  what makes the fault visible: it leaves work that stays generic behind the copy. Without
  it program 1 is refused rightly.
- **A trait's method still selects late in one leg.** OD3's first leg runs a second time over
  `(deftrait Bm (bm [self] (Box :R b)))`, written for `Int` as `(defn bm [self] (Bx (zed)))`.
- **`qq` is required,** `(qq [self] (Opt b))`, as `dev` proposes. The fault of OD3's last leg,
  no compiled instance for the call, shows over it on `build1` as over the old one.
- OD2's `(mn [self] (c2))` is annotated `:(Box primitives/Int)`, as `dev` proposes.

#### What the release still reaches

After step 1 every unannotated default's result is closed, so OD3's last leg has nothing to
release. Two loops remain in `release`:

- *Over held implementation methods:* **not reachable in a verdict.** A held method's checked type is
  its trait's signature at the target, whose variables the signature quantifies, with the
  binding, which settlement refuses when it is left open. So no held method's type names a variable
  the close releases. `dev` removes that loop. Falsifier: an accepted program in which a held
  method's scheme names a released variable at the close.
- *Over definitions:* **reachable, by reading, but not by the first OD16.** Its `(pick2 1)` settles
  as soon as it is checked, so `r2`'s variable is never withheld and never released (`dev`'s print,
  2026-12-19). A variable is released only where the drain decides the clause and the clause
  leaves a part open. The world's `c2` is released and stayed green under both plants. No generic
  caller instantiates it twice after the close, so nothing reads its stored scheme with the
  variable free.

  **OD16, restated:** `(defn r3 [] (pick2 (ov 3)))`, `ov` a family whose clause only the drain decides, so
  `pick2`'s clause is chosen in the drain and its result `(Fn [y] y)` keeps `y` open to the close.
  Then a generic `(defn w [v] ((r3) v))`, with `(defn z1 [] (w 3))` and `(defn z2 [] (w true))`:
  accepted, `z1` an `Int` and `z2` a `Bool`. The close's mint rechecks `w` twice. Without the loop
  both instances read `r3`'s stored scheme with `y` free, the first fixes it, and the second is refused.

  *First,* `dev` confirms with the same temporary print that `r3`'s `y` is released. If it is,
  the loop over definitions comes back, OD16 is this program, and it must go red under each plant.
  If it is not, OD16 is retired and the loop is graded **unreachable**: a variable the drain leaves
  open at the close is either quantified there or is never read again by a mint before
  `regeneralize_only_polymorphic`. Falsifier: an accepted program whose instance at the close is
  refused, or reports an internal error, for a variable that the next start quantifies.

**Plants to run again,** over the new world: list order restored, with the settled rule and
without it; the mint moved back into the loop; the close's mint removed; the release removed,
and the stored scheme not generalised again; a concrete clause minted as an instance; held
methods left out of the window. Each must fail the rows it names below. The first decides
whether the world stands. The other plants act on programs that use neither `bb` nor
`qq`, or on seeded state.

#### Rows

| Row | Observes (`dev`, through `check_forms`) |
|---|---|
| OD1 | Program 1 is refused at the use, as `String` against `Int`. With `(pure (d))`, `d` publishes `(Fn [] primitives/Int)` |
| OD2 | One and two more definitions between `d` and its user, and `d` as a clause, a written method and an inherited default. The clause is `qa`'s DO8: `(defn d ([:Int n] (ov1 (c2))) …)`, `(d 1)` answers 1, and the call names the clause and not an instance |
| OD16 | *Owed, restated 2026-12-19.* A released variable read by the close's mint: `(defn r3 [] (pick2 (ov 3)))`, `pick2`'s clauses both `(fn [y] y)` and `ov`'s clause decided in the drain; a generic `(defn w [v] ((r3) v))`; `(defn z1 [] (w 3))` and `(defn z2 [] (w true))`. Accepted, `z1` an `Int` and `z2` a `Bool`, and each instance of `w` names its own copy of `y`. Red under each of the two plants. If `r3`'s variable is not released, retired with the loop (below) |
| OD3 | Program 2, and with each of: a clause that returns a nullary constructor through another family; a clause whose body holds an overloaded call that stays generic; a clause that selects a method whose variable only the close releases. The call names an instance, and no concrete view names a template **or an overloaded family** |
| OD4 | Program 3, with the inner result used and unused; and with a generic definition between `ovg` and `ovz`, so the undecided type is read two instances deep; and where the read type is decided only after a generic discharge |
| OD5 | A cycle, driven on seeded obligations, each permutation of the list: the reached variables are shared, the others renamed, and the result is the same |
| OD6 | A binding of a settled variable is the internal error, located at the item, for a quantified and for a renamed one; a flexible variable binds to each. Driven on seeded state |
| OD7 | Controls: DR1 to DR7; two uses of one generic-result definition at two types stay independent |
| OD8 | Programs 4 and 5 are refused at the use; 6 is the method's nonconformance. `(add-i64 1 (f 3))` is accepted, and so is a definition over a family whose selected clause is generic, used at `Int` and at `String`. Where the selected clause fixes `Int`, the use at `String` is refused. **Program 6 also runs as an implementation alone in its turn,** with no use, its trait and `pick` from earlier turns: refused in that turn as the rigid variable's nonconformance, for a written method and an inherited default |
| OD9 | Program 7, both forms; the bounded result as an overloaded call's argument; and two bounds whose receivers become equal only through a third's binding |
| OD10 | A self-call that pins an earlier clause and one that pins a later clause, each with an external use before and after the family: one verdict |
| OD11 | An ambiguous body, [§7.0.9](#709-an-ambiguous-body-is-refused-in-every-position) |
| OD12 | A generic clause whose body holds `(ov1 (c2))`, used at `Int` and at `String`; and `(defn g ([x] (zz x)) …)` where the implementation of `Z` for `(Box a)` is held for drain work. A third form reads one released result at two types in the instance. Each call names its instance, and so does each call inside it |
| OD13 | `(pick x)` with `x` bounded by `:D`, in a definition, a clause and a lambda, through a `let`, and as both arguments of `(pick x x)`, each alone in its turn; the same refusal for `x` narrowed by a copied use of an undecided definition, located at that use, and for `x` as a trait method's binding, where the direct form is the contradiction of the binding; each of the last two in a definition and a lambda; and the definition settled together with `(add-i64 1 (f "abc"))`, the definition first and the use first. Each is refused at the item with the direct form's message, whatever the use. Controls: a family whose selected clause is generic, and `pick` on an unbounded parameter, are accepted |
| OD14 | Rings of generic calls, each accepted, each call naming an installed instance: two families, `(defn ea ([x] (eb x)) ([x y] x))` with `(defn eb ([x] (if true x (ea x))) ([x y] y))`; three families; a family and an ordinary definition, entered at each; **two clauses of one family,** `(defn ea ([x] (ea x x)) ([x y] (if true x (ea x))))`, in both clause orders; and one clause that calls itself with an argument known only later, `(ea (gen2 x))`. The second check bounds the depth, so a regression is its error and not an exhausted stack ([monomorphisation §3.10.3](monomorphisation.md#3103-recursion-through-dispatch)) |
| OD15 | A sibling clause's result that the arguments do not decide: `(defn ea ([x] (ea x x)) ([x y] (zz x)))`, and `(defn eq ([x] (eq x x)) ([x y] Nn))` with `(match (eq x) …)`. Accepted, as they are with `(gen2 x)` for the first argument; local and imported, and in both clause orders. Each has its wrongly typed twin |
| OD18 | **To write.** A source test over every non-test file under the crate's `src/`, found by reading the directory and not from a list. Counting calls and the function that holds each: `install_instance` once, in `register_mono_entry`; `register_mono_entry` twice, in `monomorphise_synth` and `finalize_mono_codegen_view`; `monomorphise_synth` once, in `prepare_mint`; `finalize_mono_codegen_view` once, in `complete_mint`; `complete_mint` once, in `recheck_mint`; and `MintInProgress` built once, in `prepare_mint`. The two ends alone would miss a caller added between them |
| OD17 | **To write.** With the families accepted in an earlier turn, a call is inferred and the drain run to its close; then `mint_overloads` is called alone. The substitution, the settled set included, is equal before and after, and the withheld set and the obligations are empty before and after: for `(k 3)`, whose body calls another generic, and for a `(g 3)` whose mint is refused: `(defn g ([x] (gg (Bx x))) ([x y] 0))`, where `gg` on `(Box t)` calls itself at `(Box (Box t))`, is refused at the depth limit. Then a window's mint, `monomorphise_call` called directly: each variable free before has the same image after |

- **Wrongly typed twins.** Each accepting leg of OD2 to OD4, OD8, OD9, OD12, OD14 and OD15 has a twin
  with its result used at another type. It is a mismatch, not "ambiguous", not the
  settled rule's error, and not accepted. **Its place is the use,** for `Nn`'s `(Opt a)`, for
  OD15's local `zz` legs and for OD12's held method alike. With §3.8, `(zz x)` in a clause has
  the `Int` that `zz`'s default fixes, so the clause's scheme says it and `(use-str (ea 3))`
  contradicts the scheme. Until step 1 is built the `zz` twins are refused at the clause, as
  built. No leg is left whose result only the instance knows: every trait now
  determines its methods' results.
- **An imported family, or one from an earlier turn, has no clause in this text.** Its
  mismatch is at the call that the cluster wrote, `(ea 3)`, and names the family
  ([§7.0.10](#7010-a-refusal-in-a-body-from-another-text)). OD15's imported twins assert
  exactly that place, the two types and the name.
- **Form order.** OD1 to OD4, OD8 to OD13 and OD15 run in every permutation of the
  program's definitions and implementations with its types and traits first, and in
  one order with its types and traits last. Each trait with more than one default
  also runs with its methods reversed. The verdict, the published schemes and the
  message are the same in each.

**Detection proof,** each run recorded in `dev`'s report:

- list order restored in step 3, with the settled rule in place: OD1 fails, because
  the **settled rule's internal error** refuses the program instead of the mismatch. With the rule
  removed too: the program is accepted. The pair proves the rule detects;
- unification not reading the settled set: OD6;
- the mint moved back into the loop: OD3, OD4, OD11, OD12, OD14 and OD15, with the
  first check's text;
- the redirect to a key on the chain removed from the clause mint: OD14, with the
  second check's text;
- the sibling arm restored: OD14's two-clause legs, with the second check's text, and
  OD15's legs whose argument is already concrete, with the settled rule's;
- the close's mint removed: OD3, OD4, OD12, OD14 and OD15, through the family clause of
  `assert_every_view_is_dispatched`;
- the release removed, or the stored scheme not generalised again, each alone: **OD16,**
  below. OD3's last leg lost this subject when `qq` became required (S130 evidence delta
  §13.175), and OD12's generic clause names no released variable;
- a concrete clause minted as an instance: OD2's clause leg;
- held methods left out of the window: OD12's held method and OD3's last leg;
- one obligation of a cycle taken at a time: OD5;
- parameters left out of the withheld set: OD8;
- normalisation left after the drain: OD9;
- a method's variables rigid only while its body is checked: OD8's lone-turn leg;
- an item decided without its own rigid variables: OD13, its two further shapes
  included;
- **owed:** the variable withheld although it is rigid for the item
  (`open_vars_at`'s exclusion), planted alone. It has been planted only together with the
  fault above, which shows nothing of its own. By reading, no verdict can change: the item
  is still decided under its rigid variables, and the plant only withholds more. It is run
  once over OD13's programs and their green is recorded, so that this is an observation; a
  red there refutes it and returns to `design`. The same plant must fail the leg at the
  seam (to write):
  `queued_drain_work`, over a seeded overloaded call whose argument is `x`'s variable, does
  not withhold it when `rigid_at` holds it there, and does when `rigid_at` does not. What
  the exclusion buys is that a bounded parameter is quantified at its group's close and its
  users owe nothing. It is not a control of OD13;
- **owed:** a mismatch at the use moved to the clause: the `Nn` twins, and from step 1 the
  `zz` twins of OD12 and OD15. The plant that moved the place of a mint's refusal is
  retired here: no twin is refused by a mint. §7.0.10's rows hold that place;
- **with step 1:** §3.8's reading removed: the `zz` twins, refused at the clause again;
- **owed:** a second caller of `register_mono_entry`, and one of `monomorphise_synth`:
  OD16. The restore dropped in `resolve_one_overload_call`: OD17, on success and on
  failure;
- a self-call that does not hold its clauses' variables: OD10 and OD15.

The full run's log must hold none of the three fixed texts: the settled rule's and
those of the two checks in `prepare_mint`. That run, with the first proof and each
check's own proof above, is what lets the three count as instruments.

**For `qa`.** Programs 4 to 6 are wrong acceptances that predate this sprint, and 4
aborts. They need refusal cells under `--run`, `--link` and at the REPL. Program 7
needs an accepting cell.

### 7.0.8 One cache step for the build

§7.0.6, §7.0.7, §7.0.9, §3.3.9 and §3.3.10 are one build, and one
`CACHE_SCHEMA_VERSION` step, 49 to 50, covers them. §3.3.9 needs it because a cached
definition may now be refused. §7.0.6 and §7.0.7 need it because a module cached at 49
may hold a wrong selection or a wrong type. §3.3.10 alone needs none. A tree built
part-way also wrote 50, so evidence for the finished build starts from no cache. The
public API is +0 for each. §2's comparison and §3.5 to §3.7 are in the same step: a cached
module may now be refused. So is §3.10's stored fact.

### 7.0.9 An ambiguous body is refused in every position

**Built, not yet accepted (2026-12-17),** in `program/finalize/ambiguity.rs`. The ambiguity scan
([monomorphisation §4](monomorphisation.md#4-the-ambiguity-backstop)) judges every
concrete body, implementation methods included, by one test: no value in it has a
type that holds a variable.

**The case.** With `c2` as `(bb (ov 3))`, `c2`'s type is `(Fn [] (Box a))`, and the
`zed` inside the `Box` needs an implementation for `a`. `(dd (c2))`, where `dd`'s
implementation for `(Box a)` ignores the content, is **ambiguous**:

- `c2` itself is valid: a definition may have a variable in its result alone (spec
  §3.11.3).
- `(dd (c2))` evaluates a `(Box a)` that nothing fixes. Spec §3.11.1 refuses that
  use, as it refuses `(is-some None)`, whether or not the content is read. There is
  no default, even when the trait has one implementation (spec §3.11).
- `(dd :(Box Int) (c2))` fixes it, and answers.

The drain agrees. Once nothing waits, the variable is `c2`'s own and each use has a
fresh one, so no order of steps gives it a type.

**What went wrong.** Under `--run`, 2026-12-16, before the build:

| Program | Result |
|---|---|
| `(dd (c2))` in a definition or a clause | Refused as ambiguous, at `(c2)` |
| The same in a written method or an inherited default | Internal error at code generation |
| `(dd None)` in an inherited default | The same |
| `(dd (bb 3))` in a **definition** | The same |

- **Methods were not scanned.** `find_ambiguous_top_level_form` reads definitions
  and clauses only. A method was refused, if at all, where its code view is built.
- **A selected call was exempt.** The scan passed over a trait-method call that has
  an implementation, and an overloaded call that has a clause, because their
  recorded result could be stale. Since §7.0.2 the result meets the selected
  method's, so a variable left in it is a real one.

**The change.**

- **One judgement, before any view.** The scan's per-body function is called for
  each implementation method as it settles, at its writeback or at the held
  methods' settlement point, before its code view is built. Definitions and clauses
  keep their place (monomorphisation §3.3 step 5).
- **The exemption goes,** and with it the set of excused variables for the `__expr`
  wrapper. The type recorded for the value decides.
- **A method whose own type holds a variable** is a template and is skipped, as a
  generic definition is. Its instance is judged at the recheck.
- **The message** is a definition's, naming the method and its implementation in
  place of the definition. It is located at the value. In an inherited default that
  is the value in the trait's text, through the copy's span map
  ([§4.2](#42-an-inherited-copy-has-its-own-node-identity)).

**Grade.** *An ambiguous value is refused in every kind of body:* **measured.**
Falsifier: a concrete body that reaches its code view unscanned.
**Public API:** +0. **Cache:** §7.0.8's step.

| Row | Observes (`dev`, through `check_forms`) |
|---|---|
| OD11 | `(dd (c2))`, `(dd (bb 3))` and `(dd None)`, each in a definition, a clause, a written method and an inherited default: refused as ambiguous, at the argument, and neither internal nor about a code view. Each has a twin whose argument is annotated `:(Box Int)` or `:(Option Int)`, accepted. Also, in a written method and an inherited default, a value whose whole type is the variable: `(let [r (zed)] 7)`, settled at the method's writeback, and `(let [k (gen2 1)] (idp (zed)))`, with `idp` as `(defn idp [x] 7)`, settled with the held methods. In a method of a generic implementation it is refused as ambiguous when an instance is made, as in a generic definition. Controls: a resolved call bound by `let`, and the same as a REPL expression, stay accepted |

**Detection proof:** methods left out of the scan fails the two method positions;
the exemption kept fails `(dd (bb 3))` in every position. The judgement made after the
view, at each of its two places in turn, fails the bare-variable leg settled there. The
other programs cannot show it: building the view gives a variable below a type
constructor a default, so the view succeeds and the later scan still refuses. A bare
variable gets none, and the view refuses first, in its own words.

#### A call entered at the prompt

**Not built** (EV1, grade C, [S130 evidence delta §13.42](../../tests/plan/s130-evidence-delta.md)).
With `(defn e [x] [])`, `(e 3)` at the prompt gives an internal compiler error: "the
recorded callee has no compiled instance". Every binary since before the sprint does.
**It is refused as the §3.11 ambiguous type, at the call.**

- **The requirement.** A use that reaches code generation unpinned is refused (spec
  §3.3.4, §3.11.1). A bare polymorphic value, `[]` or `None`, is displayed and not
  evaluated (spec §3.11.2). A call must be evaluated. `(let [v (e 3)] 0)` is already
  refused.
- **The cause is in this crate.** The scan judges the children of a body and never its
  root. Finalize then gives the wrapper's type a default under licence L-1
  ([producer obligations §3.2](non-concrete-producer-obligations.md#32-the-licence-and-its-fences)),
  so `__expr` is concrete while its callee's result is not, and no instance is demanded.
- **The change, evaluated half.** `(zed)`'s pattern serves
  ([return dispatch signal §3](return-poly-dispatch-signal.md)): this crate cannot know
  whether the expression is evaluated or only queried, so it records the fact and the
  binary applies it.
  - *Here:* for the `__expr` wrapper, an application at the **root** whose recorded type
    is not concrete is recorded, as its span, in a new field
    `CheckResult::undecided_value: Option<Span>`. A callee that is a constructor
    (`callee_constructor_probe`) is excepted, and so is an unresolved return dispatch,
    which has its own record (`is_unresolved_return_dispatch`).
  - *In the binary:* a recorded call is refused before any compile, with the scan's text
    for an expression, at that span. The place is the binary's, ruled in
    [binary design §43](../int/s130-src-defects.md#43-an-undecided-value-is-refused-before-any-compile-ev1).
    That is the only reader: `/type` and the batch `main` gate do not read the field, so
    their answers do not change.
- **What still displays.** `(Ok 1)` as `(Res Int a)`: no field has the variable's type.
  `[]`, `Nn`, and `(fn [x] 3)` are not applications.
- **A partial call** is judged by the same test (spec §4.6.3).
  - `(rr 3)`, for `(rr [self y] 5)`, has **nothing undecided**. A bare `y` has the type
    of `self` (spec §7.1), so the closure's type is `(Fn [Int] Int)`, which is concrete.
    It stays accepted, as `(let [q (rr 3)] 0)` is.
  - `(r3 3)`, for `(r3 [self :a y] 5)`, leaves `a` undecided. It gives an internal error
    today and becomes ambiguous, as `(let [q (r3 3)] 0)` is. `((r3 3) 4)` answers 5.
- **Grade:** *measured.* Falsifier: a call at the prompt whose error is internal and
  which an annotation repairs. **Public API:** one added field, approved by `arch` as
  [row UV-1](../arch/interfaces.md).
  **Cache:** none; `__expr` is never stored.
- **Place:** with §7.0.11's change-set or after it; neither needs the other.

| Row | Observes (`dev`, through `check_forms` on the wrapped expression) |
|---|---|
| EX1 | Recorded, at the call: `(e 3)`; a nullary `(e2)`; a nullary-constructor result; a field left open, `(r 1)` with `(defn r [x] (Ok x))`; a function result, `(gf)`; an `IO` result; a family's clause; a trait method's; the partial call `(r3 3)`. Not recorded: `(rr 3)`, with the type `(Fn [Int] Int)`; `((r3 3) 4)`; `:(Vec Int) (e 3)`; `(Ok 1)`; `[]`; `Nn`; `(fn [x] 3)`; `(zed)`, which has its own record. The binary's own row: each recorded one is refused with the §3.11 text, and no run prints "internal" |

**Detection proof:** the root never recorded fails every recorded leg; the constructor
exception removed fails `(Ok 1)`; every partial call recorded, whatever its type, fails
`(rr 3)`.

**The query half waits for** [Q-0072](../../sprints/questions/next/Q-0072-type-query-with-an-undecided-result.md).
Today `/type (e 3)` prints `(Vec Int)`, which is not its type, and `/type (id [])` is
refused. Either ruling can build on the field.

| | A: show the inferred type | B: refuse both |
|---|---|---|
| `/type (e 3)` | The binary reads the wrapper's recorded body type, which stays `(Vec a)`, and not its execution scheme | The binary refuses a recorded call |
| `/type (id [])` | For the wrapper only, the scan records its verdict in the same field and does not fail. Finalize then publishes the wrapper as a template: no default, no view | As today |
| Size | **Small.** Here, one change to the scan's result and one to the wrapper's publication; in the binary, one read. No public API or cache beyond the field | One read in the binary |
| To check first | A wrapper with a concrete type and an undecided part, `(let [v (e 3)] 0)`: whether the table accepts a template with a concrete scheme. If not, the type travels in the result, which is a second field and returns to `arch` | — |

A's size is by reading; nothing of it was run. Its rows: both queries print
`:(primitives/Vec a)`; the same expressions evaluated are ambiguous; `(let [v (e 3)] 0)`
queried is `Int`; a mismatch and an unknown name stay errors.

### 7.0.10 A refusal in a body from another text

**Designed S130; not in source** (grade C, older than S130;
[S130 evidence delta §13.37](../../tests/plan/s130-evidence-delta.md#1337-a-refusal-inside-an-imported-template-is-placed-by-the-wrong-text-final-lists),
cell TL1). An instance's body is its template's, and so are its spans. A refusal inside
it is therefore located in the text that holds the template. Nothing in the error says
which text that is, and the binary reads it against the text being compiled. The place
is right only where that is the template's text:

| Template | Place of the refusal before the change |
|---|---|
| In this cluster | The clause or the definition: correct |
| Imported | The same offsets in the importing file: an unrelated line, or the form that happens to hold them |
| From an earlier turn at the prompt | The same offsets in this turn's text |

**The rule.** When an instance is refused and its template is not one of this cluster's
bodies, the refusal is placed at the site of the demand for that instance, and says
which definition refused. When the template is one of them, nothing changes.

**Which templates are this cluster's.** Those that the cluster's staging table holds:

- The template is identified by what `prepare_mint` looks it up by: the module, `home`
  or else `current_module`, and `fn_name`. It is the cluster's when that module is
  `write_module()` and the **written table** for it holds `fn_name`. The written table
  is the staging table. With no staging table, in a live-mode check, it is the live one.
- `written_table_declares` asks this of `current_module` only. While an imported body is
  rechecked, `current_module` is the library, and a clause call inside that body is
  minted there. The test therefore takes the module as an argument, and
  `written_table_declares` calls it.
- It covers every kind: a definition, a clause under its selector, a held or a settled
  implementation method, and a redefinition, whose staged entry shadows the old one.
- **Not chosen:** asking which reader supplied the template. An implementation method of
  this cluster that has settled is read from the table, as an imported one is, and is in
  neither the body ledger nor the window. **Nor** comparing modules: an earlier turn has
  the same module and another text. **Nor** testing whether the span lies in a form: that
  is the accident being repaired.

**Where it is applied.** At one exit, `recheck_mint`'s, for a failure of the recheck, of a
successor or of the completion:

- `prepare_mint` makes the test and, for a foreign template, puts the demand's site and
  the definition's printed name on the `ChainLink`. `recheck_mint` already pops that link
  when the recheck ends, so nothing new is live across the recursion
  ([monomorphisation §3.10.3](monomorphisation.md#3103-recursion-through-dispatch)).
- `prepare_mint`'s own refusals are already at the demand's site. A synthesised template
  has no authored text, and its refusals are there too.

**A mint reached through another mint.** Each level applies the rule to itself, so no
level asks whether it is the outermost. A demand's site lies in the body of the instance
that makes it. If that body is foreign too, its own level moves the refusal again, to its
own demand. The refusal comes to rest at the innermost site that this cluster wrote:

| Chain | Place | Named |
|---|---|---|
| `main` calls `lib/p2`, which calls `lib/p1`, which refuses | `(p2 3)` in `main` | `lib/p1` |
| `main` calls its own `mine`, which calls `lib/p1` | `(p1 x)` in `mine` | `lib/p1` |
| `main` calls `lib/twice`, which calls `main`'s own method through its trait, and that method refuses | `(twice 3)` in `main` | `lib/twice` |

In the last row the method's own text is here, but its level is inside a foreign one,
which cannot tell the two apart and moves the refusal. The place is correct and less
exact, and the phrase stays true: `lib/twice` was being instantiated.

**The message names the definition.** It gains a phrase, once, at the first level that
moves it:

> type mismatch: expected primitives/String, got primitives/Int (while instantiating
> `lib/ea` for this use)

- The name is the demand's template owner, so a clause is named by its family. An
  implementation's method is named as the depth refusal names one, "`zz` of the
  implementation of `lib/Z` for `lib/Box`", by one function that both use.
- `ErrorLocation`'s definition identity is set to the same template. An identity already
  set means the message names its definition already, as the depth refusal's does: no
  phrase is added and the identity stays.
- The fixed internal texts take the place and not the phrase.
- **No new data flow and no public API change.** The link already holds the template, and
  `ErrorLocation::set_fq` is public. The name gives the module, not the file or the line.
- **The other half stays open.** A refusal in this cluster's own template is at the
  clause and does not name the call that demanded it. Naming it needs a second located
  place in one error, which `ErrorLocation` does not hold. That is a change to
  `cranelisp-types`, for `arch`, and is not part of this.

**What is not moved:** a `ModuleCapacity` error, which the binary locates from its
definition; a refusal raised outside a mint; a warning.

**A related fault has its own rule.** An implementation here that inherits a default from
an imported trait reported a refusal in the copy at the default's offsets. It is not a
mint. [§4.2](#42-an-inherited-copy-has-its-own-node-identity) places it at the `impl`
form, and so also an instance of such a method, whose template is this cluster's.

**Grade.** *A refusal from a mint is placed in the text being checked:* **measured,** by
the rows. The decision is made in one function and applied at one exit. Falsifiers: a
refusal from a mint whose place lies in another text; or a pass that copies an unchanged entry of an earlier turn into the staging
table, which would make it look like this cluster's.
**Public API:** +0. **Cache:** no step; no stored shape or verdict changes.

| Row | Observes (`dev`; the place is the exact source text, and each refusal names the definition once) |
|---|---|
| PL1 | Imported `ea`, in both clause orders, and imported `e1`, each with `(use-str (ea 3))`: at `(ea 3)`, `(e1 3)`. The importing text is long enough that the template's offsets fall inside another of its forms, and the leg asserts that they do. The valid twins are accepted |
| PL2 | The three chains of the table; and a library clause whose body calls another family of the library, so that the inner mint starts inside the library's scope |
| PL3 | A library's generic implementation whose method refuses, called and used as a value: at the use, naming the method and its implementation |
| PL4 | One form per turn, **with a staging table,** as `form/tests.rs` checks in cluster mode: `e1` and `ea` published by an earlier turn and refused in a later one whose text holds the old offsets in another form. At the later turn's call |
| PL5 | Controls, with no phrase: the local family at its clause, the local definition, a local generic implementation's method that has settled; and, with a staging table, a turn that redefines `ea` and uses it, refused at the **new** clause |
| PL6 | An imported re-entry past the depth limit is at this cluster's call, with its own text unchanged and one name. An exhausted module table during a foreign mint is still `ModuleCapacity`, unlocated |

**Detection proof,** each alone:

| Fault | Fails |
|---|---|
| Every template taken as this cluster's | PL1 to PL4, PL6's depth leg, OD15's imported twins |
| Every template taken as foreign | PL5. This is §7.0.7's plant that moves a mint's refusal |
| Modules compared, the table not read | PL4 |
| The table read for `current_module` | PL2's library-clause leg |
| The template's reader asked instead | PL5's settled-method leg |
| The rule applied at the innermost level alone | PL2's first chain |
| The phrase added at every level | PL2's first chain |

TL1 is the same evidence end to end, under `--run`, `--link` and at the prompt.

**The programs change with step 1.** PL1 to PL5 and TL1 are refused today because `(zz x)` has an open
result in the definition's scheme. With §3.8 the scheme says `Int`, `(use-str (ea 3))` is a
mismatch at the call, and no instance is made. The cell would turn green without this section.
A body that only its instance refuses replaces it: `(dd Nn)`, with `dd` implemented for
`(Opt a)`, so `(defn e1 [x] (dd Nn))` and `(defn ea ([x] (dd Nn)) ([x y] 0))`. The definition is
accepted alone, and `(e1 3)` is refused as ambiguous in the instance (observed on
`cranelisp-c36`, 2026-12-17, local and imported). Imported, it is placed at an unrelated
definition of the importing file, which is this section's fault. That text already names the instance, so the
rows assert the place and one name.

### 7.0.11 What a binding group shares stays undecided while it is open

**Rules 1 to 7: built and accepted, 2026-12-17. Rule 8: to build.** Build 2 refused valid
programs without this section (DO13,
[S130 evidence delta §13.42](../../tests/plan/s130-evidence-delta.md)).

#### The faults

```clojure
(deftrait (P [a]) (pp [self :a y] 11) (anchor [self :a y] primitives/Int))
(impl P primitives/Int (defn anchor [x :primitives/Int y] 1))
(pp 3 4)
```

answered 11 before build 2. Build 2 gives "internal: a settled type would change".

- **The settled rule (§7.0.7) is right, and stays.** The binding variable `β` is
  settled too early. `pp` is checked first; its type holds `β`, and its writeback
  quantifies `β`. `anchor` then binds it. The same early quantification was there
  before, unseen.
- **The withheld set is incomplete.** It holds each method's undecided result, and
  not the other variables that several bodies of one group share.

Observed under `--run` and at the prompt, 2026-12-17, on the binaries before the
sprint, after build 1, and after build 2:

| Shared variable | The body that comes too early | Before and build 1 | Build 2 |
|---|---|---|---|
| `β`, the impl-fixed binding | A default or written method that mentions `β`, checked before the method that fixes it | Accepted | The internal text |
| A definition's parameter or result, where the definition and an implementation call each other | A method whose **type** reaches it: `(deftrait Z (zz [self] (h self)))`, `(impl Z primitives/Int)`, `(defn h [x] (if true 5 (zz x)))` | 5, where the use fixes the result | The internal text, even with no use |
| The same | A method with a **value** whose type reaches it: `zz` as `(match (h x) [(Bx v) 3])`, `h` as `(if true (Bx 5) (Bx (zz x)))` | 3 | Refused as ambiguous, §7.0.9's scan judging too early |
| `β`, through such a definition | `w1` as `(h x y)`, where only `h` fixes `y` | Refused: "does not determine" | The same |
| `β`, across two implementations that call each other | `P`'s `w1` calls `r1`, whose own implementation fixes `R`'s binding | The same refusal | The same |

The last two refuse a valid program on every binary: the group's bodies do fix the
binding. A wrongly typed twin of each accepted program is refused on every binary.

**The controls that answer.** The method that fixes `β` is checked first. Callee-first
order can arrange this: a default that calls `anchor` answers. Not every written method
does: two *written* methods fail too when the one that does not fix `β` comes first.

**What is not affected,** by probe: an implementation's target variables and a method's
own variables, which are rigid and so never bound; a higher-kinded trait's, which has no
`β`; undeclared results shared by two implementations, already withheld; a family in
a cycle with a definition or an implementation, whose queued calls already withhold its
variables; and an overloaded call on a value of `β`'s type, for the same reason.

#### The rule

**A variable that several bodies of a group share is undecided until the last body that
can decide it is checked.** Nothing quantifies it, judges it ambiguous or judges it
undetermined before then.

1. **`β` is withheld while its implementation is open.** `open_impl_methods` puts it in
   its own set, `CheckState::open_bindings`, which every reader of `drain_withheld` reads
   with it (`drain_withheld_vars`). It leaves when the implementation's last method is
   written back, immediately before `check_binding_determined` (`close_binding`). The set
   is separate because `β` leaves at one known point, and a copy of it stays.
   - A method whose type or values reach `β` is then held by the existing test
     (`reaches_drain_withheld`), and settles with the held methods.
   - Uses copy `β` and owe an obligation, as for any withheld variable. A use at another
     instance of a generic target needs its own copy: `(w1 (Bx x) x)` in
     `(impl P (Box t) …)` uses the binding of `(Box (Box t))`.
2. **An implementation's own use of its own target shares `β`.** Before
   `check_binding_determined`, each obligation on this `β` that one of its own bodies
   owes, and whose receiver is the implementation's own target, is discharged by
   unifying the copy with `β`.
   - The same holds for a method's undecided result, under rule 6.
   - It is the same binding, so it can fix `β`: `w1` as `(if true 5 (w2 x y))` and `w2`
     as `(w1 x 7)` fix `β` to `Int`, and answered 5 before. A copy alone would leave `β`
     undetermined.
   - It also refuses `(w1 x "s")` where `β` is `Int`. Every binary before build 2
     accepted that when `w1` was checked first and its type was already quantified. The
     text is §7.8's: the trait "is fixed to …, but this use fixes it to …".
   - A receiver that only the drain decides does not count here. Where nothing else fixes
     `β`, the implementation is refused as undetermined, in every order.
3. **A group's definitions are in the environment of its implementations' bodies.**
   While a group that holds both is open, the Pass-1 parameter and result variables of
   its single-signature definitions are in a second set, `CheckState::group_shared`.
   - `generalize_withholding` excludes it and `reaches_drain_withheld` counts it, each
     read under the current substitution. A method that reaches it is held.
   - `check_binding_determined` allows it. A binding that the group's definitions fix is
     judged where the records are published (`publish_pending_impls`).
   - **`copy_undecided` does not copy it,** and a reader of a pending binding does not
     rename it: uses inside a recursive group are monomorphic (spec §3.10). That is why
     it is a second set, and not part of `drain_withheld`.
   - It is filled when the group's implementations open, and cleared after the last
     definition's body, before `determine_fn_state` or `close_binding_group` generalises.
     A group with no implementation, or no definition, leaves it empty.
4. **`check_binding_determined` does not excuse `β` by itself.** With `β` out of the set
   by then, `β` is allowed only if another undecided variable reaches it.
5. **At a use, a quantified variable gets its fresh name and nothing else; any other
   variable of the scheme is resolved, and the result renamed.** `use_substitution` builds
   that one map for `instantiate_use` and `instantiate_clause`.
   - *Why not "apply the substitution, then rename",* as this rule first said. An imported
     scheme is numbered in its own module. Its quantified `5` is then replaced by whatever
     this cluster has bound as `5`. Built that way, eight cells failed, examples 22, 26 and
     28 among them.
   - *The earlier order, rename and then resolve, was not wrong.* Both readers apply
     `copy_undecided`'s map last, and that map contains the renaming, so an owner's `t`
     that the substitution brings in is renamed there. The map replaces it because it says
     the rule in one place, and not to correct a verdict.
   - **The counter is corrected as well.** `advance_next_id_past_table` skipped
     `Decl::TraitMethod`, so a fresh variable could share a number with a trait method of
     another module. No reader was known to be wrong: `use_substitution` does not resolve a quantified
     variable, and `bind_var` and `binding_of` match structure. The next reader that
     resolves before it renames would be. The walk now reads the method's scheme. *Every fresh variable is above every stored scheme's:*
     **measured** by GS12.
6. **Undecided results are copied too.** Build 1 had every use in a cycle share
   the result variable of a method still open (§7.0.2). That is right at the same target only
   (DO15, grade B,
   [S130 evidence delta §13.49](../../tests/plan/s130-evidence-delta.md)). With a default
   whose result is open, `pk`'s clauses differing in result:

   ```clojure
   (defn pk ([:primitives/Int x] 5) ([:primitives/Bool x] "b"))
   (deftrait Q (q1 [self] (pk self)))
   (impl Q (Box t) (defn q1 [x]
     (match x [(Bx v) (if true v (let [k (primitives/add-i64 0 (q1 (Bx 3)))] v))])))
   ```

   the call at `(Box Int)` fixes the shared result to `Int`, and the body then gives `t`.
   `(primitives/str-len (q1 (Bx "s")))` was 1 before the sprint and was **refused from
   build 1:** "the impl's target variable `t` is held abstract". A call between two sibling
   methods does the same. Where the result is the binding, `(deftrait (Q [e]) (q1 [self] e))`,
   rule 1 has already repaired it.
   - *This program is to be refused at its `deftrait`*
     ([§2](#the-trait-determines-what-a-default-returns)), so its result is never open in the
     end. The rule still serves a default that is determined, as `7`: inside its cluster the
     method's result is a variable until the default is read. The code stays.
   - *The premise is settled:* a method's call of its own trait's method at another instance
     is an independent use, through a sibling too, however the result is fixed (`spec`'s
     reading of language §3.10, S130).
   - `selected_method_type` reads an open method with `instantiate`, as any other.
     There is no `instantiate_open_method`, and `copy_undecided` takes no `shared` argument.
   - **A use at the method's own instance rejoins.** Its copy unifies with the method's
     result, so each can decide the other (`rejoin_own_results`).
     - *When:* in the settle loop of the body that makes the use, on every turn, and not at
       the end of the implementation as `β`'s does. A dispatch in that body may wait on the
       copy, and the equation holds as soon as the instance is known. Joining early can only
       decide more; it chooses nothing.
     - *Where:* in **any** body, a definition of the cycle included. What makes the use the
       same is its instance, not the body it stands in.
     - *The instance* is the method's when every variable of its scheme, the receiver's and
       the method's own, is used as itself. A method on a concrete target with none is always
       at its own. At any other instance, or one that only the drain decides, the copy stays
       apart.
   - So `(q1 [self] (Bx (q1 self)))` is still refused as an infinite type. Between two implementations the drain's step 4 does it.

7. **A bound can fix `β` through the group.** Meeting a bound with a pending binding
   (`meet_impl_binding`) counts as a decision when it decides something of the bound **or of
   what the open group shares,** and is then kept. Without the second half the decision was
   rolled back as a repetition, and the implementation was refused as undetermined.
   - *GS11's second leg shows it:* `w1` as `(h x y)`, `c1` as `6`, `h` as
     `(if true (via x "s") (c1 x))`. In the group `h`'s `y` **is** `β`, its `x` is `Int`, and
     `(via x "s")` requires `P` of `Int` with the binding `String`. No other type for `β`
     satisfies the bodies.
   - **A required bound may determine a binding,** by language
     [§7.3.6](../../spec/07-traits.md#736-inline-constraints-on-type-arguments): one that the
     implementation's bodies require at its own target, directly or through a helper, and never
     one that an unrelated caller requires. This rule covers a helper of the same group whose
     variables are the method's. The other shapes are rule 8.
8. **Every required bound determines, wherever the body or its helper stands.**
   **Not built** ([below](#a-required-bound-determines-the-binding)).

**Ambiguity needs no second rule.** A held method is scanned when it settles
(§7.0.9). By then each shared variable is concrete, or quantified by the group and so
truly undecided.

**Why not settle each group as it closes** (§7.0.7, "Considered and not chosen")? Its
trigger is a valid program that *withholding cannot repair*. Withholding repairs all
five rows. Settling by group would not: in DO13 one implementation is the whole group,
and the fault is inside it. The choice stands, with the same trigger.

**Considered and not chosen.** *Check first the method that fixes `β`:* the fixing
method is known only after inference, and in a cycle no order serves. *Quantify no method
of a group until the group closes:* right for definitions, but a generic target's methods
must be usable at other instances inside the group.

#### Grade, cost and place

- *No variable that a later body of its group can bind is quantified, or judged, before
  that body:* **measured,** by the rows below. Falsifier: one of the three verdicts (the
  internal text, "ambiguous type", "does not determine") on a program that answers when
  its forms or methods are reordered.
- §7.0.7's *no valid program is refused because of order* rests on this, and is
  **withdrawn until these rows are green**.
- **Cost:** more methods are held, and none is checked twice. **Public API:** +0.
  **Cache:** §7.0.8's step; a module that build 2 refused was never stored.
- **Place:** first in the correction, and built. Both matrices give the same 14,814 answers
  as before rule 6, and DO15 is green (`dev`, 2026-12-17).

#### Rows

Each runs through `check_forms`, with its methods and its forms in every order, and with
a twin that uses the result or the binding at a wrong type. The twin is refused in every
order as a mismatch or with §7.8's text, never as "ambiguous type", "does not determine"
or "internal:" ([S130 evidence delta §13.43](../../tests/plan/s130-evidence-delta.md)).

| Row | Program | Observes |
|---|---|---|
| GS1 | DO13. Also: the trait's methods reversed; two defaults; three methods, the middle one fixing `β`; two written methods; `β` fixed by a body and not an annotation; fixed by a default only | Accepted; the binding is `Int` |
| GS2 | A default that returns `y`, or `(Bx y)`; that calls a sibling default; that puts a bound on `y`, with a twin whose binding does not meet it; `anchor` calling the default; the method used as a value; a method's own `:b z` beside `β` | Accepted; the published type holds the binding and no free variable of the implementation |
| GS3 | A generic target `(Box t)`: `β` is `t`, and `β` is `Int`. A sibling that does not fix `β`, used at `(Box (Box t))`, checked before the one that makes `β` be `t` | Accepted. The last fails if a reader renames first |
| GS4 | Two implementations in one cluster, at `Int` and `String`; the second uses the first; callers in the cluster, with a bound parameter and at both receivers | Each has its own binding |
| GS5 | Own uses: the `w1`/`w2` cycle above; the same with no cycle; on `(Box t)`; `(w1 x "s")` against `Int` | The first three accepted. The last refused at that use, with §7.8's text |
| GS6 | The `zz`/`h` cycle by type, with a result of `5` and of `(Bx 5)`, one definition and two, and with no use. **Shared, not copied:** `Z` with `(zz [self] primitives/Int)`, `(impl Z primitives/Int (defn zz [x] (h x)))`, `(defn h [x] (if true 5 (zz 3)))`; its twin is `(h "s")` | Accepted; `zz` publishes the result's type. In the last, the method fixes `h`'s parameter: `h` publishes `(Fn [Int] Int)`, `(h 4)` is 5, and the twin is a mismatch, as on every binary today |
| GS7 | The cycle by value, in a written method and an inherited default; a value the group leaves undecided | Accepted; the last refused as ambiguous, naming the method |
| GS8 | `β` fixed only through `h`; `β` fixed through a second implementation in the cycle | Accepted; the binding is `Int` |
| GS10 | *Binding,* a use at another instance: `(deftrait (Q [e]) (q1 [self] e))` with the body of rule 6's program; `w1` as `(if true 5 (w1 (Bx 3) 3))`, where a later `w3` fixes `β` to `t`. *Infinite types:* a body `(Bx (q1 self))`, and the same across two implementations | Accepted, with the content's type as the result, `t`; each twin uses the result at `Int` where it is a `String`, and is a mismatch, never the target-variable text. The infinite types are refused as such |
| GS11 | `(defn via [:(P b) s :b y] 5)`, which names no method; `w1` as `(h x y)`; `h` as `(if true (via x "s") (w1 x y))`. The same with `h` as `(if true (via x "s") (c1 x))`, `c1` a method that does not mention `β` | Accepted: the bound fixes `β` to `String` through the group's variable. `(w1 3 "s")` is 5; `(w1 3 4)` is refused with §7.8's text |
| GS12 | `advance_next_id_past_table` over a table whose highest variable is in a trait method's scheme | The counter is above it |
| GS13 | Across modules: below | 12 under `--run`; the twin `(pp 3 "s")` is refused with §7.8's text |
| GS9 | Negative: no body fixes `β`, with `h` in the group and without; two methods fix it differently | Refused: "does not determine", at the `impl`; a mismatch, in the second method |

**GS13's program.** Four modules, so that the trait, its implementation and the caller
are apart, beside another impl-fixed trait:

```clojure
; p.cl
(deftrait (P [a]) (pp [self :a y] 11) (anchor [self :a y] primitives/Int))
; q.cl
(deftrait (Q [b]) (qa [self :b y] primitives/Int))
; i.cl
(import [p [P anchor]])
(impl P primitives/Int (defn anchor [x :primitives/Int y] 1))
(defn ready [] 0)
; main.cl
(import [p [P pp anchor] q [Q qa] i [ready]])
(defn k [u v w z] (let [a (all3 u v w)] (pp 3 4)))
(defn all3 [:primitives/Bool u :primitives/Bool v :primitives/Bool w] true)
(impl Q primitives/String (defn qa [x :primitives/Bool y] 1))
(defn main [] (primitives/pure (primitives/add-i64 (ready) (primitives/add-i64 (k true true true 1) (qa "s" true)))))
```

`k` must come first. Its parameters then take the numbers 8, 9 and 10, which are also the
three variables of `pp`'s stored scheme (read in the cached files of this
program, 2026-12-17), and `all3` fixes them to `Bool` before `pp` is used. A reader that
substitutes first gives `pp` the receiver `Bool`, and refuses `(pp 3 4)`. At the prompt the
same happens with the trait in an earlier turn.

*Its plant.* The substitution first, **run before the counter of rule 5 is corrected:**
once it is, the numbers cannot meet and this row is silent under that plant alone. After
it, the plant is both faults together; the reader's own row and GS12 detect each alone.

**Detection proof,** each planted alone. Run by `dev`, 2026-12-17, and red: `β` not
withheld (GS1 to GS5, GS8); own uses only copied (GS5); `group_shared` left empty (GS6 to
GS8); copied, or joined to the withheld set (GS6, whose `h` is published as generic and
whose twin `(h "s")` is accepted, and GS8); ignored by `check_binding_determined` (GS8); not
counted by the held test (GS6, GS7); quantified at a method's close (GS6); `β` still in the
set at the check (one row); the substitution before the renaming (the reader's own row, and
GS13 before the counter was corrected; that output is kept, since the row cannot be shown red
now).

Three plants failed nothing:

| Plant | Disposition |
|---|---|
| The old renaming order, for the type and for the bounds | **Unreachable: it is no fault.** Rule 5 shows the two orders equal, because the last map renames again. The claim it guarded, *no use keeps an owner's target variable*, is **asserted** for this cause. Falsifier: a reader that does not apply `copy_undecided`'s map last. The fault that rule 5 does guard is the substitution first: GS13 |
| The reader of a pending binding renames `group_shared` | **A row was missing: GS11's second leg.** With the plant the bound fixes a copy that nothing ties to `β`. The first leg is silent: its `(w1 x y)` ties the two before the pending binding is read |
| "A declared method shares the binding" | **The plant is misnamed, and is the better design.** Reading with `instantiate` copies the results and `β`; that is rule 6. The plants to run are the two opposites, each alone: **an open method's result shared** fails GS10's open-result legs; **`β` shared** fails its binding legs |

**What this invalidates.**

- Rule 6 changes §7.0.2's cycle rule: RR4 to RR8 run again, with their proofs, and so do
  the cells DO1 to DO3 and RU1 to RU7, which rest on it.
- OD1 to OD17 stay as rows. Their claim to cover every form order does not: none shares a
  variable that the group declares. More methods are now held, so OD3, OD4, OD11, OD12 and
  OD14 to OD17 and their proofs run again on the corrected tree.
- The rows of §3.3.2 and §3 step 8 run again: the determination check and the held set
  both change. So do §3.6's when built, since a default can now settle later.
- The 12,814-program comparison in §7.0.7 showed two trees with the same fault. It says
  nothing of this one.

#### A required bound determines the binding

**Designed S130; not in source** (rule 8; cells GS14 and GS21, grade C each, older than S130. GS21's
cell is green since §3.11 was built, which judges a value's bound again at the end; GS14's is not;
[S130 evidence delta §13.71](../../tests/plan/s130-evidence-delta.md)). Last in the correction
and the first to carry. Required by language
[§7.3.6](../../spec/07-traits.md#736-inline-constraints-on-type-arguments).

**The faults.** With `(deftrait (P [a]) (w1 [self :a y] primitives/Int))` and
`(defn via [:(P b) s :b y] 5)`; observed on `cranelisp-src-in1`, 2026-12-17:

| Program on `Int` | Today | Required |
|---|---|---|
| `w1` as `(via x "s")`; as `((fn [q] (via q "s")) x)`; an inherited default whose body requires the bound at a closed type, `(via 3 "s")` | "does not determine" | accepted, `String` |
| `w1` as `(h x)`, with `h` as `(via x "s")`, or calling another that is | the same | accepted |
| `w1` as `(h)`, with `(defn h [] (via 3 "s"))`; `(defn h [:primitives/Int x] (via x "s"))` | the same | accepted |
| `w1` as `(if true 5 (h x))`, with `h` as `(if true (w1 3 "s") (w1 x "s"))` | the same | accepted |
| `w1` as `(viar x y)`, with `(defn viar [:(R b) s :b y] 5)` and `R` on `Int` fixed to `String`, its `impl` before or after | the same | accepted |
| `w1` as `5`, and `(defn c [] (via 3 "s"))` or `(defn c [] (w1 3 "s"))` | "does not determine" | the same: `c` is no helper |
| `(impl P primitives/Int (defn w1 [x :primitives/Int y] 5))`, with `(defn c [] (let [k :(P primitives/String) 3] 5))` **before** it | refused since §3.11 was built, as it is with `c` after it, with one text, §7.8's | the same |

These seven rows are step 12's programs, and `test` writes each as a leg before the build (S130
evidence delta §13.207 item 3): the first five go from "does not determine" to accepted, each with
its binding, `String`; the sixth stays refused; the seventh is a control, refused before and
after, with its twin, `c` after the `impl`. It was written as accepted before §3.11's judgement at
the end of the check (GS21) was built; `test` batch 79 found it refused on `step11-a` in all three
modes and both orders, with §7.8's text. **Step 12 is not designed to move any program from
accepted to refused.** Its other new refusals are of programs refused today as "does not
determine", now refused with §7.8's text instead. A program that moves from accepted to refused in
any matrix is outside the envelope and comes to `qa` by name.

**Why.** Three causes:

- an implementation's bodies never normalise their bounds at their end; a definition does;
- while its bodies are checked, an implementation's binding cannot be read. It is recorded
  only when they are done. A body that reads it then, or earlier in the order, finds nothing
  and forgets the bound. The last row of the table was that, until §3.11 judged a value's bound
  again at the end;
- a helper's closed requirement, on `3` and not on a variable, is in no type that the
  implementation sees.

**The design: one binding, readable from the start, and one collection of what is required.**

1. **`β` is open from staging.** Registration step 7 puts each implementation's target and
   `β` in `CheckState::open_bindings`, for the whole cluster and before any body. It is a map
   by trait and type, and `PendingImpl::binding_in` reads it as it reads the pending ones. So every
   body, wherever it stands, reads an undecided `β`, gets a copy, and owes an obligation
   (rule 1). `open_impl_methods` no longer fills or clears it.
   - This serves a bound, a method use and a value annotation alike, since each reads
     through `impl_binding_in`.
   - A re-entered implementation no longer reads the binding of the one it replaces. So the
     re-entry matrix is replayed after step 12, and the rows of steps 5 and 6 that hold an
     impl-fixed binding run again.
2. **An implementation's method normalises its bounds at its end,** before its type is
   written back, as a definition does.
3. **An obligation names the body that owes it.** `UseObligation` gains `by`, the form whose
   body is being checked. It replaces the count `owed_before`. Not the span: an inherited
   default's span is the trait's text ([§4.2](#42-an-inherited-copy-has-its-own-node-identity)).
4. **An implementation's helpers** are the definitions that its bodies reach by free
   references, through definitions only. `program/order.rs` has these edges; it returns the
   set for each implementation beside the groups. A family is one definition.
   - *An edge to a trait's method is not followed.* It goes to every implementation of the
     trait, so following it would make an unrelated implementation a helper. What such an
     implementation fixes through shared types still counts, as GS8 shows.
   - A helper of an earlier turn or another module needs nothing: if it is generic its scheme
     carries the bound to the call, and if it is closed an implementation already answered it.
   - *These edges are not FD1's.* They are `program/order.rs::body_check_groups`' reference
     graph, read from the forms' free references **before** any body is checked, through the
     checker's own resolution of a spelling (`Spellings::own_member` and `methods_named`, which
     walk a qualifier, a renamed import and a re-export, Principle 24). FD1's writer,
     `record_global_reference` (typecheck §12), runs while a body is checked, so its edges do not
     exist yet when the order is made, and a helper in the implementation's own group is checked
     after it. One reading, the order's, serves both the groups and the helpers.
   - *So the rows vary the route* (§13.207 item 5), in GS15. A helper in the cluster is reached by
     the order's graph: bare; written in full in its own module (`h` qualified by its own module, typecheck §5.5); a family
     whose one clause requires the bound; and contested, its spelling also naming an imported
     candidate. *Negative:* a parameter or local of the helper's name is no helper. A helper of
     another module, imported by name, under another name, or through a module that exports it
     again, is not in the graph and needs nothing, by the bullet above; a leg for each shows the
     bound carried by its scheme and the implementation accepted with the binding.
5. **`close_binding` discharges what is owed by its own bodies and its helpers,** at its own
   target, as rule 2 does. A conflict is §7.8's text, at the second requirement.
6. **If `β` is then undetermined and a helper is in the implementation's own group,** the
   verdict waits. Such a helper is checked after the implementations. `β` stays open and is
   judged where the group closes, where `group_shared` is cleared, before any generalisation:
   first every waiting implementation discharges, then each is judged, in form order.
   Otherwise it is refused at once, as today.

**Wave A as built** (`cranelisp-step12-a`: points 1, 2, 4 and 5 and the agreement check). Two
departures, both accepted, and one leg restated (ruled 2026-12-19):

- **Where `β` is read.** Point 1 opens `β` from staging, but only the implementation's own forms
  and its helpers' forms read it; `binding_in` is given the reading site. Read from the whole
  cluster, an unrelated use stood after the `impl` got the drain's "type mismatch" in place of
  §7.8's text (`bs4_the_target_is_judged_before_the_binding`, nine legs). An unrelated body could
  only ever be refused by what it read (the paragraph below), so it gains nothing from reading the
  open `β`; it reads the binding once closed, as before. This also makes GS16's "never
  determines" hold by construction of the reading site. Rows: `bs4`'s nine legs, GS16.
- **A guard in `meet_impl_binding`.** A bound that has already read the binding at its own site is
  not met again. Each round of normalisation would otherwise copy the previous copy, one `Box`
  deeper, without end (`gs10_a_use_at_another_instance_is_independent` overflowed the stack). A
  bound meets the binding once per site, which is what rule 1's one obligation per reading means.
  Its plant is the guard removed, and `gs10` is its row.
- **A family helper, restated.** A requirement that reaches the implementation only through the
  clause a call selects is decided in the drain, after the implementation has closed, so it does
  not determine `β`. That is the timing of the overloaded receiver, and it goes with
  [Q-0102](../../sprints/questions/ruled/Q-0102-binding-fixed-only-through-an-overloaded-call.md) as the same shape: falsely refused, never falsely accepted.
  GS15's family leg therefore observes a family whose **clause body** holds the requirement, as
  `(defn h ([] (via 3 "s")) ([a b] b))` called as `(h)`: the body is a helper's form, checked
  before the implementation, and determines `β` as a closed helper does. The shape where the
  selected clause's own signature carries the bound joins GS20, refused "does not determine",
  with the overloaded receiver's disposition.
- **The cause-2 plant** ("`β` opened with its group, not at staging") reddens GS15's closed leg and
  its closed leg through a second helper. Both hold cause 2, one helper apart; the plant is
  credited.

**Wave B, two results ruled** (`cranelisp-step12-b`, 2026-12-19):

- **A rigid target variable keeps its own refusal.** In the `dispatch-binding-{self,sibling,cycle3}`
  families and their module twins, 120 rows, a method of `(impl Q (Box t) …)` uses its own method
  at another instance, `(if true v (q1 (Bx 3)))`. Step 12 now refuses them with §7.8's text, "this
  use fixes it to the impl's target variable `t`". That text is wrong for this shape. The binding
  at `(Box Int)` is fixed by the implementation, to `Int`; the use fixes nothing. What conflicts is
  the result's context, `t`, which is held abstract in the implementation's methods. That is the
  refusal of language §3.3 and §7.3.5, and its text must win, as before step 12.
  - *What restores it:* where point 5 discharges a requirement against the binding, a conflict
    in which one side is a variable rigid in the implementation being checked is reported by the
    existing rigid-target refusal, at the same place, not by §7.8's. §7.8's text is kept for two
    concrete types or a type and a value. Point 5's "a conflict is §7.8's text" is read with that
    exception.
  - *The named method moving* (72 of the 120, as `q2` to `q1`) goes with it: the old text names no
    method. The place, `121..123` in the row shown, is unchanged.
  - *Rows:* the 120 differential rows return to the old text, unchanged from `step11-a`; one module
    row of each family asserts it. *Plant:* the exception removed reddens them.
- **A default may fix the binding of `self`,** by the language
  ([Q-0103](../../sprints/questions/ruled/Q-0103-default-that-fixes-the-associated-type.md),
  withdrawn). With its result type written, `(w2 [self] :primitives/Int (via self "s"))` is accepted
  at the trait and judged at each implementation: one with no binding of its own takes `String` by
  point 5, and one fixed to another type is refused at the `impl` with §7.8's text. Without the
  written type it is falsely refused at the trait: the defect AD1, carried to Sprint 131, with its
  planned repair in [§2](#what-a-default-requires-of-the-binding).

**Review of step 12, two corrections** (`review`'s R1 and R2 on `cranelisp-step12-b`; `qa`'s UH1 and
ND1, grade B each, S130 evidence delta §13.213; designed 2026-12-19, built with the rigid-variable
exception above):

- **R1. Only a selected definition determines.** The helpers that `close_binding` counts
  (`impl_check.rs`, `owes`) are today `order.rs`' reach over the order's reference edges. Those
  edges are conservative: a contested spelling has an edge to every cluster candidate, so a closed
  `h` the call never selects, because it resolves to `m/h`, still supplied its requirement.
  - *Ruling:* the order's edges are an ordering authority only, a superset by design. They never
    decide what determines a binding (Principle 24: enumerating candidates is not selecting one).
  - *What determines:* the helpers reached by **resolved** references: each body's recorded
    references, as FD1's writer (`record_global_reference`) leaves them in the completed body frame,
    followed from the implementation's own bodies through cluster definitions only, as point 4 says.
    That record is kept in production for this, not only under `cfg(test)` as `body_references`
    is now. The set is taken when the binding is judged: at `close_binding`, where every helper
    outside the group has been checked, and for a waiting implementation where the group closes
    (point 6), where every body of the group has.
  - *A use still contested when the binding is judged* adds no helper. If it is selected later, in
    the drain, it does not determine: GS20's timing, falsely refused and never falsely accepted.
  - The order's reach stays for ordering and for point 6's question, whether a helper is in the
    group.
  - *The agreement check stays as it is* (§13.213 item 1, `qa`'s preferred form). It asserts that
    every resolved reference is within the order's reach. Determination now reads the resolved
    references themselves, so an extra edge in the reach, R1's case, can no longer reach a verdict,
    and no reverse direction is needed.
  - *Rows,* in GS15: the review's program, a closed local `h` whose call `(h x 1)` selects `m/h`,
    refused "does not determine"; its controls, `(m/h x 1)` written in full and `h`'s body `5`, the
    same; `(user/h)`, accepted with `String`; and the review's program with `(w1 3 4)` added, refused
    "does not determine", not with §7.8's text, which on `step12-b` showed the unused body had fixed
    the binding. *Plant:* the determining set taken from the order's reach (`step12-b`) reddens the
    first row.
- **R2. A read is one bound's, not one span's.** `meet_impl_binding`'s guard skips a bound when an
  obligation at its span already owns or holds a copy of the binding it reads. Two bounds of one
  call share a span and read the same open binding at different receivers, so the second is
  skipped, and which one is skipped follows hash-map order (`normalise_bounds_once` sorts by span
  only).
  - *The guard's key:* the bound itself. `UseObligation` records the bound whose read made it: the
    constraint's own variable, the key it has in `active_constraints` or `body_constraints`, and the
    trait. The guard skips a bound only when an obligation made by **that bound** exists. GS10's
    re-read is the same bound in a later round, so it is still skipped and its termination holds;
    two bounds of one call each read once.
  - *A total order:* `normalise_bounds_once` sorts by span, then trait, then the constraint's
    variable. With the guard keyed by bound the verdict does not depend on the order; the order
    fixes which requirement a conflict names as the second, so the text is the same every run.
  - *Rows,* in GS10: the review's `both` program on `(Box t)`, `(both x "s" (Bx 3) 4)`, refused with
    §7.8's text, which `test` asserts whole (§13.213 item 2):

    ```text
    impl of trait `P` for `user/Box`: method `w1` does not conform: trait `user/P` on `(user/Box primitives/Int)` is fixed to primitives/String, but this use fixes it to primitives/Int (spec §7.8)
    ```

    The first bound in the total order, on `x`
    at `(Box t)`, fixes the binding to `String`; the second, on `(Bx 3)`, is the use. The prefix is
    the one the method conformance producer writes on `step12-b`; `dev` confirms it on the build; its valid twin, `"t"` for `4`, accepted, and used through `(w1 (Bx true) "s")`
    answering 5; the two requirements at two calls, refused as today; GS10's nested instance,
    which terminates. Each program is checked 20 times in one process, so each check iterates fresh
    hash maps, and gives one verdict and one text.
  - *Plants,* each alone: the guard keyed by place only (`step12-b`) reddens `dev`'s forced-order
    row, which hands the two bounds to the guard in each order: in one order or the other the conflict
    is not refused with §7.8's text, or the valid twin is refused; GS10's nested-instance row stays
    green under it (§13.213 item 4); the sort by span only reddens the repetition leg of the conflict row, whose text
    then names either requirement; the guard removed reddens GS10's nested instance, which
    overflows.

**Where typecheck iterates a hash map on the way to a verdict or a text** (§13.213 item 3).
*Reviewed, not a grade:* a reading of the production code, 2026-12-19, with no run behind any row.
ND1's correction repairs the first row only. The others are recorded for `qa` to allocate; none is
known to have changed an observed verdict. "Ties" means the sort that follows has equal keys.

| Site | Map | Order decides | Sorted after |
|---|---|---|---|
| `traits/dispatch.rs::normalise_bounds_once` | both constraint stores | which bound represents a receiver and trait, which is unified first, where a conflict is placed; ND1 | by span: ties, and every synthetic span ties. ND1 makes it total |
| `program/drain.rs::bounds_on`, read by `copy_undecided` and `discharge_together` | both constraint stores | the order of an obligation's copies, so which mismatch the discharge reports | no |
| `checker.rs::instantiate_use` | a scheme's constraints | the bounds handed to `copy_undecided`, as above | no |
| `traits/default_type.rs::held_binding` | both constraint stores | which binding a default's reading takes when two bounds of one trait are not yet unified (a verdict) | no |
| `traits/registry.rs::Renaming::schemes` | a scheme's constraints | whether two trait declarations are the same interface: a trial can leave a partial renaming behind (a verdict, possible) | no |
| `ownership/fixpoint.rs`, the universe and the worklist | a symbol table's view; the dependency map | the number of visits, so whether the cap refuses a cluster (a verdict at the cap only) | no |
| `checker.rs::attach_constraints`; `program/body.rs::retain_body_constraints` | both constraint stores | the order of one variable's bounds in a published scheme and as shown | no |
| `traits/monomorphise.rs::verify_constraints` | a scheme's constraints | which failing bound an instance's refusal names | no |
| `traits/target.rs::with_methods`, read by `target_satisfaction` | a scheme's constraints | which refused bound the "requires" text names | by position and trait: ties for one trait twice, or for subjects outside the target |
| `crates/cranelisp-typecheck/src/adt.rs::reconstruct_accessor_alternatives` | a symbol table | the order of an accessor's alternatives in the ambiguity hint; its comment's claim of registration order is wrong | no |
| `program/finalize.rs::finalize_annotations_and_publish` | the overload drafts | which family's internal error is reported first | within a family only |
| `crates/cranelisp-typecheck/src/program/register/multi_sig.rs::finalize_multi_sig_variant_types` | the mangled names | which internal error is reported first | no |

*The three sites that can reach a verdict* (§13.214). For each, whether two entries can compete so
that order changes the verdict, with a program for `test` to run 30 times on `step12-b`. Whatever the
runs show, `dev` gives all three, and the drain's `bounds_on`, a total order in ND1's pass.

- **`held_binding`: no program can change the verdict; only a text.** Two bounds of one trait
  on one receiver hold one binding, since a binding is a function of the trait and the type.
  Normalisation, which runs before any verdict, unifies the two or refuses them. Whichever binding
  `held_binding` takes, the equations that end the check are the same set, and unification's
  success does not depend on their order. *Program,* run all the same, with `via` and
  `(deftrait (P [a]) (w1 [self :a y] primitives/Int) (pk [self :a y] y))`:
  `(defn g [x u v] (do (via x u) (via x v) (pk x u)))`, accepted; its twin with `u` annotated
  `primitives/Int` and `v` `primitives/String`, refused. *Falsifier:* either gives two verdicts.
- **`Renaming::schemes`: no program can change the verdict.** Each step is forced. The types are
  matched first and bind every variable they hold; a bound's binding is then matched against the one
  right bound of the same trait, since a stored scheme holds at most one bound of a trait on a
  variable. A trial that fails leaves bindings behind only when it returns false for the whole
  comparison. So the visiting order reaches the same renaming or the same refusal. *Program:*
  `(deftrait (Q [e]) (qm [self] e))` and `(deftrait (R [a]) (m [self :(Q b) x :(Q c) y :b z :c w]
  primitives/Int))` entered twice, accepted as the same declaration; its twin whose second entry
  swaps `:c z :b w`, refused as a changed declaration. *Falsifier:* either gives two verdicts, or a
  stored scheme with two bounds of one trait on one variable.
- **The ownership fixpoint's cap: not shown either way.** The cap,
  `universe × (max_params + 4) + 32` (`ownership/fixpoint.rs::compute_cluster`), bounds the rises of
  each summary, not the visits a worklist order spends re-reading a callable with many dependents.
  So a cluster near the cap could be refused in one order and not another. *Program:* 30 functions
  of eight parameters in one recursive group, each calling the next in a ring and a hub that calls
  all of them, passing every parameter on; accepted. *Falsifier:* a refusal for an exhausted cap in
  any run. Under the total order the visit count is one number per program, and a cap reached is
  then a fault of the cap, not of the order.

Sites where order decides only how fresh variables are numbered, which leaks into a text only through
a later sort or name by number: `traits/dispatch.rs::impl_binding_in`,
`program/drain.rs::discharge_together` (through `rename_for_discharge`), `checker.rs::unify_owning`,
`traits/target.rs::renamed_apart`. About sixty other iterations were read and judged insensitive:
collected into a set or map, sorted on a total key, or read by `any`, `all` or an injective lookup.

What an unrelated body owes stays for the drain. It is compared with the settled binding
there, and can only be refused.

**Considered and not chosen.** *Keep a second list of closed bounds* beside the obligations:
it repairs the helpers and not the last row, and two lists answer one question. *Every
requirement in the group determines:* a group holds callers by the conservative edge, so an
unrelated implementation would determine. *Judge every binding after the drain:* a caller's
copy would then be discharged in the same step as a helper's, with nothing to tell them apart.

**One shape stays refused:** a receiver that only an overloaded call decides,
`(via (ov x) "s")`. It is not known to be the target until the drain (rule 2), and a method
use in that place is refused the same today. It is refused in every order, and an annotation
on the method's parameter repairs it. It is a gap against language §7.3.6 (grade C): falsely
refused, never falsely accepted. GS20 describes it and closes nothing. It closes when the
language states the limit, or when the user carries it by name with a red cell.

*GS20's cell after step 12* (§13.207 item 2). `s130_gs20_overloaded_receiver` asserts acceptance,
as language §7.3.6 reads, and is red today. **Step 12 does not turn it green, and the refusal
stays:** nothing here lets a receiver decided only in the drain fix `β` before the implementation is
judged, and judging every binding after the drain is the shape not chosen above. The cell is the
red cell of that carry. Its disposition is the user's, by name, or `spec`'s, if the language states
the limit; then the cell asserts the refusal instead.

**A value annotation counts.** `(let [k :(P primitives/String) x] 5)` requires the bound, so it
determines `β`. Language §3.3.3 says such an annotation changes nothing of its
*expression*, and that holds. This is a reading, for `spec` to confirm; it follows from
point 1 and nothing is built for it.

**Grade.** *The verdict does not depend on which body or helper requires the bound:*
**measured.** Falsifier: a program of the table refused when a bound moves into a definition.
*An unrelated body never determines:* **measured.** Falsifier: an implementation accepted
whose binding is in no body it reaches. *No wrong binding is accepted by order:* **measured,**
by GS16.

**Size: medium.** Four places in typecheck: staging, `order.rs`, the obligation and the two
closes. **Public API:** +0. **Cache:** §7.0.8's step. More programs are accepted, and those
newly refused could not have been right.

**Acceptance is on this section's terms,** since the mechanism changes: `β` is undecided for more
bodies than before, so more are held. Both matrices, with no verdict changed outside a list
written before the build; the differential pass; the full run; and each plant alone, its
output kept. The cell GS21 is GS16 end to end: the value annotation before and after the
`impl`, at the prompt and from a file, with its twin `:(P primitives/Int)` accepted in both.

| Row | Program | Observes |
|---|---|---|
| GS14 | The first two rows of the table, on `Int`, and on `(Box t)` as `(match x [(Bx v) (via x v)])`; the bound on another trait, with that `impl` before and after | Accepted; the binding is the one required; the twin call at another type is §7.8's text |
| GS15 | The helpers: generic, through two, closed on a literal, closed by an annotation, a family whose clause body holds the requirement, in the group and outside it; a method use in place of the bound | Accepted, in every form order. A family whose selected clause's signature carries the bound is GS20's shape |
| GS16 | The unrelated caller: by bound, by method use, by value annotation, each before and after the `impl`. Once with nothing fixing `β`, once with `β` another type | "does not determine"; a refusal with §7.8's text. Never accepted |
| GS17 | Two requirements that differ, in one body, in two methods, in a body and a helper; `(via x y)` alone; `(via x z)`, `z` the method's own variable; on `(Box t)`, `(via (Bx 3) "s")` alone | The first three: §7.8's text. The others: "does not determine" |
| GS18 | Two implementations of `P`, on `Int` and `Bool`, where only the second has `(w1 3 "s")`, and the first's own bodies do not call it | The first is refused: "does not determine" |
| GS19 | An implementation entered again: the bound fixes the same type; another type | Accepted; §7.3.6's text, naming the one replaced |
| GS20 | `(via (ov x) "s")` | "does not determine", in every order. A description of the gap above, and not a rule. Its cell, which asserts acceptance, stays red after step 12 |

*Detection proof,* each alone: `β` opened with its group and not at staging (GS15's helper
outside the group, GS16's annotation before the `impl`); the methods' bounds not normalised
(GS14); own bodies only (GS15); direct references only (GS15's two helpers); method edges
followed (GS18); every obligation of the cluster taken (GS16); attribution by span (a default
inherited by two implementations, in GS14); no waiting for the group (GS15 in the group);
the target not compared (GS17's `(Bx 3)`).

**For `qa`: the dimension the order matrix lacked.** It permuted forms around what an
*overloaded call* leaves undecided. It had no variable that the **group itself declares
and several of its bodies share**. Two axes: an impl-fixed binding × which body fixes it
(an earlier or later method, a default, an own use, a definition, another
implementation) × what reaches it first (a type, a value); and a cycle between an
implementation and a definition × an undeclared result or a value. Each is crossed with
method order, form order, used or not, and the twin.

## 8. Monomorphisation

`monomorphisation.md` is the subsystem design. This section records only what
the trait subsystem contributes to it.

- **Collection and driver.** `program/mono_collect.rs::pass4_monomorphise` runs in
  the settlement windows of `monomorphisation.md` §3.3 and derives one complete
  `MonoDemand` per use. Instance identity is the demand's `InstanceLink`
  (`monomorphisation.md` §3.5), not a trait-side mangled key.
- **Engine.** `traits/monomorphise.rs::monomorphise_call` instantiates one template
  from a demand. Its phases and the state channels they preserve are in
  `monomorphisation.md` §3.9. The ambiguity backstop refuses a non-concrete
  instance body (`monomorphisation.md` §4).
- **Cross-module scoping.** An imported template is rechecked in its defining
  module and verified through the instantiation's variable map, and impl lookup
  roots at the trait's home (`monomorphisation.md` §3.7).
- **Output.** An instance is an ordinary concrete entry in the caller's module,
  and its codegen view rides the entry. `MonoDefn` is a plain `Defn` wrapper
  (`monomorphisation.md` §3.6).
- **REPL.** REPL input takes the same `check_forms` path. There is no separate
  REPL monomorphisation pass.

## 9. Multi-signature definitions

Multi-signature definitions are `monomorphisation.md` §11:

- a call that selects a clause records `ResolvedCall::SigDispatch`;
- a clause that calls trait methods is its own constrained template, reached
  through the drain (§11.4). Its constraint stays on that template entry's
  scheme, which is what displays read;
- the importable-symbol predicates are `signature-match.md`.

## 10. Invariants

Violating any of these is an implementation bug.

**Storage and registration**

1. **Dispatch reads settled identity.** A trait-method use reaches dispatch as one
   canonical `TraitMethodRecord`, either because its spelling resolves uniquely or
   because use-site selection chose it. Dispatch reads the trait and its home from
   that record (§1.4, §7.0.1).
2. **Re-registration by interface.** `register_trait_decl`'s same-module probe
   answers identity only. An equivalent declaration is staged when the trait is
   live and writes nothing when it is already staged; a different same-module
   redeclaration is rejected (§2 step 1, [Interface identity](#interface-identity)).
3. **Impl completeness.** Every impl provides every non-default method.
4. **Impl type-correctness.** Every impl method body checks against the trait
   signature with `Self` set to the concrete target.
5. **Decision-45 placement.** A shell lives in the trait's defining module under
   `trait_impl_key`. Discovery probes that one key. The method definitions live
   in the writer's module, and the shell's `impl_module` points there.

   5a. **Record and shell in bijection.** At every commit boundary, the writer's
   records and the shells its registration wrote are in bijection, with at most
   one record per `(impl_type, trait)` per writer
   (`design/arch/trait-impl-cache-carrier.md` §3).
6. **Record consistency.** A `TraitMethodRecord` names a trait whose declaration
   exists at that home and declares that method.

**Constraints**

7. After generalisation, every `Scheme.constraints` key is one of the scheme's
   quantified variables.
8. `active_constraints` is not cleared between forms within a cluster.
9. `generalize` resolves constraints through the substitution before attaching
   them.

**Monomorphisation**

10. **Templates are not compiled.** A constrained definition is
    `Life::Template` and carries no slot. Only concrete instances reach codegen
    (`typecheck.md` §9.3).
11. **Per-instance views.** Each instance's body view rides its own entry, never
    a program-wide map.
12. **One instance per identity.** Uses with the same complete substitution share
    one instance (`monomorphisation.md` §3.5).
13. **Mangle lock-step.** Dispatch and definition mint through the one
    `mangle_trait_method` against the same `FQTypeName` (§3.1).

    13a. **Canonical trait identity lock-step.** Every impl method (explicit,
    default and HKT) and every re-impl enrolment and finalisation lookup mints
    from slot 1's one resolved `FQTraitName`. Source qualification is never part
    of a method symbol and is never re-resolved after the impl seam.

**Resolution**

14. **Span-keyed resolutions.** A resolution is keyed by its `Apply` span, and each
    span has at most one. A span with no resolution is an ordinary call.
15. **Deferred completeness.** After the cluster's drain (§7.0.3), every
    trait-method use with a concrete dispatch type has a resolution. Uses
    with a variable dispatch type are template-body calls, resolved in instance
    rechecks.

**Provisioning**

16. **One registration path.** Core traits and user traits use the same
    `register_trait_decl` seam and the `register_cluster` path for `impl` (§5).

## 11. Open items

- **Dead default-body fallback.** `generate_default_methods` skips every method
  without a parsed default body before its hard-coded fallback runs, so
  `type_resolve::build_default_body` is reachable only from its own tests. The
  production `stdlib/compare/eq.cl` declares `!=` as required. Retire the helper
  and its tests (`dev`, typecheck). This finding comes from reading the source.

## 12. Cross-references

- `design/typecheck/typecheck.md` — master design (this document is subordinate).
- `design/typecheck/monomorphisation.md` — the instance engine, settlement
  windows, cross-module scoping and multi-signature definitions.
- `design/typecheck/qualified-trait-impl.md`, `hkt.md`,
  `s116-method-signature-resolution.md`, `use-site-candidate-selection.md`,
  `fixme-0365-field-accessor-dotted.md` — the neighbouring subjects listed at the
  top.
- Sources: `crates/cranelisp-typecheck/src/traits/`; `checker.rs`
  (`method_to_trait_with_state`, the home-rooted impl probe, `generalize`);
  `program/register.rs`; `program/mono_collect.rs`.

---

## Former section numbers

| Former | Now |
|---|---|
| §1.1–§1.5 (registry-free model, `ModuleEntry::TraitDecl`, `ModuleEntry::TraitImpl`, `trait_origin`, `ActiveConstraints`) | §1.1–§1.5, restated in the current `Decl` vocabulary |
| §2 "Registration pipeline" (the name-freedom gate) | §2 step 1. There is no name-freedom gate; sharing a spelling is not a conflict |
| §3 "Sprint 117 — slot 1 is resolved once" | §3, introduction |
| §3.2 TB-24 (poly-applied target) and TB24b (constraint slot) | §3.2; the constraint slot is §3 step 8 |
| §5 "12 core impl registrations" | Removed. The core traits are standard-library source (§5) |
| §7.0.1 D2 | §7.0.1 |
| §7.0.2 D1 (constraint display for multi-signature clauses) | §9. Displays read the clause template's scheme |
| §7 "ResolvedCall", "`primitive_for_trait_method`", "`concrete_type_name`" | §7 steps 3, 5 and 6 |
| §9 "Known interaction limit" (multi-signature with constraints) | Resolved; `monomorphisation.md` §11.4 |
| §11 "Evolution notes" | §11 "Open items". The former follow-ups have landed or were withdrawn |
