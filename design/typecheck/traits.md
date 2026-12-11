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
parameter names, its docstring and the owning `FQTraitName`. It has the trait's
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
  (`instantiate_constrained`) and when a written `:C x` parameter is registered
  (`resolve_bound_param`);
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
   the trait. Cluster orchestration can retry a module from the top, so an
   identical re-submission is a no-op. A different declaration under the same name
   in the same module is rejected (spec §7.1). The probe answers identity only. A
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
   `register_hkt_trait` ([HKT kind derivation](hkt.md#51-kind-derivation-at-declaration-consumers-read-type_params)). Every later consumer reads the kind from
   `type_params` alone (Principle 24).
4. **Occurrence rule** for conventional traits (below).
5. **Write.** One fresh variable stands for the implementing type, and every
   method shares it. Each method's scheme quantifies that variable, constrained to
   the trait. The method records are installed first, then the trait binding.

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
2. **Kind check** (`hkt.md` §5.4). Slot 1 must echo the declared head shape and,
   for a higher-kinded trait, the constructor-variable spelling. For a
   conventional trait over an ADT, the target must be applied to exactly the
   type's declared arity. Under- and over-application each have their own
   diagnostic.
   - **The target head resolves once and is classified by its declaration**
     (S127, T-0985). `checker.rs::resolve_impl_target_head`, qualifier-aware
     and filtered to type candidates (spec §8.6.5 rule 2), yields the head's
     declaration. An intrinsic type record is "not a type constructor"; a
     defined type compares its declared `type_params` against the
     application. The higher-kinded gate and the conventional arity gate read
     that one result, and `impl_target_identity` takes the target's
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
     `Vec`-specific branch. Owed by `dev`(typecheck): the `builtins.rs` test
     mirror still declares no parameter, and `crates/cranelisp-typecheck/src/resolve.rs::resolve_named`
     still holds the carve-out keyed on the literals `primitives` and `Vec`;
     the mirror declares `a` and the carve-out is deleted
     ([typecheck §12](typecheck.md#12-designed-changes-not-yet-in-source)).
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
     form's position. Nothing of either form is checked or committed; the Pass-1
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
     coherence decision, compares no `impl_module`, and keeps no second detector; the
     cluster-local duplicate test above is a different rule (one cluster, one form per
     pair).
   - **Typecheck adds only the location.** The types refusal carries no location.
     `stage_trait_impl` (`traits/impl_check.rs`) sets the `impl` form's span on a
     refusal from `stage_trait_impl_shell` whose location is unknown, and keeps its
     variant and message, so the binary reports it at the `impl` form, never at
     `0..0`. In source the call propagates the refusal with `?` unlocated; `dev`
     (typecheck) adds that one `map_err`, with a module test whose fixture stages a
     shell from one module and then a different `impl_module` for the pair, asserting
     the location is the second form's span and the message names the first module.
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
   cannot reach the next (`typecheck.md` §5.2 item 3). Not yet in source
   ([typecheck §12](typecheck.md#12-designed-changes-not-yet-in-source)).
   - The implementation's method entries are retained here, at the start of its own
     step 8, not at step 7. Nothing writes the method entries before their own body
     check.
   - Each trait reference in the target's constraint slot (`(Box :Disp a)`)
     resolves through `resolve_trait`. An unknown trait is `TraitNotFound`, for
     every impl kind.
   - `Self` is seeded to the concrete target and each signature resolves against
     it. Arguments of a polymorphic target bind as variables (§3.2).
   - The body is checked by `check_defn_body_with_types` (`inference.md` §4.3)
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
     2. **Writeback withholds what closed items reach.** Let `W` be the free
        variables of the closed items. The declared scheme generalises the
        method's type over every free variable not in `W`, exactly as a variable
        free in the environment is not generalised. A receiver variable stays
        quantified, so same-cluster uses instantiate it freshly; a variable in
        `W` is shared by every use until the drain binds it.
     3. **Hold, then settle at one point.** Any method with drain work, open or
        closed, is declared with that scheme and held in
        `CheckState::pending_impl_views`, by mangled name, with its checked body
        and callees; nothing settles it at writeback. A method with no drain
        work settles at writeback, as a concrete view or a template.
     4. **The settlement point** is immediately after the final auto-curry drain
        ([monomorphisation §3.3](monomorphisation.md#33-the-driver-and-its-settlement-windows)
        step 3) and before step 4 and both harvest windows. Each held method's
        scheme becomes `generalize(apply(subst, declared type))`; a concrete
        result builds its strict view and settles concrete, anything still open
        settles as a template. That settled scheme is the one published:
        publication never re-publishes the writeback scheme of a held method.
        This holds only because every use instantiates the declared scheme,
        the selected-implementation refinement included
        ([§7](#7-method-resolution), "Result refinement").
        Its callee harvest takes the late resolutions, as the checked bodies'
        does.

     | Receiver | Result | Same-cluster consumer | Later-cluster consumer |
     |---|---|---|---|
     | concrete | independent of drain work | instantiates the declared scheme; concrete view at the settlement point | reads the settled concrete scheme |
     | concrete | decided by a closed item | shares the `W` variable, bound by the drain | reads the settled concrete scheme |
     | generic | independent | instantiates the receiver freshly; template settled before window 1, so its demands are minted | reads the settled template |
     | generic | decided by a closed item (`(impl T (Opt a))` inheriting `(value [self] (pick 1))`) | receiver fresh, result shared and bound to `Int` | reads `∀a. (Fn [(Opt a)] Int)`, so `(value (Some 1))` derives its instance |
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
   registers them after the sweep exactly as it registers today's Pass-1 return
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
  every method body has settled, as the last fallible act before the method and shell
  tokens commit; on a body error the shell and method entries are restored and the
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

**What else a user can meet.** The published body of an inherited method carries
copy spans, as a macro expansion's does; a consumer that locates by span (a
backend error) shows a synthetic position. No consumer treats these spans as
`Span::SYNTHETIC`: that value is `0..0`, and the allocator never issues it, so
the all-local license of `MonoExpr::synthetic_local_from_expr` is not granted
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
  later reads its `Life::Template { kind: TemplateKind::Constrained(_) }` state
  from the table rather than a parallel marker.
- **Final.** Finalize regeneralises every definition after all bodies. A
  definition whose final scheme has no constraints, because later call sites
  pinned its variables, settles concrete (`monomorphisation.md` §3.3 step 1).
- **Re-resolution.** `resolve_deferred_trait_calls` then retries calls that were
  unresolved when first seen ([method resolution](#7-method-resolution)).

## 7. Method resolution

`try_resolve_trait_method` runs in `infer_apply`. It returns a `PendingDispatch`:
either a resolved `ResolvedCall` recorded at the `Apply` span, or nothing, in
which case resolution is deferred.

1. **Owning trait and home.** Resolve the method's record (§1.4). A name that is
   not a trait method is not dispatched here.
2. **Dispatch type** (S127, defect 1076; spec §7.1.1, §7.1.4).
   - **Conventional method.** The dispatch type is what the method's own
     scheme binds its `self` variable to at this call. The registered scheme
     constrains exactly one variable by its own trait, and that is `self`
     (§2); the occurrence rule (§2) guarantees it occurs. Match the scheme
     against the settled call: the argument types present, paired position
     by position, plus the call's recorded result type. Read the binding of
     the `self` variable. One rule covers `self` in any parameter, nested
     inside a parameter (`(Option self)`), and in the result only. Pairing
     only the arguments present keeps an auto-curried partial call correct.
     If `self` is still unbound, the call defers.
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

**Result refinement from the selected implementation.** Once a call dispatches to
a concrete implementation, `infer_apply` (`infer.rs`, after `settle_dispatch`)
refines the call's result from the selected method's stored scheme, because a
default with an unannotated result leaves only a fresh variable on the trait's
carrier.

- **The selected scheme is a use, so it is instantiated.** Each quantified
  variable of the method gets a fresh variable at the call; the call never binds
  the method's own variables. Step 8 (§3) settles a held method as
  `generalize(apply(subst, declared type))` and relies on this: a call that
  unified the stored scheme directly would bind its quantified variables and
  settle the method at the caller's type (a generic receiver's independent result
  published as `(Vec Int)`). Every reader of an implementation method's scheme
  instantiates it; none unifies it in place.
- **A saturated call refines parameters and result.** The instantiated
  parameters meet the argument types, so a result that follows the receiver
  refines, then the instantiated result meets the call's result.
- **A call that does not supply every parameter refines nothing.** An
  auto-curried partial call leaves `infer_apply` through the auto-curry path
  before dispatch, so it never reaches the refinement; its result is a function
  of the remaining parameters, and the drain resolves it. At the refinement, a
  parameter count different from the argument count is therefore not a shape the
  checker produces. If one arrives, neither the parameters nor the result is
  unified: pairing a selected result with a non-saturated call's result would
  equate a value with a function. In source the parameters are skipped but the
  result is still unified; `dev` (typecheck) guards the result unification with
  the same count test. Falsifier: a call reaching the refinement with fewer
  arguments than the selected method has parameters.

**Deferred resolution.** A call whose dispatch type is still a variable has no
entry. `resolve_deferred_trait_calls` walks a body and retries each trait-method
`Apply` that has no resolution, reading argument types from the substitution-
applied `expr_types` rather than re-inferring. It runs after each body, again in
finalize over every body, and inside impl-method and monomorphisation rechecks.
A call still unresolved in a template body resolves when an instance is
rechecked.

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
2. **Idempotent re-registration.** `register_trait_decl`'s same-module probe
   answers identity only. An identical re-submission is a no-op, and a different
   same-module redeclaration is rejected (§2 step 1).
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
15. **Deferred completeness.** After finalize's `resolve_deferred_trait_calls`,
    every trait-method call with a concrete dispatch type has a resolution. Calls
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
