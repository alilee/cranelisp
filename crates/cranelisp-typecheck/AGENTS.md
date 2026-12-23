# cranelisp-typecheck — local conventions

Entry guidance for `dev` narrow-deployed to this crate: constraints a locally
reasonable edit would break, and where their canonical account lives. The
crate design is [`design/typecheck/typecheck.md`](../../design/typecheck/typecheck.md)
(document map §10); the public contract is the crate-root rustdoc in
`src/lib.rs`.

## Written type variables

Required behaviour: `spec/03-types.md` §3.3.1–§3.3.5. Canonical design:
[`inference.md`](../../design/typecheck/inference.md) §"Written type
variables".

- A **bare** written var (`:a`) is a flexible inference variable with a display
  name. `written_var_scope` threads only lexical co-reference; nested `fn`
  closures share the enclosing frame. Do not add rigidity to the bare path.
- In a `defn` body, `BodyFrame.rigid_vars` holds only parameter vars that
  already carry an asserted constraint (`:C x`) at Pass-2 entry. A bare param
  that accrues a constraint from body use stays flexible.
- An implementation-method frame also holds the signature's method-local vars
  rigid, and the impl's target vars in `BodyFrame.held_vars`. Every pending
  impl's target vars stay held until it settles (inference §4.3; traits
  §3.3.2).
- Every unification of the cluster reads the one rigid set,
  `checker::rigidity` / `CheckState::rigidity` (the body frame plus every
  pending impl's target vars), through `unify::unify_in`. Do not pass a
  site's own set; `unify_with_rigid` serves only scratch comparisons and
  tests. A rigid var must not bind to a concrete type; two rigid vars merge.
  A held var binds to nothing, another rigid var included.
- A value annotation naming a trait (`:Num2 5`) is a satisfaction check only:
  it neither unifies nor disambiguates return-type dispatch. A concrete
  non-nominal type (`Fn`) implements nothing and is rejected.
- There is no eager "polymorphic value escapes" check; rank-1 polymorphic
  returns are legitimate. Multi-type use and rank-2 fail in unification;
  a result-only var is caught by the §3.11 ambiguity gate.
- `resolve::resolve_type_expr` is the sole `TypeExpr -> Type` walk, driven by
  `TypeExprCtx`. Extend the context; do not add a local mint-on-miss resolver.
  A `/`-qualified name never mints a type var.

## Codegen views

Canonical: `program/support.rs::build_concrete_codegen_view` rustdoc and
[`non-concrete-producer-obligations.md`](../../design/typecheck/non-concrete-producer-obligations.md).

- Concrete source bodies get their view through that one helper; only a
  `Life::Concrete` callable gets one. Synthesised constructor and accessor
  bodies build theirs at the synthesis site; templates carry none.
- The helper returns `Result<Option<MonoDefnVariant>, _>` and its two
  `ViewBuildError` arms differ deliberately. `NotConcrete` gets bounded
  defaulting then a located ambiguity error. `Unresolved` (a real-span
  `Var`/`Apply` with no recorded verdict) **propagates**. Never `.ok()` it:
  swallowing it ships an unresolved body to the backend, where it resurfaces
  as an unlocated codegen error.

## `callees` completeness

Canonical: [`checked-body-publication.md`](../../design/typecheck/checked-body-publication.md)
and `design/int/session-transaction.md` §3.2.

- A checked body's `callees` names every statically resolved user-function
  reference, call and value position alike. It is harvested by the one
  `crates/cranelisp-typecheck/src/program/callees.rs::harvest_callees` projection from the resolution delta
  plus `BodyFrame.user_fn_refs`.
- A new body-check seam uses the shared `BodyFrame` wrapper and routes through
  `harvest_callees` before publication. Do not publish a body and mutate its
  callees afterward; missing edges silently starve the session transaction's
  affected-set closure.
- Self-edges, non-`UserFn` kinds, dotted member references and mono-instance
  rechecks record no edge.
- Changing what `callees` records changes `.meta.json` meaning: bump
  `CACHE_SCHEMA_VERSION` in the same change-set.

## Name resolution

Canonical: spec §8.6; [`use-site-candidate-selection.md`](../../design/typecheck/use-site-candidate-selection.md);
`design/arch/symbol-table-lifecycle.md` §3, §5.8–§5.9.

- The prelude is an implicit `(import [prelude [*]])`. Its fallback is a
  resolution mechanism, not an outer scope. It is decided once per module
  (`PreludeFallback`) and applied inside `cranelisp_types::ResolutionScope`.
- Route every bare-name reference through `scope_resolve` / `scope_resolve_in`
  (one terminal, rejecting a multi-candidate spelling) or
  `scope_resolve_candidates` (the full candidate set, for selection). Do not
  re-thread `prelude_fallback_target` at a new call site or add a name-key
  shortcut to primitives.
- A local definition, import, export, prelude binding or derived member may
  share a spelling with distinct canonical identities; the spelling then
  denotes a candidate set resolved at each use (spec §8.6.4–§8.6.5). Nothing
  is rejected, shadowed or chosen by declaration order at registration.
- The raw current-module `probe_module_entry_owned` answers same-module
  identity (idempotent re-registration, REPL redefinition), never scope.
- A reader holding an `FQTypeName` reads its type with
  `TypeCheckEnv::type_def_by_identity`. Never pass its halves to a scope
  lookup such as `lookup_type_def_in_module`: another type's constructor may
  share the spelling, and the scope resolve then reports it as ambiguous
  ([typecheck §3.3](../../design/typecheck/typecheck.md#33-cross-module-lookups)).
- No constructor is internal: visibility alone decides who may name one.
  `IO` is opaque because it has no constructors, so its spellings miss through
  the ordinary paths. Do not add a name-keyed gate or exhaustiveness exemption
  ([IO typing §1](../../design/typecheck/io-types.md#1-constructors-and-opacity)).
- An own-module qualified spelling (`cur/f`) always names the current
  module's declaration; no binder captures it (spec §8.6.1). Value and callee
  spellings are decided once by `checker.rs::normalize_self_qualified`, whose
  `ValueSpelling` outcome is the only gate for environment reads
  (`ValueSpelling::is_local`); do not strip a current-module qualifier anywhere
  else. `refuse_qualified_local_verdict` turns a qualified reference recorded
  as `VarRef::Local` into a located error
  ([typecheck §3.7](../../design/typecheck/typecheck.md#37-own-module-qualified-names)).
- A bare `/` or `//` is a value name, not a qualified reference. The
  non-empty-parts guard lives in `cranelisp-types`; file against `arch`
  rather than short-circuiting it here.

## Members: accessors and constructors

Canonical: [`fixme-0365-field-accessor-dotted.md`](../../design/typecheck/fixme-0365-field-accessor-dotted.md)
(accessors), [`dotted-ctor-registration.md`](../../design/typecheck/dotted-ctor-registration.md)
and `design/arch/dotted-ctor-canonical-keys.md` (constructors).

- Each product field and each sum constructor has exactly one binding, keyed
  `Type.member` in the type's home module. The bare spelling is a
  `NameCandidate` onto it, not a second binding. No sentinel, alias or
  poisoned entry exists.
- A product constructor keeps its type-name key and carries the type facet
  on `CallableOrigin::Ctor { type_def: Some(..) }`. Read an entry as a type
  only through `checker::type_def_view_of`. Constructors do not auto-curry.
- `checker.rs::dotted_member_identity` is the only resolver of a bare dotted
  spelling (`checker::DottedMember`); no consumer reads the literal
  `Parent.member` key through scope. Value position, pattern position and
  trait dispatch branch on `DottedMember::parse` and take its
  Member / Miss / Rejected outcome; a Rejected parent (several type/trait
  candidates, or a walk error other than not-found) propagates its
  `ResolveError`, never a fallback to the literal key. A type's members are recognised by `adt::committed_member_owner`, a
  trait's methods by the record's owning trait. Do not widen
  `committed_member_owner` to traits or add another recogniser
  (see the [owner recognisers](../../design/typecheck/dotted-ctor-registration.md#12-the-committed-member-recogniser)
  and `dotted-ctor-registration.md` §3.1, §3.5).
- A constructor-key change reaches every crate's raw key probe, not just this
  one; audit readers workspace-wide (`dotted-ctor-canonical-keys.md` §3).
- An impl method named like a field accessor of its target registers beside
  the accessor; both are candidates of the bare spelling
  (`spec/07-traits.md` §7.3.1). Do
  not add an accessor-name check at impl registration.
- **Known divergence:** pattern-position selection in
  `infer.rs::check_constructor_pattern` is not yet the approved lifecycle
  (`dotted-ctor-registration.md` §"Unresolved obligations").

## Cross-module monomorphisation

Canonical: [`monomorphisation.md`](../../design/typecheck/monomorphisation.md) §3.7.

A constrained function called from another module is monomorphised into the
caller's module as an ordinary concrete binding. Get any of these wrong and
the symptom is a spurious `no impl of trait T for type X`:

1. The body recheck switches `state.current_module` to the defining module.
2. Constraint verification maps through the instantiation's original→fresh
   var mapping, never raw scheme var ids.
3. Impl lookup is one keyed read at the trait's home, keyed by the receiver's
   identity (`checker.rs::impl_shell`, fed by `traits::receiver_identity`;
   [typecheck §9.1.1](../../design/typecheck/typecheck.md#911-impl-existence-is-keyed-by-the-receivers-identity)).
   Never match an impl by bare type name. The bare-name predicates in
   `checker/test_support.rs` exist only for the chain-follow unit cells.

## Ownership inference seams

Canonical: [`ownership-inference.md`](../../design/typecheck/ownership-inference.md).

- `ownership/transfer.rs::join_origin` is commutative: the parameter reach is a
  sorted set of parameter indices and the join is union. Do not reintroduce a
  representative parameter; it made memory-safety verdicts depend on `if` arm
  order.
- Reach is resolved at the mint, never re-derived from a binding name;
  macro-generated `(let [a a] …)` shadowing makes names unreliable.
  `bind_pattern`'s `shadow` flag gates only the symbol-keyed provenance fact,
  never the reach.
- When touching a join, merge or fold seam, extend the algebraic property
  cells (`src/ownership/transfer/tests.rs`, `join_lattice_*`), not only
  example cells.
- `mono_collect.rs::resolve_auto_curry` takes a required `AutoCurryDrain`.
  `Final` is the dangerous polarity; never give a new seam a default. The seams
  are listed on the enum.

## Trait dispatch and the drain

Canonical:
[the refinement](../../design/typecheck/traits.md#702-every-dispatch-is-refined-where-it-settles),
[the drain](../../design/typecheck/traits.md#703-a-dispatch-that-waits-on-the-drain-is-settled-by-it)
and [the redirect](../../design/typecheck/traits.md#704-a-dispatched-template-used-as-a-function).

- A selected implementation reaches a use only through
  `crates/cranelisp-typecheck/src/program/callees.rs::settle_dispatch`, which
  refines the use's type. Do not expose `PendingDispatch`'s contents.
- A method of the binding group being checked is read from
  `CheckState.declared_impl_methods`, before the table.
- `crates/cranelisp-typecheck/src/program/drain.rs` holds
  [the drain's order](../../design/typecheck/traits.md#707-what-the-drain-discharges-and-when-it-mints).
  Each step takes the items that share a property, never the first of a list.
- Only unification binds, and never a settled variable: `ClusterSubst`
  (`unify.rs`) keeps its fields private. If the fixed text
  "internal: a settled type would change" appears, something was settled while
  the drain could still decide it. Withhold that variable; do not relax the rule.
- Read a type the drain may still decide only through `copy_undecided`.
- What several bodies of one open group share stays undecided until the last of
  them is checked ([traits §7.0.11](../../design/typecheck/traits.md#7011-what-a-binding-group-shares-stays-undecided-while-it-is-open)).
  `open_bindings` holds each open implementation's binding, and a use copies it;
  a use of an open method copies its undecided result too, and `rejoin_own_results`
  ties the copy back only at the method's own instance;
  `group_shared` holds the group's definition parameters and results, and no
  reader copies them. Empty each where its last body is checked: a variable left
  in either after the group makes the drain repeat without end.
- An instance is made only after the drain has closed: overloaded calls at one
  point, `mint_overloads`. `prepare_mint` refuses any other with a fixed
  "internal: an instance was asked for …" text. If one appears, move the mint or
  redirect to the instance on `mono_chain`; do not weaken the check.
- Decide work queued at an expression under `CheckState::rigid_where_written`, so
  it cannot fix a parameter that was bounded where the expression stands.
- Selection reads the trait method's type at the use, the `callee_type` that
  `settle_dispatch` is given. Never look up a result by span.
- A concrete body is judged by the ambiguity scan before its code view is built,
  an implementation method's as it settles.
- A new kind of waiting work joins `candidate_selection.rs::drain_round`, and
  its variables join `reach` in `program/drain.rs`; do not add a second retry. A queue an instance's recheck can fill is saved and
  restored in `recheck_body_for_mono`.
- Print a type in a message only through `message_types.rs`, all of one message's
  types in one call. `Type`'s `Display` is the debug form.
- Point a function value at its instance only through
  `redirect_function_value`: annotation adds a resolution and never removes one.

## Testing

- Unit tests live in-crate, driven by `TestFixture` (`checker/test_support.rs`).
  `TestFixture::new()` seeds a synthetic world from `cranelisp-types` only (no
  `cranelisp-primitives`). Seed the prelude-fallback bit directly
  (`tf.prelude_fallback.insert(module, true)`).
- Registering a type with typed fields in a bare module needs the field types
  in scope there; prefer nullary constructors for prelude-resident test ADTs.
- Each `program/` production submodule has a sibling test file
  (`program/<unit>/tests.rs`); put a test in the home of the unit it
  exercises. Shared fixtures and the common type re-exports live once in
  `program/test_support.rs`, so a test file needs only:

  ```rust
  use super::*;
  use crate::program::test_support::*;
  ```
