# Inference — typecheck interior

Owner: `design` narrow-deployed to typecheck. Subordinate to
[`typecheck.md`](typecheck.md); where they disagree the master wins. The pass
structure that drives inference (register, body check, finalize) is
[`typecheck.md` §5](typecheck.md#5-pipeline-inside-check_forms) and is not
restated here. Required behaviour is `spec/03-types.md`.

This document owns Algorithm W as the crate realises it: the substitution,
unification, generalisation and instantiation, written type variables, and the
per-expression type record.

---

## 1. State and seams

- **One substitution per cluster.** `CheckState.subst` is shared by every body
  in the cluster, so a call in one body constrains the callee's registration
  variables (`typecheck.md` §5.2 item 3). There is no per-body substitution.
- **Fresh variables** come from the environment's atomic counter. The counter is
  monotonic and a failed cluster's ids are abandoned, never reused
  (`typecheck.md` §7.4).
- **One helper per expression variant.** `infer_expr` dispatches to a helper per
  `Expr` variant; `infer_var` is the reference-resolution chokepoint
  (`typecheck.md` §3.1).
- **One unification seam.** `unify::unify_with_rigid` (§2). `TypeCheckEnv::unify`
  threads the current body's rigid set and re-spans an error that carries
  `Span::SYNTHETIC` to the caller's span. `unify`, `bind_var` and `fresh_var` are
  free functions over `&mut Subst` / the counter so inference can hold the
  substitution and mint variables in one step without a `&mut self` borrow
  conflict.
- **Per-body state is one frame.** `CheckState.body_frame` (`BodyFrame`) holds the
  rigid set, the written-variable scope, the recursion binding and the body's
  deferred name and pattern uses. `check_defn_body` and
  `check_defn_body_with_types` swap a fresh frame in and restore the previous one
  at a single point on every exit, success or error. `infer_lambda` and
  `infer_annotate` take the shared written-variable scope and reinstall it on
  every exit. A frame or scope leaked by an error path would be installed for the
  next form; restoring on both paths keeps that structural rather than dependent
  on the whole call aborting.

## 2. Unification

```
unify(Var(a), t)        = unify_var(a, t)                    ;; symmetric
unify(Int, Int)         = ok                                 ;; likewise the other scalars
unify(Fn(ps1, r1), Fn(ps2, r2))
                        = arity equal; unify each (p1, p2); unify(r1, r2)
unify(ADT(n, as1), ADT(n, as2))
                        = unify each (a1, a2)                ;; nominal: same FQ name
unify(TyConApp(f, as1), ADT(n, as2))
                        = arity equal; unify_var(f, ADT(n, [])); unify each arg
unify(TyConApp(f1, as1), TyConApp(f2, as2))
                        = arity equal; if f1 != f2 then unify_var(f1, Var(f2)); unify each arg
unify(_, _)             = TypeError (types printed as typecheck.md §8.3)
```

`unify_var` carries the rigid-variable asymmetry (§4.2):

- a flexible variable binds to anything, including a rigid variable, subject to the
  occurs check;
- a rigid variable must not bind to a concrete type: that is a skolem escape and is
  rejected;
- two rigid variables merge, and both stay abstract.

Both `TyConApp` head binds go through `unify_var`, not a raw `bind_var`. HKT
constructor variables are never written skolems, but `apply` can rewrite a head
id along the substitution; routing the head through the rigid guard makes a
kind-confused signature a located error rather than a silent acquire.

Lookup follows the substitution transitively until it reaches a non-variable.

### 2.1 Roles in a mismatch (S127, defect 1080)

A mismatch reports `expected <E>, got <A>`. The expected type is what a site
requires (a return annotation, a value annotation, `Bool` for a condition, the
callee's parameter); the actual type is what the expression produced. With two
unlabelled operands, callers passed them in either order and the return
annotation, the `if` condition and the value annotation reported the roles
exchanged.

- **The roles are typed at the seam.** `TypeCheckEnv::unify` takes
  `Expected` and `Actual` operands (`checker.rs`), distinct wrapper types, so
  every call site names each role and an exchange is visible where it is
  written (Principle 18).
- **A pattern's requirement is the scrutinee.** A constructor or variable
  pattern is checked against the scrutinee's type: the scrutinee is `Expected`
  and the pattern's type is `Actual` (`infer.rs`, the pattern sites).
- **The free `unify_with_rigid` keeps a positional form** whose first operand
  is expected. Its direct callers, inside `unify.rs` and the trait modules,
  follow that rule. Asserted, with a named falsifier: a cell whose message
  names the two roles exchanged.
- **Roles do not flip under a constructor.** Inside `Fn` and `ADT` the expected
  side stays expected; there is no subtyping to reverse them.
- Unification's result is unchanged; only which operand is rendered as which
  role.

## 3. Generalisation and instantiation

- **Instantiation** replaces each quantified variable with a fresh one, so every
  reference gets its own copy. A scheme with no quantified variables is returned
  unchanged, so a reference to a sibling whose generalised scheme has not yet been
  written back unifies into that sibling's registration variables. This is
  ordinary monomorphic binding-group behaviour: sound, sometimes over-restrictive.
- **Generalisation** applies the substitution, quantifies the variables not free in
  the environment, and lifts trait constraints from `active_constraints` onto the
  quantified variables they resolve to ([`traits.md` §6](traits.md#6-constrained-polymorphism)).
- **Each body keeps its own constraints** (S127, the file-loaded scheme defect).
  Every binding group, and every implementation method, starts from the Pass-1
  constraint snapshot, so one body's instantiation residue cannot reach the next
  (`typecheck.md` §5.2 item 3). The constraints of a definition's own generalised
  scheme are kept past that reset in one cluster-wide set,
  `CheckState::body_constraints`, which finalize's generalisation reads with the
  active set. Each entry is keyed by one of that body's quantified variables,
  which no later body unifies, because a later body instantiates the written-back
  scheme with fresh variables. One set therefore keeps the bodies apart without a
  per-body record. Without it, a file's `(defn add2 [a b] (combine a b))`
  followed by any other form published its scheme without `Combine` (Principle 26).
  - Considered: keeping each body's constraints on its ledger record. Not
    chosen: the record would be read only to union the records back into the
    set finalize already reads, and the key already separates the bodies.
    Falsifier for the keying: a later body that unifies an earlier body's
    quantified variable, which would let its constraint leak; a recursive group
    generalises its members together for that reason (`typecheck.md` §5.4).
- **Writeback order.** A scheme, constrained or not, is written back when its
  binding group closes, and groups are checked callee-first
  (`typecheck.md` [§5.4](typecheck.md#54-dependency-order-and-binding-groups-condition-54);
  `monomorphisation.md` §5.1). A later group instantiates a fresh copy. Until a
  group closes, a reference to a member unifies into that member's registration
  variables: ordinary monomorphic binding-group behaviour.
- **Writeback withholds what a drain item decides** (spec §3.5.2,
  §5.1.2). This one rule serves both definitions and implementation methods
  ([traits §3](traits.md#registration-pipeline) step 8 item 2 states the same rule
  for methods). An overloaded or auto-curried call queued in a body is decided by
  the cluster's drain in finalize, after the body's group has closed.
  - *Which items withhold.* An overloaded call withholds every variable it holds,
    the body's parameters included, because it can still decide each. A partial
    call withholds its variables only when it shares none with the parameters.
  - *What is withheld.* The cluster keeps one withheld set `W` on its
    `CheckState`, from the first group's close until the top-level drain. When
    a group closes, the variables its members' items withhold join `W`,
    and so do those an implementation method holds back (traits §3 step 8
    item 2). Every generalisation in the cluster then excludes
    `fv(apply(subst, W))`, as a variable free in the environment is not
    generalised: each group's close (`generalize_withholding`), each
    implementation method's, and a `let` binding's generalisation inside a
    body. The variables excluded are the drain-dependent ones as they stand
    under the current substitution, whichever body they reached. An
    implementation method whose type reaches one is also held for the
    settlement point, as a method with its own drain work is
    ([traits §3](traits.md#registration-pipeline) step 8 item 3), because a
    method settles its view at writeback and a definition does not.
  - *Why cluster-wide, not per body.* A caller one hop away from the queued
    item has none of its own. If `W` came from the closing body's own items, that
    caller would quantify the shared variable at its own close, and the next
    caller would instantiate a copy the drain never reaches. With `pick`,
    `(defn r [] (pick 1))`, `(defn s [] (r))` and `(defn t [] (s))` in one
    cluster, `t` would keep a polymorphic result. Reading one set at every
    boundary covers any chain of callers.
  - *Waiting trait-method uses.* One that reaches the set adds its own
    variables to it, less the body's parameter variables
    ([traits §7.0.3](traits.md#703-a-dispatch-that-waits-on-the-drain-is-settled-by-it)).
  - *What a group shares.* An impl-fixed binding is withheld too while its
    implementation is open, and a definition's variables are excluded from
    generalisation while an implementation in its group is checked
    ([traits §7.0.11](traits.md#7011-what-a-binding-group-shares-stays-undecided-while-it-is-open),
    not built).
  - *What the set does not do.* Those apart, it holds only variables a drain item
    can decide. An unrelated definition in the cluster generalises as before, and
    a variable leaves the excluded set's reach once the substitution binds it
    to a type without one. After the top-level drain, finalize's
    regeneralisation reads the substitution, and `W` is not consulted.
  - *Uses copy a withheld variable; only the drain decides it.* A variable in `W` belongs to the body
    that withheld it: a definition's scheme, a held implementation method's
    declared scheme, or a pending impl binding (traits §3.3.3). Every other use
    takes a copy. The one instantiation step, used by scheme instantiation and
    by the pending-binding reader alike, gives each withheld variable of the
    owner a fresh variable and records an *obligation*: the use's span, the
    owner, and the map from each withheld variable to its copy.
    - *The whole scheme is copied.* The map is built first, over every
      withheld variable the owner's complete scheme reaches: its type and the
      bindings of its constraints. The type and the constraints installed in
      `ActiveConstraints` are then both built through it, so no instantiated
      piece names an owner's withheld variable. A withheld variable can occur
      in a constraint's binding alone: with `r2`,
      `(defn f [stack] (contains? (r2) stack))` has the type `(Fn [s] Bool)`
      and `Lookup(w)` on `s`, with `w` withheld and absent from the type.
      Copying only the type would leave `w` shared, and two uses at receivers
      whose `Lookup` bindings differ would conflict through normalisation.

    The copies join `W` in their turn, so the user's own
    scheme withholds it too and a chain of callers stays connected through
    obligations rather than through a shared variable. Sharing the owner's
    variable instead would let any body narrow what only the drain should
    decide: a caller of an impl's method would fix the impl's binding under
    `--run`, while the REPL, which settles the owner in its own turn, refuses
    the impl.
  - *Discharging obligations.* Inside finalize's drain, whenever its rounds
    decide nothing more ([traits §7.0.3](traits.md#703-a-dispatch-that-waits-on-the-drain-is-settled-by-it);
    in the order of
    [§7.0.7](traits.md#707-what-the-drain-discharges-and-when-it-mints)), and
    before the settlement point of held methods
    ([monomorphisation §3.3](monomorphisation.md#33-the-driver-and-its-settlement-windows)
    step 3), obligations are discharged in dependency order, callee first. For
    each, the owner's settled scheme is
    `generalize(apply(subst, owner's declared type and constraints))`, over
    the variables the drain left free and that no undischarged obligation
    reaches. One fresh renaming of those quantified variables is made for the
    obligation, and each copy is unified with the renamed image of its
    withheld variable, `ρ(apply(subst, w))`. One renaming per use keeps the
    copies of one use consistent with each other, as one instantiation does;
    a withheld variable in a constraint's binding is discharged the same way
    as one in the type. Unification treats every pending impl's target
    variables as rigid (§4.3). A failure is
    a type error located at the use's span. This is what one form per REPL
    turn does: the owner settles first and each later use instantiates the
    settled scheme. No settlement window is added; the discharge is a step of
    the drain. Finalize's regeneralisation (step 4) then
    settles each user from the discharged substitution.
  - *The effect.* So `(defn r [] (pick 1))` beside
    `(defn main [] (primitives/pure (r)))` types `r` as
    `(Fn [] primitives/Int)` in one cluster, as one form per REPL turn already
    does, and `main`'s copy is bound to `Int` at discharge. With a `pick2` whose
    clauses both return `(fn [y] y)`, `(defn r2 [] (pick2 1))` settles to
    `∀y. (Fn [] (Fn [y] y))`, and two uses of `(r2)` at `Int` and at `Bool` are
    both accepted, as at the REPL.
  - *Without the rule,* `r` generalises its result before
    the drain selects `pick`'s clause. Every caller instantiates an unrelated
    copy, and a codegen-reaching use is refused as ambiguous under `--run`.
  - *A quantified or renamed variable is never bound*
    ([traits §7.0.7](traits.md#707-what-the-drain-discharges-and-when-it-mints)).
  - *An ambiguous overloaded call on a parameter is not deferred.* A call whose
    arguments more than one clause can take, such as `(defn r2 [x] (pick x))`
    for a `pick` with `[:primitives/Int x]` and `[:primitives/Bool x]`
    clauses, is the call-site ambiguity of
    [monomorphisation §11.4](monomorphisation.md#114-constrained-and-polymorphic-clauses)
    ("ambiguous call to `pick`"), refused at the call. It is not left for each
    instance's recheck to select. The language settles this: dispatch is
    resolved statically from the inferred argument types (spec §5.1.2,
    §7.4.4 step 3), a scheme has no form that would carry "some clause of
    `pick` takes `a`", and spec §7.3.3 states the same rule for a generic
    impl's template: an overloaded call that cannot select a clause is
    refused, "not deferred until a concrete instance is monomorphised". A
    `defn` has no different rule.
  - *Considered:* draining a group's own items when the group closes.
    Rejected, because it adds a settlement window, which is an architectural
    event ([monomorphisation §3.3](monomorphisation.md#33-the-driver-and-its-settlement-windows),
    standing rule), and it would be a second rule beside the methods' one.
  - *Detection proof:* with `W` taken from the closing
    body's items only, the chain row's `t` keeps a quantified result and the
    `let` and method rows fail likewise; with every free variable withheld,
    the `id` row fails; with uses sharing the owner's variable instead of
    copying it, `z2` is refused and traits §3.3.2's caller row
    is accepted.
  - *Grade.* *A drain-dependent variable is never quantified before the
    drain*: **measured** by the chain rows, and **asserted with a named
    falsifier** beyond them: a generalisation site in the cluster that does
    not exclude `fv(apply(subst, W))`.
  - *Grade.* *No body but the owner and the drain narrows a withheld
    variable*: **structural** within the one instantiation step, which copies
    every withheld variable; **measured** by the rows below. Falsifier: an
    instantiation site that bypasses the step, or a reader of a pending binding
    that shares a withheld variable.
  - *Evidence.* The two cells `function_result_from_an_overloaded_call_is_typed_before_its_use`
    and `…_in_a_fixed_position` (`tests/spec_07_traits.rs`), with the
    annotated-result control. Module cells in `program/body/tests.rs`,
    through `check_forms`:
    - an item in a caller-free definition settles concrete;
    - a chain of callers: `pick`, `r`, `s` and `t` as above, then `t`'s
      published scheme is `(Fn [] primitives/Int)`, as are `s`'s and `r`'s, in
      dependency order and with the forms written in reverse; a fourth
      definition `(defn u [] (primitives/add-i64 (t) 1))` is accepted;
    - the same chain through a `let`: `(defn s2 [] (let [y (r)] y))` and a
      caller of `s2` settle to `Int`;
    - the same chain through an implementation method that calls `r`, and a
      definition that calls the method;
    - the set does not over-reach: `(defn id [x] x)` in the same cluster keeps
      the scheme `(Fn [a] a)` and is used at two types;
    - copies, not sharing: with `pick2` and `r2` as above,
      `(defn z1 [] ((r2) 5))` and `(defn z2 [] ((r2) true))` in one cluster are
      both accepted, and `r2` publishes `∀y. (Fn [] (Fn [y] y))`;
    - a use that contradicts the drain: with `pick` over `Int`,
      `(defn bad [] (primitives/str-len (r)))` is refused at `(r)`'s span when
      the obligation is discharged;
    - the impl binding (traits §3.3.2): the rows there for a binding only a
      caller would determine;
    - a withheld variable in a constraint's binding only: with `r2`, a trait
      `(deftrait (Lookup [e]) (contains? [:e needle stack] primitives/Bool))`,
      two receiver types whose impls fix `e` to
      `(Fn [primitives/Int] primitives/Int)` and to
      `(Fn [primitives/Bool] primitives/Bool)`, and
      `(defn f [stack] (contains? (r2) stack))`, two uses of `f` at the two
      receivers in one cluster are both accepted, as in one form per turn.
      Detection proof: with only the type copied, the second use is refused
      as a conflicting binding;
    - a same-cluster caller in a fixed position, in either form order;
    - a call on a parameter that two clauses can take is refused as an ambiguous call
      at the call, in either form order, and a caller in a later group does
      not make it selectable; its control, a call that one clause alone
      can take by arity, is accepted;
    - a later-cluster consumer reads the concrete scheme.
- **Recursion is monomorphic.** A definition's own name is bound to its
  monomorphic function type inside its body (`spec/03-types.md` §3.10). Considered: making the
  self-reference polymorphic to relieve the over-restriction above. Rejected:
  polymorphic recursion is undecidable in HM, and the spec generalises at the
  binding-group boundary. Any generalisation-order fix acts on cross-definition
  references, never on self-reference. An implementation method's call to itself is a
  trait dispatch, not a self-reference: it instantiates the member's scheme freshly
  (spec §3.10, S124-Q7; [monomorphisation §3.10.3](monomorphisation.md#3103-recursion-through-dispatch)). Template check accepts every such re-entry shape
  (`crates/cranelisp-typecheck/src/traits/impl_check/tests.rs::reentry_shapes_check_at_template_time_without_a_caller`).

## 4. Written type variables

Required behaviour is `spec/03-types.md` §3.3.1–§3.3.5. A written variable takes
one of two paths, chosen by what is written.

### 4.1 A bare variable is flexible and named

`:a`, alone or nested as in `:(Box a)`, is an ordinary inference variable that
carries a display name. The name relates same-named occurrences and documents
the displayed scheme. It carries no rigidity and no checking obligation: the body
may narrow it to a concrete type (`(defn f [:a x] :a "hello")` is
`(Fn [String] String)`), and two bare variables tied by the body merge.

### 4.2 A constraint at a parameter position is rigid

`:C x`, where `C` names a trait, is a checkable claim (§3.3.2). The variable is
held abstract over `C` for the body check; narrowing it to a concrete type is a
skolem escape. Rigidity exists only on this path, because a caller relies on the
constraint and not on the name.

### 4.3 Realisation

- **Co-reference.** The written-variable scope is built at registration
  (`register_defn_signature`; the scope rides the body's registration in the
  body ledger, `checked-body-publication.md`), installed for the body by `check_defn_body`, and shared without reset into nested
  `fn` bodies by `infer_lambda`. A body `:a` therefore co-refers with a parameter
  `:a`, and an inner `(fn [:a y] …)` co-refers with the enclosing `a`.
- **Rigid seeding.** `check_defn_body` seeds the rigid set from parameter
  variables that already carry a constraint at body-check entry, which
  registration recorded from a written `:C x` (`resolve_param_annotation`), and
  every variable of the signature's written scope that carries a declared
  bound, which includes a bound type variable written inside a parameter's type
  ([traits §3.3.4](traits.md#334-bounds-with-a-binding-inference-and-settlement)).
  A bare parameter that only acquires a constraint from body use is not seeded,
  so it stays flexible: an inferred constraint is not an asserted one.
  A `fn` parameter's bound is rigid only while the lambda's body is inferred
  (§4.6).
- **Transient.** Rigidity and the written-variable scope live on the body frame for
  one body check and are never serialised. No `cranelisp-types` type carries
  rigidity.
- **Explicit-type bodies.** `check_defn_body_with_types` serves two callers
  with different frames:
  - **A monomorphisation recheck** receives concrete parameter types and
    installs an empty frame: no co-reference and no rigidity, because there is
    no variable left to hold abstract.
  - **An implementation method body, written or an inherited default copy**
    (spec §3.3.2, §7.3.6). It is checked against the
    trait method's signature with `self` seeded to the target
    ([traits §3](traits.md#registration-pipeline) step 8). Its frame is built
    from the resolved signature and the impl's prepared facts:
    - *Rigid:* every method-local variable of the signature. The caller of
      the method chooses it, so it is at a quantified position whether it
      is written bare (`:b other`) or bounded (`:Disp y`). A bounded one
      also carries its bound, so the body may use it only through that
      interface. Narrowing either is a skolem escape, reported as the
      method's nonconformance (spec §7.3.6: an impl "MUST NOT narrow"
      them). This applies to every trait, so a bare method variable becomes
      rigid here although a bare `defn` variable is not (§4.1): the trait's
      signature, not the impl, is the contract callers instantiate.
    - *Also rigid:* the target's variables, bare or constrained, by user
      ruling Q-0059: an impl claims its trait for every instance of its
      target, so a body that forces one is refused
      ([traits §3.3.2](traits.md#332-determination-at-the-impl), "Target
      variables are held abstract"). They stay rigid in the drain and in the
      discharge of obligations (§3), until the impl settles.
    - *Flexible:* the impl-fixed binding variable only. Determining the
      binding is permitted (spec §3.3.2).
    - *Written scope:* the target's variable map for a written method, and
      the binder mapped to the impl's binding for an inherited copy, whose
      body is written in the trait's scope.
    - *Written parameter annotations* of the impl method are checked against
      the signature
      ([traits §3.3.2](traits.md#332-determination-at-the-impl)).

  The caller states which frame it needs; the body checker does not infer it.

Considered and rejected, so neither is reintroduced:

- minting a fresh quantified variable for each written variable, which loses
  co-reference;
- treating every written variable as rigid, with a flag to suppress rigidity on
  rechecks and an eager escape check on lambdas. This rejected bodies that the
  spec admits and was deleted from the source.

### 4.4 Rank-1 polymorphic values need no eager check

A body that defines a rank-1 polymorphic function value, whether returned,
let-bound, passed or applied in place, is legitimate, and the written form is the
same as its unwritten twin (§3.3.4). No check is added for it. The genuine limits
are enforced elsewhere:

- one polymorphic instance used at two types, and a polymorphic argument used at
  two types inside a callee, are unification failures;
- a result-only variable left unresolved at a codegen-reaching use is refused by
  the ambiguity backstop ([`monomorphisation.md` §4](monomorphisation.md#4-the-ambiguity-backstop)).

### 4.5 Value-position annotations

`infer_annotate` handles `:T expr` (§3.3.3):

- a variable or concrete type annotation unifies with the expression's type,
  flexibly. It can pin a type or select a return-type dispatch;
- a trait annotation (`:Num 5`, or `:(Lookup a) e` for a trait declared with a
  parameter, [traits §3.3.9](traits.md#339-a-bare-bound-on-a-trait-declared-with-a-parameter-is-refused)) is a satisfaction check only and
  changes nothing. A nominal concrete type must have an impl; a concrete
  non-nominal type such as a function is rejected, because impls are keyed by
  a nominal type's identity (`typecheck.md` §9.1.1). A still-variable type is
  left for the ambiguity backstop.
- **Location.** A mismatch between the annotation and the expression's type, and a
  failed satisfaction check, are reported at the `Annotate` node's own span. An error
  raised while inferring the inner expression keeps that expression's location.
  `design`(frontend) relies on this: the synthesised `:macros/Sexp` annotation on a macro
  clause body carries the body's source span, so a non-`Sexp` body is located inside its
  `defmacro` form ([defmacro synthesis §2.2](../frontend/defmacro-synthesis.md#22-the-body-is-constrained-to-sexp-in-every-clause-shape),
  ACT-1057). `infer.rs::infer_annotate` unifies at that span. Changing it moves that diagnostic;
  `crates/cranelisp-typecheck/src/infer/tests.rs::annotate_mismatch_is_located_at_the_annotate_span` pins it.

### 4.6 A `fn` parameter's annotation

Required by spec §4.5.2, a trait annotation on a lambda parameter adds a trait
constraint, and by §3.3.2, which makes a parameter a quantified position (defect L1,
[S130 evidence delta §3.13](../../tests/plan/s130-evidence-delta.md#313-a-trait-bound-on-a-fn-parameter-is-refused)).

**One parameter-annotation path.** A parameter annotation means the same on a
`defn`, a `fn`, a trait method ([traits §3.3.5](traits.md#335-bounds-on-caller-chosen-method-variables-act-0985-ruling-a))
and an implementation method ([traits §3.3.2](traits.md#332-determination-at-the-impl)).
One crate-private step, `checker.rs::resolve_param_annotation`, returns the
parameter's type and its bounds: a stacked run as bounds on a fresh variable,
otherwise type-then-trait
([typecheck §7.3.2](typecheck.md#732-type-or-trait-annotations)). Each site
calls it with its written-variable scope and its bound policy
([traits §3.3.4](traits.md#334-bounds-with-a-binding-inference-and-settlement));
`infer_lambda` passes the shared scope it already takes. Considered: a
lambda-only trait fallback. Rejected, because it would be a second spelling of
type-then-trait, free to drift from the `defn` path (Principle 07).

**Held abstract only inside the lambda's body.** A bounded lambda parameter is
rigid while the lambda's body is inferred, so `(fn [:Disp y] (add-i64 y 1))` is a
skolem escape (spec §3.3.2 MUST (b)). The variables the lambda makes rigid
leave the body frame's rigid set when its body has been inferred, on every exit,
as its scope frame does. Applying the lambda instantiates the variable, which is
never an error: `((fn [:Disp y] (disp y)) 3)` unifies `y` with `Int` after the
body, with nothing rigid. A lambda is not a generalisation boundary (§4.4), so
the bound stays on the variable in `ActiveConstraints`. If the variable stays
quantified, the enclosing definition's generalisation lifts the bound into its
scheme, and `(defn mk [] (fn [:Disp y] (disp y)))` is constrained on `Disp` like a
`defn` with a `:Disp` parameter.

**Judged at settlement when pinned.** When the variable is pinned, as by an
in-place application, generalisation drops the bound, as it drops a pinned
`defn` parameter's ([typecheck §9.2.1](typecheck.md#921-declared-bounds-are-discharged-at-settlement)).
So `infer_lambda` records each bound with its variable, the parameter's name and
the lambda's span on a cluster-lived list in `CheckState`, and the declared-bound
check reads that list after the body ledger's registrations, through the same
satisfaction step. `((fn [:Disp y] 7) NS)` is then refused at the lambda, naming
`Disp`, `NS` and `y`; a still-variable subject is skipped. The ledger cannot
carry it: its registrations are Pass-1 facts, a lambda's bound is found during
body inference, and implementation bodies have no registration. Unlike
`active_constraints`, the list is not reset per body, because it holds written
claims, not inference residue. An entry a monomorphisation recheck adds after
the check is not read: its template's cluster judged it, or the bound was lifted
into the template's scheme and the mint judges each instance.

A bound type variable in a `fn` parameter's type takes the same policy, scoped
to the lambda's body ([traits §3.3.4](traits.md#334-bounds-with-a-binding-inference-and-settlement)).

**Evidence** (`infer/tests.rs`):

- `a_fn_parameter_trait_annotation_constrains_the_parameter`;
- `a_fn_body_that_narrows_a_bounded_parameter_is_refused`;
- `a_pinned_fn_parameter_bound_is_judged_at_the_lambda`;
- `a_quantified_fn_parameter_bound_joins_the_enclosing_scheme`;
- `infer_lambda_teardown_is_symmetric_on_body_error`, for the frame on the
  error exit.

`qa`'s e2e cells are L1 and L2
([S130 evidence delta §6.14](../../tests/plan/s130-evidence-delta.md#614-conditions-86-to-92-and-94-the-second-intakes-cells)).

## 5. Expression types

Every inference helper records its node's type through `record_expr_type` into
`CheckState.expr_types`, keyed by span. Finalize drains the map into the
accumulator, resolves it through the final substitution and writes it onto the
AST ([`ast-annotation.md` §2–§3](ast-annotation.md#2-carriers-while-a-cluster-is-checked)).

### 5.1 Polymorphic type variables in expr_types

A template body legitimately records `Type::Var` entries: `(defn id [x] x)` types
`x` as a variable. Concrete bodies reach codegen only as monomorphised instances
([`monomorphisation.md` §1](monomorphisation.md#1-the-invariant-only-concrete-callables-are-realised)).
A residual variable in a concrete view is refused by the ambiguity backstop
unless the defaulting licence applies ([`non-concrete-producer-obligations.md`
§3.2](non-concrete-producer-obligations.md)).

## 6. Stack depth (S127, defect 1067)

Inference recurses once per nested expression. The spec states no nesting
limit, and a legal program nested about 57 applications deep exhausts the
compile worker's stack: `infer_apply`'s debug frame is large, and the worker
runs on the default thread stack. The frontend's builder and the binary's
expander recurse per level too, so the depth a program can reach is the
minimum over every stage that walks it.

- **Typecheck's element is a frame budget.** `infer_apply`'s rarely taken
  arms move out of line, so the frame each nesting level costs is small, as
  the instance engine's recursion already did (`monomorphisation.md` §3.10).
  A module test checks a cluster with a nest of fixed depth on a thread of
  fixed stack size; that test is the measured grade, and it is the falsifier
  for a later change that grows the frame.
- **The quoted-list shape is the same recursion.** Typecheck has no walker of
  its own for quoted data. The frontend lowers a quoted or quasiquoted list
  before typecheck sees it (`crates/cranelisp-frontend/src/quasiquote.rs`),
  into nested constructor applications, `(SList (SCons e0 (SCons e1 …
  SNil)))`, about three applications per quoted level. Typecheck infers them
  through `infer_expr` and `infer_apply` like any other application. `arch`'s
  reading of about 104 KiB of stack per quoted level against about 36 KiB per
  application fits that ratio. So the frame budget for `infer_apply` covers
  the quoted shape in typecheck, and the module test includes a quoted nest
  beside the plain one. The quote lowering and the AST builder's per-form
  recursion are the frontend's walkers, and their budget is the frontend's.
- **The guarantee is not typecheck's.** Which depth a program may reach is
  decided once, outside this crate: a worker stack size set where the worker
  is spawned (`src/`), or a nesting limit ruled by `spec` and diagnosed once
  at the reader. Typecheck adds no limit of its own (Principle 12).
- **Considered: an explicit worklist for inference.** Rejected. Settlement,
  demand collection, the callee harvest, ownership, the codegen view and the
  backend also recurse per level; one iterative walk moves the limit to the
  next walk at high cost (Principle 6).
- **Limit.** The frame budget alone is not shown to make the depth-64 cell
  pass; the cells close when the outside decision lands. The fixed depth and
  stack size of the module test follow that decision.

---

## Former section names

| Former heading | Now |
|---|---|
| Architecture; Module Layout; Key Design Decisions | §1 and `typecheck.md` §3.1 |
| Two-Pass Pipeline; REPL Mode | `typecheck.md` §5. The REPL takes the same `check_forms` path |
| Cross-Defn Generalization Timing (FIXME 0344) | §3 and `monomorphisation.md` §5.1 |
| Written type variables, including the shipped hybrid and realisation | §4 |
| Structural hardening of the rigid-model invariants (FIXME 0595) | §1 (frame restore) and §2 (head binds). Both are landed |
| Rank-1 polymorphic returns | §4.4 |
| Value-position annotations | §4.5 |
| Open design note — constraint-path rigidity in trait-impl method bodies; §6 "Open item — constraint rigidity in impl-method bodies" | §4.3, explicit-type bodies (ruled by spec §3.3.2) |
| Unification | §2 |
| Scheme Operations | §3 |
| Expression Type Recording; Polymorphic Type Variables in expr_types | §5, §5.1 |
| Per-Ring Evolution | Removed; Git history |
