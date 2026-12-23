# Monomorphisation — typecheck interior

**Status:** current design, verified against source on 2026-09-21; §3.1, §3.4, §3.9 and
§3.10 re-verified at `951622cf` (S124 W3: ACT-1034, the in-progress chain and ACT-1072).
**Owner:** `design`, narrow-deployed to `cranelisp-typecheck`.
**Subordinate to:** [`typecheck.md`](typecheck.md) §9.3.
**Governed by:**
- [the unified symbol-table lifecycle](../arch/symbol-table-lifecycle.md) — the `Life`
  machine and its settlement funnels;
- [the full-signature identity contract](../arch/s122-overload-reorder-publication.md);
- the demand-replay entry in `design/arch/bounded-contexts.md` §2;
- Principles 20, 24 and 26;
- the language rules in `spec/03-types.md` §3.6.3, §3.10 and §3.11 and
  `spec/05-definitions.md` §5.1.2.

**Elaborated by:**
- [result-context specialization](result-context-specialization.md) — how a complete
  substitution demand is derived and replayed;
- [non-concrete producer obligations](non-concrete-producer-obligations.md) — how each
  producer population reaches the funnel.

Monomorphisation turns every *used* generic callable into concrete instances, and makes
it impossible for a non-concrete callable to be compiled. The primary mechanism is
representation. The ambiguity scan and the mint-time refusal are backstops.

- §1 The invariant: only concrete callables are realised
- §2 Settlement through the funnel
- §3 Monomorphisation from roots
- §4 The ambiguity backstop
- §5 Fold accumulators and generalisation order
- §9 Residual parameters at the mint
- §11 Multi-signature definitions
- §12 Evidence
- §13 Residuals and triggered extensions
- [Former section numbers](#former-section-numbers)

Numbers 6–8 and 10 are unused so that the cited numbers stay stable.

---

## 1. The invariant: only concrete callables are realised

> A callable has a slot and a codegen view if and only if its type is fully concrete
> (`Type::is_concrete()`: no `Type::Var`, no unresolved constructor head).

- **Realisation.** `Life::Concrete { slot, realization, … }` is constructed only inside
  the lifecycle's settlement and installation funnels (§2.1). Each checks concreteness,
  accepts the realisation, and mints or rebinds the slot in one act.
- **Templates.** A non-concrete callable is `Life::Template { body, kind }`. It has no
  field for a slot or a view, and it is a monomorphisation source, never a codegen
  target. `kind` keeps *why* the variables are open:
  - `Constrained` — pinned per use through trait constraints;
  - `Parametric` — pinned by nothing but the use.

  The Pass-1 interim state is `Life::Declared`.
- **"Unconstrained" is not "concrete".** `id : ∀a. a → a`, or a higher-order function
  returning `(Box a)`, has no constraints and still carries a variable. A gate keyed on
  empty constraints once slotted such definitions, and the residual variable reached
  heap classification as a segfault. Only the concreteness predicate decides
  realisation.
- **Consequence.** A type variable cannot reach codegen as a callable value.
  Monomorphisation from roots (§3) supplies the instances.
- **A missed instance is not yet a located failure.** A reached use of a template with
  no instance must fail, never fall back. The backend's direct-call tail still
  answers a slot-less entry by its written spelling, so a missed instance can call
  another function of that spelling (§3.1, the wrong-callee face; backend, S127 wave 5).
  Grade: asserted, with a named falsifier: defect 1075's `--run` subject returns a value
  other than 2. The backend owns the repair. A typecheck publication check for the same
  fact was considered and rejected: it would duplicate the refusal the backend's keyed
  read already states.

## 2. Settlement through the funnel

### 2.1 Where the decision is made

The funnel is the only place this crate decides "concrete or not". Every producer settles
through one of the types-owned operations on the symbol table
(`crates/cranelisp-types/src/module.rs`):

- `settle_checked_concrete` or `settle_checked_template`, for a checked body:
  - ordinary definitions after Pass 2;
  - definitions whose constraints turn out spurious at re-generalisation;
  - multi-signature clause variants (§11);
  - trait-implementation methods;
- `install_instance`, for monomorphised instances (§3);
- `install_concrete` or `install_template`, for synthesised constructors and accessors.

The lifecycle's own `settle_concrete` and `settle_template` are test-only; production
does not reach them.

None allocates a slot itself. Each population's route is recorded in
[non-concrete producer obligations](non-concrete-producer-obligations.md) §2.

Scheme generalisation for sibling instantiation is a separate decision from settlement.
It lets a polymorphic helper's generalised scheme reach later siblings and never grants a
slot. Conflating the two either slots a non-concrete definition or suppresses the
generalisation the fold accumulator depends on (§5).

---

## 3. Monomorphisation from roots

### 3.1 Components

| Component | Location | Responsibility |
|---|---|---|
| `pass4_monomorphise` | `crates/cranelisp-typecheck/src/program/mono_collect.rs` | per-window driver over one definition family (§3.3) |
| `collect_mono_call_sites` and its collectors | same file | find use sites (local parametric calls, imported constrained calls, dispatch to a template) and derive a complete `MonoDemand` for each |
| `monomorphise_call` | `crates/cranelisp-typecheck/src/traits/monomorphise.rs` | instantiate a template from a demand, verify constraints, recheck the body in its defining scope, and install the instance |
| `monomorphise_synth` | same file | derive an instance of a synthesised template from its recipe, with no body recheck |
| `instance_successors` and `settle_successors` | same file | successor discovery inside a rechecked body: three collectors derive every successor demand, then one loop settles each and redirects its site (§3.10) |
| `record_self_recursion_dispatch` | same file | a self-call inside an instance dispatches to that instance |
| `register_mono_entry` | same file | publish through `install_instance` with the demand's `InstanceLink` |
| `instantiate_demands` | `crates/cranelisp-typecheck/src/form.rs` | map-free replay entry (§3.8) |

There is one engine. Replay, the multi-signature drain's template arm and every window
enter the same core. A second instantiation entry point is rejected (Principle 7).

**A collector takes the callee's identity from its `var_refs` verdict.** The verdict is
the selected canonical identity ([candidate selection §8](use-site-candidate-selection.md#8-final-identity-writeback);
[Principle 24](../arch/principles/24-resolve-once.md)). Re-resolving the written spelling
re-derives it, and when several declarations share the spelling (spec §8.6.4) it misses
the selected one.

- **One reader returns the identity** (S127, defect 1075; ACT-1098 R2). Every
  collector (the constrained-call, local, imported and fn-value collectors) and the
  instance's free-function hop (`parametric_hop_successors`) take the verdict's
  `FQSymbol`, carry it through collection, and read the entry by key
  (`probe_module_entry_owned`). Self-exclusion compares the full identity, so a local
  definition and an import of one spelling stay distinct. No collector holds a
  spelling path, so a candidate selected from a shared spelling, including a user
  `bind` beside the prelude's, or a qualified `(test/f 0 1)` beside an imported `f`,
  is the one minted. Grade: structural.
- **The wrong-callee face is the backend's.** Before this reader, a collector that
  re-resolved a contested spelling collected no demand, and the backend's direct-call
  tail then answered the slot-less template entry by its written spelling, calling a
  same-unit definition of that name. Typecheck's reader removes the trigger. The
  tail's name-keyed fallback is forbidden by
  [backend keyed consumption](../arch/backend-keyed-consumer.md) §1.2 and is
  `design`(backend)'s; typecheck adds no second refusal for it (§1).
- **Reach under spec §8.6.4.** The any-overlap rule refuses a pair whose generalised
  schemes unify, such as `(Fn [a] Int)` beside `(Fn [Int] Int)`; those pairs become
  registration refusals under [row OV-1](typecheck.md#53-overlap-at-registration-row-ov-1).
  It leaves disjoint pairs legal: a type head the peer lacks (`(Vec a)` beside `Int`) or
  a different arity (`[x y]` beside `[:Int x]`). For those, only reading the verdict's
  identity mints the selected template; the overlap rule alone would not.

### 3.2 Roots

- A concrete top-level definition, and the synthetic `__expr` definition, is a root at
  its concrete type.
- `register_test_fn_mono_roots` gives a degenerate polymorphic `test-*` function a
  concrete `(Fn [] (Option String))` instance under its bare name.
- A replayed demand set is a root set (§3.8).
- A generic definition is not a root. It is specialised only through a concrete use. A
  template nothing instantiates is dead for codegen, which is correct under rank-1
  inference (spec §3.10).

### 3.3 The driver and its settlement windows

`finalize_check_result_inner` settles every input monomorphisation reads before it runs
the driver:

1. `regeneralize_defn_schemes`;
2. multi-signature registration (`resolve_multi_sig_overloads`);
3. the cluster's drain (`drain_and_discharge`): overloaded calls, waiting
   trait-method uses, partial calls and use obligations, to one fixed point
   ([traits §7.0.3](traits.md#703-a-dispatch-that-waits-on-the-drain-is-settled-by-it)),
   then the settlement of every held implementation method from the drained
   substitution ([traits §3](traits.md#registration-pipeline) step 8, defect 1074);
4. `regeneralize_only_polymorphic`, then the cluster-end overlap comparison
   ([typecheck §5.3](typecheck.md#53-overlap-at-registration-row-ov-1); asker 1), then
   test-function roots;
5. the ambiguity scan (§4) and the unresolved-dispatch signal;
6. `finalize_multi_sig_variant_types` (§11.3), then the declared-bound check
   ([typecheck §9.2.1](typecheck.md#921-declared-bounds-are-discharged-at-settlement));
7. **window 1:** `pass4_monomorphise` over the `MultiSig` family;
8. **window 2:** `pass4_monomorphise` over the `SingleSig` family;
9. the sweep and `finalize_annotations_and_publish`, then ownership inference.

- **Families.** `collect_defns_for_mono` partitions every top-level definition into
  exactly one family, and a debug assertion checks the partition. The multi-signature
  family reads each clause variant's body. `Defn::body()` asserts a single variant, so
  the single-signature family cannot reach those bodies.
- **Why both windows follow settlement.** A multi-signature clause is settled concrete
  only after the drain and step 6. A single-signature body that consumes a
  multi-signature return sees a concrete argument type only after the same point. Both
  windows therefore read settled state (Principle 26), and a demand's substitution is
  never provisional.
- **Admission.** A demand is admitted only when every generalised variable has a
  concrete substitution. A use whose type is still residual is not queued: a deeper root
  or sibling may pin it, and an unpinned codegen-reaching use is §4's.
- **Idempotence.** Each invocation owns its own `seen` set. Installation reuses an
  existing instance and its slot. Each window reads the substitution only after it has
  settled, so a re-reached demand derives the same key.
- **Standing rule.** The windows are an enumerated set. A new `pass4_monomorphise`
  invocation at another settlement point is an architectural event. File it to `arch`
  rather than adding it; `arch` judges it under
  [Principle 26](../arch/principles/26-record-from-settled-state.md), which governs
  what a window may read, and no general seam rule exists beyond this local one.
  The auto-curry drain's seams are the sibling instance
  (`design/typecheck/auto-curry.md` §1.2).

### 3.4 Termination

- Monomorphic recursion (spec §3.10) means a recursive call uses the instantiation in
  force, not a growing type.
- A self-call inside an instance dispatches to that instance
  (`record_self_recursion_dispatch`).
- From a finite root set the reachable demand set is finite, and deduplication makes each
  distinct demand mint once.
- Monomorphic recursion binds functions only. A trait dispatch, including one from an
  implementation's body to that same implementation at another instantiation, is an
  ordinary dispatch (spec §3.10), so a chain through dispatch can grow: an
  implementation body can dispatch to its own template at a growing type. The
  in-progress chain refuses a chain that does not settle (§3.10.3), so termination does
  not rest on the program being well-formed.

### 3.5 Instance identity — complete generic substitution

The demand's `InstanceLink` supplies the instance key once, through
`InstanceLink::instance_key`. Collection, worklist deduplication, recursion, minting and
`install_instance` retain that same link.

- Its `CallableTarget` identifies the defining binding or the selected overload arm.
- `type_args` records the concrete substitutions in structural first-occurrence order
  within the template scheme. A repeated generic variable occupies one position.
  Result-only variables occupy positions even when the function has no value
  parameters.

[Result-context specialization](result-context-specialization.md) owns the derivation
and replay collaboration. Typecheck keeps no second instance-name composer. The recursive
key encoding belongs to `cranelisp-types`, and overload-member naming is separate (§11.5).
`concrete_type_name` serves nominal trait lookup, not instance identity.

### 3.6 Output

An instance is an ordinary concrete entry installed through the lifecycle, and the
backend compiles it like any other concrete body. Monomorphisation adds no boundary type.
A successor-discovery datum that would have to cross the crate boundary goes to `arch`
first.

### 3.6.1 An instance is not a name

**Built and accepted, 2026-12-17** (cell IM1, grade B, older than S130;
[S130 evidence delta §13.58 and §13.65](../../tests/plan/s130-evidence-delta.md)), by row
[IN-1](../arch/interfaces.md#an-instance-is-private-row-in-1). The direction is
`arch`'s: an instance is no module's name, and no import carries one
([symbol-table lifecycle §5.2](../arch/symbol-table-lifecycle.md#52-templates-and-instances)).

**The fault, before.** `tr.cl` holds `(defn gen [x] 1)`. `a` and `b` import `gen` and use it at
`Int`. `(import [a [*] b [*]])` is then refused: "`(tr/gen [primitives/Int] primitives/Int)`
names two declarations whose types overlap". Imported by name, both are accepted. Observed
2026-12-17 on the binary from before the sprint and on `cranelisp-r6`.

**The cause.** An instance gets the visibility of its template. It is a binding in the table
of the module that demanded it, so a public one is one of that module's public names, and a
wildcard takes every public name. Its key names the template and the types and not the
module, so two such modules export one name for two callables. The overlap check is right
to refuse what it is given.

**It is wider than the report.** All refused in the same way:

| Program | The instance |
|---|---|
| Two modules that each write `(Sm 1)`, for a generic `(deftype (Opt a) Nn (Sm [:a v]))` | the constructor's |
| A use of one clause of a generic family | the clause's |
| The template's own module and one user of it, both by wildcard | the function's |
| `a` uses `gen` and has `(export [b [*]])` | "defines … and also exports …" |

The same instance names also reach the agent's list of a module's exports
(`src/agent/harvest.rs`), by reading.

**The rule.** Every instance is private, whatever its template is. Types makes it so:
`SymbolTable::install_instance` loses its `visibility` parameter and installs
`Visibility::Private`. A public instance then cannot be constructed.

**Nothing relies on a public one.** An instance is reached by its key in a named table
(`view.lookup`, `table.get`), never through an exposure, and the key cannot be written in
source. The instance of a *private* template is private today, and works everywhere that was
tried on `cranelisp-r6`, 2026-12-17: through a public generic of another module, as a call,
as a value and from a family; on a fresh run, from the cache and with `--link`. The stored
tables were read to confirm that it was private. The readers of visibility, by reading:

| Reader | With a private instance |
|---|---|
| A wildcard import or export, a member wildcard | does not take it: the repair |
| `/exports`, `/list`, the search index | skip instances already, by `is_internal_listing_entry` |
| The agent's list of exports | no longer shows it |
| The redefinition guard, which refuses a changed visibility | both sides are private, once the cache has stepped |
| `refuse_staged_definitions_beside_exports` | no exposure of that key is left to find |

**A macro's code is found without it.** No clause is generic: every clause has the one type
`macro_clause_scheme` gives. The instance in question is that of a generic function which a
clause's body *calls*. `retain_checked_instances` installs it in the macro's module.

- *The expander* reads the macro's declaration by name in its home table, then the clause's
  own slot (`src/expander.rs::macro_execution_snapshot`,
  `self.symbol_tables.get(&fq.module)?` and `table.got.load_slot(slot.index())`). It looks up
  no instance and reads no visibility.
- *The clause's code* calls the instance through its slot, which the backend finds by key
  in a named table (`crates/cranelisp-backend/src/compiler/context.rs::entry_at`), again with
  no visibility.
- *Observed:* with a macro whose clause calls a public generic that calls a private one, the
  macro's module stores a **private** instance of the second. A second module's use answers,
  fresh, from the cache, with the user edited and the macro's module cached, and linked.

**Who changed what.**

- **`cranelisp-types`, through `arch`:** the parameter, −1 argument on one public method. It
  records no holder and adds no field, so it does not stand against one instance for each
  template and types.
- **Typecheck:** `register_mono_entry` drops the argument, and `build_annotated_mono_defn`
  stops reading its template's visibility.
- **`src/`:** the two other producers, in `worker.rs` (the settled family) and
  `process_form/macro_clause.rs`.
- **Tests:** about nine fixtures pass the argument.
- **Cache:** a stored table holds public instances, so the schema steps. Step 50 covers it
  while that is uncommitted ([traits §7.0.8](traits.md#708-one-cache-step-for-the-build));
  later, it needs its own.

**Size: small,** some twenty lines beside the fixtures. It landed with row DS-1 in one types
session, before WI-1.

**Considered and not chosen.** *The three producers pass `Private`:* the same effect with no
API change, and the next producer can be wrong. *The wildcard skips instances:* it leaves
the other readers, and each would need the test. *The overlap check permits two instances of
one template:* the importer would still hold names that no one can write.

**Not changed:** an implementation's method is stored under a key such as `Z.zz$main/Box`,
which is public and which a wildcard carries too. Two of one trait cannot meet, since one
module writes a pair, and the key names the trait's module
([traits §3.1](traits.md#the-key-names-the-traits-module)), so two traits with one short name
have two keys. It goes when instances and methods get their own home.

**Grade.** *No import carries an instance:* **structural,** by the missing parameter.
*Nothing needs one to be public:* **measured,** by the rows. Falsifier: "not found" or "not
public" for an instance key, in any mode.

| Row | Place | Observes |
|---|---|---|
| IN1 | types | An instance of a public template is private; `public_name_candidates` does not give it, and `get` does |
| IN2 | typecheck | After a check, every instance in the table is private: of a public and a private function, a constructor, a clause, an implementation method and a default's callee |
| IN3 | `src/` | The report's program and each of the table's, by wildcard, answer, and the importer holds no name that begins with `(`. Each has a twin that uses a result at a wrong type, refused as a mismatch. The agent's list of a module's exports shows the module's own names and no instance |
| IN4 | `src/` | Twin: two modules that each **define** a public `g` at overlapping types are still refused by wildcard |
| IN5 | `src/` | The report's program with `--run` fresh and from the cache, with `--link`, and at the prompt, where the second import is a later turn. `gen` redefined at the prompt, then used |
| IN6 | `src/` | A public macro whose clause calls a generic function of a third module, used from a second module: answers fresh, from the cache, with only the user changed, and linked. The instance in the macro's module is private |
| IN7 | end to end, in cell IM1 | The report's program with `--link`, and with it the template's own module beside one user, and the module that exports another's names by wildcard |

*Detection proof:* public installed always fails IN1, IN2 and IN3; the overlap check removed
fails IN4; the agent's list read from all bindings fails IN3's last leg.

*The step from 49 to 50 undone* fails IN5's stored-table leg. That leg's table:

- is marked **version 49, written as the number 49** and not computed from
  `CACHE_SCHEMA_VERSION`. A version relative to the constant moves with it, so the leg
  would pass with the step undone. The number stays 49 when the schema steps again;
- holds at least one public instance, and the leg requires that before it goes on;
- is refused as stale and its module compiled again, and the import and the use then answer.

Its control is the same table marked `CACHE_SCHEMA_VERSION`: it is read, and the import is
refused for the overlap. So the public instance is what the step keeps out.
**To restate:** the leg in source (`src/process_form/private_instance_tests.rs`) uses
`CACHE_SCHEMA_VERSION - 1`.

**The family's producer has no program.** `materialize_settled_overload_demands`, in
`src/worker.rs` until S130 removed it, installed an instance when a replaced clause was already concrete. Its one test
(`same_type_backflow_concrete_arm_replacement_uses_staged_arm`) builds the prior instance by
hand, with no type arguments. By reading, no source gives that state:

1. A clause is concrete only if its type has no variable: its slot cannot be made otherwise
   (`SymbolTable::mint_callable_slot`).
2. The producer takes a key from the prior instance's type arguments and that type. The
   counts must match (`InstanceLink::instance_key`), so the prior instance has **none**.
3. Typecheck demands an instance of a clause in one place, the overload drain
   (`program/register/multi_sig.rs`), and only for a template. A template's type has a
   variable and every one is quantified, so such an instance has **at least one**.

A clause that calls fix in place, as in `rp4`, is called by its own slot and gets no instance.
Tried at the prompt on `cranelisp-src-in1`, 2026-12-17: `rp4` entered twice answers through
its caller, with no instance to renew; a generic clause with an instance, replaced by a
settled one, is refused before this, because the family's types change.

So IM1 gains no leg for it, and the producer goes to `arch` as one with no consumer. That is
its installing half; the half that keeps an instance already staged is not judged here.
**Asserted.** Falsifier: an instance in a table whose link names a clause and has no type
argument.

### 3.7 Cross-module body-recheck scoping

A constrained or parametric function defined in an imported module is instantiated in
the **caller's** module, with its own slot. Its body is rechecked with the defining
module as `home`. Three facts are load-bearing. Getting one wrong produces a spurious
`no impl of trait T for type X`:

1. **The recheck resolves in `home` and writes to the instantiating module.** The body's
   bare references resolve in the defining module's imports, so the recheck's resolution
   scope is `home`. Every write it causes, an instance or an arm minted by the overload
   drain inside the recheck, and every dispatch target it records, goes to the cluster's
   staging module, the instantiating module, which is the one write target of a cluster
   (`typecheck.md` §6.2). The two are distinct facts held in distinct places: the
   resolution scope is what `state.current_module` names during the recheck, and the
   write funnel and the dispatch recorders read the instantiating module, never
   `current_module` (S127, defect 1071; Principles 07 and 24). Grade: structural when the
   write funnel cannot be handed the resolution scope.
   - **Why the write target matters.** An imported implementation's instance whose body
     calls a polymorphic overload arm mints that arm during the recheck. Written to
     `home`, the arm was never compiled under `--run` or the REPL, where `home` is
     emitted once before the importer, and the instance called through a null slot;
     under `--link` it was compiled only when `home`'s emission happened to follow the
     recheck. Written to the instantiating module, the arm is compiled in that module's
     own object in every mode, and no outcome depends on when `home` is emitted.
   - **Recursion inside a scoped recheck.** A recursive generic overload rechecked from
     another module records its same-instantiation self-dispatch against the write
     module, where the instance is installed, not against `current_module`
     (`infer.rs`, the recursion branch; §11.3.4).
   - **Overload keys under a scope switch.** The overload queue belongs to the writer's
     cluster. While the resolution scope differs from the write module (an imported
     recheck, or an inherited default checked in its trait's home), a callee spelling
     is resolved once in the body's scope, and its queue key is its canonical identity
     (`infer.rs::scoped_overload_key`): the writer's own group keeps its bare name, a
     group of another module is keyed by its full `home/symbol`, and a spelling that
     selects no overload group in that scope has no key. A bare call in the writer's
     module therefore never reaches another module's group, and an inherited default
     never reaches the writer's (spec §8.6; Principle 24).
2. **Constraint verification resolves through the instantiation's original→fresh
   variable map**, never through raw scheme variable identifiers. Across modules those
   are stale and can collide with a caller variable.
3. **Impl lookup for verification roots at the trait's home**
   through the shared satisfaction step
   (`crates/cranelisp-typecheck/src/traits/target.rs::bound_satisfaction`;
   [typecheck §9.1.1](typecheck.md#911-impl-existence-is-keyed-by-the-receivers-identity)). Every trait
   implementation is recorded in the trait's defining module.

The implementation-level statement, and the unit test that guards these facts, are in
`crates/cranelisp-typecheck/AGENTS.md` §"Cross-module monomorphisation".

### 3.7.1 An instance's body is checked in its template's written scope (PV1)

**Designed S130; not in source.** Cell PV1, grade B (S130 evidence delta §13.179), and GL1, C, of
[traits §3.9](traits.md#39-an-instance-does-not-know-its-templates-written-variables), which it
replaces. Older than S130.

**The fault.** The recheck installs an empty written-variable scope
(`ExplicitTypesFrame::MonoRecheck`, `BodyFrame::explicit_types()`). A written variable that only a
lambda never applied names, `(fn [:t z] z)`, then gets a fresh variable that nothing binds, and the
view refuses it as a residual. Language §3.3.1: the nested `:t` is the enclosing one, fixed in the
instance.

**The rule.** The recheck starts with the template's written scope, each name standing for its type
in this instance. Nothing else in the body changes.

**Shape: rebuilt inside the recheck, from one source** (decided 2026-12-19, after `dev`'s plants).
No stored field, no cache step, no `arch` row. `MonoRecheck` carries the instance's scope in place of an
empty one. Each body annotation that writes a name reads the type the template's check stored at
that place (`Expr::inferred_type`, a lambda's parameter type), over the template's variables, under the
instance's map of them. `dev` confirmed on 2026-12-18 that the stored tree carries these types on every
route (traits §3.12), and the plants showed it also in the same cluster.

*Not chosen: three sources,* the parameters resolved again and the trait's parameter through
`impl_binding_at` beside the stored types. Planted alone, neither of the first two reddened a row on
any route; the stored type carried every row. Two readings of one fact that cannot disagree in any
program found are a second home for it (Principle 07), and about 55 lines more.

- *Not chosen: the scope stored with the template* (`dev`'s second). A field in `cranelisp-types` and a
  cache step for what the template's own tree already gives.
- *Not chosen: the trait's parameter alone.* It leaves the definition's and the target's names refused.

**What enters the scope** (ruled 2026-12-19, S130 evidence delta §13.184). A name enters when its
stored type is fixed by the instance's map of the template's variables, wherever it was written.
`instance_scope` needs no filter by place:

- *A name of the signature, trait or target* is fixed by the map, since the instance fixes those
  variables.
- *A name written only in the body* enters only where the template's own check tied it to one of
  them. In `(defn g [:t x] (let [q (fn [:u z] z) y :u x] 11))`, `u` was tied to `t`, so it enters as
  `t`'s type. The recheck, without it, would tie `u` the same way at `:u x`, and the lambda's `:u`
  co-refers with that occurrence (language §3.3.1 MUST (g)). The scope gives the type the recheck
  derives, only earlier.
- *A body name the template left free,* as `pn`'s `u`, has a stored type outside the map. It stays out,
  fresh, and keeps the ambiguity refusal of language §3.11.

*Grade:* **asserted.** Falsifier: a program whose instance's verdict or view types differ with a body-only
name in the scope and without it. Nothing else is kept out.

**A bounded annotation** (PV2). `instance_scope` reads an annotation for its names, and so reads a
bound type variable, as in `:(Box :V t)`, as its bare variable: `t` takes its stored type there and
enters as any name does. The bound is not judged by `instance_scope` and is not dropped. Where it is judged depends on where
it is written, as today:

- *In the scheme:* a bound on a parameter's annotation; a target's bound, which the method's scheme
  holds; and a lambda parameter's bound on a variable the scheme quantifies, which is lifted into it, as
  `V` on `t` in `(defn g [:(Box t) x] (let [f (fn [:(Box :V t) z] z)] 11))`. The mint's
  `verify_mono_constraints` judges these at the instance's types, or the call refuses them first.
- *Inline at its body site, during the recheck:* a bound inside a value annotation,
  `(let [q :(Opt :V t) Nn] 11)`, judged by `judge_value_bound` as inference meets it.
- *At the end of the recheck* (`judge_recorded_bounds`): a value's bound whose type is still a
  variable where it stands, decided later in the instance's body, as `(fn [w] (let [k :V w] 5))` applied
  to `z`. Row: `bs6_a_values_bound_is_judged_when_its_type_is_decided`, its legs "in an instance" and
  "later in an instance".
- *A lambda's bound on a variable the scheme does not quantify* has no path at the instance, and needs
  none: the template's own check decides that variable or leaves it free, so the template's
  end-of-check judgement, or its ambiguity verdict, settles it before any instance.

Both stay. So
the resolver that `instance_scope` asks uses a policy that admits a bound type variable for its name
and discards the bound, written for this reader alone, since a policy that refuses it skips the name
silently. A name written only in the body, `(defn pn [x] (let [f (fn [:u z] z)] 5))`, and any
name in a concrete definition, are fresh as today and keep the ambiguity refusal of language §3.11.
Each instance builds its own scope, so two instances never share a binding.

**Size.** About 150 lines in `traits/impl_check.rs` and `traits/monomorphise.rs`, as built less the two
sources. Public API +0.

**Grade.** *An instance's written name is its template's:* **measured,** by the rows.
Falsifier: an instance refused as ambiguous for a name its template's signature, trait or target
introduces, or an instance accepted for a name only its body writes. With one source a third is added:
a route on which a written name's place has no stored type, which would leave that name fresh again.

| Row | Observes (`dev`, `traits/monomorphise/written_scope_tests.rs`; each at `(Box Int)` and `(Box Bool)` in one program, in the same cluster, a later turn and a later module, each asserting its instance's view types) |
|---|---|
| PV-a | The definition: `(defn g [:(Box t) x] (let [f (fn [:t z] z)] 11))`, and the same in a clause, with `(let [k :(Opt t) Nn] 5)`: accepted, 11 and 5 |
| PV-b | The target: a written method of `(impl P (Box t) …)` whose body is `(let [f (fn [:t z] z)] 11)`: accepted |
| PV-c | The trait's parameter: PV1's program, the default `(w1 [self] (let [f (fn [:a z] z)] 11))` over `(Box t)`, through `via-bound` and directly: accepted |
| PV-e | A bound type variable in each source's annotation, `:(Box :V t)` at a parameter, a target `(Box :V t)` and a lambda's `(fn [:(Box :V t) z] z)`: accepted at `(Box (Box Int))` with `V` for `Int`; at a type without `V` refused with today's text: the parameter's by `verify_mono_constraints` or the call, the target's at the call, the lambda's by `verify_mono_constraints`, a value annotation's `(let [q :(Opt :V t) Nn] 11)` inline in the recheck |
| PV-f | A body-only name tied to a parameter, `(defn g [:t x] (let [q (fn [:u z] z) y :u x] 11))` at `Int` and `Bool`: accepted, each instance's view type its own |
| PV-d | Negatives: `pn` above, and `(defn h [] (let [f (fn [:t z] z)] 11))`: refused as ambiguous, with today's text, semicolon included. A twin of PV-a whose body writes `(let [k :t "s"] 5)`: refused at the template, as today |

*Detection proof,* each alone: the scope left empty, today's code (PV-a, PV-b, PV-c); the first
instance's scope kept for the second (the `(Box Bool)` leg of each, by its view types); every body
name bound, as if written in the signature (PV-d's `pn`); a bound type variable skipped (PV-e); `verify_mono_constraints`
left out (PV-e's parameter and lambda negatives, and 19 rows beside it); `judge_value_bound` left out
of the recheck (PV-e's value-annotation negatives); the recheck's recorded bounds left unjudged (bs6's
instance legs; no PV-e leg depends on it). The plants "source 1 left out" and "source 2
left out" are retired with their sources.

*Gaps, recorded.* The cache route is held by `test`'s end-to-end cell alone. A clause in a later turn has
no leg: the module fixture's later turn does not see a multi-signature family, so that leg is the
end-to-end cell's too, and asserted here until it is.

### 3.8 "Instantiate this symbol at these types" — `instantiate_demands`

### 3.8.1 The capability

- When a REPL turn redefines a generic base or overload family, the module's existing
  concrete instances of it must be re-minted from the replacement.
- Replaying a remembered driver form was insufficient: it covered only one past
  instantiation, and it re-ran whatever ill-typedness that form had acquired.
- The redefinition therefore requests instantiation of named templates at recorded
  substitution vectors: data, not forms. Binary/int captures the demand set from the
  still-live module (`src/worker.rs::capture_affected_mono_demands`); its cadence is
  `design/int/s122-closure.md` §2.
- A module reload does not replay demands. The module is rebuilt whole from source and
  its dependents recompile, so ordinary monomorphisation from their roots re-mints the
  instances still used (`design/int/session-transaction.md` §7.3.1 and §7.3.5).

### 3.8.2 Replay

- `instantiate_demands` seeds the ordinary driver and engine with
  `MonoDemand { template, type_args, site }`. Its source rustdoc is the entry-point
  contract.
- The selected template's own scheme interprets `type_args`, in the same order
  collection uses.
- Replay checks the vector's length before binding. It then reconstructs the whole
  signature, verifies constraints and rechecks the body in its defining scope. Value
  arity never defines the vector length.
- Instances install in the demanding module through the funnel. A repeated demand reuses
  its instance and slot.
- **Dispositions:**
  - a missing home is a load-and-retry gap (`Err(CheckError::Gap)`);
  - an absent or changed template, a malformed vector or a rejected constraint is a
    per-root stale-demand warning, and other roots continue;
  - a rejected root installs nothing partial;
  - hard invariant failures propagate.
- Replay uses `Span::SYNTHETIC`, so it writes into no live span-keyed carrier. The
  result has no display and no unresolved dispatch sites.

### 3.8.3 Ownership of the halves

| Half | Owner |
|---|---|
| instantiate at the given substitutions | typecheck (this section) |
| codegen the instances | nothing new: they are ordinary `Life::Concrete` entries with a body realisation |
| capture the live demand set before the replacing commit, and re-request it into the same candidate | Binary/int |

### 3.8.4 Public surface

`instantiate_demands` is the crate's one public entry point for this capability. It sits
beside `check_forms`, consumes the `cranelisp-types` `MonoDemand`, and adds no boundary
type, cache-schema or ABI effect. Its approval and binding contract are in
`design/arch/bounded-contexts.md` §2.

### 3.8.5 What replay must not become

- It adds no caller of `monomorphise_call`, and does not duplicate the driver.
- A hybrid of keyed read and form replay is rejected.
- The acceptance falsifiers are:
  - two separately minted instantiations of one template both survive a redefinition;
  - a stale, ill-typed driver record does not break a redefinition;
  - repeating a demand set is idempotent;
  - a declined demand leaves no residue next to a valid demand for the same template;
  - a gap is not a decline.

### 3.8.6 Demand completion includes ownership inference

- After the complete demand set drains successfully, `instantiate_demands` runs the
  ordinary ownership pass once over the same environment and state, then returns
  `instantiate_demand_roots`'s result.
- Otherwise replayed instances would carry no summary, and a consumer could not tell that
  omission from a refusal.
- **Constraints:**
  1. Ownership runs once after every accepted root has registered, so interdependent
     re-mints converge in one fixpoint.
  2. The ownership universe predicate is unchanged. Arriving through replay does not make
     a body eligible.
  3. The analysis-off and non-convergence shapes are retained. Completion promises that
     the producer ran, not that every instance has a summary.
  4. Publication goes only through the ownership funnel. In cluster mode, reads see
     staging over live. A live-only same-module entry may inform the fixpoint but is not
     written.
- A hard demand error returns before ownership inference. Stale-root warnings drain with
  valid roots, and inference covers the accepted set.
- The two producer units are in `crates/cranelisp-typecheck/src/form/tests.rs`. The first
  mint must carry equal fresh summaries on the entry and on its view, in live mode and in
  cluster mode. In cluster mode the instance and its summaries appear only in staging, and
  live keeps its keys and payloads.

### 3.8.7 A demanded instance starts from its module's families (DM1)

**Designed S130; not in source.** Cell DM1, grade B provisional, older than S130
([S130 evidence delta §13.192](../../tests/plan/s130-evidence-delta.md)). Same family as TF1 and PV1:
a recheck in a state built without what the session knows.

**The fault.** `instantiate_demands` builds `CheckState::new` and nothing else, so the state holds no
overload family. A template whose body calls a family of the demanding module is refused with
"undefined variable". The bare spelling's key is the family's own name, and
`maybe_rehydrate_imported_overload_base` loads only a family of *another* module. `check_forms`, by
contrast, loads the module's families when it builds its state (`env.rehydrate_live_overloads`).

**The rule.** The recheck of a demanded instance starts from the demanding module's families, as
that module's cluster reads them: staging over live. No other family is loaded up front.

- *The demanding module is the write module,* where the instance is installed (`CheckState::write_module`).
  Its families are keyed by their bare names, as in its own cluster.
- *Staging over live.* In cluster mode the staging table can hold a family new in this cluster, or
  redefine a live one, as on the path at `src/worker.rs::instantiate_captured_demands` after a change of
  calling convention. The family loaded for a name is the entry the module's first-hop view resolves
  it to (`TypeCheckEnv::current_symbol_table`). A live family the staging replaces, by another
  family or by a plain function, is not loaded.
- *A family of any other module, the template's home included,* is not loaded up front. When the
  template is another module's, the recheck enters its home's scope (§3.7 fact 1). A spelling there
  is resolved once and keyed by its canonical identity (`infer.rs::scoped_overload_key`), and the
  family is loaded then under `home/symbol`. So the demanding module's family of the same name
  cannot capture the call. Nothing changes here; the capture row below holds it.

**Shape: one rehydration, read through the first-hop view.** `rehydrate_live_overloads` reads the
state's module through `current_symbol_table` instead of the live table alone, and `instantiate_demands`
calls it on its state, as `check_forms` does.

- *For the other two callers nothing changes.* `check_forms` starts with an empty staging table
  (`src/worker.rs::check_cluster_to_staging`), so its view equals the live table there. The
  default reading's own-home state (`traits/default_type.rs::default_state`) is for a module other
  than the cluster's, where the view is live.
- *Not `CheckState::over_cluster`.* That constructor copies a cluster's state. `instantiate_demands`
  runs after the cluster's check has returned and has no state of it. What the cluster settled is in
  the staging table, which is what the rehydration reads. TF1's constructor and this rehydration are the
  two ways a fresh state gets its families: over a cluster, or over a module's table.
- *Signature unchanged.* `instantiate_demands` keeps its parameters; no `arch` row. Public API +0.
  `CheckState::new` stays public, so the survey's question, whether a bare state is still built where
  families are needed, remains `review`'s, not structural here.
- *Size:* under 20 lines, less the rename.

**Grade.** *A demanded instance's recheck sees the same families its module's cluster sees:*
**measured,** by the rows. Falsifier: a demand refused, or dispatched to another clause, where the same
call written in the demanding module's next cluster answers.

| Row | Observes (`dev`, `form/tests.rs`, through `instantiate_demands`) |
|---|---|
| DM-a | The repro: `(defn pick ([x] x) ([x y] y))` and `(defn wrap [x] (pick x x))` live; a demand for `wrap` at `Int` is minted, and its call dispatches to `pick`'s two-parameter clause |
| DM-b | The control: `pick` a plain two-parameter function; minted. Green today |
| DM-c | The same cluster: cluster access, `pick` and `wrap` only in staging; minted from the staged family |
| DM-d | A redefinition: `pick` a family live and a plain two-parameter function returning `String` in staging, `wrap` in staging; the instance calls the staged function, no clause of the live family. A negative: green with no rehydration too, since no family is loaded either way |
| DM-e | A clause chosen by a known argument: `(defn pk ([:Int x] 1) ([:String x] 2))` and `(defn w2 [x] (pk "s"))`; a demand for `w2` at `Int` dispatches to the `String` clause. A call `(pk x)` on the template's own parameter is refused at its declaration under step 1's rule ("ambiguous call to 'pk'"), so an instance cannot choose a clause by its own type |
| DM-f | Another module's family: `pick` and `wrap` in `m`, the demand from `d`, which imports `wrap`; minted, dispatching to `m`'s clause. Green today |
| DM-g | **Capture negative:** as DM-f, and `d` also has a family `pick`, whose two-parameter clause answers otherwise; the instance dispatches to `m`'s clause, never `d`'s. Green today |
| DM-h | **Capture negative on today's red path:** `pick` and `wrap` in `m`, the demand from `m` itself, with module `d` loaded and holding a family `pick` that answers otherwise. Red today with "undefined variable"; after the repair it dispatches to `m`'s clause, never `d`'s. It is not DM-g: DM-g guards the key under a scope switch, DM-h which module's table the rehydration reads |

*Detection proof,* each alone:

| Plant | Fails |
|---|---|
| P1: no rehydration in `instantiate_demands` (today's code) | DM-a, DM-c, DM-e, DM-h; DM-b, DM-d, DM-f and DM-g stay green |
| P2: the rehydration reads the live table only | DM-c, DM-d |
| P3b: under a scope switch, a callee keyed by its bare spelling when the write module has a family of that name | DM-g alone: `m`'s call is keyed `pick`, which names `d`'s family, and `d`'s clause numbers land on the wrong clause of `m`'s family ("ambiguous type …") |
| P4: the rehydration loads `d`'s families in place of the write module's | DM-h alone, with the same failure ("ambiguous type …") |

*Not used:* the scoped branch of `overload_key` removed outright. It reddens DM-f, DM-g, SV1 and seven
more existing rows, so it does not show DM-g's own detection.

DM-g is green before the repair and after it, so its plant is its only evidence: the bare-name plant
P3b must redden DM-g and no other row, for the reason the table states.

*The same gap at `check_forms`* (S130 evidence delta §13.195). `check_forms` loads the live families
before the cluster registers its own definitions, so a cluster that redefines a live family `pick` as a
plain function and defines `wrap` beside it types `wrap` against the live family. Nothing upstream
excludes that input: `check_forms`' contract does not, and the binary's redefinition gate
(`src/redefine.rs::classify_redefinition`) runs after the check and treats a family and a plain function
as one callable class. It is a D at the seam, held by `dev`'s fixture as a red row. The rule is DM-d's:
the cluster's own definition of a name replaces the live family of that name, as staging replaces live.
Whether a session can form such a cluster is `test`'s attempt.

*Session cell.* `test`'s `s130_dm1_demanded_instance_whose_body_calls_a_family`, on `dev`'s turn
sequence, which reaches the path: `pick` and `wrap` as in DM-a, `wrap` realised at `Int` by a call,
then a turn that edits `wrap`'s body without changing its type. A redefinition of `pick` that changes a
clause's type is not a route: REPL §18.3 forbids it while `wrap` depends on it. That the build accepts
it has gone to `qa` as a possible defect.

### 3.9 The instance engine's state channels

`monomorphise_call` is a phase-delimited driver: look up the template, reconstruct the
signature from the demand and check that its key equals the demand's key, verify
constraints, recheck the body, record self-recursion dispatch, build the annotated
instance, then build its codegen view and install it. The phase helpers' rustdoc
states each phase's local contract. The driver threads five mutable channels through
`CheckState`, and a helper extracted, merged or reordered without honouring them
mis-monomorphises. The symptom is a spurious `no impl of trait T for type X`, a wrong
ambiguity refusal on a valid program, or a crash one instantiation hop deeper.

1. **`current_module`.** Constraint verification and the body recheck each switch it
   to the defining module (§3.7), and each restores it before propagating its own
   result. A phase that returns an error before restoring leaks the defining module
   into its caller.
2. **The check-run side state** — method resolutions, expression types, pending
   auto-curry sites and pending overload resolutions. `recheck_body_for_mono` takes
   them before the recheck, returns the instance's own resolutions and expression
   types, and restores the enclosing state. Later phases read that returned harvest.
   The codegen view is built from the same per-instance resolutions (the check-run
   pairing rule in `design/arch/backend-keyed-consumer.md` §1.1.3). Re-reading
   `state.method_resolutions` there reads the enclosing run's map: two instances of
   one template would collide at a shared span, and a template checked in another run
   would lose its pattern constructors.
3. **`subst`.** The instance's signature and body settle on the live substitution,
   which building the annotated instance then reads. Each recursive mint of an inner
   hop saves and restores the substitution around its own call, inside the successor
   helpers. Lifting that isolation into the driver lets one instantiation's
   accumulator bindings leak into its siblings, which re-collapses the fold
   accumulator (§5).
4. **The recheck context** (`mono_recheck_self`). For a multi-signature clause the
   driver installs the concrete self-recursion identity and restores the previous
   context unconditionally, so nested rechecks do not inherit it (§11.3.4). The
   same-cluster template set is not part of it: it is the window's (`mono_window`,
   §3.10.2), installed by whoever drives the window and read unchanged by every mint
   inside it.
5. **The in-progress chain** (`mono_chain`, §3.10.3). The driver pushes the demand
   before the recheck and pops it after the recheck and its successors settle, on the
   error arm too. A helper that returns early without popping makes a later, unrelated
   demand read as recursion.

Evidence: `crates/cranelisp-typecheck/src/traits/monomorphise/tests.rs` (distinct
instances of one template, annotations on the instance AST, rechecked constructor
values in the caller's module) and the cross-module, collector and multi-signature
cells in §12.

### 3.10 Successor discovery inside an instance

Corrects ACT-1034 (S124). Required behaviour: `spec/07-traits.md`
§7.3.3 and `spec/05-definitions.md` §5.4.3 (an implementation body discharges its
constraint on its payload); `spec/03-types.md` §3.10 as ruled at S124-Q7 (a dispatch to
the enclosing implementation at another instantiation is an ordinary dispatch, and a
program whose instantiation of implementations does not terminate is a type error;
§3.10.3).

A rechecked instance body is a check run of its own (§3.9 channel 2), so the demands it
reaches are found from its own carriers, not by the cluster scan. The rule is that an
instance discovers exactly the successor kinds the cluster scan discovers, from the same
carriers, under the same admission predicate.

| Successor kind | Cluster scan (§3.1) | Inside an instance |
|---|---|---|
| A call read through its callee whose `var_refs` verdict names a monomorphisable template | local and imported collectors | `parametric_hop_successors` |
| A function used as a value | the fn-value collector | `function_value_successors` |
| A call whose `apply_refs` verdict is `Dispatch` to an AST-bodied template (an implementation-method template) | `collect_dispatch_template_calls` | `dispatch_hop_successors` (§3.10.1) |

- **Collect, then settle.** `instance_successors` runs the three collectors over the
  rechecked body before anything is minted; `settle_successors` then settles each
  demand in turn (§3.10.3) and redirects its site through the one redirect writer. The
  collectors read disjoint site classes and every mint restores the substitution, so
  collecting first changes no demand. It keeps the frames live across the recursion
  small (§3.10.3, host recursion).

Admission is [concrete boundary §4-A](../arch/concrete-boundary-type.md#4-a-mono-completeness--only-all-args-concrete-instances-are-minted)'s
one predicate in both columns: every argument type concrete, read from the run's own
expression types (the instance's `mono_expr_types`, the cluster's settled `expr_types`).

#### 3.10.1 The dispatch hop

A trait-dispatched call inside an instance resolves to an implementation-method template
and has a `resolved_calls` entry. Before S124 every successor step skipped a site with
that entry, and `collect_dispatch_template_calls` walks only the cluster's own bodies, so
an instance never demanded the implementation instance it dispatched to (ACT-1034 A1, A2,
C3; and at the enclosing implementation, T-1034-d and T-1034-e). `qa`'s observation is
[evidence delta §2.2](../../tests/plan/s124-evidence-delta.md#22-the-producer-omits-the-inner-instance).

- **Classification reads the keyed carrier.** A site whose `apply_refs` verdict is
  `Dispatch` is classified by that verdict alone: a template target is a dispatch-hop
  successor, and a concrete target is already settled. A site spelled as the
  enclosing method's own name is such a site like any other (T-1034-d), and so is a
  sibling member's (T-1034-e). `resolved_calls` is supplementary metadata, not the
  keyed carrier ([interfaces, method resolutions](../arch/interfaces.md#method-resolutions)),
  so it does not decide a `Dispatch` site (Principle 24 corollary).
- **A site read through its callee** (`ApplyRef::ViaCallee`) is the free-function hop's,
  classified by its callee's `var_refs` verdict. It keeps the `resolved_calls` presence
  skip: there the entry records an intercept, an auto-curried application or an
  overload already settled, which the callee's verdict does not carry. The own-spelling
  exclusion applies to this arm only, and `record_self_recursion_dispatch` keeps the
  free function's own-key redirect.
- **One template-target predicate.** `dispatch_template` ("this `Dispatch` target is an
  AST-bodied `Life::Template`") is shared by `collect_dispatch_template_calls` and
  `dispatch_hop_successors`. A second copy is the divergence §3.1 rejects.
- **Admission and demand.** A site is admitted when every argument type is concrete in
  the instance's `mono_expr_types` (§3.10's one predicate). Its demand is derived through
  `derive_mono_demand` from the site's use type; the template's home is the target's
  module.
- **One redirect writer.** `record_instance_dispatch` rewrites the site's
  `ApplyRef::Dispatch` to the instance key and its `resolved_calls` entry to the matching
  `SigDispatch`, or keeps an `AutoCurry` shape with the instance as its target. It is
  parameterised by the `MethodResolutions` it writes, so the cluster scan
  (`record_mono_dispatch`) and every successor step inside an instance record a dispatch
  identically. A value site is redirected by its `var_refs` verdict. The instance's
  codegen view is built after settlement from the same `resolutions`, so the redirect
  reaches the view by construction (§3.9 channel 2;
  [producer obligations §2.2](non-concrete-producer-obligations.md#22-p-2--one-instance-identity)).
- **A dispatched template used as a value or partially applied** reaches its
  instance as [traits §7.0.4](traits.md#704-a-dispatched-template-used-as-a-function)
  states: a value's collectors read its dispatch verdict first, and a curry's inner
  resolution is redirected with its target.
- **Reuse before minting.** Settlement first reads the table for a concrete instance at
  the demand's key and redirects to it (§3.10.3).

#### 3.10.2 Same-cluster templates are the window's

Same-cluster checked templates stay `Life::Declared` until final settlement, so the table
cannot answer "is this a template" for them. Before S124 the set that answered it was
carried per template and installed only for a ledger-selected mint, so an
implementation-method instance, selected from the table, rechecked with no set and dropped
its same-cluster generic callee (ACT-1034 A3).

- **One fact of the settlement window.** `MonoWindow` on `CheckState` holds the
  cluster's checked bodies that are still templates, keyed by canonical identity, and
  the cluster's module. `cluster_template_window` derives it from the body ledger. Every
  mint inside a window reads it, whatever selected the template: a ledger body, a table
  template or a dispatch target. `TemplateFn` carries no copy.
- **Who installs it.**
  - each `pass4_monomorphise` invocation, once, for its window (§3.3);
  - replay (§3.8): an empty window, since replayed templates are published;
  - the multi-signature drain's template arm (§11), which mints outside the finalize
    windows: it derives a window for that mint when none is being driven. This adds no
    settlement point; the drain's mint already existed (§3.3 standing rule).
- **Keyed by identity.** `MonoWindow::template` answers only for a resolved callee whose
  home is the window's module, by its canonical symbol. A same-spelled callee of an
  imported body therefore never selects the cluster's template.
- **Readers.** The free-function hop, the function-value step and the drain's clause
  selection.

#### 3.10.3 Recursion through dispatch

Without §3.10.1 the engine never followed a dispatch inside an instance, so nothing
exercised its termination there. With it, an implementation body that dispatches to its
own template at a growing type (`(size (Yep o))` inside `(impl Size (Opt :Size a) …)`)
would mint for ever, turning today's located codegen refusal into a compiler hang.

**The rule (spec §3.10; S124-Q7, ruled B, 2026-11-17).** A trait dispatch from an
implementation's body to that same implementation at another instantiation is an
ordinary dispatch, whether the re-entry is direct, through a constrained helper or
through another implementation. A program whose instantiation of implementations does
not terminate is a type error. Monomorphic recursion for functions is unchanged
([inference §3](inference.md#3-generalisation-and-instantiation)).

- **Template check adds nothing.** An implementation method's call to itself or to a
  sibling member is a trait dispatch, not a reference to a recursion binding, so it
  instantiates the member's scheme freshly at the site. `(size (Yep 0))`,
  `(size (Yep o))`, a sibling at `(Opt Int)`, a default method's re-entry, a method used
  as a value and a partial application all check as any other dispatch does. The
  implementation body check ([traits §3](traits.md#registration-pipeline) step 8) runs no
  recursion judgment.
- **Termination is a property of instantiation, so it is judged where instantiation
  happens:** in the finalize window that mints the demand, by the in-progress chain
  below. Considered: a template-time judgment over the cluster's dispatch graph;
  rejected because a constraint-mediated dispatch's target is chosen by the instantiating
  type, so no template-time graph decides termination without refusing terminating
  programs, and it would be a second detector beside the chain the engine needs anyway.
- **Consequence: an undemanded implementation is not refused.** A growing
  implementation compiles until a root reaches it; the refusal is raised by the cluster
  whose finalize demands it, which in the REPL can be a later turn than the `impl`.

**The in-progress chain.** The engine carries the chain of demands being minted (§3.9
channel 5) and checks each successor against it before minting. The limit is spec
§3.10's instantiation depth limit (ruled 2026-11-17: a chain of implementation
instantiations exceeding a limit of at least 64 is a type error), set at 64 as one
named constant in the engine (`INSTANTIATION_DEPTH_LIMIT`). A demand is checked against
the chain when its mint is prepared, whether a window or a successor step drives it.

**The counting unit is spec's: the implementation instantiation**, one implementation
at one concrete implementing type (the type, or for a higher-kinded implementation the
constructor, the dispatch selected the implementation by). The constant counts
implementation instantiations, not method instances. Every member minted at one
implementation instantiation belongs to it, so two members that call each other at
each level of a type nested 64 deep make a chain of 64 implementation instantiations
and 128 method instances, and it mints.

- **Reading the implementation instantiation.** A chain element records it from the
  template's `CallableOrigin::TraitMethod`: the shell, and the type the trait member's
  `self` variable takes in the demand's concrete signature. The member is the trait
  declaration's method whose mangled implementation entry is the template; its
  declared scheme is matched structurally against the signature, and `self` is the
  scheme variable constrained by the trait. The reading follows `self` wherever the
  signature places it, so it does not depend on which argument dispatch selects by
  ([traits §7](traits.md#7-method-resolution) step 2). Considered: the first type in
  the signature whose head is the implementing type; rejected because an earlier
  annotated parameter with that head (`(Opt Mi)` before a `self` of `(Opt Int)`) makes
  each sibling member a distinct instantiation, and 65 siblings at one instantiation
  were refused (ACT-1072). The trait's own record decides whether it is higher-kinded
  (non-empty type parameters); a higher-kinded implementation records no type, since
  its constructor is the shell's. A member whose scheme cannot be read records the
  shell alone.
- **Termination does not rest on that reading.** An element that does not count is a
  member's first entry at an instantiation already on the chain, at most one per
  member per instantiation, and each instantiation's first entry counts. So the depth
  grows with the chain for any choice of recorded type; the reading decides only where
  spec's limit falls.

- **Depth.** An implementation-method demand adds one to the chain's depth when its
  implementation instantiation is not yet on the chain, and when its own member is
  already on the chain at that instantiation. A sibling member's first entry at an
  instantiation already on the chain adds nothing. Free-function instances ride on the
  chain and add nothing.
- **The second clause is the method-level re-entry.** An equal key redirects (below),
  so a member already on the chain at its own implementation instantiation can recur
  only at a different instantiation of its method-level type variables (spec §7.1.4,
  §7.3.6). `(impl Functor Opt …)`'s `fmap` dispatching to itself at `(Opt (Opt b))` is
  one: its implementing constructor `Opt` never changes. Counting it is what makes such a chain finite.
  Whether spec's text counts it is not settled (§13); every S124 cell has members
  without method-level variables, where the two clauses reduce to spec's count exactly.
- **A non-parametric implementation whose members are concrete is never on the chain:**
  nothing is minted for it. One whose member has method-level variables is minted and
  counts once per instantiation under the rule above.

| The successor's demand | Disposition |
|---|---|
| Its key is on the chain | Redirect the site to that key's instance and do not mint. The instance is installed when its own mint completes. T-1034-d's own-key self-dispatch is this case |
| An implementation method's that would add one to a depth already at 64 | The depth refusal at the successor's site. No instance on the chain is installed |
| Otherwise | Mint |

- Reuse before minting (§3.10.1) is checked first, so an installed instance is
  redirected to without consulting the chain.
- **A clause call takes the same redirect,** in `resolve_one_overload_call`: to an
  installed instance, or to a key on `mono_chain`. The call's type is already
  concrete, so nothing is read from the instance.
- **Every ring is covered by the two redirects.** A step from an instance is either
  a successor, which `prepare_successor` redirects, or a clause call. A ring closes at
  one of them, and both compare the same key, whichever kind of step pushed it. So a
  ring through an ordinary definition closes at that definition's step if not at the
  clause's. `prepare_mint` refuses a key on the chain, so a step added without a
  redirect fails and does not recur.
  [Traits §7.0.7](traits.md#707-what-the-drain-discharges-and-when-it-mints), rows
  OD14 and OD15.
- **Why it terminates.** Each demand has finitely many successors, so a reachable set
  that never settles has an infinite chain (König). A run of free-function demands on a
  chain is finite: a function's recursive call uses the instantiation in force (§3.4)
  and a free function cannot reach a later cluster, so such a run is shorter than the
  program's free-function templates. An infinite chain therefore holds unboundedly many
  implementation-method instances, all with distinct keys. Its depth is then
  unbounded: either it holds unboundedly many implementation instantiations, or one
  member recurs unboundedly at one of them, and each occurrence adds one. Every chain
  is finite.
- **Exact detection is not available.** Trait selection by a type's head lets
  instantiation simulate a two-counter machine (one trait per state, Peano types as the
  counters), so whether instantiation terminates is undecidable in general, and any
  rule that always terminates refuses some terminating program. The depth count is the
  least mechanism with that property: one count for the chain, read from the chain's
  own elements, no type measure. Its false refusals are the terminating chains deeper
  than 64: a type nested that deep through a constrained implementation (A1's shape at
  `(Opt` nested past the limit `Int)`), that many distinct implementations each
  dispatching to the next, or a member recurring that often at its own implementation
  instantiation. Spec §3.10 states the limit, so the first two are refusals the
  language admits, not defects; the third waits on the §13 question.
- Considered: counting implementation-method instances. Rejected: two members per
  level are refused at 33 implementation instantiations, below spec's floor.
  Considered: counting distinct implementation instantiations only. Rejected: a
  method-level re-entry never grows it, so the `fmap` chain above would not terminate.
  Considered: a per-template recurrence count. Rejected: it is not spec's unit (two
  alternating implementations would reach 128 instances before refusal) and it keeps an
  integer per template where one suffices. Considered: refusing a recurrence at a key no
  smaller than the template's previous occurrence (the size rule). Rejected: it refuses
  constant re-entry, which spec accepts (`(size (Yep 0))` reached from `(Opt Bool)` mints
  `(Opt Int)` once, then redirects to it), and a chain that grows once then settles (an
  `(impl F (P a b) …)` body dispatching at `(P b (Opt Int))` reaches
  `(P (Opt Int) (Opt Int))` and stops). Homeomorphic embedding refuses the second shape
  too, with more mechanism.
- The rule covers both successor arms: a growing chain through a constrained helper
  (F-PR-2's `wrap`) or through two implementations holds an implementation instance per
  cycle and is the same refusal as a direct one.
- **The depth limit does not bound the time to refusal.** Each mint costs at least the
  size of its instance's type: the key is a rendered symbol, the signature is
  substituted and the body rechecked at that type. A re-entry whose type doubles at each
  step (F-PR-3: `(impl Size (Two :Size a :Size b) …)` dispatching at `(MkTwo t t)`)
  holds about 2^n constructor nodes at depth n, so the chain reaches depth 64 only after
  building types of about 2^64 nodes; in practice the compiler exhausts memory or time
  first. No counting unit or key encoding inside this crate removes the cost, since the
  backend consumes the instance at that type. Bounded refusal would need a second
  limit, on the size of an instance's type. **The user declined it (2026-11-17): the
  doubling shape is an accepted named risk and no second limit is added** (§13). The
  program is non-terminating under spec §3.10 either way, so the residual is a hang or
  exhaustion in place of a located type error, never an accepted or miscompiled
  program.
- **The chain is host recursion.** Each mint recurses once on the compile worker's
  stack. Measured on the debug build (S124 W3): 26.6 KB of stack per chain level
  overflowed a 2 MiB thread, the default spawned-thread stack, at 128 levels (two
  members per level). The frames live across the recursion (`recheck_mint`, the
  settling loop) now hold only boxed state, with preparation, harvest and completion
  kept out of line; 6.4 KB per level, and the 128-element chain passes on a 2 MiB
  thread. The boundary rows run on such a thread (§3.10.5), so a change that grows
  those frames fails them. The worker's actual stack size is `int`'s; a source
  expression deep enough to exhaust it is defect 1067 ([inference §6](inference.md#6-stack-depth-s127-defect-1067)).

**The diagnostic.** One constructor, so the class cannot differ by route (Principle 7). It
is a located `TypeError`, raised by typecheck before any instance on the chain is
installed or any code is emitted, and identical in the REPL, `--run` and `--link`.

- **Location:** the span of the successor site whose demand exceeded the limit (the
  call, the value `Var` or the partial application), with the error location's
  definition identity set to the template whose instance body holds that site. The site
  can lie in an imported or earlier-cluster body; the identity names its home. *Designed,
  not in source:* from such a body the refusal then moves to the site that this cluster
  wrote, and keeps its identity and text
  ([traits §7.0.10](traits.md#7010-a-refusal-in-a-body-from-another-text)).
- **Text:** the instantiation of the named definition exceeds the instantiation depth
  limit, naming the limit; it renders the template's first instantiation on the chain
  and the refused one through the one message renderer ([traits §3.3.10](traits.md#3310-types-in-messages)).
- It fails the cluster being finalized, which `int` discards whole.

#### 3.10.4 What does not change

- No mode parameter: `qa` showed the REPL/batch difference is cluster shape (evidence
  delta §2.1), and §3.10.1 and §3.10.2 make demand a function of the program alone
  ([Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md)).
- No new settlement window (§3.3 standing rule): the instance step runs inside the mint
  that the existing windows already drive.
- No public item, no `cranelisp-types` change, no cache-schema change. An instance
  recheck records no `callees` edge (`crates/cranelisp-typecheck/AGENTS.md`
  §"`callees` completeness"), so `.meta.json` meaning is unchanged.

#### 3.10.5 Evidence

- **Solution tier** (`qa`): the committed A1, A2, A3 and C3 cells and T-1034-a to
  T-1034-c (evidence delta §2.3), with C1 and C2 as controls.
- **Module tier**, `crates/cranelisp-typecheck/src/traits/monomorphise/successor_tests.rs`
  (RED before W3 on their assertions unless marked a guard; the boundary rows run on a
  2 MiB thread):

  | Row | Test |
  |---|---|
  | Dispatch hop, same and another implementation (A1, A2) | `dispatch_hop_to_the_same_template_mints_the_inner_instance`, `dispatch_hop_to_another_implementation_mints_its_instance` |
  | Dispatch hop from an imported free-function instance (C3) | `dispatch_hop_from_an_imported_free_function_instance` |
  | Free-function hop and its value twin (A3) | `impl_instance_mints_same_cluster_generic_callee`, `impl_instance_mints_same_cluster_generic_callee_used_as_value` |
  | Window keyed by identity (guard) | `window_templates_are_selected_by_identity_not_spelling` |
  | Own-key redirect (T-1034-d); sibling in both orders (T-1034-e) | `dispatch_to_the_instances_own_key_redirects_to_it`, `sibling_member_at_the_same_instantiation_is_minted_in_either_order` |
  | Refusal by three routes, one diagnostic, at the successor's span and identity | `growing_reentry_is_refused_by_every_route_with_one_diagnostic` |
  | Constant and grow-once controls | `constant_and_grow_once_reentries_mint` |
  | Boundary: 64 mint, 65 refused | `depth_boundary_64_mints_65_is_refused_on_the_worker_stack` |
  | Counting unit: two members per level (T-DEPTH-c); alternating implementations; method-level re-entry; free functions ride | `depth_counts_implementation_instantiations_not_method_instances`, `alternating_implementations_count_on_one_chain`, `method_level_reentry_at_one_instantiation_is_refused`, `free_function_instances_ride_the_chain_without_counting` |
  | Instantiation read from `self`, not an earlier same-head parameter: 65 siblings at one instantiation mint; a growing `self` behind a fixed earlier parameter is refused (ACT-1072) | `siblings_differing_in_an_earlier_parameter_of_the_implementing_head_count_once` |
  | Settled sites mint nothing (guard) | `settled_sites_inside_an_instance_mint_nothing` |

  Template check accepts every re-entry shape with no caller (guard):
  `crates/cranelisp-typecheck/src/traits/impl_check/tests.rs::reentry_shapes_check_at_template_time_without_a_caller`.

**Solution tier.** F-PR ([evidence delta §9.1](../../tests/plan/s124-evidence-delta.md#91-type-concreteness-item-1))
and F-PR-2 are refused by the chain when `main` demands them: a type error at the
successor's line, not at codegen and not when the `impl` form is checked. A
template-resolved re-entry at a shrinking or constant type runs. `qa` re-allocates T-Q7-a and T-Q7-b, written
for the superseded ruling A. T-DEPTH-c's shape mints at 64 levels under this unit.
F-PR-3 has no condition: the doubling shape is an accepted risk with no second limit
(§13).

---

## 4. The ambiguity backstop

### 4.1 Role

- The funnel makes a residual variable at codegen unrepresentable. Monomorphisation makes
  the template set exactly the set never used as a value.
- The ambiguity scan catches what both leave behind: a codegen-reaching value whose type
  no reachable instantiation pins.
- It produces the located user diagnostic (spec §3.11.1). It is not the mechanism that
  keeps variables out of codegen.

### 4.2 Position-complete

`find_ambiguous_top_level_form`, in
`crates/cranelisp-typecheck/src/program/finalize/ambiguity.rs`, applies its verdict at
every value position the shared child enumeration `for_each_child_expr` visits, not only
at `let` bindings. Those positions are:

- binding values and `par` bindings;
- call arguments;
- match scrutinees and arms;
- `if` branches;
- vector elements and constructor fields;
- return positions.

A partially polymorphic ADT that reaches codegen through a non-`let` position is rejected
as an unpinned `let` binding is.

### 4.3 The verdict

- The verdict is **full concreteness**: a codegen-reaching value whose resolved type is
  not `is_concrete()` is ambiguous. No representation-based exemption exists. `(Vec a)`,
  `(Fn [a] a)`, `(Option a)` and a bare variable all reject when unpinned, even when their
  machine shape is determinate.
- It is the same predicate the funnel applies and the backend's `ConcreteType` boundary
  encodes, so the two sides agree by construction.
- **Scheme-quantified variables are allowed.** A value position inside a generic
  template's own body may mention its quantified variables. They are pinned at each
  instantiation.
- **A selected call is judged like any value,** by the type recorded for it, and
  implementation methods are scanned as definitions are
  ([traits §7.0.9](traits.md#709-an-ambiguous-body-is-refused-in-every-position)). A
  return-type-polymorphic dispatch that selected nothing is also reported by the
  [return-poly dispatch signal](return-poly-dispatch-signal.md).

### 4.4 Where it fires

- It fires once, in finalization (§3.3 step 5):
  - after the overload drain, so a clause pinned by a sibling self-call is scanned with its
    settled types;
  - after `regeneralize_only_polymorphic`, so a caller left spuriously polymorphic at drain
    time is scanned as concrete;
  - before the sweep, which empties the expression-type map it reads;
  - before either monomorphisation window, so an ambiguous form is rejected before it
    seeds a demand.
- Multi-arity definitions are scanned by the same pass, per clause, with that clause's
  settled signature supplying its allowed variables (§11.3).
- A generic definition whose variables are quantified is a legitimate template, not an
  ambiguity (spec §3.11.3).

### 4.5 Diagnostic

- The raised error is `CranelispError::TypeError`, located at the offending value.
- `AmbiguousForm::message` owns the wording. It names the clause and parameter when known
  and cites §3.11. It never names the internal `__expr` binder, and it never cites
  independent clause checking as the reason (§11.1).

---

## 5. Fold accumulators and generalisation order

- **The fold canary.** A fold helper whose polymorphic accumulator is distinct from its
  element type must keep that distinction. Three things preserve it:
  - generalisation and settlement stay separate decisions (§2.1);
  - a demand is admitted only when fully concrete (§3.3);
  - recheck substitution isolation keeps an inner instance from specialising the
    enclosing template.

  Distinct full signatures of the helper are distinct instances. An identical re-reach is
  deduplicated.

### 5.1 Generalisation-ordering debt

Pass 2 checks bodies in dependency order, one binding group at a time
(`typecheck.md` [§5.4](typecheck.md#54-dependency-order-and-binding-groups-condition-54);
spec §3.5.2, condition 54). A helper is checked and generalised before its users
wherever it is written, so a user instantiates the helper's settled scheme. This is
the callee-first cure; the alternative, one writeback at finalization, would make the
whole cluster one monomorphic binding group and refuse at least four example helpers
used at two types (`07-polymorphism`'s `id` and `first-of`, `14-vecs`'
`get-or-default` and `apply2`), so the spec ruled for dependency order.

- **One writeback rule.** A scheme is written back when its binding group closes:
  at its body boundary for a group of one, after the last member for a recursive
  group. Constrained and unconstrained schemes take the same rule (T-NARROW), so a
  constrained function is not narrowed by its first concrete use in a later sibling;
  each use instantiates a fresh copy, and same-cluster demands come from each use
  site's type, as for an imported constrained scheme. A same-cluster call at a type
  with no implementation is refused at the call, by the mint
  ([typecheck §9.2.1](typecheck.md#921-declared-bounds-are-discharged-at-settlement)).
  No settlement window is added (ACT-1098 R4).
- **No re-settle.** Nothing generalises an earlier definition again before a later body:
  it would settle a family's clause while a later clause can still pin it. A scheme
  that names a withheld variable is generalised again when the drain releases it
  ([traits §7.0.7](traits.md#707-what-the-drain-discharges-and-when-it-mints)).
- **Implementations are nodes of the order.** An implementation is checked after the
  helpers its bodies use and before the bodies that name its trait's methods
  (`typecheck.md` §5.4).
- **Evidence.** The smallest helper-last program,

  ```clojure
  (defn int-use [] (g 3))
  (defn main [] (primitives/pure (if (primitives/eq-f64 (g 1.5) 1.5) 0 1)))
  (defn g [x] x)
  ```

  exits 0 in either order. Module cells: `program/body/tests.rs`
  `helper_written_after_its_users_is_generalised_before_them` and the recursive-group
  cells; the e2e cells of condition 54 are `qa`'s
  ([S127 evidence §19.23](../../tests/plan/s127-evidence-delta.md#1923-acceptance-of-1922-two-attributions-and-cells-for-three-review-findings)).

---

## 9. Residual parameters at the mint

- The collector admits a demand only after every generalised variable has a concrete
  substitution.
- The minter validates vector length, reconstructs the complete function signature and
  refuses a residual parameter type with the located ambiguity error.
- The strict concrete-body builder and lifecycle settlement keep their own boundary
  checks.
- `InstanceLink::instance_key` consumes the demand's already-concrete substitutions and
  never receives an inference variable. There is no argument-only name composer left that
  could observe one.

### 9.3 Why the refusal is at the mint

A residual parameter once reached a debug-only assertion inside the argument mangler.
Debug builds, which include the REPL, panicked, while release builds produced the
ambiguity error later. Refusing at the earliest non-concrete observation makes every build
and mode produce the same located error. A genuinely unpinned multi-signature clause
parameter is now rare, because sibling self-calls pin clause parameters (§11), and it is
reported as the ambiguity the equivalent standalone function would raise.

---

## 11. Multi-signature definitions

### 11.1 The rule

A multi-signature `defn` is inference-equivalent to its clauses written as separate,
mutually recursive top-level functions that share one dispatched name (spec §5.1.2). A
self-call from one clause to a sibling is an ordinary call. It selects the sibling by
arity, and among same-arity clauses by argument types (§7.4.4), then unifies its
arguments with that clause's parameters, pinning them. There is no independence barrier.

```lisp
(defn rp4
  ([p rot]     (let [q (rp4 p rot 0)] p))        ; infers (Fn [Int Int] Int)
  ([p rot idx] (add-i64 p (add-i64 rot idx))))   ; (Fn [Int Int Int] Int)
```

### 11.2 One inference path

- Each clause is an internal `{name}__v{i}` variant definition. Pass 1 registers its
  signature exactly as a single-signature definition does, and Pass 2 checks its body.
- A call to an overloaded base is deferred as a pending overload resolution and drained
  by `resolve_pending_overloads`.
- **That drain's unification is the back-flow.** No bespoke clause routine exists.

### 11.3 Ordering

- `resolve_multi_sig_overloads` (`crates/cranelisp-typecheck/src/program/register/multi_sig.rs`)
  registers the base's dispatch table and the clause entries before the drain.
  Selection tolerates variable parameters, so a call selects the right clause before
  its types are concrete.
- The ambiguity scan runs after the drain, over multi-arity definitions exactly as over
  single ones (§4.4).
- `finalize_multi_sig_variant_types` promotes each back-flow-pinned clause from its
  `$Var` template to a concrete entry (Phase A), and refreshes persisted return types
  (Phase B).
- The concrete key, the `OverloadVariant` fields, the re-annotation name map and every
  self-call dispatch derive from **one** `mangle_sig` over the finalised clause parameter
  types (Principle 7). No concrete `$Var` entry survives.

### 11.3.1 Two drain passes

Each round of the drain (§3.3 step 3) runs both passes over the calls that still
wait.

- Pass 1 resolves **self-calls**, calls to the base from inside one of its own clause
  bodies. They **unify**, which is monomorphic recursion within the letrec group.
  Instantiating them freshly would discard the pin.
- Pass 2 resolves **external calls**. A call selecting a concrete clause unifies and
  dispatches to it. A call selecting a template clause monomorphises at that call's
  arguments, so two external uses at different types never conflict.
- **Why the tag.** The same surface call must unify in one position and instantiate in the
  other, and argument concreteness cannot tell them apart. So each pending entry carries
  an `is_self_call` tag.
- **The tag's limits:**
  - it is textual: the active recursion name equals the base or starts with
    `{base}__v`, so a user definition literally named `f__v1` would misclassify;
  - the overload gate that queues the entry has the lexical-shadow guard of §11.8.7.

### 11.3.2 Self-call dispatch is derived after the drain

- A self-call's dispatch target must not be recorded mid-drain. In a chain of two or more
  delegating clauses, a callee clause may still be a `$Var` template when its caller's
  self-call drains. Phase A then removes that template, and the recorded dispatch
  dangles.
- **Design.** Pass 1 unifies and records **no** dispatch. It defers the site
  (`deferred_self_call_dispatch`). `finalize_multi_sig_variant_types` then records each
  deferred dispatch from the same `mangle_sig` that produced the concrete entry.
- Six carriers must agree, and do by construction:
  - the concrete entry key;
  - the base's `OverloadVariant`;
  - `resolved_overloads`;
  - the re-annotation name map;
  - the self-call's `resolved_calls` entry;
  - its dispatch-target carrier.
- **Considered: re-pointing the carriers Phase A misses.** Rejected: a provisional record
  repaired later leaks through any carrier the repair forgets (Principles 22 and 26).
  Deferral makes the name a pure function of settled state.
- External calls drain in pass 2 over settled types and need no deferral.

### 11.3.3 Definition-site overlap on written signatures

Required by spec §5.1.2 (user ruling M1, 2026-07-18): two same-arity clauses
whose *written* parameter signatures can unify are a dispatch ambiguity,
reported at the definition and naming both clauses, even if inference would
later settle them disjoint. `(defn t ([x] x) ([:Int y] y) ([a b] (t "s")))` is
refused, and annotating `([:String x] x)` is the remedy. Call-site ambiguity
remains as the backstop.

**The judgment runs at registration.** `check_form_register_multi_sig`
registers every clause's signature in Pass 1 (`register_defn_signature`), each
in its own written-variable scope, before any body is checked. A clause's
written signature is that registration's parameter tuple: an annotated type as
resolved, a fresh variable for an unannotated parameter, a fresh constrained
variable for a bound one. Once all clauses are registered, and before the
family's overload entry is recorded,
`program/register.rs::refuse_written_overlap` judges each pair of same-arity
clauses on those tuples. The substitution is never read, so no inferred type
can reach the judgment.

**Why not after inference.** A judgment on settled types accepts
`(defn t ([x] (primitives/add-i64 x 1)) ([:primitives/String y] y))`, because
the body settles `x` at `Int`, and refuses `([x] (primitives/str-len x))` beside
`[:primitives/String y]` under a type nobody wrote (defect O1,
[S130 evidence delta §3.18](../../tests/plan/s130-evidence-delta.md#318-clause-overlap-is-judged-after-inference-not-on-the-written-signatures)).

**One comparison.** The pair is judged by the comparison that overlap at
registration uses ([typecheck §5.3](typecheck.md#53-overlap-at-registration-row-ov-1)):
both tuples' variables renamed apart into the scratch range, then the whole
tuples unified on a scratch substitution through the one unifier, with no
rigid variables, no bound discharged and no side effect. Whole-tuple
unification keeps co-reference within a clause and the occurs check, which a
pairwise per-parameter test loses. Bounds are disregarded, as at registration,
so `([:Num x] x) ([:Num y] y)` and a bounded clause beside a concrete one
overlap. `overlap.rs::parameter_tuples_unify` is the comparison over
parameter tuples, and clause selection uses it too (§11.4; Principle 07).

**One refusal, the later clause located.** An overlapping pair is a located
refusal at the later clause's span that names the family, the arity and both
clauses by position. It renders no type, settled or written. There is no
separate duplicate-signature refusal: equal written signatures unify. The
`user/` sample in `user/errors/trait-impl-diagnostics.md` (`amb`) prints this
wording.

**No post-inference check backs it up.** Inferred parameter types are
instances of the written ones, so clauses whose written signatures do not unify
cannot settle to unifying types. `resolve_variant_types` only resolves each
clause's settled types. §11.5's selector argument ("a collision implies their
signatures unify") holds for the same reason.

**Grade.** *No inferred type reaches the overlap judgment:* **structural**, by
position, since the judgment runs in Pass 1 and reads no substitution.
*Every same-arity pair whose written signatures unify is refused:*
**measured** by `program/register/multi_sig/tests.rs`
(`same_arity_clauses_whose_written_signatures_unify_are_refused`,
`clauses_whose_written_signatures_do_not_unify_are_admitted`,
`the_overlap_refusal_precedes_every_body`) and by `qa`'s cell O1
(`tests/spec_05_definitions.rs::clause_overlap_is_judged_on_written_signatures_neg`).

A generic clause beside a disjoint concrete clause of one arity is admitted,
and its calls are selected by the same whole-tuple comparison (§11.4).

### 11.3.4 Recursion inside a monomorphised clause

- While a template clause is rechecked at a concrete instantiation,
  `CheckState.mono_recheck_self` (`MonoRecursionContext`) carries the instance's
  recursion context. The context is saved and restored around nested rechecks.
- **Same-instantiation self-call.** A self-call at the same instantiation resolves inline
  to the instance. The callee node is retyped to the instance's concrete signature, which
  is exact at a monomorphic-recursion site and scoped to the recheck.
- **Sibling self-call,** at another arity or another instantiation. It defers normally,
  and the recheck's scoped drain resolves it against the settled overload set
  (§11.8.3), whether or not its arguments are already concrete
  ([traits §7.0.7](traits.md#707-what-the-drain-discharges-and-when-it-mints)).

### 11.4 Constrained and polymorphic clauses

- A clause whose scheme keeps variables or constraints is its own one-variant template
  under its normalised `$Var` selector, and the base's `OverloadVariant` names that
  selector.
- It is reached through the drain, not through the single-signature collectors, which
  keep excluding multi-signature definitions because `Defn::body()` asserts a single
  variant.
- In drain pass 2, an external call that selects a template clause is monomorphised at the
  call's concrete arguments, and the resolution records the instance. The mint runs
  when the drain has closed, and decides nothing for the cluster
  ([traits §7.0.7](traits.md#707-what-the-drain-discharges-and-when-it-mints)).
- The entry's own lifecycle state decides template versus concrete, so `OverloadVariant`
  carries no extra field.
- **A generic clause beside a concrete clause of the same arity.** The overlap
  rule (§11.3.3) refuses the pair only when their written signatures unify, so
  `[:a x]` beside `[:Int x]` is refused, but
  `(defn p ([:a x :a y] 1) ([:primitives/Int x :primitives/String y] 2))` is
  admitted: no tuple fits both. Such a family dispatches statically, like any
  other; nothing chooses at run time.
  - *Selection* is by the comparison §11.3.3 uses, applied to the call:
    each clause's parameter tuple, with its variables renamed apart from the
    call's, is unified as a whole with the call's argument tuple on a scratch
    substitution. A clause matches when that succeeds, and exactly one must
    match. `select_unique_overload_variant` is the one selection predicate,
    read by the drain.
    Whole-tuple unification keeps `a`'s co-reference, so `(p 1 "s")` matches
    only the concrete clause; a pairwise test would match both.
  - *The instance.* A call that selects the concrete clause dispatches to its
    concrete entry. A call that selects the generic clause is monomorphised at
    the call's arguments in drain pass 2 (above), keyed by the authored family
    and the settled signature (§3.5): `(p 1 2)` and `(p "s" "t")` mint two
    instances of clause 1, and `(p 1 "s")` reaches clause 2.
  - *The call is typed by the selected clause first.* When the drain selects a
    generic clause for an external call, it instantiates that clause's scheme
    fresh and unifies the instance with the call: each parameter with its
    argument and the return type with the call's result variable. Only then
    does it derive the demand. The fresh instance keeps the clause's own
    parameters unpinned, so a second call at other types does not conflict
    (`program/register/multi_sig.rs`, `resolve_one_overload_call`). Without the
    unification the call's result would stay a free variable:
    with `pick2`, whose clauses both return `(fn [y] y)`,
    `(defn r2 [] (pick2 1))` would publish `∀t. (Fn [] t)`, and
    `(defn z3 [] (primitives/str-len ((pick2 1) 5)))` would be accepted. A demand still not concrete after the
    unification mints nothing: the caller is a template, or a
    later use grounds it.

    Rows, in `program/register/multi_sig/tests.rs`, through `check_forms`:
    - `r2` publishes `∀y. (Fn [] (Fn [y] y))`, and with `(defn z1 [] ((r2) 5))`
      and `(defn z2 [] ((r2) true))` both accepted in the same cluster
      (inference §3's copy row);
    - `z3` is refused with a type mismatch located at `(pick2 1)`; its control
      `(defn z4 [] (primitives/add-i64 ((pick2 1) 5) 1))` is accepted;
    - O2's three calls mint and dispatch as above.

    Detection proof: with the instantiation and unification removed, `r2`
    publishes `∀t. (Fn [] t)` and `z3` is accepted.
  - *Undecided arguments.* When the call's arguments still hold variables
    that more than one clause can take, as in `(defn q [u v] (p u v))`, the
    call is the call-site ambiguity of §11.3.3's backstop, as for any family
    called with undecided arguments. A partially decided call, `(p 1 v)`, is
    ambiguous for the same reason.
  - *Bounds are disregarded by selection*, as by the overlap rule. The
    selected clause's bounds are verified at the mint, so a call never falls
    through to another clause because a bound fails.
  - *A single clause of its arity* is selected the same way. A call that breaks
    its co-reference is a no-match, and the arity-only fallback reports the
    mismatch.

  **Evidence.** `crates/cranelisp-typecheck/src/program/support/tests.rs::selection_unifies_the_whole_parameter_tuple`
  for the predicate; `program/register/multi_sig/tests.rs` for the drain's
  typing of the call; and `qa`'s cell O2
  (`tests/spec_05_definitions.rs::clause_with_a_repeated_variable_is_disjoint_from_a_mixed_concrete_clause`):
  `(p 1 "s")` = 2, `(p 1 2)` = 1 and `(p "s" "t")` = 1, with two instances of
  the generic clause. The control `[:a x :b y]` beside the same concrete clause
  stays refused at the definition.

### 11.5 Determinism of overload selectors

- `OverloadVariant.mangled_name` is persisted, so a template clause's selector must be
  session-independent. `mangle_type` spells every variable as the constant `Var`.
- Two admitted same-arity clauses cannot collide, because a collision implies their
  signatures unify (§11.3.3).
- An inference-only constructor-head spelling never reaches a finalised selector.
- A selector is private. Once a concrete call selects a template, the instance key comes
  from the authored family and complete settled signature (§3.5). Concrete arguments are
  never appended to the selector to form a second executable identity.

### 11.8 The settled-overload harvest

#### 11.8.3 Harvest from settled state

- A poly hop inside a concrete multi-signature clause body is minted by window 1, the
  multi-signature family (§3.3). The clause is settled concrete by then, and its minted
  dispatches reach the publication rebuild.
- Overload dispatch inside a monomorphised body is settled by **one scoped invocation of
  the real drain**. `recheck_body_for_mono` takes the outer pending list, checks the
  body, drains just the body's own deferrals, then restores the outer list.
- The scoped drain gives the full concrete/template split and return-variable
  unification by construction.
- **Considered: a bespoke inner dispatch scan.** Rejected: it partially re-implemented
  the drain, wrote template selectors into frozen views and orphaned pending entries.
- The scoped drain also resolves cross-arity sibling self-calls (§11.3.4).

#### 11.8.7 Lexical shadows at the call head

- A `let`, `fn` or parameter binding lexically shadows a same-named top-level definition
  (spec §4.6). This is distinct from the definition-over-import conflict of spec §8.6.4:
  the boundary is binder kind, not name collision.
- **The overload gate** enters overload dispatch only when the name is not locally bound
  or is the genuine recursion self-reference (`CheckState::is_recursion_self_ref`).
- **The self-recursion writer** inside an instance reads the frame-guarded verdict
  materialised as a carrier. A self-application whose callee span has no global `var_refs`
  carrier is a shadow, and gets no dispatch. It then compiles as the local call it is.
  Re-evaluating the frame guard there would be unsound, because the frames are gone when
  the writer runs.

#### 11.8.8 The name is a trigger; the carrier is the identity

- Every name-scanning mono collector treats the callee name only as a candidate.
  Identity is the per-span resolution carrier.
- One reader of the callee span's `var_refs` verdict decides: it proceeds only for a
  `VarRef::Global` and returns that identity
  (`program/support.rs::callee_identity`; §3.1). The top-level collectors read the state's `var_refs`, and the recheck
  consumers read the recheck's harvested `var_refs`.
- A callee with no carrier resolved to a local, and dispatching it by name would
  wrong-value the shadow (Principle 24).

#### 11.8.9 Imported multi-signature bases

- A base imported from another module is invisible to the local overload tables.
  `maybe_rehydrate_imported_overload_base` chain-follows the callee at the application
  seam. When the name ends at another module's overloaded entry, it mirrors the entry
  into the local tables and records the base's home in `CheckState.overload_homes`.
- The one drain keys the dispatch by the bare base name through `mangle_sig`, then
  overrides the dispatch target's module with the recorded home.
- **Residual, tripwired rather than redesigned.** The qualified face re-derives the bare
  base name by splitting the reference. That is sound while stored entries are uniformly
  bare-mangled. Retire it by carrying the storage base name on the rehydrated overload
  record.

#### 11.8.10 Settlement windows

- The harvest runs at exactly the two windows of §3.3, both after overload settlement and
  in family order, multi-signature then single-signature.
- The idempotence obligations are the ones §3.3 lists:
  - reuse of the slot on re-installation;
  - a per-invocation `seen` set;
  - a substitution read only after it has settled;
  - pending-list isolation in rechecks.
- Adding a window is governed by §3.3's standing rule.

#### 11.8.11 Consumption through a wrapper

- A multi-signature return consumed inside a single-signature wrapper, and reaching a
  separately monomorphised consumer through the wrapper's parameter, must re-mint against
  the settled element type. The window-2 single-signature harvest runs after settlement,
  so the wrapper's inner demand derives from settled state.
- The drain also retypes a dispatched callee node to the **selected** clause's concrete
  signature. Otherwise the node would keep the base's pre-dispatch instantiation and ship
  a residual variable into the strict view.
- **Acceptance bar.** The multi-signature program and its two-function twin both compile
  and agree (`tests/mc_x4_consume_at_distance_0719.rs`), per the spec §5.1.2
  equivalence.

---

## 12. Evidence

- **Funnel boundary.** `adt::tests::polymorphic_constructors_are_slotless_templates`, and
  the lifecycle's own settlement cells.
- **Collectors, demands, windows and multi-signature cells.** The test files under
  `crates/cranelisp-typecheck/src/program/mono_collect/`, including the batch, carrier
  and multi-signature topic files, and
  `crates/cranelisp-typecheck/src/program/register/multi_sig/tests.rs`.
- **Cross-module scoping.**
  `program::mono_collect::tests::cross_module_imported_constrained_fn_monomorphises_in_defining_scope`.
- **Replay.** `crates/cranelisp-typecheck/src/form/tests.rs` (§3.8).
- **Successor discovery inside an instance and the in-progress chain.** §3.10.5.
- **Solution tier.** `tests/multi_arity_clause_param_51_2.rs` (back-flow, recursive
  polymorphic clauses against their standalone twins), `tests/multi_sig_base_mono_carrier_loss.rs`,
  `tests/multi_sig_poly_callee_cross_arity_mono.rs`, `tests/shadowing_scope_lookup.rs`,
  `tests/mc_x4_consume_at_distance_0719.rs`, and the fold canary
  `mono_tier2_fold_accumulator_not_over_monomorphised` in `tests/regression.rs`.
- **Inversion fences** that must keep rejecting:
  - same-arity written-signature overlap (§11.3.3);
  - a bare unresolved return-type dispatch (§4.3);
  - a duplicate method import (spec §8.6.4).

## 13. Residuals and triggered extensions

| Item | Status and trigger |
|---|---|
| Generalisation-order debt (§5.1) | Compensated. A test pinning a reverse-order under-tie as a known boundary is `qa`'s to allocate. Trigger for the linear cure: the next change opening the generalisation seam |
| Textual self-call tag (§11.3.1) | Documented limitation. Trigger: a real definition named `{base}__v{n}` |
| Qualified imported-base re-derivation (§11.8.9) | Tripwired. Trigger: a storage entry that is not bare-mangled |
| The depth limit's refusals of terminating programs (§3.10.3) | Admitted by spec §3.10 (ruled 2026-11-17). Trigger: a real program refused at 64, which raises the constant rather than adding a measure |
| Time to refusal for a re-entry whose type grows exponentially (§3.10.3) | **Accepted named risk** (user decision, 2026-11-17): no second limit is added. The depth limit is reached only after types of about 2^64 nodes, so the compiler exhausts memory or time instead of reporting a located type error; it never accepts or miscompiles the program. The extension, if ever wanted, is a limit on the constructor-node count of a demand's concrete type arguments, checked before the key is derived and refused by the same diagnostic constructor; it needs a spec obligation first. Trigger: a real program, not a constructed one, observed to hang or exhaust memory on this shape |
| Method-level re-entry and the depth unit (§3.10.3) | Open question for `spec`, through `sprint`. When a member dispatches to itself at its own implementation instantiation but at a different instantiation of its method-level type variables, is that another implementation instantiation for spec §3.10's depth? The design counts it, which keeps such a chain finite. If spec says it is not counted and not otherwise refused, a growing chain of that shape exceeds no limit and §3.10's finiteness cannot hold. If spec makes it polymorphic recursion, refused at template check, the design's second depth clause becomes unreachable. No solution cell has this shape; the module row `method_level_reentry_at_one_instantiation_is_refused` pins the design's count. Trigger: the ruling |
| Worker stack at the depth limit (§3.10.3) | Measured: 6.4 KB per chain level in the debug build; the boundary rows pass on a 2 MiB thread and failed there before the frame cut. Trigger: a boundary row overflowing, or `int` running the worker on a smaller stack |
| A new settlement window (§3.3) | Not to be added. Trigger: any need for one, which files to `arch` |
| Stale concurrency note | `crates/cranelisp-typecheck/src/checker.rs`'s `new_with_staging` rustdoc says the environment is not `Sync`, but the type keeps `Send + Sync` through its unsafe implementation, with single-cluster non-sharing as the precondition. A `dev` documentation repair |

---

## Former section numbers

- §0, §1 (incl. the S119 and S121 amendments) → §1
- §2.1–§2.4 → §1, §2.1
- §3.1, §3.3, §3.4 → §3.1, §3.3, §3.2
- §3.2 (the `(Box a)`-through-HOF gap) → §3.3 (admission by complete substitution)
- §3.5, §3.6, §3.7 → unchanged
- §3.8.1–§3.8.6 → unchanged; §3.8.5 now lists the replay falsifiers
- §4.1–§4.6 → §4.1–§4.5; the verdict is full concreteness (§4.3)
- §5, §5.1 → unchanged
- §6, §6.1 (the `Polymorphic` variant) → §1 (`Life::Template`)
- §7, §8 → §12, §3.4
- §9, §9.1–§9.7 → §9, §9.3
- §10, §11.7 → the header
- §11.1–§11.5 → unchanged
- §11.6 (return-type dispatch framing) → [return-poly dispatch signal](return-poly-dispatch-signal.md)
- §11.8.1, §11.8.2 → §11.8.3
- §11.8.4, §11.8.5, §11.8.6 → §12 (inversion fences); no carrier shape changed
- §11.8.7–§11.8.11 → unchanged; §11.8.10 now records two windows

Change history, the superseded pre-drain harvest window and the per-sprint evidence are in
Git history.
