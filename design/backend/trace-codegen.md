# Trace codegen

**Owner:** `design`, narrow-deployed to `cranelisp-backend`. **Subordinate to:**
[backend.md](backend.md).

**Status:** the backend's interior decisions for `(trace …)` that the
architecture leaves to it. The emitted sequence, the descriptor blob, the GOT
swap and the nested trace are
[tracing](../arch/tracing.md) §3–§6 and are not restated here.

Verified against `compiler/trace_codegen.rs`, `lib.rs` and `schema.rs` at
`39db1bb1` (2026-11-20).

- §1.1–§1.3, the traced set, are built: selection by claim and the covered
  set (row B10, `69cd9c18` and `f8c55626`), the within-module order
  (`e8a9cac5`), and the set travelling with each target (row B10-C2,
  `94749709`).
- §1.4, an instance frame's name, is built: row B16's projection in types
  (`c9f573e0`), then discovery (`2ffc84d3`) (ACT-1091).
- §2 is built: `3cdca9dc` (packet row D8) and its module row M-1038 at
  `997c6c2d`.
- §3, the substitution correction (ACT-1062's backend reader), is built
  (row B14, `4d2bd8a4`).
- §4, the root's result (row B17, ACT-1094), is built at `3c5e41ca`.
- §5, the S126 sequence (rows B18, TR-2, TR-1 and TR-3, with §5.1.1's
  cache-hit loader change), is in the uncommitted S126 Phase 5 working tree
  (read 2026-12-02). §5 supersedes §2's rule-2 mechanism and §4.1's collect
  call.

**Authority:** spec §4.12.2, §4.12.3, §4.12.4 and §4.12.9; [tracing §3.3](../arch/tracing.md#33-backend-codegen) and [§3.6](../arch/tracing.md#36-the-roots-result) for the form's emitted sequence and the root's result;
[tracing §5](../arch/tracing.md#5-discovery-swap-every-symbol-table) for the
traced set and [§5.1](../arch/tracing.md#51-which-modules-a-form-covers) for
the covered modules;
[tracing §7](../arch/tracing.md#7-strict-evaluation-within-the-trace-extent)
for the strictness and allocation rules.

---

## 1. The traced set is fixed by slot claims, not by slot contents

**The fault it corrected (ACT-1039, closed in S124).** Under `--run` a trace
recorded no call to a function in its own module, and in every mode it
recorded no call to a function restored from the cache. Discovery skipped
every entry whose GOT slot read zero **at trace codegen**. A batch
compiles a module's functions before it publishes any of them, and a cache
restore can write an import's slots after the entry's codegen, so the set was a
function of compilation and load order
([Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md)).

### 1.1 Decision

- **Selection reads claims.** An entry of a covered module (§1.3) is traced
  when it has a callable GOT slot (`callable_got_slot()`) and a
  function-typed scheme. The slot's
  contents are not read at codegen. Slot layout is pinned before codegen
  ([backend.md](backend.md) §4), so the set does not depend on compilation or
  load order.
- **The live check is made at run time, by the swap.** A recording form's
  swap reads each selected slot from the table it saves, writes that entry to
  `originals[i]`, and installs `wrappers[i]` only where the entry is not
  empty (row TR-3, §5.1). A slot that is still empty at swap time stays
  empty, so no wrapper calls through a null original. Under row TR-3 the
  emitted code reads no slot.
- **No publication window of the backend's own.** The whole-table copy-swap
  presumes that no other thread publishes into a swapped GOT during the trace
  extent: the restore copies the saved table back and would revert such a
  publication
  ([tracing §3.5](../arch/tracing.md#35-got-copy-swap-and-completeness-by-construction)).
  That precondition is the copy-swap contract's; the emitted sequence adds
  no load before the swap that would widen it.
- **Evidence.** `trace_records_user_function_calls_in_every_mode` and the
  T-1039-w cells are the end-to-end guards. Module rows in
  `compiler/trace_codegen/tests.rs` cover the selection:
  `discovery_selects_claimed_slots_whatever_they_hold` (a claimed but empty
  slot is selected; a slotless entry and a non-function scheme are not) and
  `discovery_skips_constrained_poly_base_and_overloaded`.

### 1.2 What the built selection showed

The evidence behind §1.3: selection by claim cannot land alone. Read against
a reverted patch and probed with the built binary at `1e4b0ce4`. Each probe
used a fresh directory. It stays because a later change to selection or to
the covered set would meet the same constraints.

- **The trace's object may reference only a GOT that every image holding it
  defines.** For each module it swaps, the trace form imports
  `__cranelisp_got_{M}`. The JIT binds that symbol for every loaded symbol
  table (`Jit::new`). A linked executable defines it only for modules that have
  an object, plus the primitives slab and the platform GOTs.
- **`macros` claims slots that no image fills.** Its synthetic constructors
  carry callable slots, but construction and constructor values are emitted at
  the use site, so no probe wrote to `macros`' GOT in any mode. A `--link`
  image defines no `__cranelisp_got_macros`. The content gate skipped these
  slots because they always read zero, so it hid the gap. Selection by claim
  swaps `macros`, and `--link` fails to link: eight previously green cells,
  for example `link_traced_extern_primitives_appear_as_children_exit_42` and
  the `trace_linked_*` cells.
- **A trace's object referenced modules outside its own dependencies**
  (ACT-1078, closed by §1.3), independent of the selection rule. Discovery
  read every loaded table, so a cached object recorded the GOTs of whatever
  modules were loaded when it compiled, which its cache key does not cover.
  - *Reproduction.* `u` holds a trace form. Entry `e1` imports `u` and `x`;
    entry `e2` imports `u` only.
  - After `--run e1.cl`, both `--run e2.cl` and `--link e2.cl` fail with
    `unresolved symbol: __cranelisp_got_x`.
  - Under the content gate the reference depends on whether `x` was published
    before `u` compiled. Under selection by claim it is always made.

### 1.3 Which modules a form covers

Spec §4.12.3 states the rule and
[tracing §5.1](../arch/tracing.md#51-which-modules-a-form-covers) states it
architecturally. Int computes the set; the backend reads it and composes no
copy of the enumeration
([Principle 7](../arch/principles/07-single-source-of-truth.md)). The set is a
function of the form's module's validity record, so it is the same cold, warm
and in every mode, and an object references only GOTs that every image holding
it defines (§1.2).

**The form's module is the module whose source holds the form**, which for a
monomorphised instance is its template's module, not the module whose batch
compiles it (tracing §5.1, *The form's module*; ACT-1086). One set per
`compile_to_module` call cannot state a batch whose targets were written in
different modules, so the set travels with each target (row B10-C2, decided by
`arch` 2026-11-20; built at `94749709`).

- **Input.** `compile_to_module` takes
  `targets: &[CodegenTarget<'_>]`; each `CodegenTarget` pairs a
  `&CallableTarget` with the `&BTreeSet<ModuleFullPath>` a trace form in that
  target's body covers. The call-wide `trace_modules` parameter is removed
  ([tracing §5.1.1](../arch/tracing.md#511-how-the-set-reaches-the-backend)).
  Every target carries a set, whether or not its body holds a form. The
  rustdoc on `CodegenTarget` owns the exact shape.
- **The set is the whole covered set.** It lists the module that holds the
  body, the closure of that module's finished reference edges, and
  `primitives`. The backend adds no module, `module_path` included, and
  privileges none by name
  ([Principle 19](../arch/principles/19-no-module-privileged-by-name.md)).
  That the set lists the body's own module is the producer's obligation; the
  backend does not ask which module holds a body.
- **Where the set lives in the backend.** The body loop already builds one
  `CompileContext` per target; its covered set is that target's. Inner
  compilers (lambdas, wrappers) inherit the context, so a form in a lambda
  inside the body reads the same set. No other reader takes it.
- **Discovery, for a form in a target's body.** Groups are the modules of
  the set together with `module_path`, visited in `BTreeSet` order.
  - A listed module's table is read whole, under §1.1's selection.
  - When `module_path` is not listed, its group holds only the entries whose
    callable arm's `CallableArm::template_module()` is listed: the instances
    of a covered module's templates that this batch's module demanded
    (tracing §5.1). Every other entry of `module_path` is skipped.
  - A listed module with no table in `symbol_tables` is a located codegen
    error at the form, not a skip
    ([backend.md](backend.md#2-the-reading-discipline--a-pure-keyed-consumer)
    §2).
- **Within a group, entries are ordered by name** (built, `e8a9cac5`, row
  `discovery_orders_each_group_by_name`). Hash-map iteration would otherwise
  fix the wrapper, descriptor and swapped-slot order, and two compilations of
  one module could emit different CLIF ([backend](backend.md) §6;
  [JIT/object convergence](jit-object-convergence.md) §1.3).
- **`macros`.** The enumerator never lists it, so its claims are never read.
- **A frame's name** is §1.4's.

#### What the set must contain

The backend does not check the set's contents; a wrong set is a wrong trace,
or an unresolved GOT symbol at load. Spec text decides each case below. Int
owns the composition.

- **Platform modules: decided by existing spec text.** A platform module is
  the synthetic module `platform.<name>` (spec §8.9.3). A non-entry module
  reaches it by import (§10.9.1); the entry reaches it by its `platform`
  declaration, which is a dependency edge (§8.10.1). §4.12.3's "every module
  it imports, directly or indirectly" therefore covers a platform module
  exactly when the form's module reaches it through those edges, and no
  other. An image holding the form's object has that platform declared
  (§10.9.1), so the platform's GOT is defined. Platform functions hold
  callable slots, so §1.1 selects them as it selects any other entry. Int's
  load edges exclude platform modules
  ([int §7.6](../int/int.md#76-dependency-record-and-validity)). The
  enumerator therefore adds the platform modules reached from the covered
  modules, which is how this design reads tracing §5.1's "the platform
  modules those modules declare". `link_traced_extern_primitives_appear_as_children_exit_42`
  expects `primitives` externs (`str-concat`, `str-len`), which §4.12.3's
  "plus the built-in primitives" covers. It expects no platform call.
- **The prelude: decided by existing spec text, and not in arch's
  wording.** Spec §8.8.1 makes the implicit prelude import a dependency
  "like the written import it stands for", so §4.12.3 covers the prelude,
  and every module it reaches, for a module whose fallback is on. Int's load
  edges exclude the prelude, which its injection loads rather than the walk
  ([int §7.6](../int/int.md#76-dependency-record-and-validity)). The
  transitive closure of the load edges alone would stop an entry form
  recording the standard-library frames that §4.12.3 and
  [tracing §3.5](../arch/tracing.md#35-got-copy-swap-and-completeness-by-construction)
  require. Int's enumerator adds the prelude when the fallback is on
  ([int §7.6.4](../int/int.md#764-reference-edges-and-the-covered-trace-set-row-b10));
  tracing §5.1 admits the prelude read as it stands.
- **`macros`: consistent with §4.12.3.** §4.12.3 instruments a synthetic
  module's function only through a slot that holds a real code pointer, and
  no mode writes `macros`' GOT (§1.2). Excluding it therefore drops no
  frame. *Asserted; falsifier:* a write to `macros`' GOT in any mode.

#### Evidence

Module rows in `compiler/trace_codegen/tests.rs`, each stated RED against the
one-set rule before `94749709`:

- `discovery_reads_module_path_whole_only_when_listed`: with `module_path`
  absent from the set, an ordinary claim in its table is not selected;
- `discovery_selects_instances_of_covered_templates_from_module_path`: of two
  instances in an unlisted `module_path`, only the one whose
  `template_module()` is listed is selected;
- `two_targets_with_two_sets_in_one_batch_swap_different_modules`: two
  targets in one batch whose bodies each hold a form select different groups;
- carried: `discovery_covers_the_listed_modules_only`,
  `discovery_selects_claimed_slots_whatever_they_hold`,
  `discovery_refuses_a_covered_module_with_no_table` and
  `discovery_orders_each_group_by_name`.

End to end, the ACT-1086 cells are `qa`'s; spec §4.12.3's generic library
row names them.

**Cache.** No persisted shape changed and no `CACHE_SCHEMA_VERSION` bump was
owed. An object built under the old rule differs only in its own trace form's
emission: which GOTs it imports and which slots it swaps. It shares no
convention with code it was not compiled with, because the swap intrinsics,
descriptors and wrapper body are unchanged. So
[module caching](module-caching.md) §14.2's bump rule does not fire.

- The build identity separates the two. B10 is a commit, so `BUILD_ID`
  changed, and the manifest's compiler fingerprint catches an uncommitted
  rebuild.
- The remaining gap is module caching §12's existing empty-fingerprint
  residual. Its face here is a stale trace form, which fails as today, with
  an unresolved GOT symbol at load or a missing frame. *Asserted; falsifier:*
  that residual's own experiment, run on a module holding a trace form.
- B8's bump, 34 to 35, is for B8's own persisted shape. It landed before
  B10, so it does not separate B10's objects, and nothing needs it to.
- B10-C2 is the same case. An object whose trace form sits in an instance
  changes content, and the build identity separates it; no bump is owed.

**End-to-end cells:** `trace::trace_records_user_function_calls_in_every_mode`,
`trace::s124_1039_w_subject_run`, `_link` and `_repl`, and
`trace::s124_1078_subject_run` and `_link`. A library form follows the same
coverage rule, and a call reached through a caller-passed function is recorded
when its slot is in a covered table (spec §4.12.3; library ruling of
2026-11-30). The backend has no rule for caller-passed functions: discovery
reads the covered set and nothing else. T-1039-lib's former expectation of no
caller frames is retired with the rule; its successor is `qa`'s.

### 1.4 A frame's name

**Requirement.** Spec §4.12.4, the `name` row (user ruling, 2026-11-20):
a frame for an instance of a generic function is named by the template's
fully qualified name alone, for example `m/helper`.

**Owning surface: the backend.** Discovery spells every frame's name and
bakes it into the wrapper's read-only data; `cranelisp_trace_enter` records
the bytes it is passed. No other surface composes or rewrites the name
([tracing §5](../arch/tracing.md#5-discovery-swap-every-symbol-table) step 3
makes `TracedFnInfo` backend-internal). Before `2ffc84d3` the name was
`{covered_module}/{table key}`, so an instance held in `user`'s table read
`user/(m/helper [primitives/Int] primitives/Int)`, the spelling ACT-1091
observed.

**Decision (built at `2ffc84d3`).**

- **The frame names the arm's source definition.** An authored entry keeps
  `{covered_module}/{table key}`, which is its own qualified name. An
  instance takes its template's qualified name, read from the instance link
  that typecheck recorded when it minted the instance, as
  `CallableArm::template_owner()` returns it (row B16), rendered by the
  `FQSymbol`'s `Display`. For an arm or clause of an overloaded or macro
  declaration that is the owning declaration. The backend parses no key and
  strips no type arguments
  ([Principle 24](../arch/principles/24-resolve-once.md)).
- **A name is not an identity.** Two instances of one template share a frame
  name. Discovery keeps each entry's table key as its sort key within a
  group and in its codegen diagnostics (`TracedFnInfo` holds both, as `key`
  and `frame_name`), so the wrapper, descriptor and
  swapped-slot order stay as built (§1.3) and the change moves only the name
  bytes.
- **No runtime, ABI or cache change.** `cranelisp_trace_enter`'s signature
  and the descriptors are unchanged. An object holding a trace form differs
  only in its baked name bytes, so §1.3's *Cache* argument holds: the build
  identity separates it and no `CACHE_SCHEMA_VERSION` bump is owed.

**Public projection: row B16, `arch`'s** (approved at `eb1aa36f`, built at
`c9f573e0`). `CallableArm::template_owner()` in `cranelisp-types`, from which
`template_module()` derives
([interfaces](../arch/interfaces.md#an-instances-template-owner-row-b16) owns
the contract). Backend `public-api.txt` moved +0. The backend reads no
`InstanceLink` or `CallableTarget` itself.

**Evidence.**

- *Module row:* `discovery_names_an_instance_frame_by_its_template`
  (`compiler/trace_codegen/tests.rs`, `2ffc84d3`, stated RED first). An
  instance in a covered table is named by its template; an authored entry in
  the same group keeps its qualified name (control); instances keep their
  table-key order.
- *End to end:* T-FRAME-NAME (`qa`'s allocation,
  [evidence delta](../../tests/plan/s124-evidence-delta.md) §14.3),
  `trace::s124_template_frame_name_{run,link,repl}` (`76165d36`). Its
  acceptance is `qa`'s.

## 2. The trace extent and the wrapper's allocation

Built at `3cdca9dc`. The two rules of tracing §7 are intrinsics'. The backend's
half was a deletion and an unchanged call sequence.

- **Rule 1, no spark in the extent.** Every lenient spark is admitted only
  through the create-gate's `cranelisp_spark_budget_try_reserve`, which
  declines while the calling thread holds the trace role. The lexical
  `in_trace_body` flag is deleted
  ([lenient evaluation](lenient-eval.md) §2.3), so a trace form's own spark
  sites take the ordinary gate. A decline is counted in intrinsics' own
  `trace_declines` statistic ([trace runtime](../intrinsics/trace-runtime.md)
  §2); the backend emits nothing for it. Module row M-1038
  (`compiler/trace_codegen/tests.rs`) shows a trace form's spark site calling
  the gate. Its detection was observed: restoring a lexical suppression fails
  the row.
- **Rule 2, no wrapper allocates before it has a consumer.** *In source*:
  the wrapper formats its arguments before it calls `cranelisp_trace_enter`,
  so the decision is made inside the formatting call. Under row B18 (§5.3)
  the wrapper holds no String and the rule holds by construction. `cranelisp_trace_format`
  returns no string (`0`) on a thread that does not record, by the predicate
  `cranelisp_trace_enter` and `cranelisp_trace_exit` use to return early. The
  predicate and its single source are intrinsics'
  ([trace runtime](../intrinsics/trace-runtime.md) §3).
- **The emitted wrapper does not branch on recording state.** A backend-side
  branch would need a new query export and would be a second reading of a
  fact intrinsics owns.
- **Public surface: none.** Row D8 changed the documented contract of two
  intrinsic exports and kept their signatures; backend `public-api.txt` moved
  +0/−0.
- **The descriptor round-trip tests hold the trace role.** The `fmt` helper in
  `compiler/trace_codegen/tests.rs` acquires the role through the public swap
  entry, on a GOT buffer the test owns with no slot wrapped, and releases it
  through restore and collect. That is the only route open to a backend test.
  The negative leg, a call off the recording thread reading `0`, is
  intrinsics'.
- **Residual, asserted.** A thread that started a spark before the trace began
  can still call through a wrapper during the extent. Under rule 2 that call is
  unrecorded and allocates nothing. *Falsifier:* a trace whose body forces an
  IVar created outside it, showing a residual or a lost frame.

## 3. Field types in descriptors and the schema (ACT-1062)

**Status:** built at `4d2bd8a4` (backend row B14).

**The fault it corrected.** The trace descriptor baker and the platform
schema walk paired a type's arguments with the type variables of its
constructors' fields in order of first appearance. For
`(deftype (P a b) (MkP [:b y :a x]))` at `(P Int String)`, the baker gave
`y` the type `Int` and `x` the type `String`, and the descriptor then
formatted the integer as a string, which faulted with signal 11
(ACT-1062, REPRO-1062-f; the defect is carried by its failing reproduction
and named in `qa`'s register,
[evidence delta](../../tests/plan/s124-evidence-delta.md) §14.15). A parameter that no field mentions shifted every later pairing
in the same way.

**Decision: pair each argument with the declared parameter in its
position.** This is the rule `cranelisp_types::ctor_field_types_at` applies
(release contract §7.4 step 1), here over `Type` rather than `ConcreteType`,
because a traced function's scheme can still carry a residual variable.

- **One helper, both callers** (Principle 7): `schema::ctor_field_types_at`,
  with `schema::declared_params` reading the declared parameters from a
  constructor's scheme, `Fn(fields, ADT(name, params))` or a bare
  `ADT(name, params)` when nullary. It pairs `params[i]` with `args[i]` and
  returns the constructor's field types under that substitution.
  - A declared parameter that is not a variable must equal its argument; a
    mismatch is a keying error, as is an argument count that differs from
    the declared count.
  - The baker propagates either error as a located codegen error. The schema
    walk treats it as a leaf, as it treats its other keying misses, because
    its public entries `compute_layout_hash` and `generate_schema` return a
    `String`. A miss there yields a wrong layout hash, which the DLL load
    refuses; it never reaches memory. Making the walk's misses errors would
    change those entries, a public change that no failing test asks for.
  - The identity elision of FIXME 0284 stays: a declared `Var(id)` paired
    with `Var(id)` is not inserted.
- **Per constructor, not across constructors.** Each constructor's own result
  parameters decide its fields, so the result does not depend on whether
  constructors share variable ids.
- **Readers.** The baker reads each constructor's scheme through
  `CompileContext::constructor_metas`. The schema walk already holds each
  constructor's scheme.
- **No public item changed.** The binary's value display reads the same rule
  from `cranelisp_types::ctor_field_types_at` (S125,
  [interfaces](../arch/interfaces.md) row D-1) and is outside this design.

**Platform layout hash.** The hash changes only for a schema type whose fields
name its parameters out of declared order, or omit one. The only in-tree
platform type in a schema is `shapes`' `Rectangle`, which has no parameters.
*Read from the in-tree platform sources on 2026-11-19*: no hash changed.
*Falsifier:* a platform DLL's layout-hash check failing after this change.

**Evidence.** Module rows in `schema/tests.rs`, each RED against the
first-appearance pairing: an out-of-order product, a sum whose constructors
disagree on first appearance, an unmentioned parameter, a concrete declared
parameter and the schema walk over an out-of-order product, beside the
carried identity-elision row.
`compiler/trace_codegen/tests.rs` holds the baker's refusal of an
instantiation whose arguments do not pair. End to end,
`match_field_parameter_order::s124_1062_f_subject_run`, `_link` and `_repl`
pass, with their ordered, scalar and untraced controls.

`s124_1062_e_subject_repl` stayed RED at S124 close. Its locus was the
binary's display reader, owned by `dev`(`src/`). `arch` resolved it in S125
by giving that reader the type-level rule `cranelisp_types::ctor_field_types_at`
(row D-1); the backend is not party to it.

## 4. The root's result (row B17, ACT-1094)

**Status:** built at `3c5e41ca` (step 4 of `arch`'s build order). The interface, its delta, the
persistence and ABI effect and the alternatives are
[tracing §3.6](../arch/tracing.md#36-the-roots-result) and the
[batch record](../arch/interfaces.md#the-roots-result-row-b17); the
collect entry's interior is [trace runtime](../intrinsics/trace-runtime.md),
`design`(intrinsics)'s. This section is the backend's interior.

- **The fault it corrected.** Before `3c5e41ca` the swap and no-swap paths
  each compiled the body, released its value with no drop glue, and called
  `cranelisp_collect_trace` with no argument, so the root's result was empty
  in every mode.
- **What the root holds beyond its result is not the backend's.** The root's
  name, recorded or not, and the display of a value inside it (for example
  the markers for a closure or an `IO` value) are the collect entry's and the
  formatter's, under [trace runtime](../intrinsics/trace-runtime.md). The
  user's rulings of 2026-11-22 change that specification text and the
  compiler work is carried; this tail passes the same value and descriptor
  whatever they decide.
- **The two untyped words are replaced** by row B18's entry per
  representation, which takes the form's handle under row TR-2 (§5).

### 4.1 One closing tail

- **One form, one emission.** A form whose discovery selects nothing runs
  the same sequence with zero groups, as the paragraph after
  [tracing §3.3](../arch/tracing.md#33-backend-codegen)'s steps states: no swap,
  no restore, and the same tail. The swap and restore externs are declared
  only when a group exists, so a no-swap form imports only the collect
  entry.
- **The tail, in order, after the body:**
  1. the restores, per group in reverse order (none for a no-swap form);
  2. the root descriptor's address (§4.2);
  3. `cranelisp_collect_trace(value, descriptor)`, declared with two `i64`
     parameters and an `i64` return, emitted exactly once and as the form's
     last trace call. Its result is the form's value. Under rows B18 and
     TR-2 it becomes the collect entry for the body's representation, given
     the form (§5.1);
  4. the release of the body's value (§4.3).
- **No branch on recording state.** The backend emits the same tail whether
  or not the thread recorded and whether or not the form swapped; which of
  those states holds is the collect entry's to read (tracing §3.6, *Simple
  API*).

### 4.2 The body's descriptor

- **One more blob per form.** The root's descriptor is baked for the body's
  static type, `body.ty()` taken to a `Type` by `ConcreteType::to_type`,
  through the same `bake_descriptor` the wrappers use (§3 and
  [tracing §3.4](../arch/tracing.md#34-display-descriptor)), with its own
  memo, into one read-only anonymous data symbol. Its address is a
  `global_value` against that symbol plus the root's offset, as a wrapper's
  is. No absolute address is baked.
- **One blob builder.** `bake_descriptor_roots` bakes a list of types into
  one blob and returns each root. It is shared by the wrapper's set (parameters, then result) and the
  form's root (one type). The wrapper's emitted blob does not change.
- **The type is concrete.** A body reaches codegen with a `ConcreteType`, so
  the root never meets a residual variable; a recursive type terminates at
  its back-edge as for any wrapper. A type the baker refuses is a located
  codegen error at the form's span, as it is for a wrapper.
- **The emitter's obligation.** That the descriptor matches the value is the
  backend's, as for every wrapper (tracing §3.6, *Strongly typed*): the
  descriptor and the value both come from the one body node.

### 4.3 The release

- **After the collect call, never before.** The collect entry borrows the
  value (tracing §3.6), so the body's value is live from the body's
  completion through the restores and the call, and is released after it.
- **Through the crate's release rule.** The release is
  `FnCompiler::emit_release(value, body.ty())`: the category gate, then the
  type's canonical drop glue
  ([release contract](non-concrete-release-contract.md) §3.5).
- **What this also corrected.** The earlier discard decremented with no drop
  glue, so a body whose value owns heap, for example an ADT with a `String`
  field, a closure with captures or a `Vec` of heap values, freed its cell
  and leaked what it owned. A `String` body was unaffected, so
  `s124_trace_root_heap_result_and_balance` could not see it; module row 5
  (§4.5) fails against the glue-less discard.
- **No trace is live during the release.** Every GOT is restored and the
  form is collected before the release, so drop glue it reaches is never
  recorded.

### 4.4 Cache

`CACHE_SCHEMA_VERSION` went from 35 to 36 in the change-set that changed the
emitted sequence (`3c5e41ca`; tracing §3.6, *Persistence and ABI*;
[module caching](module-caching.md) §14.2). An object built before it calls
the entry with no argument; the build identity does not cover an
uncommitted build. No persisted shape, descriptor layout or platform ABI
changed.

### 4.5 Evidence

No backend public item changed; `public-api.txt` moved +0. The `fmt` helper
in `compiler/trace_codegen/tests.rs` closes its role over an `Int` root it
owns.

Module rows in `compiler/trace_codegen/tests.rs`, through production
`compile_to_module`, each stated RED first (`3c5e41ca`). Rows 1 to 3 read
the form function's CLIF; rows 4 and 5 execute in the JIT.

1. `trace_root_swap_path_passes_the_value_and_its_descriptor`: the collect
   call takes the body's value and a descriptor address, after the last
   restore.
2. `trace_root_no_swap_path_is_the_same_tail`: no swap and no restore, and
   the same two arguments.
3. `trace_root_release_follows_the_collect_call`: for a heap-typed body, no
   decrement of the value precedes the collect call. A planted release
   before the call fails it.
4. `trace_root_result_is_the_value_display`: `(trace 42)`'s root reads `42`,
   with the child frame of `(trace (ident 42))` as the control.
5. `trace_root_release_balances_an_owning_value`: allocations and
   deallocations balance for a body that owns heap. The glue-less discard
   fails it.

End to end, T-TRACE-ROOT's nine subjects and four child controls
(`tests/trace.rs::s124_trace_root_call_cold` and its siblings) are `qa`'s.

## 5. The S126 sequence: the form's start, typed entries, the `Io` marker

**Status:** designed in S126 Phase 3; in the uncommitted Phase 5 working
tree, including row TR-3's change to §5.1 and §5.1.1's loader change (read
2026-12-02: the swap takes `originals`, the form emits no buffer store, the
wrapper fences before its load, and `Linker::load_object` applies data
relocations outside the GOT atoms). Rows
[B18](../arch/interfaces.md#the-typed-intrinsics-batch-row-b18) part 2,
[TR-2](../arch/interfaces.md#the-forms-start-row-tr-2) and
[TR-1](../arch/interfaces.md#display-markers-in-a-trace-row-tr-1), approved by
the user on 2026-11-29, 2026-12-01 and 2026-11-26, and
[TR-3](../arch/interfaces.md#the-swap-owns-the-sites-buffers-row-tr-3),
approved by the user on 2026-12-01. The rulings are S126-Q4
and S124-Q18 ([tracing §6](../arch/tracing.md#6-nested-trace)). The runtime's
half is [trace runtime](../intrinsics/trace-runtime.md) §3 and §7–§8. The
four rows are one cascade, so the backend writes the sequence once.

### 5.1 The form's sequence

```text
form  = cranelisp_trace_begin()
per group:            saved = cranelisp_trace_swap_got(form, got_base, n, slots, wrappers, originals)
body
per group, reversed:  cranelisp_trace_restore_got(got_base, saved)
node  = cranelisp_collect_trace_<rep>(form, value[, descriptor])
release the body's value
```

- **Begin is the form's first call.** Its result is passed to every swap and
  to the collect.
- **The swap owns the site's buffers** (row TR-3). Each site has, per group,
  three static data symbols, shared by every invocation of the site on any
  thread:
  - `slots`: read-only, the `u32` slot indices.
  - `wrappers`: read-only, 8-byte aligned. Entry `i` is a function-address
    relocation against the wrapper compiled for entry `i`, written with
    `write_function_addr` as `crates/cranelisp-backend/src/lib.rs::define_module_got_data` writes a GOT
    atom's slots. Every entry holds its wrapper; whether a slot receives it is
    the swap's empty-slot rule.
  - `originals`: writable, defined with explicit zero bytes rather than as
    zero-initialised data, for the macOS reason `emit_zero_data` records.
    Its one writer is a recording form's swap; its readers are the site's
    wrappers (§5.3).
- **The form's code loads no GOT slot and writes neither buffer.** The
  per-entry load, compare, select and stores go, and so does the wrapper's
  `func_addr` in the form's function. The form refers to each buffer only as
  a `global_value` passed to the swap. One wrapper is still compiled per
  entry.
- **Re-entry cannot make a wrapper call itself.** The role is taken at begin
  and released at collect, and every restore precedes the collect, so a
  recording swap saves a table that holds no wrapper and writes the slot's
  body to `originals`. A form that does not record writes nothing. Example:
  `f(n)` evaluates `(trace (if (= n 0) 42 (let [ignored (f (- n 1))] 42)))`.
  `f(2)` re-enters the site through `f(1)` while it records, `f(1)`'s form
  is unrecorded, and the site's originals hold `f`'s body throughout, as
  spec §4.12.5 requires.
  - *Grade.* The single writer is structural: the form emits no store (§5.7
    row 9). The wrapper-free saved table rests on the emitted order, every
    restore before the collect. `compile_trace` emits the whole sequence from
    one site, and §5.7 rows 1 and 9 read that order in CLIF.
  - *No residual of the earlier guard survives.* Its cross-thread race needed
    a store by a form that does not record.
- **A wrapper on another thread sees the swap's write.** A thread outside
  the recording, for example one running a spark started before the trace
  (§2), can call through an installed wrapper. The swap writes `originals`,
  issues a release fence and then installs the wrappers
  ([trace runtime §7.3](../intrinsics/trace-runtime.md#73-swap-restore-and-collect),
  whose §7.6 hands this reading side to the backend). The reading thread
  loads the GOT slot in the caller, which is an ordinary load, and reaches the
  wrapper by an indirect call. The wrapper's load of `originals[i]` has a fixed
  address and depends on the slot's value only through that branch. On a
  weakly ordered target (aarch64) a control dependency does not order one
  load after another, so without a barrier the wrapper could read `originals[i]`
  before the swap's write is visible. At a site's first recording that word is
  zero, and the wrapper would call a null pointer. After a redefinition it
  would hold the superseded body.
  - *Decision: the wrapper emits a `fence` immediately before it loads
    `originals[i]`* (§5.3). It pairs with the swap's release fence: the
    caller's slot load comes before it in program order, and the
    `originals` load comes after it. An acquire load of `originals[i]` is not
    enough, because acquire orders later accesses, not an earlier ordinary
    load. Making every caller's GOT load an acquire would put the cost on
    every call in every program. The fence costs one barrier for each call
    through an installed wrapper, and a wrapper is installed only while a
    form records.
  - *Grade.* Emission is measured (§5.7 row 13). That the fence is enough
    rests on the target's memory model and is asserted. *Falsifier:* a
    null-pointer or superseded-body call from a wrapper on a thread other
    than the recorder, observed during a site's first recording on aarch64.
- **A same-type REPL redefinition is picked up.** It patches the callee's
  slot in place and recompiles no dependent
  ([session transaction §2](../int/session-transaction.md)). Every recording
  swap refills `originals` from the live table, so the next recording calls
  the new body. A redefinition while the site records is reverted by the
  restore (§1.1).
- **Per-invocation originals are not available.** A wrapper is entered
  through the GOT with the traced function's arguments only, so it can reach
  static data and no frame of the form that installed it.
- **Every form emits this sequence.** A form whose discovery selects nothing
  emits begin, the body, the collect and the release; it imports begin and
  the collect, and neither swap nor restore. The no-swap case needs no special
  root: begin gives it a start time (tracing §6).
- **No branch on recording state.** Begin decides whether the form records,
  and the runtime reads that from the form. The emitted code is the same
  either way and reads no GOT slot.
- **One collect, last.** The runtime relies on it: a form is collected once,
  on the thread that began it
  ([trace runtime §7.5](../intrinsics/trace-runtime.md#75-residual-asserted-with-a-named-falsifier)).
  The body runs on the form's thread to completion, so one collect at the end
  of the emitted sequence discharges it.
- **The release follows the collect**, as §4.3 states.

#### 5.1.1 The cache-hit loader relocates data

Row TR-3 needs relocated read-only `wrappers` data to hold in the JIT,
cache-hit and `--link` paths. `arch` adopted the loader change below on
2026-12-01, and row TR-3 stands on it
([the three load paths](../arch/interfaces.md#the-swap-owns-the-sites-buffers-row-tr-3)).

- **JIT.** cranelift-jit 0.116 puts a non-writable data object in its
  read-only memory. `JITModule::finalize_definitions` applies each data
  object's relocations and then makes that memory read-only.
- **`--link`.** cranelift-object 0.116 places non-writable data with
  relocations in `.data.rel.ro` on ELF and `__DATA,__const` on Mach-O
  (object 0.36.7). The system linker applies its absolute relocations as it
  applies the GOT atom's. The atom is 8-byte aligned for macOS `ld`, as the
  GOT atom is.
- **Cache hit.** `cache::load_cached_object` loads the `.o` through
  `cache/linker.rs::Linker::load_object`. Before this change
  `load_data_sections` copied every data section and `load_object` applied
  relocations from the text section only. A restored `wrappers` buffer would
  have read zero, and the swap would have installed a null pointer at every
  non-empty slot.

**The loader applies each data section's absolute relocations.**
`Linker::load_object` applies them after it registers the object's text
symbols, because a wrapper is a local text symbol. A target resolves through
the text loop's chain: local symbols, then defined symbols, then registered
symbols.

- **The kinds are `R_AARCH64_ABS64` and `ARM64_RELOC_UNSIGNED` of length 3.**
  `apply_elf_aarch64_reloc` and `apply_macho_arm64_reloc` already implement
  both for text. Any other kind in a data section is a located error and is
  never skipped.
- **Relocations inside a `__cranelisp_got_` range are skipped, not applied
  and then zeroed.** At cache hit the `.o`'s GOT atom is never read; the GOT
  is the `SymbolTable`'s slab. Skipping resolves nothing whose result would
  be discarded. The zeroing in `load_data_sections` stays as the defence it
  already is, and it remains the only code that touches those bytes.
- **Only the JIT and the system linker page-protect `wrappers`.** The cache
  loader maps data sections writable. `arch` judged that this changes no
  substance: row TR-3's single-writer grade rests on no emitted store
  existing (§5.1), not on page protection.
- **No public signature changes and no persisted shape changes.**
  `load_cached_object`'s rustdoc already promises that loading resolves
  relocations against registered symbols. There is no bump beyond the one
  the cascade takes (§5.6).

The loader change lands in the same backend change-set as §5.1's emitted
sequence, before any cache-hit cell runs. §5.7 rows 11 and 12 are its
evidence.

### 5.2 One selection from a static type to an entry

Row B18 gives the parameter, exit and collect families one entry per
representation. The backend chooses with one crate-private selection from a
value's static type, used by all three families
([Principle 07](../arch/principles/07-single-source-of-truth.md)):

| Static type | Entry | Argument at the call |
|---|---|---|
| `Int` | `_int` | the word |
| `Float` | `_float` | the word bit-cast to `f64` |
| `Bool` | `_bool` | the word compared against zero |
| every other type | `_described` | the word and the baked descriptor's address |

- **Every other type** is `String`, `Vec`, an ADT (an `Option` value may be a
  bare tag), `IO` and a function value. The descriptor tells the runtime how
  to read it.
- **A type that is not concrete.** A root's type is a `ConcreteType`. A
  wrapper takes its parameter and result types from the traced entry's scheme,
  and only a concrete signature has a callable slot: I-CONC, safety register
  [R11](../arch/safety-invariants.md). The selection's domain stays `Type`,
  because the scheme supplies one, and is total over it: a residual variable
  would take `_described` with a `TypeVar` descriptor, which renders the bare
  word and reads nothing through the borrow. `arch` confirmed this selection
  within row B18 (2026-12-01).
- The conversions are [compile-to-module](compile-to-module.md) §18.2.

### 5.3 The wrapper

```text
cranelisp_trace_enter(name_ptr, name_len)
per parameter:   cranelisp_trace_param_<rep>(arg[, descriptor])
fence
result = call_indirect(load originals[i], args)
cranelisp_trace_exit_<rep>(result[, descriptor])
return result
```

- **Each value is handed to the runtime once** and the wrapper holds no
  String. The formatting entry, the parameter array and its stack slot, and
  the result passed back through exit all go. Rule 2 of tracing §7 then holds
  by construction (§2).
- **The parameter calls precede the original call**, which consumes the
  arguments; the exit call borrows the result before the wrapper returns it.
  The wrapper performs no count operation.
- **Descriptors are baked only for described values.** A wrapper whose values
  are all scalars emits no descriptor blob.
- **The original is loaded from the originals buffer, after a `fence`.**
  The wrapper never calls through the swapped slot. A recording form's swap
  is the buffer's only writer and writes the slot's body there (§5.1). The
  fence orders the load after the caller's load of the GOT slot, so a wrapper
  on another thread reads what the swap wrote (§5.1).
- The frame name stays §1.4's.

### 5.4 Declarations

Every trace entry is taken from the one catalog declaration
([compile-to-module](compile-to-module.md) §18.1). `declare_trace_extern` and its
literal arities go. The swap and the four collect entries take the form as a
`Word`; `SavedGot` and `TraceForm` are words. Under row TR-3 the swap's row
has six word parameters; the backend reads that arity from the catalog row and
does not state it again.

- **The `Trace` field accessors use the same declaration.**
  `compiler/apply.rs`, the `HostPromisedLowering::TraceAccessor` arm, lowers
  `name`, `params`, `result`, `children` and `nanos` through
  `compile_extern_call`. That function declares the name again with one word
  per operand and a word result. All five are catalog entries
  (`cranelisp_trace_name` … `cranelisp_trace_nanos`). `dev` routes the arm
  through the intrinsic call path (`intrinsic_call::emit_intrinsic_call`, read
  back by name), as every other catalog entry is called. `compile_extern_call` stays
  for extern primitives, which are not catalog entries. The second
  declaration is all-word, so it fails nothing today; this is
  compile-to-module §18.1's asserted case, and its falsifier is the
  `declare_function` of a catalog name outside the declaration loop that this
  arm currently makes.

### 5.5 The `Io` marker (row TR-1)

- An ADT type for which `Type::is_io` holds bakes `DescriptorKind::Io`, tested
  before the `Vec` and ADT arms, so the walk never treats an IO node as an
  ADT. It has no children.
- A function type keeps `DescriptorKind::Fn`; the runtime renders it
  `#closure`.
- The descriptor layout does not change.

### 5.6 Cache

The emitted sequence and the imported symbols change, and cached objects hold
both, so `CACHE_SCHEMA_VERSION` +1, from 38 to 39 in the uncommitted cascade.
One bump serves rows B18, TR-2, TR-1 and TR-3 and
[compile-to-module](compile-to-module.md) §18 when one backend change-set carries
them (architecture review risk 7). §5.1.1's loader change alters no persisted
shape and needs no bump of its own.

### 5.7 Evidence

Module rows in `compiler/trace_codegen/tests.rs` unless another file is named,
each written first and seen to fail against source. Rows 1 to 4, 9 and 13
read CLIF; rows 5 to 8 execute in the JIT; rows 10 to 12 read an emitted
object or load one.

1. **Begin first:** the form's first call is begin, and its result is an
   argument of every swap and of the collect.
2. **No-swap form:** begin and the collect, no swap and no restore; the
   collect is given the form.
3. **Selection:** for one wrapper over `(Fn [Int Float Bool String] Int)`,
   the parameter calls are `_int`, `_float`, `_bool` and `_described` in
   order, the `_float` argument is a bit-cast and the `_bool` argument an
   `icmp`; the exit is `_int`. A wrapper with no described value has no
   descriptor data.
4. **`Io` marker:** the descriptor baked for an `IO` result has kind `Io`; an
   ADT result keeps `Adt` (control).
5. **Root display** (§4.5 rows 4 and 5, carried) through the typed collect.
6. **A nested form:** `(trace (trace (ident 42)))` returns a recorded root
   whose children hold the inner form's call, with the inner form's own root
   unrecorded (`::untraced::`). The runtime's rows decide the kinds; this row
   shows the backend's sequence reaches them. Its two forms are distinct sites.
7. **A site re-entered while it records:** §5.1's example, one site, `f(2)`.
   It returns 42; the recorded root's children hold `f(1)` and, beneath it,
   `f(0)`; the inner forms' results display `::untraced::` roots. Under an
   emitted fill the unrecorded inner form stores the wrapper as the original
   and the wrapper calls itself until the stack faults, so the row runs in a
   child process (`test_child.rs`). Row 6 covers only the distinct-site
   variant of nesting; same-site re-entry is the variant that shares buffers
   ([Principle 23](../arch/principles/23-tests-mirror-module-composition.md)).
8. **A form that does not record leaves another site's buffers usable:** at
   site S2 inside a recording at S1, both over one function, then S2
   recording alone. S2's tree holds each call once, so S2's wrapper did not
   call S1's.
9. **No emitted store:** the form's function contains no `store` and no load
   whose address derives from a GOT base. Each swap call's fifth and sixth
   arguments are the `global_value`s of the site's `wrappers` and
   `originals` symbols, and the `originals` symbol is not otherwise referenced
   in the form's function.
10. **`wrappers` is relocated read-only data:** a form compiled through
    `compile_to_module::<ObjectModule>` emits its `wrappers` symbol in a
    read-only-with-relocations section (`.data.rel.ro` or `__DATA,__const`),
    8-byte aligned, with one absolute relocation per entry, each against
    that entry's wrapper. Its `originals` symbol is writable and carries no
    relocation.
11. **The cache-hit loader relocates data** (`cache/linker/tests.rs`, under
    §5.1.1): an object whose read-only data holds
    a function-address relocation against a local function, loaded through
    `Linker::load_object`, reads that function's loaded address. The negative
    leg is the same object's `__cranelisp_got_` range, which still reads zero
    after the load.
12. **A cache-restored form records** (a `cache/tests.rs` row, or `qa`'s warm cell
    if one already exercises it): a module holding a trace form, compiled to
    an object, restored through `load_cached_object`, and run, records its
    callee's frame and returns the body's value.
13. **The wrapper's fence:** in each wrapper a `fence` precedes the load of
    `originals[i]`, and no load of `originals` precedes the fence.
14. **Accessors from the catalog** (`compiler/apply.rs`'s tests): a `nanos`
    accessor call in a compiled body calls the catalog's declared
    `cranelisp_trace_nanos`, and the accessor path makes no
    `declare_function` call (§5.4). A second all-word declaration links, so
    this row reads the call path, not the module's declarations.

- **Detection proofs.**
  - *Row 7:* plant the earlier emitted fill (load each slot, store it to
    `originals[i]`, before the swap). Row 7 fails with a stack fault, and
    rows 6 and 8 still pass. Remove it and all pass.
  - *Row 9:* the same planted fill fails row 9.
  - *Rows 11 and 12:* with the loader's data-relocation step removed, row 11
    reads zero and row 12 faults in its child. Restored, both pass.
  - *Row 13:* deleting the emitted `fence` fails it. No row executes the race
    itself; §5.1 grades that claim as asserted.
- **The redefinition case is the runtime's.** Recording through a site,
  redefining a traced callee with the same type and recording again shows
  that the second trace calls the new body. Under row TR-3 the swap does that
  fill, so the backend has no variant for this case to separate. `qa` decides
  whether to allocate it end to end
  ([S126 evidence delta](../../tests/plan/s126-evidence-delta.md) §11,
  condition 23).
- **The round-trip tests take the role through begin.** The `fmt` helper
  (§2) acquires the role with the public begin entry, closes it with the
  collect, and wraps no slot.
- End to end, `qa` allocates the cells
  ([S126 evidence delta](../../tests/plan/s126-evidence-delta.md)).
