# The compilation entry — `compile_to_module`

> **Owner**: `design`, narrow-deployed to `cranelisp-backend`.
> **Status**: current design, verified against source 2026-09-25; §2.6 at
> `441e31ea`, 2026-11-18; §1, §10, §12 and §14 at `1e4b0ce4`, 2026-11-18,
> with §12.1 built at `777412a7`; §12.1 and §15 at `044bd8da`, and §12.2 at
> `39db1bb1`, 2026-11-20. §2.1, §3, §8, §9.1.2, §9.1.3, §11 and §13.1 (row
> PF-1) read 2026-12-03 and in source at `d9f9515a`; §7.1, §8's accessors,
> §11's slot check, §12.1's combinators, §13.2 (row PF-2) and §19 verified 2026-12-16. §19.1
> describes the source §19 replaced.
> **Authority**: `design/arch/bounded-contexts.md` §3 owns the boundary and its
> invariants; the rustdoc in `crates/cranelisp-backend/src/lib.rs` owns the exact
> signatures. This document explains how the one entry is organised and why.
> Section numbers are cited by source and tests, so unused numbers are skipped
> rather than renumbered.

## 1. What the entry is

`compile_to_module` is the only place the backend emits Cranelift IR. It
compiles a caller-chosen set of executable targets from one module into a
caller-supplied Cranelift `Module`, publishes each compiled address into the
target's GOT slot, and returns the introspection byproducts.

- **One path for every mode.** Fresh JIT batches, REPL evaluation, cache
  objects and `--link` objects all call it. The emitted CLIF is identical in
  each case ([JIT/object convergence](jit-object-convergence.md)).
- **Mode is the `Module` instance.** A `JITModule` and an `ObjectModule` differ
  only in how they finalise and resolve the per-module GOT symbol (§5, §9.1).
  There is no mode parameter, environment trait or wrapper entry.
- **It decides nothing it could be told.** Targets, bodies, identities and
  ownership summaries arrive resolved on the symbol tables ([backend master](backend.md) §2).

The public codegen surface around it is small: `produce_disasm` (§11),
`build_isa` and the `Jit` construct boundary. Their exact shape is the
crate-root rustdoc.

## 2. The entry contract

### 2.1 Inputs

| Input | Meaning |
|---|---|
| Module path | The one module whose targets are compiled. |
| Targets | `CodegenTarget` values. Each pairs an exact `CallableTarget`, an executable arm owned by that module, with the modules a trace form in its body covers ([trace codegen](trace-codegen.md) §1.3). |
| Symbol tables | The shared concurrent map. It is the single source for bodies, schemes, GOT slots, constructor metadata and callee identity. |
| Cranelift module | The emission target, exclusively borrowed for the call. |
| CLIF capture flag | Whether to render CLIF text into the returned artefacts (§8). |

The entry is generic over the symbol table's code and linker stores and never
names or constructs either (§2.5).

### 2.2 What the caller does not supply

The backend derives each of these internally, so no caller can supply a
disagreeing copy:

- intrinsic function identities — declared on the module (§6);
- bodies, parameter types and ownership summaries — read from each target's
  concrete realization (§4);
- arities — from each target's own parameters or, for a callee, its keyed entry;
- GOT slot assignments — from the symbol table;
- GOT base addresses — never a compile-time value (§5);
- function labels and linkage — derived per target (§7).

### 2.3 Caller obligations

- **JIT callers construct the module through `Jit::new(symbol_tables)`.** That
  one constructor registers every symbol the emitted code imports: intrinsics,
  each module's `__cranelisp_got_{M}` base and platform effects. Host-promised
  externs are added through `Jit::define_symbol`.
- **Object callers need no pre-registration.** Imports remain relocations.
- **Targets must come from the owning table's `codegen_targets()`
  projection** (BC §3 invariant 4). A target outside it is an error (§16).

### 2.4 No internal fork

The body never inspects which `Module` it holds. Every mode difference is a
method on the `Module` implementation or its `CodeFinalizer` capability (§9.1).

### 2.5 Caller finalisation and lifecycle ownership

- **Object mode.** The backend does not produce bytes. The caller calls
  `finish().emit()` on the object module after the entry returns and writes the
  result. There is no separate object-compile entry; that keeps mode out of the
  entry point.
- **JIT mode.** The backend finalises internally (§9.1.1) and writes GOT slots,
  but it never owns the `Arc<Jit>`. The caller composes `Code::Jit` from the
  `Jit` it owns and publishes it; the cache-hit path composes `Code::Linker` the
  same way. `Code` carries lifecycle only; the GOT is the single home of
  callable addresses (BC §3 invariant 3).

### 2.6 Constructor codegen

A constructor is an ordinary callable `Def` whose `DefKind::Constructor`
carries its type, tag and field count. Typecheck synthesises its body as a
single `ConstrADT` node. The backend reads the constructor metadata by one keyed
fetch (`CtorMeta`); pattern matching reads the same tag.

#### 2.6.1 One construct operation, several call shapes

`emit_adt_construct(tag, field values)` is the single construct emitter:

- **no fields** — the type's case decides: the tag (`iconst`), with nothing
  allocated, when `fieldless_is_tag()`, and otherwise a block with no fields
  that stores the tag ([sum representation](sum-representation.md) §4);
- **fields** — allocate an ADT payload on the RC heap, store the tag and store
  each field. No site places a construction elsewhere: stack placement retired
  at S124 ([ownership codegen](ownership-codegen.md) §4).

Every construction reaches it:

| Shape | Lowering |
|---|---|
| Saturated application `(Some 3)` | Inline at the call site, with no call frame. This is the constructor analogue of inline primitives. |
| Nullary reference `None` | Folds to the tag at the variable site. |
| The constructor's own body | `compile_constr_adt` compiles the synthesised `ConstrADT` node into the constructor function. |
| Wrapper body that needs no call | A borrowed-builder form performs the same construction inside a generated wrapper (§2.6.2). |

A data-constructor *reference* is not special-cased at the variable site. It
falls through to the generic function-as-value path (§12).

#### 2.6.2 Constructor as a value

`(map Some xs)` builds a zero-capture closure through the ordinary
function-as-value path. Its wrapper body chooses by what is known:

1. the constructor function is in this compilation unit — a call through the
   constructor's own slot (§12.2);
2. otherwise the keyed constructor metadata is present — construct inline in the
   wrapper. This covers primitive constructors such as `Some`, whose GOT slot
   does not hold a callable constructor body, and constructors from other
   modules.

#### 2.6.3 Value-flattened constructors

Retired at S124 B5: no type is flattened, so every construction with fields
allocates (§2.6.1; [ownership codegen](ownership-codegen.md) §7).

#### 2.6.4 Reference-counting contract

`emit_adt_construct` is **RC-neutral**: it stores the field values it is given.
Callers produce those values under the uniform consuming convention
(`compile_consuming_arg_list`): a non-last-use heap variable is incremented and a
last use or temporary is transferred. Adding an increment inside the construct
operation would double-count at the inline site.

#### 2.6.5 Upstream production

The backend consumes constructor `Def`s and their slots; it produces neither.
Typecheck registers and slots constructors and int batches their targets, as it
does for any callable. Constructor-as-value runs end to end in `--run` and
`--link` (`tests/ctor_as_value.rs`).

#### 2.6.6 Evidence

- Crate unit: `compiler/control_flow/fn_as_value/value_use_tests.rs` compiles a
  constructor and a consumer that binds it as a value. It is the guard that the
  generic function-as-value path replaced the deleted bespoke constructor
  wrapper.
- Solution: `tests/ctor_as_value.rs` covers a user constructor to a
  higher-order function, a primitive constructor bound with `let`, and the
  composed IO form, each in both execution modes.

## 3. Phase order

One invocation runs these phases in order:

1. Declare intrinsics on the module (§6).
2. Collect targets and their concrete bodies (§4).
3. Declare every target function (§7).
4. Request drop glue for each body's result root
   ([transitive drop glue](transitive-drop-glue.md) §3.3).
5. Compile bodies. Release seams request further glue as they need it.
6. Fence the glue registry: every requested glue body is defined.
7. Emit the per-module GOT data symbol (§5.4).
8. Finalise (§9.1.1).
9. Project glue addresses into the artefacts (§8).
10. Publish each compiled address into its GOT slot, and complete each
    target's artefact with the address published (§8.2, §9.1.3).

A failure in phases 1–8 publishes nothing (§9.1.4).

## 4. Target collection

The backend compiles exactly the targets it is handed:

- **No expansion.** An overload arm, a monomorphic instance or a
  default-method instance is already a separate executable arm with its own
  concrete body. The backend never splits a multi-signature definition.
- **No template filtering.** A constrained or generic template is not a codegen
  target; typecheck's `codegen_targets()` projection omits it (BC §3 invariant 4).
  The backend does not scan the table to exclude templates.
- **One body source.** Each target must be a `Life::Concrete` arm realised as a
  body. Its typecheck-built codegen view supplies the concrete body and ownership
  summary. The backend has no rebuild from untyped syntax; a missing view is a
  producer gap and an error (§16).
- **The selected arm owns the parameter types.** Generated overload and macro
  labels are not table bindings, so types come from the arm's scheme, never a
  later lookup by label.

## 5. GOT references

### 5.1 The reference site

Every GOT-indirect call or load emits the same three steps: import the target
module's `__cranelisp_got_{M}` as a `Linkage::Import` data symbol, take its
address with `global_value`, and load `base + slot × 8`. The slot comes from the
callee's keyed entry. The backend never composes the symbol's name;
[per-module GOT §5](per-module-got.md#5-where-the-symbols-name-comes-from-row-gs-1)
states where it comes from.

### 5.2 Two resolvers, one reference

- **JIT.** `Jit::new` resolves each `__cranelisp_got_{M}` to that module's live
  table base, the redefinition swap target.
- **Object.** The symbol stays a relocation. The in-process cache linker or the
  system linker resolves it against the data symbol the defining module's own
  object exports (§5.4).

[Per-module GOT](per-module-got.md) owns the two-GOT model.

### 5.3 Why the reference is uniform

A per-mode reference would be two emission paths that can drift (Principle 7;
Principle 11). Uniformity also makes GOT emission testable with any `Module`,
without mode scaffolding (Principle 5).

### 5.4 The per-module GOT data definition

`CodeFinalizer::define_module_got_data` defines the module's own GOT slab:

- **JIT: no-op.** The live table is defined outside the module by `Jit::new`.
- **Object: an exported, writable, 8-byte-aligned data symbol.** It holds
  explicit zero bytes plus one function-address relocation per compiled target
  at `slot × 8`.
  - The slab is sized to the larger of the fixed runtime `GOT_TABLE_SIZE` and
    the module's highest live, target or retired slot plus one. The `(trace …)`
    GOT swap copies a fixed `GOT_TABLE_SIZE` words in every mode, so a smaller
    object slab would be read past its end.
  - It is writable because the trace swap writes into it.
  - It uses explicit zero bytes rather than zero-fill, because the macOS linker
    faults applying relocations to a zero-fill section.
  - A relocation slot beyond the declared count is an error, never a
    truncation.

## 6. Intrinsic declaration

The entry declares every intrinsic in the catalogue as an imported function on
the supplied module, one catalogue for both modes. `runtime/dealloc` is
mandatory: drop-glue emission and every compiled body depend on it, and its
absence is a codegen error. The resolved identities seed the function map
before any target is declared.

## 7. Function labels and linkage

Each target is declared under its executable label with `Linkage::Local`,
uniformly across modules. The module-level name is the label's reserved
spelling (§19.4), so no import can bind it.

- **Why local suffices.** Every call is GOT-indirect, including calls within a
  module (redefinition correctness), so no function symbol is referenced across
  objects. Exporting function symbols would only pollute the linked symbol
  table.
- **No entry-module special case.** The linked program's `main` alias is int's
  (BC §3 invariant 7).
- **Labels stay private to the backend.** Integration crosses back with
  semantic `CallableTarget` values, never label spellings (§10).
- **Glue is the exception.** Drop glue is exported under the types-owned
  per-module name because cache-hit and linked execution locate it by symbol
  ([transitive drop glue](transitive-drop-glue.md) §3.3).

### 7.1 A label is unique within one module's compile, not across modules

A target's label is its owner's symbol, with an arm or clause suffix
(`callable_target_label` in `lib.rs`). It carries no module, so functions
`a/f` and `b/f` have the same reserved local name. The name stays unique
because each Cranelift module holds one cranelisp module's targets, and
because the cache linker keeps a locally bound symbol per object. Read
against source on 2026-12-15:

- **Within one call:** **structural**. `compile_to_module` refuses a target
  whose owner is outside `module_path`, and one table holds each symbol once.
- **JIT:** every production compile builds a fresh `Jit` for one call, for
  one module. That covers cluster publication (`worker.rs`), trace
  recompilation (`trace_recompile.rs`) and platform releases
  (`platform/releases.rs`). This is **asserted**, a convention at each
  binary site. If it breaks, the second definition of a shared name is
  refused as a duplicate: a loud refusal, not wrong code.
- **Objects:** the object worker builds one `ObjectModule` for each module's
  `.o` (`session_v4/nice_worker.rs`). A label has local linkage, so the
  system linker never resolves it across objects under `--link`.
- **Cache restore:** **structural** for a locally bound symbol, whatever
  the binary shares. `Linker::load_object` keeps every text or data symbol of
  local binding, and every `.L` symbol, in the loading object's own map, and
  returns that map. `load_cached_object` resolves its targets in it, so
  another object's same label cannot answer them. A relocation against a
  locally bound target takes its GOT indirection slot from a per-object map
  too, so two objects that take their own `f`'s address get their own slots.
  A globally bound symbol still has one entry, and one GOT slot, across the
  linker. GOT observer events are unchanged.
  - Each cached module still loads through its own `Linker`
    (`load_cached_module_via_linker` in `worker.rs`). That is no longer what
    keeps labels apart.
  - The session linker's other registrations use bare table names, never the
    reserved spelling (§19.4), so a lookup by label cannot reach them.
  - **Measured** by `cache/linker/tests.rs`, built in S130. In
    `a_local_name_defined_by_two_objects_answers_each_its_own_body`, one
    linker loads two objects that define one label, and each lookup answers
    its own body. In `a_local_address_taken_through_the_got_is_each_objects_own`,
    each object takes its own label's address through the GOT, for ELF and
    Mach-O. Each has a distinct-label control. The GOT row went red,
    `(1, 1)`, on the shared-slot linker, and green after the change. This
    document does not record the lookup row's red leg.
- *Falsifier for the asserted JIT leg:* a production path that compiles twice
  into one `Jit`.

## 8. Returned artefacts

`CompilationArtifacts` is returned by value on every successful call. Its
fields are public and it is non-exhaustive, so additions do not break callers.
The exact shape is the crate-root rustdoc and
[row PF-1](../arch/interfaces.md#per-function-compile-artifacts-row-pf-1).

| Field | Content |
|---|---|
| Functions | One `FunctionArtifacts` for each target passed, keyed by that target's `CallableTarget` (§8.1). |
| Compile duration | The whole call. |
| Drop glues | Each canonical glue body emitted, keyed by concrete type, with its symbol and, in JIT mode, its finalised address. |

Each `FunctionArtifacts` describes one function from this compile. Its fields
are private. A caller reads three of them through one accessor each; the
fourth, the target, has none
([row PF-2](../arch/interfaces.md#disassembly-by-artifact-row-pf-2)):

| Accessor | Content |
|---|---|
| `clif_ir()` | `Some` exactly when the caller asked for capture; uncaptured is `None`, never an empty string. |
| `code_size()` | That function's finalised code alone, including the constants Cranelift places after it. |
| `jit_address()` | Where finalisation put that function; `Some` exactly in JIT mode. |
| *(no accessor)* | The `CallableTarget` the function was compiled for: the key it is published under. Only `produce_disasm` reads it (§11.1). |

- **Nothing is joined.** The backend returns no concatenated text and no summed
  size. A caller that wants a total computes it
  ([Principle 07](../arch/principles/07-single-source-of-truth.md)). Backend
  tests that inspect a whole batch use a crate-private helper (§13.1).
- **The address is a record, not a second home.** It states where this compile
  put the function. The GOT slot stays the one home of the address a name runs
  (BC §3 invariant 3); the address in the artefact is read only to compare it
  with that slot (§11.1).
- **Only the backend makes or changes an artefact.** The fields are private,
  so no other crate can construct one or assign a field of one it holds; it
  can read and clone. Every artefact passed to `produce_disasm` therefore
  holds the target, address and size this entry recorded together for one
  finalised function, which §11.1 and §11.2 rely on
  ([Principle 20](../arch/principles/20-model-invariants-by-representation.md)).
  Grade: structural, since an assignment outside the crate does not compile.
  The type's `compile_fail,E0616` doctest illustrates it; `dev` proved it
  against a planted public field, but the suite does not run doctests. The
  measured leg is `arch`'s: a public field adds a line to the backend
  baseline, which `tests/public_api_relocations.rs` reports.
- **Capture is caller-selected.** Int requests CLIF only while introspection is
  live, so batch runs skip rendering. The `CRANELISP_CODEGEN_DUMP` stderr dump
  has its own trigger and renders matching functions regardless. A function
  rendered only for the dump still gets `None` in its artefact.
- **Disassembly is not an artefact.** It is re-derived on demand (§11).
- **The backend never writes introspection.** Placement belongs to the caller
  (`design/arch/d1-introspection-repl-only.md`).
- **Keys are targets, not owners.** A key here may be an overload arm or a
  macro clause. The binary's record is keyed by owner and holds the owner's
  artefacts as its pieces
  ([int §4.3](../int/int.md#43-introspection-placement-decision-38-mode-conditional)).
  Every arm and clause has its own GOT slot, and a call to it loads that slot
  (§12.2), so `produce_disasm` reads an arm or a clause through its own slot
  as it reads a binding (§11.1).
- **The target is written where the key is.** Publication (§8.2) stores into
  the artefact the same `CallableTarget` it inserts it under. Target
  collection has already refused a target with no owner or a foreign one
  (§4, §16.2), so every stored target names an owner in this module. The
  artefact carries no separate owner: the owner is read from the target
  ([Principle 07](../arch/principles/07-single-source-of-truth.md)).

### 8.1 Exactly one entry per target

The rustdoc promises that, on `Ok`, `functions` holds exactly one entry for
each target passed, keyed by that target, and that drop glue is not a target.

- **Lockstep.** Target collection yields one body per target, in order, or
  fails (§4). Body compilation yields one crate-private per-body record per
  body, in the same order. Publication pairs each record with its target and
  inserts it under that target (§8.2).
- **No duplicate reaches `Ok`.** A target passed twice declares one label
  twice (§7), and Cranelift refuses the second definition, so the compile fails
  in phase 5. Two distinct targets that happened to share a label fail the same
  way. No successful call can therefore collapse two targets into one key.
  Grade: structural, resting on Cranelift's duplicate-definition refusal, and
  measured by test D (§13.1).

### 8.2 How each entry is filled

- **During body compilation (phase 5).** The per-body record carries the CLIF
  text if it was rendered, for capture or for the dump, and the code size read
  from Cranelift's compiled code at definition. The record is crate-private and
  has no address field, so no artefact exists in a "JIT mode, not yet
  finalised" state.
- **Code size does not depend on the batch.** Every call is GOT-indirect (§5)
  and glue is its own function, so a body compiled in a batch has the size it
  has compiled alone. Test A measures this.
- **After finalisation (phase 10).** One loop visits the targets in collection
  order. For each, it reads the finalised address once, publishes it (§9.1.3),
  and builds the public artefact from the per-body record, that same address
  and the target it keys. CLIF is moved in only when the caller asked for capture. Because
  publication and assembly are one read, the recorded address is the stored
  address by construction.
- **Object mode.** No address exists, so every artefact has `None` and no slot
  is written. Every target still gets its entry; the loop does not stop at the
  first absent address.
- **A slot-less target in JIT mode** still has finalised code and so carries
  its address; nothing is stored for it.

## 9. Finalisation and publication

### 9.1 The `CodeFinalizer` capability

`cranelift_module::Module` exposes neither finalisation nor finalised-pointer
reads. `CodeFinalizer` adds them as a capability of the implementation, so mode
differences stay on the `Module` rather than becoming a parameter. Any new
`Module` target must implement it.

#### 9.1.1 Finalise

The entry finalises once, after every body and the GOT data are defined. JIT
finalisation patches relocations and makes pages executable. Object
finalisation is a no-op; bytes are produced by the caller's later `finish()`.

#### 9.1.2 Read addresses

After finalisation, JIT mode returns each function's address. Object mode
returns none for every function. The publication loop reads each target's
address exactly once (§9.1.3).

#### 9.1.3 Publish into the GOT

For each target, in collection order, the entry reads the finalised address.
When the address is present and the target has a slot, it stores the address
into that module's table (`store_slot`). This is the one production write of a
freshly compiled address. It then emits a `JitWrite` event to the GOT observer,
if one is registered ([backend master](backend.md) §5). In every case the same
read completes the target's artefact (§8.2).

#### 9.1.4 Failure before publication

Any error before the publication loop returns without writing a slot. The
caller-owned module may retain declarations or definitions, but it is
unpublished and the caller discards it. The backend therefore needs no rollback,
retention or transaction step. The publication loop itself has no failure path.

#### 9.1.5 Relationship to the cache

The entry is cache-ignorant. A cache hit does not call it: int maps the cached
object and publishes the linker's addresses ([module caching](module-caching.md) §8).
The object compiled for the cache comes from this same entry, so a restored
module runs the same code a fresh compile would.

#### 9.1.6 Object-mode behaviour

`ObjectModule` has no runtime address. Finalisation is a no-op, no address is
read, no slot is written, and glue artefacts carry no address. The caller emits
the bytes (§2.5). The same entry body runs; the capability's absent address is
what skips publication.

## 10. Cache-hit loading

The live cache-hit path is `cache::load_cached_object`. It maps a cached object
into a caller-prepared `Linker` and returns one address per semantic
`CallableTarget`; [module caching](module-caching.md) §8 states its rules.
It is the only object-loading entry. The crate-root `load_object`, which had no
production caller, and its artefact types were deleted in S124 (rows R10-1 and
R10-2, `06210347`).

## 11. On-demand disassembly

`produce_disasm` disassembles one body on request, for the REPL `/disasm`
command. The caller passes the `FunctionArtifacts` it received for that body
and no name: the artefact carries its own target (§8), so the backend persists
no size and the caller cannot pair one name with another body's artefact. The
backend reads the artefact's code only while that target's own live GOT slot
holds the artefact's address. The body may be a binding, an overload arm or a
macro clause; which bodies `/disasm` offers is the binary's
([REPL §3.10](../../repl/spec/03-slash-commands.md#310-module-qualified-arguments-to-introspection-commands-s102)). Disassembly costs far more than CLIF
capture, which is why it is not an artefact.

### 11.1 The slot check

1. Resolve the artefact's target to its slot by keyed reads, never a search
   ([Principle 24](../arch/principles/24-resolve-once.md)): the owner's
   module table, then `SymbolTable::callable_target` for the arm the target
   names, then that arm's slot, present only while the arm is
   `Life::Concrete`. A missing table or arm, or an arm without a slot,
   refuses. For a binding this is the slot `Binding::callable_got_slot`
   gives; for an overload arm or a macro clause it is the arm's own slot, the
   one its calls load (§12.2).
2. An artefact without an address, from object mode, refuses.
3. Load the slot once. Unless it holds the artefact's address, refuse. No
   separate null check is needed, because an artefact's address is never null.
4. Read the artefact's code size from that address and disassemble it at that
   runtime address. A zero size returns empty text.

Every refusal is `SymbolNotCompilable` naming the target's owner, including
the refusal of an arm or a clause: the variant has no field for an arm, and
the binary's one reader treats every refusal alike
([Principle 02](../arch/principles/02-narrow-interfaces.md)). There is no new
variant. The table's read guard is held from step 1 through the read. It is
not a lock on the slot and does not stop a slot store.

The owner is taken from the target with the crate's
`callable_target_owner`. Its `None` arm, which exists because
`CallableTarget` is non-exhaustive, cannot be reached here: only publication
writes the target, after target collection refused an ownerless one (§8).
The read treats `None` as a broken backend invariant and panics with a
message naming it, rather than inventing an owner to name in a refusal.
Grade: structural, resting on the private field and its one writer. A total
owner accessor on `CallableTarget`, noted under row PF-2, would remove the
arm.

The check turns two wrong reads into refusals. A stale artefact, left by a
path that installed code without recording it, names an address the slot no
longer holds. Each arm is checked against its own slot, so recompiling one
arm makes only that arm's earlier artefacts stale. A member of a multi-function compile has its own size (§8), so
no read can pair one function's address with another's size
([Principle 20](../arch/principles/20-model-invariants-by-representation.md)).
Code restored from the cache was installed without this entry, so no artefact
names its address; an older JIT artefact for that name is refused. What the
binary records for restored code is its own design.

### 11.2 Why the read is sound

`produce_disasm` is not an `unsafe fn`. Its rustdoc `# Safety` note rests on
the check, not on the caller:

- The address and size are one compile's facts about one function (§8.2), so
  `[address, address + size)` is that function's code and its trailing
  constants.
- The slot held that address at the check, so the code was installed. Installed
  code stays mapped while its retention owner holds it, and displaced code
  moves to a retention owner rather than being freed
  ([Principle 22](../arch/principles/22-published-pointers-have-retention-owners.md)).

Two residuals remain. Each is asserted, not structural or measured.

- **A store between the check and the read.** The read then lands on displaced
  code, which is still mapped only while its owner retains it. Every reader and
  every drain runs on the evaluation thread
  ([binary design §6.2](../int/s125-binary-clean.md#62-1087-the-owed-trace-recompile)),
  so no store interleaves. *Falsifier:* a GOT store into the module of the
  artefact's target's owner, from another thread, while `produce_disasm`
  runs. This is the residual rows PF-1 and PF-2 name.
- **Address reuse.** The check compares addresses, not compiles. A `Jit` frees
  its pages when its last owner drops (`jit.rs`, `impl Drop for Jit`). If a
  stale artefact's compile has been freed and a later compile of the same
  target is placed at the same address, the stale artefact passes the check and
  its size is read over the new code. That needs a stale record (the defect
  class the check catches), the old owner released, and the allocator reusing
  the address for the same target. *Falsifier:* two artefacts of one target,
  from different compiles, with equal addresses and different sizes. The
  backend carries no compile identity that could close it. Whether a
  displaced owner can be released while a stale artefact survives is the
  binary's retention question, and row PF-1 now states it: the session's
  retention pool keeps every pooled owner mapped, and cache-hit owner
  publication, which does not pool, is the one path left open
  ([row PF-1](../arch/interfaces.md#per-function-compile-artifacts-row-pf-1),
  *Residual: address reuse*).

## 12. Function values

A function used as a value becomes a closure over a generated wrapper body. The
wrapper's call follows the first applicable rule:

1. **target in this compilation** — the carrier's module is the compiling
   module — a GOT-indirect call through the target's own slot, found under
   the carrier's symbol (§12.2, §19.3);
2. **constructor** — construct inline (§2.6.2);
3. **inline Vec primitive** — emit the operation inline, since it has no slot;
4. **host-promised primitive** — lower the call exactly as direct application
   of that primitive does (§12.1), since it has no slot by construction;
5. **otherwise** — a GOT-indirect call through the uniform reference (§5.1).
   A target with no GOT carrier is a located error, never a name search.

Every wrapper parameter arrives owned and the wrapper's call consumes it, so
every code pointer reachable from a closure obeys the uniform consuming
convention ([RC discipline](ring2-rc.md) §3.1). No callee borrows, so there is
nothing to adapt. The wrapper body's counts, including the auto-curry
wrapper's captured arguments, are the forwarding template of
[uniform counting](uniform-counting.md) §3.3.

### 12.1 Host-promised primitives as values (ACT-1063, S124)

Spec §3.2.1 makes every function a first-class value, and the host-promised
primitives are functions: the IO combinators `bind`, `select`,
`sleep` and `pure`; the Trace field accessors; `sconcat`; and `discover-tests`. Each is a
`RustPrimitive` entry whose life is `HostPromised`, which carries no GOT slot
by construction ([BC §7](../arch/bounded-contexts.md#7-cross-crate-types--cratescranelisp-types),
"callability is structural"). Direct application lowers each without a slot. The wrapper had no such rule, so a value use fell through to the GOT rule
and was refused.

- **Who owes it: this crate alone.** Read at `4b58ab93`: a value-position
  `bind` reaches the GOT rule with its carrier intact. The `Var`'s
  `VarRef::Global` storage key fetched the entry, since the callable gate and
  the arity read both answered from it, and the `Var`'s type is a
  `ConcreteType` by representation. The refusal asks for a GOT slot that the
  entry's life rules out. No producer owes a carrier, and typecheck's
  `ResolvedCall` is not needed: the storage key already names the entry
  (Principle 24).
- **Rule.** A wrapper whose target is a host-promised primitive lowers its one
  saturated call through the same lowering direct application uses. An IO
  combinator mints its IO node inline. A Trace accessor imports its intrinsic
  by ABI name, and every other host-promised entry imports its entry key by
  name. Both apply to the fn-as-value wrapper and to the auto-curry wrapper's
  builtin arm.
- **Partial application.** Of the family, `bind` and `sconcat` take two
  operands, so only they have a partial face. Rule 4 serves it. No builtin is
  imported by its bare name as a last resort: such a name resolves against
  whatever the host process exports rather than against an entry, and a
  partial `bind` once linked that way and aborted at run time.
- **The auto-curry wrapper's rules, as built.** Rule 4 is decided first, from
  the curry carrier or from the `BuiltinFn` carrier's name in `primitives`.
  For a `BuiltinFn` target the remaining rules, in order, are:
  - (a) inline Vec primitive;
  - (b) extern shim;
  - (c) inline scalar primitive (`primitives_inline`, for example `add-i64`),
    emitted inline as a direct call is. If the inline table declines a name
    that `primitives_inline` lists as known, the call goes through that
    primitive's GOT slot;
  - (d) otherwise a located internal error, never a symbol lookup.

  Every other resolution takes rule 5. A collision with a host-process symbol
  is therefore unconstructable for every name, not just avoided for this
  family. Rule (c) was already the arm's rule, and dropping it would change
  emission.
- **Rule (d)'s row** is
  `fn_as_value/unclaimed_builtin_tests.rs::unclaimed_builtin_partial_application_is_refused_before_import`
  (`3eea1589`): a planted unclaimed name yields the located error and
  declares no import, and a claimed name does not.
- **One lowering per primitive** (Principle 07). The combinator
  classification (`IoCombinator`), the IO node layouts, the disposer
  derivation and the Trace accessor ABI mapping each keep one home. Both the
  direct call and the wrapper reach them; the wrapper holds no copy. The
  combinator classifier is asked of the wrapper target's resolved storage
  symbol, under the same rule as the `BuiltinFn` carrier's name: identity
  comes from resolution, never from the written spelling. A local `bind` is a
  scope-stack value and never reaches this rule. A user `bind` resolves to its
  own entry.
- **The wrapper's builder.** The lowering emits into the wrapper's function,
  not the enclosing body. As built, an inner body compiler over the wrapper's
  builder, as lambda bodies have, compiles no expression and consults no plan.
  A copy of a lowering written for the wrapper is not admissible. Such a copy
  is how the curry arm's private list of extern primitives drifted from
  `is_extern_primitive`. That list is deleted, and the arm reads
  `is_extern_primitive`.
- **Disposer type.** An IO combinator's result disposer is derived from its
  first operand's concrete type. Direct application reads that operand's
  expression type. The fn-as-value wrapper reads the first parameter of the
  value site's concrete `Fn` type. The curry wrapper reads its first applied
  argument's type. All three are `ConcreteType`s already, so no derivation
  meets a type variable. For `pure` that first operand type is the payload
  type itself, and the same derivation gives the `Pure` node's glue word
  ([io-trampoline.md](io-trampoline.md) §2.1).
- **Counts unchanged.** Host-promised primitives consume every argument (BC §3
  invariant 2). An IO combinator's node takes its owned operands. The
  forwarding template therefore stays
  the wrapper body's only RC emission
  ([uniform counting](uniform-counting.md) §3.3).
- **Totality, structural.** Rule 4 is selected by matching the fetched entry's
  life exhaustively. A new slot-less life or host-promised lowering then fails
  to compile until the wrapper decides its rule, instead of reaching rule 5.
  After this, rule 5's refusal is reachable only when a slot-carrying entry
  has lost its slot. That is an internal invariant failure, and its text is
  worded as one rather than naming a carrier
  ([REPL §5.5](../../repl/spec/05-error-presentation.md)).
- **Extent.** The family is the one `qa` observed before rule 4
  ([evidence delta](../../tests/plan/s124-evidence-delta.md) §3.9, REPRO-1063
  and REPRO-1063-p). `quote-sexp` carries a slot, so it is outside the family.
- **Not covered.** The direct call's unrecognised-builtin arm
  (`compile_platform_or_direct_extern_call`) keeps its by-name extern
  fallback, and no program is known to reach it. A host promise that int
  fails to keep still panics at finalisation instead of returning a located
  error. Neither has been observed. The trigger for designing either is a
  program that reaches it.
- **Falsifier.** The design is falsified if any REPRO-1063 or REPRO-1063-p
  leg fails. It is also falsified if a value use or partial
  application emits an IO node whose tag, fields or disposer differ from the
  direct application's (T-1063-b, M-1063).

### 12.2 Every call to a slotted function goes through its slot

**Built at `1238b31c` (ACT-1088).** Tracing §3.5 states the obligation
([tracing §3.5](../arch/tracing.md#35-got-copy-swap-and-completeness-by-construction)):
no emitted call reaches a named function that claims a callable slot by any
route but a load of that slot. §7 rests the module's linkage on it ("every
call is GOT-indirect, including calls within a module").

- **Rule 1.** A wrapper whose target is in this compilation calls through
  the target's own slot of `module_path`'s GOT, by the uniform reference
  (§5.1). A direct call would bypass a trace's swap and a later
  redefinition, and would differ between a value taken in its defining
  batch and in a later one
  ([Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md)).
- **One read of the unit's slots.** `unit_got_slots` (`lib.rs`) maps each
  target to its slot once. GOT data emission (§5.4), the finalised-pointer
  writes and rule 1 all consume it, so the slot a wrapper loads is by
  construction the slot that receives its target's code. The map holds the
  unit's targets only, so an intrinsic in the function map (§6) never
  matches rule 1. *Read in source at `044bd8da`.*
- **Constructors.** A same-unit constructor's function is a callable
  constructor body with a real slot, so it is called through that slot like
  any other target (§2.6.2). A constructor with no callable body is still
  constructed inline (rule 2).
- **Not a second site.** Direct application calls a unit function only
  through its slot. Its by-name tail is deleted by §19.
- **Cost.** One load per call through a value, a constant factor the dev
  tier does not keep (Principle 27). No public item, persisted shape or
  schema version changed. An object built under the old rule stays valid: it
  only called directly. No golden moved, because the CLIF dump renders no
  wrapper body.
- **Grade: measured, not structural.** A new emission site that calls a
  slotted function by its `FuncId` still compiles.

**Evidence.**

- *Built:* `fn_as_value/slot_call_tests.rs` repoints the target's slot after
  compilation and observes the call follow it. The same-unit leg was RED
  before `1238b31c`; the other-module leg is the control. End to end,
  REPRO-1088's cells are `qa`'s.
- *Built:* `fn_as_value/slot_call_tests.rs` (`4407b008`, corrected at
  `39db1bb1`). `object_holds_no_direct_call_into_its_unit`: over the object
  `compile_to_module` emits for a unit holding a plain wrapper, a curry
  wrapper and a constructor taken as a value, no call or jump relocation in
  a code section names a function of the unit. A direct call leaves a call
  relocation against the callee's symbol; a call through a slot leaves none.
  `object_relocation_scan_reports_a_planted_direct_call` is the detection
  proof: a direct call planted beside the unit is reported, naming its
  target. `dev` also reports a production mutation calling each target by its
  `FuncId` turning the row RED for each wrapper kind. It fences the residual
  of the grade above ([evidence delta](../../tests/plan/s124-evidence-delta.md)
  §14.4).
- *Limit, platform.* The scan recognises AArch64 call and x86_64 branch
  relocations, and Mach-O's leading-underscore symbol spelling. Only the
  AArch64 ELF form has run, on the Linux host; the x86_64 and Mach-O forms
  are written and unexercised. *Falsifier:* the detection row failing on an
  x86_64 or macOS host.
- *No JIT-only emission path.* `dev` reported none, and source agrees at
  `4a58af99`: no code generation under `compiler/` branches on JIT versus
  object mode. Every emitter is generic over `M: Module`, and the mentions of
  either module there are comments. The modes differ below emission:
  Cranelift lowers a `global_value` by the target's PIC flag, and the JIT's
  module compiles every call far
  ([JIT/object convergence](jit-object-convergence.md) §3), which changes a
  call's reach, not its target. The object scan therefore sees every call
  `compiler/` emits. *Falsifier:* a mode test, or a `Module`-specific
  emitter, under `compiler/`.

## 13. Evidence

- Entry contract, object mode, target collection and GOT emission:
  `crates/cranelisp-backend/src/module_assembly_tests.rs`.
- Slab stability and bounds: `crates/cranelisp-backend/src/got_slab_tests.rs`.
- Per-member failure attribution: §15.
- Constructors: §2.6.6.
- Per-function artefacts and the disassembly check: §13.1.
- Disassembly by artefact, for overload arms: §13.2.

### 13.1 Per-function artefacts (row PF-1)

In source (`d9f9515a`). Each
module test names its row in a `// spec:` comment. Condition 45 of the
[evidence delta](../../tests/plan/s126-evidence-delta.md#2710-addendum-introspection-of-a-multi-function-compile-and-qualified-disasm-2026-12-03)
is the acceptance cell, owned by `test`.

| Row | Test | Setup, action and observation |
|---|---|---|
| A. Two targets, two entries | `module_assembly_tests.rs::two_targets_in_one_compile_get_their_own_artifacts` | Two bodies of different code size, each at its own slot, compiled in one JIT call with capture on. Precondition: each body compiled alone in a fresh JIT and table gives a different size. Observes exactly two entries, keyed by the two targets; each CLIF has exactly one line beginning `function `; each size equals that body's size alone. It was red first against the joined shape: two headers, and the sum. |
| B. Uncaptured CLIF | `jit/disasm_tests.rs::capture_clif_selects_clif_in_every_entry` | One compile with capture off and one with it on. Off gives `None` in every entry, on gives non-empty `Some` in every entry, and both give a non-zero size. |
| C. Address by mode | `module_assembly_tests.rs::object_mode_gives_every_target_an_entry_without_an_address`, `::jit_mode_records_the_address_its_slot_holds` | Object mode: one entry per target, each with `None` and a non-zero size. JIT mode: each slotted target's address equals the non-null value its slot holds after the call. |
| D. A duplicate target fails | `module_assembly_tests.rs::a_target_passed_twice_fails` | The same target passed twice fails with `CodegenFailed` naming it. Measures §8.1. |
| E. A stale artefact is refused | `jit/disasm_tests.rs::a_stale_artifact_is_refused` | One target, compiled in JIT A, kept alive, and again in JIT B, which republishes the slot. Precondition: the two addresses differ. The first artefact, and an object-mode artefact for the same name, are refused with `SymbolNotCompilable`. Negative leg: the second disassembles to exactly one line whose mnemonic is `ret`. |

- **E's detection proof.** `dev` ran E with the slot comparison removed: the
  stale leg failed because the read succeeded. With the comparison restored,
  E passes. JIT A stays alive so that the planted read is memory-safe and the
  addresses cannot be reused.
- **Migrated tests.** `produce_disasm_returns_nonempty_for_jit_compiled_fn`
  passes its target's entry, and the tests that read CLIF or code size read
  per target through the accessors. A test that inspects a whole batch uses
  the crate-private `joined_clif` in
  `crates/cranelisp-backend/src/test_support.rs`, which joins captured CLIF
  in the order of the targets the test passed, never in map order. Nothing
  joined is public
  ([Principle 05](../arch/principles/05-testability-is-structural.md)).
- **Privacy** has no module row: it is a compile-time fact (§8).
- **The refusal in E names the owner.** It is the binding `seven` in module
  `user`, read as the owner of the artefact's binding target (row PF-2).

### 13.2 Disassembly by artefact (row PF-2)

In source (`d9f9515a`), in
`crates/cranelisp-backend/src/jit/disasm_tests.rs`, each with a `// spec:`
comment naming this section. The fixture is an overloaded
declaration with two arms of different code size, installed with
`install_overloaded_entry` and targeted with `overload_target`, both in
`crates/cranelisp-backend/src/test_support.rs`. The e2e cell for `/disasm :(Fn …) f` on an
overloaded name is `qa`'s to allocate.

| Row | Test | Setup, action and observation |
|---|---|---|
| F. Two arms, two artefacts | `two_overload_arms_both_disassemble` | Both arms compiled in one JIT call. Precondition: the two artefacts' addresses and sizes differ. Observes exactly two entries, keyed by the two `OverloadArm` targets, and each artefact disassembles to a listing whose first address is that artefact's `jit_address()` and which has exactly one `ret`. A read keyed by the owner's name refuses both, because the owner has no callable slot under its name. |
| G. One arm recompiled | `a_recompiled_arms_old_artifact_is_refused` | Both arms compiled in JIT A, kept alive; arm 0 alone compiled again in JIT B, which republishes arm 0's slot. Precondition: arm 0's two addresses differ. Arm 0's JIT A artefact is refused with `SymbolNotCompilable` naming the owner. Negative legs: arm 1's JIT A artefact still disassembles, and arm 0's JIT B artefact disassembles. |

- **Detection proofs.** With the slot comparison removed, G's stale leg fails
  because the read succeeds. With step 1 reading arm 0's slot for every arm,
  F's arm 1 leg and G's arm 1 negative leg fail. JIT A stays alive so that
  the planted reads are memory-safe and addresses cannot be reused.

## 14. Open points

No backend point is open. The address-reuse residual of the disassembly
check (§11.2) is held by rows PF-1 and PF-2, and measuring its reachability
is `qa`'s.

## 15. Failure attribution

When one member of a batch fails, the error names that member's module and
executable label. The attribution is attached at the body loop, where the
identity is in hand, and the original cause and location pass through
unchanged; the helper must not format and re-parse either. A later-member
failure may leave declarations inside the caller-owned, unpublished module,
but it cannot publish a function pointer to the live GOT, so the backend gains
no rollback, retention or transaction responsibility. If row CE-1 is built,
the member is named by its typed `CallableTarget` in place of the module and
label, attached at the same point
([release contract](non-concrete-release-contract.md) §7.2.2).

- **Rejected sources of the identity**, each a second resolver for a fact the
  loop already has: the failing body's callee or punctuation, a "last name"
  side channel, a scan of the requested names or symbol tables, message
  parsing in the backend or the binary, and a new error variant or shared
  carrier to hold it.
- **Out of scope:** a non-body batch error (target collection, declaration,
  the glue fence, GOT emission) is not attributed by the body helper. It is a
  failure of the module, `CompilationError::ModuleFailed`, naming
  `module_path` only (row B15, built at `9bee5930`;
  [release contract](non-concrete-release-contract.md) §7.2.1,
  *Unattributed*).
- **Unit scenarios** (`module_assembly_tests.rs`, through production
  `compile_to_module`): a later member failing after an earlier success is
  attributed to the later member with its original source location, never to
  the cause's callee; reversing the names moves the attribution with the
  failing member; a single-name failure attributes the same way; a non-body
  error stays unattributed; the success control is unchanged; and in JIT mode
  the live GOT values are unchanged after the failure.

## 16. Error contract

Every refusal is a located `CodegenError` or `CompilationError`. None
silently skips a target.

### 16.1 Missing module table

The module path has no symbol table.

### 16.2 Foreign or unsupported target

The target belongs to another module or is not an executable arm of this one.

### 16.3 Empty compilation

The collected target set is empty.

### 16.4 No concrete body

The target is not a concrete body realization, or its body is absent. The
backend has no fallback synthesis: a codegen-reached arm without a body is a
typecheck producer gap. A silent skip would publish no address for a callable
others may call, and a panic would stop the process on a recoverable wiring
error.

## 17. Related designs

- `design/arch/bounded-contexts.md` §3 — boundary and invariants.
- `design/arch/concrete-boundary-type.md` — the concrete typed body.
- `design/arch/backend-keyed-consumer.md` — resolved identity carriers.
- [Per-module GOT](per-module-got.md), [module caching](module-caching.md),
  [executable generation](executable-generation.md),
  [transitive drop glue](transitive-drop-glue.md).

## 18. Intrinsic calls

**Status:** the S126 design for the backend's share of row
[B18](../arch/interfaces.md#the-typed-intrinsics-batch-row-b18) parts 1, 3 and
4, approved by the user on 2026-11-29. It is in source (`d9f9515a`). The trace
family of the same row is [trace codegen](trace-codegen.md) §5. The catalog's
shape and its class derivation are intrinsics'
([intrinsics table](../intrinsics/intrinsics-table.md) §2–§4); this section is
how the backend uses them.

Each intrinsic is declared once, from its catalog row, with the register class
of each parameter and of the result. Every emitted call takes its function id
from that declaration and converts its language words to the declared classes
at the call. Where a runtime entry used to inspect a word to learn something
the backend knew when it emitted the call, the backend now chooses the entry.

| § | Topic |
|---|---|
| 18.1 | One declaration per entry |
| 18.2 | Values at the call |
| 18.3 | The Vec entries: scalar or counted |
| 18.4 | The remaining typed entries |
| 18.5 | The poll leaf is an address |
| 18.6 | Cache and evidence |

### 18.1 One declaration per entry

- **The declaration loop builds each signature from the row's classes**
  (`jit.rs::declare_intrinsics_generic`): `Word` is `I64`, `Float` is `F64`,
  and `Bool` is `I8` with unsigned extension on parameters and on the result,
  so the callee receives 0 or 1 at whatever width its ABI reads.
- **Every call to an intrinsic takes its id from that declaration.** No
  emitting site declares a catalog name. A site reads the declared id back
  from the module by the entry's name (`intrinsic_call::declared`), which
  refuses a name that is undeclared, defined in this module rather than
  imported, or not a call target (the poll leaf).
  Extern primitives are not catalog entries and keep their own path.
  - *Read back by name, not a passed map.* The module's own name table is
    the map the declaration loop built, so the read is a keyed lookup of the
    one declaration and adds no second statement of it
    ([Principle 24](../arch/principles/24-resolve-once.md)). Passing an id
    map instead would thread a parameter through every RC and drop-glue
    helper that already receives the module, for no fact the module lacks.
  - *A miss is a located codegen error*, never a fallback declaration.
  - *Gated diagnostic calls panic on a miss.* The RC-check and RC-stats
    calls are emitted only under their diagnostic switches, from helpers
    that return no error. Every compile declares the catalog before any
    body, so a miss there is a compiler defect, and the helper panics with
    an invariant message (`heap.rs`). Skipping the call instead would leave
    the diagnostic silently absent, an instrument that cannot fire;
    threading an error through every RC helper for a defect that cannot
    come from a program is not worth its cost.
- **Why one site.** A second declaration with a literal signature is a second
  statement of the row's arity and classes
  ([Principle 07](../arch/principles/07-single-source-of-truth.md)).
  - *Structural* for an entry with a `Float` or `Bool` class: Cranelift
    refuses a second declaration of a symbol with a different signature, so
    the stray declaration fails compilation.
  - *Asserted* for an all-word entry, where a matching second declaration
    succeeds silently. *Falsifier:* a `declare_function` of a catalog name
    outside the declaration loop; `review` rejects it.

### 18.2 Values at the call

Language values are 64-bit words. The conversion happens at the call, and the
emitted value representation does not change.

- **`Float` argument:** a bit-cast of the word to `f64`.
- **`Bool` argument:** a comparison of the word against zero, never a
  truncation, so the entry cannot receive a truth value that is neither 0 nor
  1 (intrinsics table §4; a Rust `bool` with another bit pattern is undefined
  behaviour).
- **`Bool` result:** an `I8`. A branch uses it directly; a site that needs a
  language `Bool` word extends it without sign.
- No catalog entry returns a `Float` now. One would bit-cast back to a word.

### 18.3 The Vec entries: scalar or counted

Row B18 part 3 splits the Vec copy and drop entries into a scalar entry and a
counted entry that takes a non-null element function
([intrinsics ownership §2](../intrinsics/ownership-and-disposal.md#2-the-typed-handle-vocabulary)).

- **The element's category chooses the entry.** Every Vec site already
  classifies its element type. `NeverHeap` takes the scalar entry with no
  element function; `AlwaysHeap` and `Mixed` take the counted entry with the
  element type's retain adapter (copy) or canonical release adapter (drop).
- **The choice is one value, not two words.** The backend carries an element
  policy with two variants, scalar and counted, where the counted variant
  holds the element's retain and release adapters. It replaces the function
  pointers that are `iconst 0` for a scalar element and the optional release
  adapter. A counted call without its function cannot be built
  ([Principle 20](../arch/principles/20-model-invariants-by-representation.md)).
- **Sites:**
  - the copy arm of `vec-set`: `vec-set-copy-scalar` or `vec-set-copy-counted`;
  - the copy arm of `vec-push`: `vec-push-copy-scalar` or
    `vec-push-copy-counted`;
  - Vec release (`emit_vec_rc_dec_with_drop`), wherever it is reached:
    `runtime/vec_drop_scalar` or `runtime/vec_drop_counted`;
  - the in-place `vec-set` arm and the robust failure arm release an element
    through the same release adapter ([backend.md](backend.md) §7.2).
- **The copy entries are reached only in range.** The index guard dominates
  both copy-on-write arms, so an entry's in-range precondition holds by
  construction (backend.md §7.2).
- `runtime/vec_new` and `vec-push-grow` change their Rust types only; their
  emission does not change.
- **Order.** This section lands before or with the robust `vec-set` lowering
  (row RP-1).

### 18.4 The remaining typed entries

Row B18 part 4 states handles on six entries. Five keep word classes, so their
emission does not change: `runtime/alloc_string`, `runtime/run_io`,
`cranelisp_ivar_create`, `cranelisp_ivar_spark` and `cranelisp_ivar_force`.

`cranelisp_spark_budget_try_reserve` returns a truth value. The create-gate
branches on the `I8` result directly
([lenient evaluation](lenient-eval.md) §3.6.2).

### 18.5 The poll leaf is an address

`runtime/sleep_pollfn` is not a call target: the `sleep` lowering takes its
address and stores it in a poll node
([intrinsics table §2.2](../intrinsics/intrinsics-table.md#22-address-only-rows-the-runtime-poll-leaf)).

- **The declaration loop holds that row as an address-only handle**, outside
  the map of callable ids. The handle's one operation is taking the address,
  and the `sleep` lowering's own by-name declaration goes.
- This makes "emitted code never calls a poll-leaf row" structural inside the
  crate, short of a by-name re-declaration, which §18.1's falsifier covers. The
  loop identifies the row by its catalog name; it is the only address-only
  row. A second one reopens the question with `arch`, as intrinsics table
  §2.2 states.

### 18.6 Cache and evidence

- **Cache.** Emitted symbols and register classes change, so
  `CACHE_SCHEMA_VERSION` +1. One bump serves this section and
  [trace codegen](trace-codegen.md) §5 when they land in one backend
  change-set, which row B18's build order expects.
- **Module rows `dev` writes, each seen to fail first:**
  - the declared signature of one entry per class combination in use matches
    its row's classes;
  - a by-name all-word declaration of a `Bool`-class entry after the loop is
    refused (the structural leg of §18.1);
  - `Bool` arguments are produced by a comparison: CLIF of a `_bool` trace
    call shows an `icmp` feeding the argument, no `ireduce`;
  - a `Bool` result is used as declared: the create-gate's `brif` takes the
    reserve call's `I8` result directly, with no comparison or extension
    between them (§18.4);
  - a `Vec Int` copy calls the scalar entry, and a `Vec String` copy calls the
    counted entry with a non-null function, each with balanced allocations;
    the same pair for the drop entries;
  - the `sleep` lowering takes the poll leaf's address and no CLIF contains a
    call to it.
- **No backend public item changes**; the backend's `public-api.txt` moves
  +0.

## 19. Direct calls

**Status:** in source (`da9bdb64`), verified 2026-12-16. Its architecture
authority is [keyed consumption](../arch/backend-keyed-consumer.md) §1.3 and
§3. It closes
the wrong-callee face of defect 1075 in this crate
([S127 evidence delta §8.7](../../tests/plan/s127-evidence-delta.md#87-third-intake-tests-delivery-and-the-design-returns)).
Typecheck owns the missed instance itself
([monomorphisation §3.1](../typecheck/monomorphisation.md#31-components)).

**Rule.** A call reaches the function its carrier names, or it is refused.
The recorded storage identity is the only key the call's emission reads
(keyed consumption §1.1, §1.2). The written spelling appears only in an error
message. Neither a lookup by spelling nor a declaration by name can reach a
function the carrier does not name.

### 19.1 The faults it removed

This section describes the source before §19, read at `66561a42`. It stays
because it says what the rules below prevent. Two name-keyed routes let a call
reach a function its carrier did not name.

**The direct-call tail.** `compile_direct_call` (`compiler/apply.rs`) fetches
the carrier's entry once, then tries three arms: a poll-shape platform effect,
a GOT slot and a host-promised primitive. An entry that matches none falls to
a tail that looks up the **written** name in the unit's function map and emits
a direct call.

- **Wrong callee.** Monomorphisation leaves a selected template uninstantiated,
  so the carrier names `m/f`, a template with no slot. Under `--run`, `main`'s
  own `f` is in the unit, so the tail calls it on the vector's address (exit 20,
  where 2 is required). At the REPL that `f` was compiled by an earlier input,
  so the lookup misses (`undefined function: f`). The modes disagree because
  the tail's answer depends on what the unit holds.
- **Or an intrinsic.** The map is seeded with every catalog intrinsic before
  the unit's functions (§6), so the tail can also answer a spelling with an
  intrinsic. Deleting the tail closes both.
- **Not a resolver, still a fallback.** The tail walks no import chain, but it
  answers a keyed miss with a different key, which keyed consumption §1.2
  forbids. It checks neither the carrier's module nor its symbol.
- **No legitimate production reach.** Every target of a unit is a
  `Life::Concrete` arm with a slot (§4), so every call into the unit already
  takes the slot arm. The tail serves only test fixtures that declare a
  callee without settling it (`test_support::insert_user_fn_stub`,
  `compile_defns_in_module`'s declare-only set) and defects. *Asserted;
  falsifier:* an e2e cell turns RED with the §19.2 refusal once the tail is
  gone.

**The module's declaration table.** A unit function is declared in the
Cranelift module under its bare label (§7). A by-name import is declared in the
same namespace (`compile_extern_call`), and Cranelift merges a redeclaration of
an existing name into that function. An import whose name a unit function
already holds is therefore a call to the unit function (keyed consumption
§1.3).

- **Observed by `arch`** (REPL, `66561a42`):
  `(defn discover-tests [v] (primitives/discover-tests v))` calls itself and
  exhausts the stack. The same body named `wrapper-dt` imports the host symbol
  and returns 0.
- **Every by-name function import shares the mechanism, by reading.** The
  host-promised arm, the slotless extern-primitive arm, the vec-op
  fallthrough and the platform direct-extern arm all lower through
  `compile_extern_call`. `qa`'s sweep of the `primitives` functions found only
  `discover-tests` bound inside the unit, and only at the REPL, because that
  primitive is refused outside it
  ([S127 evidence delta §8.8](../../tests/plan/s127-evidence-delta.md#88-fourth-intake-the-1075-chain-a-host-import-by-name-and-two-cells-that-passed)).
  The other arms have no program face found, and the platform arm was not
  probed.
- **The reverse order refuses a legal program (observed, §8.8).** Intrinsics
  are declared as imports before the unit (§3). A unit function labelled
  `vec-push-grow` with the intrinsic's signature is refused under `--run` by
  the intrinsic call's linkage check, and runs at the REPL. With another
  signature, the declaration fails in both modes. No user code ran in the
  intrinsic's place, but the modes disagree.
- **Local names collide with each other (observed, §8.8).** A unit function
  spelled like `f`'s synthesised wrapper name is refused as a duplicate
  definition. It is a refusal, never a wrong call.

### 19.2 The call's arms

The fetched entry's life is a closed sum (`cranelisp_types::Life`). The call
matches it exhaustively, with no wildcard arm, so a new life does not compile
until it decides how a call reaches it.

| Fetched entry | Emission |
|---|---|
| `Concrete`, poll-shape platform effect | poll node over the slot's poll function, as built |
| `Concrete`, any other | GOT-indirect call through the entry's slot, with the platform stamp for an effect, as built (§5.1) |
| `HostPromised` primitive | import by entry key (§12.1), through the §19.4 import declaration |
| `Template` | refused: the recorded callee reached a call with no instance |
| `Declared` | refused: the recorded callee is not settled |
| `Inline` | refused: an inline primitive reached slot dispatch, so its intercept was missed |
| not callable | refused: the recorded callee is not a function |

- **Every refusal is a located codegen error** about the recorded callee. It
  is the call-position twin of the value-position template backstop (keyed
  consumption §7 leg 2). It names the callee as the user wrote it qualified,
  never an instance key
  ([REPL §5.5](../../repl/spec/05-error-presentation.md#55-compiler-stage-diagnostics-name-user-facing-subjects)),
  and states an internal failure, not a user mistake. The exact text is
  `dev`'s.
- **There is no tail.** A tail keyed by storage identity
  (same module, symbol in the unit's map) was considered and rejected. It
  would keep a production branch that only fixtures reach, it would call an
  unsettled entry, and it would emit a direct call into the unit, which §12.2
  forbids.
- **The body compiler holds no function map.** Nothing under `compiler/`
  reads the unit's functions by name, and `CompileContext` carries neither a
  function map nor a per-name arity map (§19.3). `lib.rs` keeps the function
  ids for declaration, GOT data emission and publication.

### 19.3 Paths that shared the tail

Every call path that ends in `compile_direct_call` once reached the tail, and
now takes §19.2's arms:

- **Bare-name application** (`compile_var_apply`): the 1075 subject and its
  arity variant (`Verifier errors`).
- **Trait-method and single-binding signature dispatch**
  (`compile_moded_user_call`): the tail looked up the mangled or owner symbol
  in the unit's map without checking the module.
- **The inline drift arm** (`compile_inline_ring0_call`): when the inline table
  declines a name it lists, the call goes to `compile_direct_call`. A slotless
  carrier then reached the tail by the primitive's spelling. It now takes the
  slot arm or is refused (`Inline` row).
- **The extern-primitive and platform arms** call `compile_direct_call` only
  when the entry has a slot, so they never reached the tail. Their slotless
  arms are imports, which §19.4 covers.

The value position makes three reads, all in
`compiler/control_flow/fn_as_value.rs`, and each uses the carrier:

- **The callable gate** (`is_known_function`) is the keyed read alone. A gate
  that also asked whether the written name is in the unit would pass a
  template because of a local namesake and skip the template backstop (keyed
  consumption §7).
- **The arity** is `arity_at` on the carrier, never a local namesake's.
- **Rule 1 of §12:** a target is in the unit when the carrier's module is the
  compiling module, and its slot is found under the carrier's symbol. A
  missing carrier is refused.

### 19.4 Imports cannot bind a unit function

**Rule.** The names the backend defines in a Cranelift module and the names it
imports are disjoint. Every local name comes from one naming function, and no
two local bodies share a name. An import declaration that resolves to anything
but an import is refused.

- **One naming function, injective across kinds.** One function in
  `compiler/resolution.rs` (keyed consumption §1.4) produces every local
  function name the backend declares. Its input is a closed sum of kinds:
  a unit function's label, and each synthesised body (function-value and
  partial-application wrappers, lambda bodies, spark and continuation bodies,
  the capture, poll-state and Vec glue bodies, and the discharges of
  [transitive drop glue §3.5.2](transitive-drop-glue.md#352-identity-retention-and-the-registry)).
  A shared prefix alone is not enough: a user function spelled like another
  body's name would collide with it.
  - Each name is the marker, then a tag for its kind, then the kind's
    components, each length-prefixed. Decoding is unambiguous whatever a
    label contains, so two distinct inputs never yield one name.
  - The function declaration of §7 and cache restore's symbol read (§10) both
    call it, so they cannot drift.
  - Labels stay what §4 and §7 describe everywhere else, including
    `current_fn_name` and the self-call predicate. Those compare labels and
    storage symbols, never module-level names. Labels are backend-private
    (§7), so no other crate sees the change.
- **Exported glue keeps its name.** Drop glue is exported under the
  types-owned per-module name (§7). That grammar does not begin with the
  marker, so it cannot equal a local name.
- **How we know no import carries the marker.** It depends on who chooses the
  import name.
  - **In-tree names:** catalog intrinsics, primitive keys, the trace accessors
    and `runtime/dealloc` are fixed in source. A census test reads each of
    them and finds no marker.
  - **Platform names:** the platform direct-extern arm imports a name the
    platform author chooses. A symbol name may contain almost any byte, so no
    marker is guaranteed to lie outside it. The import declaration therefore
    refuses a name that carries the marker, before declaring it, with a located
    error naming the import. A platform that used the marker would be
    refused, never bound to a unit function.
  - Together these make disjointness hold for every import that passes
    through the one declaration.
- **One import declaration.** Every by-name function import goes through one
  crate-private declaration. That covers `compile_extern_call`, the curry
  wrapper's import (`fn_as_value.rs`), the drop-glue `dealloc` imports and the
  JIT's imported-function declarations.
  - It refuses a marked name, as above.
  - After declaring, it checks that the declaration's linkage is `Import`, as
    the intrinsic call already does (`intrinsic_call.rs`), and refuses
    otherwise.
  - On a correct build neither check fires. The linkage check is kept because
    it is one comparison. It catches a local name declared without the naming
    function, which the marker alone cannot rule out.
- **Rejected: refusing the clash.** Refusing a unit function whose label
  equals an import name would refuse a legal program: a user may name a
  function `discover-tests`. Rejected: renaming the import, since the host
  symbol's name is fixed by its provider.

*Grade:*

- **Injectivity of local names: structural.** It follows from the encoding,
  given that every local declaration calls the naming function.
- **Disjointness from imports: structural for every import through the one
  declaration.** The in-tree census confirms the in-tree names. The marked-name
  refusal covers names the platform author chooses.
- **"Every declaration goes through the two functions": asserted.**
  Cranelift's `Module` cannot be narrowed to forbid a direct
  `declare_function`. *Falsifier:* a `declare_function` call under `src/` other
  than those two routes, found when `review` re-runs the keyed-consumption §3 grep. The
  linkage check catches a bypassing local that collides with an import.
  A collision between two bypassing locals is caught only by that grep.

### 19.5 Evidence

- **The call (§19.2): structural.** The arms are an
  exhaustive match on the closed `Life` sum and the body compiler holds no
  name-keyed function map. A by-name module declaration is the remaining
  route, and §19.4 holds it.
- **The value position (§19.3): measured.**
- **The names (§19.4): structural for injectivity, and for disjointness
  through the one import declaration. That every declaration takes those
  routes is asserted, and §19.4 names its falsifier.**

Unit cells:

- `compiler/apply/keyed_miss_tests.rs`: a unit compiles a concrete `f` beside
  a caller whose call carrier names a template `m/f` in another module. The
  call is refused, the message names `m/f`, and no direct call to the unit's
  `f` is emitted.
  - Control: the same call with its carrier naming the unit's `f` goes through
    `f`'s slot.
  - Cells for the `Declared`, `Inline` and not-callable arms, one each
    ([Principle 23](../arch/principles/23-tests-mirror-module-composition.md)).
- `fn_as_value/keyed_miss_tests.rs`: the value form of the same pair reaches
  the template backstop, not the GOT refusal. A wrapper for a carrier in
  another module never takes the arity of a same-named unit function.
- **Import capture.** The arms no program was found to reach, each as a
  subject and a renamed control: a slotless extern primitive and a vec-op
  fallthrough. The emitted call is an import of the host symbol, not a call to
  the unit's function. A unit function under each catalog intrinsic name keeps
  the intrinsic's declaration an import.
- **Injective naming.** The naming function, given a unit label spelled
  exactly like a synthesised wrapper's name and one spelled like a lambda
  body's name, returns names distinct from those bodies'. Control: an
  ordinary label. This is a unit cell, not a program, because a program
  fixture must embed another form's byte offsets and would break when its own
  source is edited (§8.8 records the wrapper face, refused at `66561a42`).
- **Import names.** A census over the in-tree import catalog (intrinsics,
  primitive keys, trace accessors, `dealloc`) finds no marker. A planted
  platform name carrying the marker is refused at the import declaration and
  names the import.
- **The linkage check's detection proof.** A local function planted under an
  import's name before the import is declared makes the declaration refuse.
  The negative leg: every import in a normal unit passes.
- **Cache restore.** A unit compiled to an object and restored through cache
  restore publishes every target's address under the reserved spelling.

End to end, for `qa` to allocate:

- The 1075 wrong-callee subject never exits 20, and the arity variant never
  fails with `Verifier errors`. A call whose instance typecheck did not mint is
  refused at the call in every mode; with the instance, each mode exits 2.
- `arch`'s `discover-tests` repro returns 0 at the REPL, with `wrapper-dt`
  as its control. It has no `--run` or `--link` leg, because that primitive is
  refused outside the REPL.
- The three modes are carried by a unit function named after the intrinsic
  `vec-push-grow`, with the intrinsic's signature and with another, beside the
  renamed control `wrapper-ctl`. Each program yields its value with no
  diagnostic, in every mode. The fixture name must be a catalog intrinsic with
  the catalog's first signature, or the cell passes without meeting the
  defect.
- The full suite is the falsifier of §19.1's *no legitimate production
  reach*: an e2e cell RED with the §19.2 refusal refutes it.

### 19.6 Cost and boundary

- **No public item changes.** `CompileContext`, `FnCompiler`, the naming
  function and the import declaration are crate-private, so `public-api.txt`
  moves +0. Labels are not persisted, and no persisted shape changes.
- **`CACHE_SCHEMA_VERSION` covers the object's function symbol names**, which
  cache restore reads (§10). A change to the naming function steps it.
- **A fixture's callee takes the production shape.** A callee that is only
  declared is refused, so each fixture gives its callee a `Concrete` entry
  with a slot, and an executing fixture also publishes that slot, as the
  production entry does (§9.1.3). A fixture that reads a function symbol reads
  it through the naming function.
- **No crate boundary moves.** Typecheck still owns the instance. The backend
  refuses where it would otherwise run the wrong function.
