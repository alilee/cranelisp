# The compilation entry — `compile_to_module`

> **Owner**: `design`, narrow-deployed to `cranelisp-backend`.
> **Status**: current design, verified against source 2026-09-25; §2.6 at
> `441e31ea`, 2026-11-18; §1, §10, §12 and §14 at `1e4b0ce4`, 2026-11-18,
> with §12.1 built at `777412a7`; §12.1 and §15 at `044bd8da`, and §12.2 at
> `39db1bb1`, 2026-11-20. §2.1, §3, §8, §9.1.2, §9.1.3, §11 and §13.1 (row
> PF-1, in its amended shape) verified against the uncommitted S126 Phase 5
> working tree, 2026-12-03. §8, §11 and §13.2 state row PF-2, approved by
> `arch` 2026-12-03 and not yet built.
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

- **no fields** — the value is the bare tag (`iconst`); nothing is allocated,
  preserving the `NULLARY_TAG_THRESHOLD` contract;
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
callee's keyed entry. The data-symbol name is the types-owned
`got_data_symbol_name`; the backend forwards to it and must not re-derive it.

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
uniformly across modules.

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

1. **target in this compilation** — a GOT-indirect call through the
   target's own slot (§12.2);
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
primitives are functions: the IO combinators `bind`, `race`, `select`,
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
- **Partial application.** Of the family, `bind`, `race` and `sconcat` take
  two operands, so only they have a partial face. Before rule 4, the curry
  builtin arm's last resort imported any unlisted builtin by its bare name,
  which resolves against whatever the host process exports rather than
  against an entry. A partial `bind` linked and aborted at run time, and a
  partial `race` panicked the compile worker. Rule 4 removes both faces, and
  the bare-name fallback is gone.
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
  invariant 2). An IO combinator's node takes its owned operands, and a race
  takes both through its branch Vec. The forwarding template therefore stays
  the wrapper body's only RC emission
  ([uniform counting](uniform-counting.md) §3.3).
- **Totality, structural.** Rule 4 is selected by matching the fetched entry's
  life exhaustively. A new slot-less life or host-promised lowering then fails
  to compile until the wrapper decides its rule, instead of reaching rule 5.
  After this, rule 5's refusal is reachable only when a slot-carrying entry
  has lost its slot. That is an internal invariant failure, and its text is
  worded as one rather than naming a carrier
  ([REPL §5.5](../../repl/spec/05-error-presentation.md)).
- **Extent, observed by `qa`** ([evidence delta](../../tests/plan/s124-evidence-delta.md)
  §3.9, REPRO-1063 and REPRO-1063-p). As values, `bind`, `race`, `select`,
  `sleep`, `nanos`, `name`, `sconcat` and `discover-tests` are refused at
  rule 5. The other three Trace accessors are refused by source reading only.
  A partial `(bind io)` compiles, links and aborts on a misaligned pointer in
  `--run`, the REPL and the linked executable. A partial `(race a)` panics the
  compile worker. `quote-sexp` carries a slot, so it is outside this family
  and works as a value.
- **Not covered.** The direct call's unrecognised-builtin arm
  (`compile_platform_or_direct_extern_call`) keeps its by-name extern
  fallback, and no program is known to reach it. A host promise that int
  fails to keep still panics at finalisation instead of returning a located
  error. Neither has been observed. The trigger for designing either is a
  program that reaches it.
- **Falsifier.** The design is falsified if any REPRO-1063 or REPRO-1063-p
  leg fails with rule 4 built. It is also falsified if a value use or partial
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
- **Not a second site.** The direct-application tail in `compiler/apply.rs`
  is reached only for an entry with no slot.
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

Built with the change, in the uncommitted S126 Phase 5 working tree. Each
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
- **Row PF-2 migrates these tests.** Every `produce_disasm` call drops its
  `fq` argument. E keeps its assertion that the refusal names the
  binding `seven` in module `user`, now read as the owner of the artefact's
  binding target.

### 13.2 Disassembly by artefact (row PF-2)

Owed by `dev`(backend) with the change-set, in
`crates/cranelisp-backend/src/jit/disasm_tests.rs`, each with a `// spec:`
comment naming this section. Not built. The fixture is an overloaded
declaration with two arms of different code size, installed with
`install_overloaded_entry` and targeted with `overload_target`, both in
`crates/cranelisp-backend/src/test_support.rs`. The e2e cell for `/disasm :(Fn …) f` on an
overloaded name is `qa`'s to allocate.

| Row | Test | Setup, action and observation |
|---|---|---|
| F. Two arms, two artefacts | `two_overload_arms_both_disassemble` | Both arms compiled in one JIT call. Precondition: the two artefacts' addresses and sizes differ. Observes exactly two entries, keyed by the two `OverloadArm` targets, and each artefact disassembles to a listing whose first address is that artefact's `jit_address()` and which has exactly one `ret`. Red first against today's read, which refuses both because the owner has no callable slot under its name. |
| G. One arm recompiled | `a_recompiled_arms_old_artifact_is_refused` | Both arms compiled in JIT A, kept alive; arm 0 alone compiled again in JIT B, which republishes arm 0's slot. Precondition: arm 0's two addresses differ. Arm 0's JIT A artefact is refused with `SymbolNotCompilable` naming the owner. Negative legs: arm 1's JIT A artefact still disassembles, and arm 0's JIT B artefact disassembles. |

- **Detection proofs.** `dev` runs G with the slot comparison removed: the
  stale leg must fail because the read succeeds. `dev` runs F and G with step
  1 planted to read arm 0's slot for every arm: F's arm 1 leg and G's arm 1
  negative leg must fail. Both plants are reverted and the tests pass. JIT A
  stays alive so that the planted reads are memory-safe and addresses cannot
  be reused.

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
no rollback, retention or transaction responsibility.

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
4, approved by the user on 2026-11-29. It is in the uncommitted S126 Phase 5
working tree (2026-12-01). The trace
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
