# Platform — master design

`crates/cranelisp-platform/` — the shared interface contract between the
cranelisp host binary and every platform DLL. Both sides depend on this crate;
that is its purpose. It owns the C-ABI types, the safe wrappers that present
them in Rust, the layout constants both sides agree on, the macro a DLL uses to
publish its manifest, the parser for the generated schema artifact, and the
marshalling helpers that keep RC discipline correct across the boundary.

**This document carries the crate's shape and its invariants.** Per-item public
truth is the source rustdoc plus `public-api.txt`; this document does not
re-derive an item list, a file census or a line count. Counts are not design
invariants and predictably decay.

**Subordinate documents:** `platform-dlls.md` (authoring and loading mechanics),
`poll-leaf-authoring.md` (the poll-shape contract), `adt-marker-binding.md` (the
marker mechanism decision).

**Status: current at ABI 14.** The source matches this document except for one
narrowing, recorded where it applies (§6.1).

Three choices here are `arch`'s
([rows SR-3a to SR-3c](../arch/interfaces.md#the-platform-wrapper-at-abi-14-rows-sr-3a-to-sr-3c)):
`construct` builds only a value of its type (SR-3a, §4.5); the block floor and
the case's numbering are ABI-governed (SR-3b, §4.3); an embedded schema that
does not parse is not installed (SR-3c, §6.2).

---

## 1. Bounded context

Per `design/arch/bounded-contexts.md` §5, platform is the **shared interface
contract crate**. It owns no session-coordinated state and no cadence: it spawns
no thread, runs no state machine, and makes no scheduling decision.

**Owns**

- **ABI value wrappers** — the `CLType` trait and `CLInt`/`CLBool`/`CLFloat`/
  `CLString`, `CLIO<T>`, `CLOwned<T>`, the `CLHeap` trait.
- **ADT marshalling** — `CLAdt<T>` and its tag-or-block view
  (`CLAdtView<T>`, `CLAdtBlock<T>`), decided by the type's case in the
  embedded schema; the `CLAdtType` marker trait,
  `CLTypeWitness`/`ExpectedFieldType`, and name-keyed field access over the
  same schema.
- **C-ABI contract types** — `PlatformManifest`, `PlatformFn`, `HostCallbacks`,
  `EffectOutcome`, all `#[repr(C)]`, and `PlatformManifestEntry`, the one
  statement of the entry point's type.
- **Host-reactor C-ABI** — `HostCtx`, `Waker`, `WakerVTable`, `PollFn`, plus the
  `cranelisp_types` re-exports they need. Core and ungated.
- **Layout constants** — `ABI_VERSION`, the `IO_TAG_*` family, `HEAP_HEADER_SIZE`,
  `STRING_HEADER_BYTES`, and the payload offsets in §4.
- **The DLL-author macro** — `declare_platform!`, the single writer of a
  platform's exports (its ABI stamp, GOT, manifest entry and, with a schema, its
  layout hash; §4.7), plus the const scanners it depends on.
- **The schema parser** — a small S-expression reader over the compiler-generated
  `/platform-schema` artifact, total and frontend-independent (Principle 3).
- **Leaf-author ergonomics** — the `poll_support` scaffolds.
- **Per-DLL globals set at DLL load** — one slot per host heap entry
  (`GLOBAL_ALLOC`, `GLOBAL_ALLOC_WITH_TAG` and the free and release slots of
  §4.6) and the schema `OnceLock` (`GLOBAL_SCHEMA`), bounded by the no-unload
  invariant ([bounded contexts §5](../arch/bounded-contexts.md#5-platform-cratescranelisp-platform)
  invariant 6).

**Does not own**

| Concern | Owner |
|---|---|
| DLL discovery, `dlopen`, ABI-version refusal, retention, lifecycle | `src/` (int) |
| Type-signature parsing into the typecheck vocabulary | `src/` (int) — keeps this crate free of a typecheck dependency |
| The IO trampoline, the reactor, teardown, the permit pool | `cranelisp-intrinsics` |
| Scheduling decisions | the trampoline, off the manifest facts int lifts |
| Platform-fn dispatch state | the host's `GotTable`, which wraps the DLL's exported GOT in place |
| IO semantics | `spec/10-io.md` |
| Per-DLL platform implementations | the DLL crates themselves |

**Crossing outward**: the C-ABI types, the wrappers, the constants and the
macro, to host and DLL alike. **Inward**: `SchedulingClass`, `HeapHeader` from
`cranelisp-types`. **Re-exported** under Principle 15's external-audience
exception: `SchedulingClass` and `PlatformError`, because an out-of-tree DLL
author depends only on this crate and has no other reason to learn about
`cranelisp-types`. This is the only crate in the workspace that exercises that
exception.

---

## 2. Public surface

The facade *is* the source rustdoc — the standalone facade document retired at
S71, the third instance of that pattern. The shape:

- **Marshalling layer.** The four primitive wrappers and `CLAdt<T>` implement
  `CLType`; `CLIO<T>` does not. What that exclusion guarantees, and what it does
  not, is stated once, in the `CLType` and `CLIO` rustdoc. `CLHeap: CLType +
  Copy` marks the RC-participating subset: `CLString` and `CLAdt<T>`.
- **The ADT view.** A `CLAdt<T>` word is a tag or a block's base, and
  `view()` says which, from the case the schema records for `T`; only the
  block offers field reads (§4.5).
- **Ownership vocabulary.** `CLHeap::own(&self)` increments (a borrowed read
  becomes an owned reference); `CLHeap::into_owned_consuming(self)` does not (a
  transferred reference becomes the `CLOwned`'s). `CLOwned<T>` decrements on
  drop. `CLOwned::into_raw(self)` is the inverse of `into_owned_consuming`: it
  gives up the wrapper without releasing, so the returned word carries the
  reference, as a value handed back to the program must.
- **Manifest layer.** `PlatformManifest` + `PlatformFn` + `HostCallbacks` +
  `EffectOutcome`, layout-stable contracts governed by `ABI_VERSION`.
  `manifest_to_descriptors` is the host-side conversion into the owned,
  UTF-8-validated `OwnedPlatformFnDescriptor`.
- **Author macro.** `declare_platform!`, in two arms — with an embedded schema
  and without.
- **Schema layer.** `Schema`/`TypeShape`/`Ctor`/`Field`/`FieldType` and the
  parser.
- **Poll layer.** The host-reactor contract types and the `poll_support`
  scaffolds.

Drift between facade and implementation is `cargo-public-api`'s job against
`public-api.txt`, and `review`'s per-change audit. It is not this document's.

---

## 3. Internal shape

Six cohesive modules, each one concern:

| Module | Concern |
|---|---|
| `lib.rs` | the wrapper family, the `#[repr(C)]` contract types, the constants, `HostContext`, `manifest_to_descriptors` |
| `declare.rs` | `declare_platform!` and the const scanners over the embedded artifact |
| `schema.rs` | the generated-artifact parser and its lookups |
| `adt.rs` | `CLAdt<T>`, the witness machinery, `GLOBAL_SCHEMA`, name→offset resolution |
| `concurrency.rs` | the host-reactor C-ABI — pure `#[repr(C)]` shape, with layout-stability pins |
| `poll_support.rs` | leaf-author ergonomics |

The crate has two *faces* — host and DLL — compiled from the same source. Each
loaded DLL gets its own copy of the per-DLL globals, because it is a separate
compilation unit; `HostContext::init` runs inside each DLL's manifest entry
point, and the host calls `manifest_to_descriptors` to read what that DLL
exposes.

Unsafe work is concentrated at the ABI and heap-wrapper seams and carries
explicit safety contracts. There is no internal cadence and no second path for
anything: one manifest type, one entry type, one macro, one GOT export, one
schema parser, one host-callback builder, one host function through which both
loaders enter a platform (§4.3), and one decrement (§4.6).

---

## 4. The ABI

Per spec §10.10.1 every value crosses the boundary as a single `i64`.

| Cranelisp type | `i64` interpretation | Wrapper |
|---|---|---|
| `Int` | the value | `CLInt` |
| `Bool` | 0 / 1 | `CLBool` |
| `Float` | `f64::to_ne_bytes` reinterpreted | `CLFloat` |
| `String` | base pointer to a heap allocation | `CLString` |
| ADT | a tag or the base pointer of a tagged heap block, as the type's case says (§4.5) | `CLAdt<T>` |
| `IO a` | base pointer to a heap IO node | `CLIO<T>` |

`Fn a b` has no row and will not gain one: there is **no closure-callback
capability across this boundary** (bounded contexts §5 invariant 3).

### 4.1 IO node layout

Every node is `[header (16 bytes) | tag | fields…]`. The constructors return the
**base** pointer, not the payload pointer, because the trampoline reads the tag
at `base + HEAP_HEADER_SIZE`.

| Constant | Tag | Payload | Fields | Constructed by |
|---|---:|---:|---|---|
| `IO_TAG_PURE` | 0 | **24** | `[tag, payload, payload_glue]` — glue at `IO_PURE_GLUE_OFFSET` (payload+16, base+32) | backend, and `CLIO::pure` in a DLL |
| `IO_TAG_EFFECT` | 1 | 40 | `[tag, thunk_ptr, resource_token, fn_name, capacity]` at payload offsets 0/8/16/24/32 | `CLIO::effect*` in a DLL |
| `IO_TAG_BIND` | 2 | — | `[tag, inner, cont]` | host |
| `IO_TAG_PAR` | 3 | — | `[tag, count, branch_0…]` | host |
| `IO_TAG_EFFECT_POLL` | 4 | — | `[tag, state_closure]` | backend |
| `IO_TAG_LAUNCH` | 5 | — | `[tag, sub-tree \| 0 sentinel]` | host |
| `IO_TAG_SELECT` | 6 | — | `[tag, branch carrier]` | host |

**The `Pure` payload-glue word** says what field 0 owes: `0 = Scalar` (nothing)
or `Owned(glue)`, the canonical `drop<T>` for the payload's concrete type. `1` is
reserved and emitted by nothing; it is not a platform tag, field or public
constant. The payload stays at field 0.

**Two writers, both before publication — the write authority at this seam.** A
DLL cannot supply a real glue address: those are host-process, per-concrete-type
values, and `HostCallbacks` has no channel to fetch one and will not gain one
(bounded contexts §5 invariant 3). The authority is therefore split:

| Stage | Who | What |
|---|---|---|
| **Initialise** | the DLL, in `CLIO::pure` | while the fresh node is exclusively owned and unpublished, writes the `0` sentinel and nothing else |
| **Stamp/adopt** | the backend | while the node remains exclusively owned and unpublished, writes `0` or the payload type's canonical `drop<T>`; at construction for a host-built node, and at the ABI crossing for a DLL-built one (§4.4) |

Nothing writes either word after publication. Forcing reads the word and mints
the consumer's reference, so one node may be forced any number of times, and
teardown discharges `Owned(glue)` once. That rule, and the handling of the
reserved `1`, are `intrinsics`' (`design/intrinsics/ownership-and-disposal.md`
§6.1); platform code implements no part of it.

The DLL's `0` is therefore not a claim about ownership: it is an initial value the
crossing replaces, exactly as the `Effect` node's null `fn_name` already is.

**Effect-node offsets are append-only.** Every widening so far appended;
nothing has ever moved. `fn_name` is initialised null by the DLL and stamped by
the host under the tag licence of §4.4, so an unstamped node degrades to
`"<unknown>"` rather than crashing.

### 4.2 Effect forcing

An `Effect` node is a reusable IO value: a program may force one node any
number of times, sequentially or from concurrent `Par` branches. The thunk is
therefore **repeatable and borrowed**, and its lifetime is the node's. The
approved surface is `arch`'s (`design/arch/total-concreteness.md` §3.4,
"`Effect` public-API delta"); this section is its interior.

**Ownership.** The node's `thunk_ptr` word is the sole owner of one heap thunk:
a double box (the outer box makes a thin pointer from the trait object) around
the DLL-built wrapper closure, which owns the author's closure and every
capture. One private type names that stored shape, and the constructor, the
force and the drop all use it, so the three cannot disagree about what the word
points to. The box carries no count of its own; the node's reference count
already covers every lane still able to force it.

| Operation | Who | What happens to the thunk |
|---|---|---|
| construct | `CLIO::effect*`, in the DLL | boxes the wrapper; writes its pointer into the fresh node |
| force | `call_effect_thunk`, host, any number of times, possibly concurrently | calls the wrapper through a shared reference; nothing is moved or freed |
| discharge | `drop_effect_thunk`, host, exactly once | reclaims and drops the box, running the capture destructors |

The author closure's bound, `Fn() -> CL + Send + Sync + 'static`, is what makes
this sound without a lock: `Fn` permits calls through a shared reference,
`Sync` permits two branches to make them at once, and `Send` permits the box to
be built on one thread and discharged on whichever thread releases the node.
The compiler rejects a capture that cannot meet them; the surface adds no
runtime check and no per-node lock (Principle 20).

**The wrapper, per force.** It calls the author closure by reference under
`catch_unwind`, converting a panic into an `EffectOutcome` fault. That catch
is fault *transport*, not application recovery: it exists so the unwind stops
inside the DLL's own panic runtime (below) and the cause crosses as a value the
host can attribute. The host does not resume: intrinsics' force guard hands a
faulted outcome — or a hardware trap its signal guard intercepts — to the
process terminator, which reports the fault against the effect's name and
ends the process (`design/arch/bounded-contexts.md` §4b (invariant 14);
`spec/12-runtime.md` §12.7.6). No later force of a faulted node is part of
the contract, and the closure's survival of the catch is a property of the
wrapper, not a retry path. Clean forces repeat freely, as the table states.

**Discharge and capture-destructor containment.** Capture destructors run at
discharge, outside the per-force catch, and a DLL-originated unwind must
never reach host frames. The wrapper therefore holds the author closure in a
private containment holder whose destructor drops the closure under
`catch_unwind`. The holder is instantiated inside the generic constructor, so
its destructor — reached through the trait object's drop entry — is
monomorphised into the DLL and caught by the DLL's own runtime; unwinding drop
glue still drops the remaining captures. The caught payload is leaked rather
than dropped, so a payload whose own destructor panics cannot escape either;
that leak is bounded like the fault-cause bytes (bounded contexts §5 invariant
6). Nothing is reported to the host: the effect's result has already been
delivered, there is no outcome channel at discharge, and `HostCallbacks` carries
the heap's entries and will not gain a reporting one (bounded contexts §5
invariant 3). The DLL's panic hook has already printed the message. What the
panicking destructor failed to release stays leaked.

*Grade: asserted, with a named falsifier — not structural.* Building the holder
outside the generic constructor still compiles, and the platform unit test runs
in one panic runtime, so it proves the holder catches but not that the catch
runs on the DLL's side of a cdylib boundary. The falsifier is a real platform
DLL whose `Effect` capture panics in its destructor: discharge must leave the
host running with the DLL's panic message, not abort. The force path has that
measurement (`platforms/boom`) of its catch running DLL-side; discharge does
not. Whether a fixture earns its cost is `qa`'s decision.

Aborting was rejected when the force path recovered from the same failure.
Since the force path now ends the process on a fault (§1.6 of the S123
contract), that comparison no longer supports the containment policy; the
policy itself is unchanged here, and whether discharge should instead
terminate is an open question routed to `arch` and `intrinsics`, which own the
termination contract and teardown. A host-side catch is impossible either way,
for the reason below.

The panic catch is **DLL-local** on both paths, and that is the only sound
arrangement: a platform cdylib statically links its own panic runtime, so a
host-side `catch_unwind` would see a DLL-originated unwind as a foreign
exception and abort, and `extern "C-unwind"` cannot bridge two panic runtimes.
The catch is monomorphised into the DLL at the `CLIO::effect*` call site, and a
force fault crosses as a value. The host's `call_effect_thunk` only forwards it.

**Allocator pairing.** The boxes are allocated by the DLL's Rust global
allocator and freed host-side. This holds because both sides use the default
system allocator. *Asserted, with a named falsifier:* a `#[global_allocator]` in the host binary or in any platform
DLL breaks the pairing.

**Consciously unprotected.** A hardware trap inside a capture destructor is not
recovered: the host's signal guard covers the force, and discharge runs during
teardown. Known captures are `i64`s and `CLOwned`, whose destructor is a host
reference decrement. *Trigger:* a platform whose captures own foreign resources
with destructors that can trap. That trigger returns the question to
`intrinsics`, which owns teardown and the guard.

### 4.3 Version discipline

`ABI_VERSION` is the single host↔DLL compatibility gate (Principle 14). None of
the `#[repr(C)]` or `#[repr(transparent)]` boundary types carries
`#[non_exhaustive]`: their absence is the signal that they are *layout*
contracts, not source contracts. A `#[non_exhaustive] #[repr(C)]` pair would
actively mislead, because the JIT-emitted code and the DLL read these structs by
hard-coded byte offsets — adding a field is source-compatible in Rust and
binary-breaking here.

The governing property, which the bump-rule enumeration in `ABI_VERSION`'s
rustdoc states:

> **A node layout is ABI-governed iff a DLL constructs or reads that node.**

So `Pure` and `Effect` are governed — `CLIO::*` builds them inside the DLL — and
`EffectPoll`/`Launch`/`Select` are not, because they are host-built and
host-interpreted and never cross the boundary. A change to what a word denotes
is governed even when no offset moves, as the repeatable `Effect` thunk was. So
is any constant a platform compiles in that fixes a shared layout or the meaning
of a crossing word: for example `GOT_TABLE_SIZE`, which sizes the exported table
the host wraps in place, and the tag bound that `SumRepr::classify` reads for
the ADT view (§4.5), although `cranelisp-types` keeps the bound private. So is
the numbering the case's codes take in the schema, which a platform compiles in
through `SumRepr::from_code`. The inline policy is not: a platform compiles in
none, because it reads each type's case from its schema, and a changed case
changes the schema's text and hash
([row SR-3b](../arch/interfaces.md#the-platform-wrapper-at-abi-14-rows-sr-3a-to-sr-3c)).
The floor is the one of these the layout hash cannot see, so the crate's tests
pin `SumRepr::TagOrBlock.tag_bound()` to its literal value beside the
`ABI_VERSION` pin, with a message naming the step; a change to the floor fails
that pin until the version steps with it. The enumerated bump rules and the per-version history are the
`ABI_VERSION` rustdoc's alone.

**The stamp is read before anything is exchanged** (row VA-1). Each platform
exports the `ABI_VERSION` it was built with as data (§4.7). A loader reads those
four bytes first and refuses a platform whose stamp is absent or different;
only on a match does the host build its callbacks and call the entry. Both
loaders, the compiler's and the linked executable's start, do this through one
host function, intrinsics' `load_platform_manifest`, so neither can call the
entry first: the check and the call are one function. The manifest carries no
copy of the version, because it does not exist until the version is settled.

The refusal is a safety property, not bookkeeping. A mismatched platform's
entry would read a `HostCallbacks` of another length and write a
`PlatformManifest` of another size into the host's storage, and a stale-layout
node read by a current host can produce a garbage word that the teardown walker
would call as a function pointer. A refused platform contributes nothing. A
different stamp is `PlatformError::AbiVersionMismatch`; an absent one is a load
failure whose guidance is to rebuild, which is how every platform built at ABI 12
or earlier is refused. There is one ABI and no accepted range
([platform interface §6.8.0](../arch/platform-interface.md#680-one-platform-abi)).

**What the stamp does not cover.** Opening a dynamic library runs its
initialisers before any symbol is read. The stamp aligns layouts between
cooperating builds; it is not a defence against a hostile library.

**The refusal fixture.** One dependency-free fixture stands for refusal, in two
platforms under `platforms/abi-refusal/`
([evidence delta §6.1](../../tests/plan/s128-evidence-delta.md#61-fixtures)).
Neither depends on this crate or declares a manifest type; each exports its
entry symbol, whose body writes a sentinel and exits, so a test shows the entry
was never called. A third platform beside them, the compatible control, is an
ordinary `declare_platform!` platform of the same name.

- *The newer-stamp platform* also exports the stamp symbol holding the literal
  999. The literal is above any version the project will reach and is never
  computed from `ABI_VERSION`, since computing it would make the fixture track
  the host and stop being a mismatch. No bump re-points it, so a bump carries no
  fixture obligation.
- *The unstamped platform* exports no stamp. It stands for every platform built
  at ABI 12 or earlier.

Packaging, names and the cells are `test`'s and `qa`'s; this crate fixes only
that the fixture shares nothing with it, so no change here can make it compile
or load differently.

### 4.4 Post-call stamps are tag-licensed

The host stamps a returned IO node after a platform call, and **the stamp is
selected by the returned node's tag, never by the callee's kind**: `IO_TAG_EFFECT`
takes the FQ fn-name pointer at base+40, `IO_TAG_PURE` takes the payload-glue word
at base+32 (valid at ABI ≥ 10 only), and any other tag takes no write at all.

The Pure arm is what closes the DLL's inability to name a glue address. The
backend knows the payload's concrete type from the platform entry's
`(Fn […] (IO T))` scheme — concrete by §5, *Concrete signatures* — and adopts
the node at the crossing with the same canonical `drop<T>` every release site
calls. No second release identity is minted, and no DLL-minted `Pure` escapes the
seam inside another node, because none of the crate's typed constructors accepts
an IO node as a payload (the `CLType` rustdoc states what that does and does not
guarantee).

A stamp selected by the call target's *kind* would store the fn-name at base+40
in a `Pure` node, out of bounds; selection by tag is what rules that out. The
rule of record is `arch`'s (`design/arch/total-concreteness.md` §3.4, "the platform-return
seam"; register row R19 in `design/arch/safety-invariants.md` §4). This crate owns
the layout, the constant, the compile-time pin that fixes `HEAP_HEADER_SIZE +
IO_PURE_GLUE_OFFSET` at absolute byte 32, and the version gate that makes the
Pure arm's offset true — and owns no part of the emission. The backend owns its
independent absolute-offset pin and the tag-dispatched emission.

### 4.5 ADT words: a tag or a block

An ADT value crosses as one word, and the word is a tag or the base of a tagged
heap block ([spec §12.1.4](../../spec/12-runtime.md#1214-algebraic-data-types)).
Which one is not written in the word. It is decided by the type's *case*, one
value of `cranelisp-types`' `SumRepr` derived from the type's constructors and
one private policy ([S129 review §2](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/s129-architecture-review.md#2-the-representation)):

| Case | Every word of the type is | `view()` answers |
|---|---|---|
| `Tags` | a tag | `Tag(tag)` |
| `Blocks` | a block's base; a field-less constructor is a block with no fields | `Block(block)` |
| `TagOrBlock` | a tag for a field-less constructor, a block otherwise; the case's `classify` separates them | either |

A constructor with fields is a block in every case. Emitted code, the host's
generated releases and intrinsics ask the same value; this crate reads it from
the schema and asks it nothing else.

**The case travels in the schema.** The schema generator writes each type's
case into the type's entry as the code `SumRepr::code` gives, and the parser
turns it back with `SumRepr::from_code` (§6.2). The layout hash is computed over
that text, so a schema generated under another policy, or from a table whose
case differs, has another hash and is refused at load like any stale schema
(§6). The platform therefore holds no policy: nothing compiled into it says
which types keep their field-less constructors as tags. What it does compile in
is the tag bound inside `classify`, which is ABI-governed (§4.3).

- *Rejected: the platform derives the case from the schema's constructor list.*
  The derivation needs the policy, so the platform would compile one in, and a
  host and a platform built under different policies would read one word two
  ways with the same hash.
- *Rejected: the marker carries the case,* as a constant `adts:` would write
  from the artifact. It adds an item to `CLAdtType`, a second carrier of a fact
  the schema already holds, and a hand-written marker could state it wrongly.

**The view looks the case up and classifies.** `view()` finds `T::TYPE_NAME`'s
case in the embedded schema and answers from it. Under `Tags` every word is a
tag and the view reads no memory; under `Blocks` every word is a block; under
`TagOrBlock` it asks the case's `classify`, the one comparison this crate makes
and one it does not restate
([Principle 07](../arch/principles/07-single-source-of-truth.md)). A word the
case calls a tag becomes `Tag(u32)`, the width the schema and the block give a
tag. A word too wide for that is not a value a program holds; the view refuses
it rather than truncating it to some other constructor's tag.

`CLAdtView::Tag` means *a value held as a tag*, not *a field-less variant*.
The two differ only for a `Blocks` type that has a field-less constructor,
whose values view as blocks with no fields; and they agree on every type whose
field-less tags fit the policy, which includes every type an in-repo platform
handles.

**The wrapper's type carries both cases** (row TB-1). `CLAdt<T>` holds the word,
and `view()` is the one place it is classed. A `CLAdtBlock<T>` exists only
inside that answer: its fields are private, it has no public constructor, and it
is not a `CLType`, so it cannot cross as a value or be read as a field. The field
readers live on the block alone, so a field read on a tag has no receiver and
does not compile
([Principle 20](../arch/principles/20-model-invariants-by-representation.md)).
What works on either case stays on `CLAdt<T>`, and each decides through the
view:

| Operation | On a tag | On a block |
|---|---|---|
| `read_tag` | the word itself | the `u32` at payload+0 |
| `inc_rc` / `dec_rc` | nothing: a tag is not counted | the count at base+8; the last decrement releases (§4.6) |
| `construct(tag, fields)` | a field-less constructor, and the case keeps field-less constructors as tags: returns the tag, never calls the host | a constructor with fields, or a field-less one in a `Blocks` type: one `alloc_with_tag` call, below |
| `from_raw` | takes the word | takes the word |

**`construct` builds only a value of its type** (row SR-3a). It finds `tag`
among `T`'s constructors in the schema and refuses, with a panic naming the
tag, the count given and the type, unless that constructor's field count equals
`fields.len()`. One check covers both paths and a tag that names no constructor.
For a count of zero the case's `fieldless_is_tag` then says whether the value
is the tag or a block with no fields. Under `TagOrBlock` every field-less
constructor's tag is below the bound by the case's derivation, so a value built
this way reads back as what it is. With fields, the check keeps the block's size equal to what the
host's release for `T` reads for that constructor: fewer fields would be read
past the block's end at release, and more would leak their references. A block
with no fields is the block below with a field count of zero, and the host's
release for `T` frees it.

The check does not type the fields: they are untyped words, and a word of the
wrong type in the right position still builds. The marker extension in §8 is
where that would be answered.

**Every `CLAdt` operation needs its type in the schema.** `from_raw` and
`to_raw` read nothing; every other operation above, a block's field reads, and
the drop of a `CLOwned<CLAdt<T>>` look `T::TYPE_NAME` up. A platform that
handles an ADT must therefore embed its schema, and each marker's key must be
an entry of it. A miss **aborts the process**, wherever it is first met: in a
blocking thunk, in a poll leaf, or in a capture's drop at discharge, where an
unwinding panic would be contained and the value leaked (§4.2). A miss has two
causes, and one ending:

| Cause | The report's message names | Remedy in the message |
|---|---|---|
| *No schema installed*: the platform embeds none, or its embedded text did not parse (§6.2) | the marker's key, and that no schema is installed | regenerate the artifact with `/platform-schema <name>`, embed it with the `schema:` arm, and rebuild |
| *A key the installed schema lacks*: a hand-written marker whose key is not an entry | the marker's key and the schema's keys | copy the key from the artifact exactly |

**The ending, exactly.** The miss is reported by a panic inside a crate-private
`extern "C"` function, the mechanism of the uninstalled-host fallbacks (§4.6),
so it cannot unwind and the Rust runtime aborts. For both causes:

- The process is killed by `SIGABRT`; it has no exit status.
- Standard error carries the platform's panic report, which is several lines:
  the runtime's framing (the panicking thread and location, the backtrace
  note and the non-unwinding abort notice) around the message. The message is
  one line, and exactly one line of the report contains the marker's key. The
  framing is the Rust runtime's and is not part of this contract; a check
  should match the message line, not count lines.
- Nothing reaches stdout from the ending, and no host terminator runs.

This differs on purpose from the host's ending for an unknown key at release,
which is status 1 and one line from intrinsics' terminator. The platform has
no channel to that terminator (bounded contexts §5 invariant 3), and a second
terminator inside the crate that writes one line and exits would duplicate the
host's one report (§5, *Attributed faults*;
[bounded contexts §4b](../arch/bounded-contexts.md) invariant 14). The host's ending remains
reachable for a key the installed schema holds and the host does not register,
for example in a stale schema the REPL has loaded with its warning (§6.2). A
marker absent from the schema now meets the platform's ending first:
`tests/s127_platform_adt_boundary.rs::unknown_release_key_ends_the_process`,
whose `probe/Ghost` value is dropped at discharge, observes `SIGABRT` and a
message line naming `probe/Ghost`, no longer status 1 and one line.

- A macro-written marker cannot miss: `adts:` checks its key against the
  artifact at build time (§6).
- A marker passed as a field witness cannot miss either: the witness compares
  it with the declared field type, and the schema is the transitive closure of
  the types a platform reaches, so the field's type is an entry.
- *Measured at `43a34ad3`, by source search over every `declare_platform!`
  platform:* the three in-repo platforms that name `CLAdt`, under
  `platforms/adt-probe`, `platforms/shapes` and `exemplar/platforms/web`, all
  embed a schema. Every marker key is an entry of its platform's schema except
  `probe/Ghost`, which `adt-probe` leaves out on purpose to reach the host's
  unknown-key ending; under this design that cell meets the platform's ending
  first, at the captured value's drop. Two unit tests outside a platform build
  `CLAdt` values
  with no schema installed: this crate's release seam tests and intrinsics'
  platform-host cell 2.

**A view costs a schema lookup.** It was one comparison; it is now one
key lookup in the parsed schema, then the case. The view is not cached per
type: a generic static is not expressible, and a cache keyed by the marker's
type identity is itself a lookup of the same cost. The trigger for a cache is
a profile of a platform workload in which the lookup is material.

`own_field` hands back a `CLOwned` of a field that may itself be a tag; its
increment and decrement then do nothing, which is why the count operations
belong to `CLAdt<T>` and consult the view rather than the block.

A product's author still writes the tag arm of the view, which is unreachable for
a `Blocks` type. Removing it is the marker extension in §8.

- *Rejected: a tag-or-block test inside one-case methods.* It stops the crash
  but leaves a field read on a tag as a runtime refusal
  ([platform interface §5.6](../arch/platform-interface.md#56-the-calling-convention-and-the-value-encodings)).
  A helper that returns the block or panics is the same refusal under another
  name.
- *Rejected: the host converts at the crossing.* It gives a value a second
  representation and cannot reach a field-less variant held in a field of the
  value that crosses
  ([platform interface §5.6](../arch/platform-interface.md#56-the-calling-convention-and-the-value-encodings)).

**The block.** A block is the one heap shape a DLL *asks the host to build*
rather than building itself. `CLAdt::<T>::construct` with fields, or with none
in a `Blocks` type, calls the `alloc_with_tag` host callback, which allocates
`HEAP_HEADER_SIZE + 8 + 8 × field_count` bytes, writes the header, writes the
variant tag as a `u32` at payload+0 (four bytes of pad follow, so fields stay
8-byte aligned), writes the `i64` fields from payload+8 upward, and returns the
**alloc base** pointer. A field count of zero is a block of header, tag and
pad only; the entry's provider in `cranelisp-intrinsics` states today that it
never builds one, which row SR-3 changes:

```
base + 0   [alloc_size: i64][rc: i64 = 1]   ; HeapHeader
base + 16  [tag: u32][pad: u32]             ; payload + 0
base + 24  [field_0: i64][field_1: i64] …   ; payload + 8, +16, …
```

Two properties are load-bearing, and both are asymmetries an author trips over:

- **`alloc_with_tag` returns the base; `alloc` returns the payload.** Every
  scalar, string and IO constructor subtracts the header size from what `alloc`
  hands back; `CLAdt::construct` passes `alloc_with_tag`'s result straight
  through. Every heap `CL*` wrapper stores a base pointer, and a block's
  readers add `HEAP_HEADER_SIZE` to reach the payload.
- **The tag is four bytes, the fields eight.** A field index is not a payload
  offset; the pad word is what keeps field 0 at payload+8.

The callback is wired to the `cranelisp-intrinsics` allocator by the host at DLL
load. Per-item truth — including the uninitialized-host fallback that panics
when a unit test constructs without a wired host — is the `HostCallbacks::
alloc_with_tag` rustdoc, which is this layout's canonical statement.

### 4.6 Release through the host

**The crate counts; the host releases.** Every wrapper release reaches one
decrement: `CLOwned`'s drop, whichever of `own` or `into_owned_consuming` made
it, including a capture dropped when the host discharges an `Effect` thunk. The
decrement is `SeqCst`, as emitted code's is. When it takes a count from 1 to 0
the wrapper hands the block to the host once and touches it no further. Where it
hands it depends on what the block can refer to:

| Wrapper | The last reference goes to | Because |
|---|---|---|
| `CLString` | `free(base)` | a string refers to nothing, so one block is the whole value (row HF-1, ABI 12) |
| `CLAdt<T>`, a block | `release(base, T::TYPE_NAME)` | a block can hold strings and other values; the host's generated release for that concrete type releases them and frees the block (row HR-1, ABI 13) |
| `CLAdt<T>`, a tag | nowhere | a tag is not counted (§4.5) |

`CLAdt<T>` overrides `CLHeap`'s default count methods; the default remains
`free`'s. One crate-private decrement serves both and reports whether it took
the count to zero, so the count's offset, its ordering and the 1→0 test are
written once and the two wrappers differ only in where the last reference goes.
The defaults read the word through `CLType::to_raw`, since `CLHeap::raw_ptr`
goes (row TB-1).

**The contract of `release` is the boundary's.** The caller's precondition, the
host's obligations and the ending on an unknown key are
[platform interface §6.6](../arch/platform-interface.md#66-host-callbacks-and-retired-surface)
and the row. The crate's side is narrow: it passes the key its marker names,
which is the schema key its field reads already use, and it never walks the
schema or frees a block that can refer to others.

- *Rejected: the platform walks its schema to release a block's fields.* It is a
  second releaser beside the host's generated one, and it would need the
  host's per-type knowledge of which fields are counted.
- *Rejected: the author releases the fields.* Every platform would repeat it by
  hand, and a missed field is a silent leak.
- *Rejected: `release` falls back to `free` when it cannot be served.* That was
  the ABI 12 behaviour, which leaked what a block refers to.

**The key must be the schema's key, exactly.** Every `CLAdt` operation but
`from_raw` first looks the marker's `TYPE_NAME` up in the installed schema, so
a key that is not an entry aborts the process at the value's first use, with a
report naming the key (§4.5): `construct` aborts before it calls the host, and
a value received from the program aborts at its first view, `read_tag` or
count operation. It never reaches the host's release, which maps the key text
it regenerates from its own tables and ends the process on a key it does not
hold; that ending remains for a key the installed schema holds and the host
does not (§4.5). A macro-written marker cannot reach either ending: `adts:`
checks its key against the embedded artifact at build time, and the layout hash
binds the artifact to the host's tables. A hand-written marker can be wrong in
two ways:

- *A misspelled key.* It aborts at its first use, as above, whether the marker
  is used to construct, to read or only to hold a value.
- *A head-only key on an applied field type,* such as a marker for
  `core/Option` used to own a field declared `(core/Option shapes/Rectangle)`.
  The field witness compares the whole type (§6.1), so `own_field` refuses the
  marker where the mistake is made; if the head-only key is not itself an
  entry, the marker aborts at its first use instead.

**The slots.** `free` and `release` are the third and fourth host entries and
take the shape of the two allocation entries: `HostContext::init` copies each
into a per-DLL `AtomicPtr` slot, `SeqCst`, and the last-reference paths read the
slot. No other code in the crate releases a cranelisp heap block, so the crate
holds one decrement and hands every last reference to the host.

**Before a host is installed** each slot is null and reads as a crate-private
fallback that panics, naming the uninitialised host and the remedy, as
`null_alloc_with_tag` does. The fallbacks are `extern "C"`, so the panic ends the
process rather than unwinding through a drop. Production cannot reach them: a
DLL's entry runs `init` before it returns its manifest, and no cranelisp heap
block exists in a DLL before a host does. Only a unit test that drops a last
reference without wiring a host reaches one, and the abort names the omission.

- *Rejected: falling back to Rust's deallocator.* It keeps a second release
  path in the crate, the shape of defect 1018, and it is correct only while
  platform and host share one allocator. Its only users would be tests, which
  would then pass without exercising the host route.
- *Rejected: a fallback that does nothing.* A silent leak hides a missed
  wiring, where the panic reports it at the first release.

**Release can re-enter, so the decrement holds nothing across it.** A released
value can hold an `IO` whose effect node discharges a platform thunk, and that
thunk's captures are dropped in this DLL and release in turn. The decrement
reads the slot before the call and holds no lock, no borrow of crate state and
no reference into the block across it, so nested releases, on this thread or
another, are independent calls. The host holds no lock of its own across a
release for the same reason (row HR-1).

**Captures are not heap blocks.** The boxes holding an `Effect` closure are
Rust allocations the host frees by Rust's allocator (§4.2, "Allocator
pairing"). Neither row changes them, and their pairing stays asserted with its
falsifier.

**Unit tests at the seam**, in `crates/cranelisp-platform/src/tests.rs`. A
recording entry records the bases, and for `release` the keys, it receives, and
asserts on its own block, so a test sharing the process cannot confuse it:

- a last `CLString` drop calls `free` once with the base and never `release`;
- a last `CLAdt` block drop calls `release` once with the base and the marker's
  `TYPE_NAME`, and never `free`;
- a drop above a count of 1 calls neither;
- the count operations on a tag call neither and touch no memory: the tag is a
  small integer, so any access through it faults;
- `construct` with no fields returns the tag without calling `alloc_with_tag`
  (wired to an entry that fails the test if called) when the case keeps
  field-less constructors as tags, calls it once with a field count of zero for
  a `Blocks` type, and refuses too few fields, too many and an unknown tag,
  each beside a matching count as its control (row SR-3a);
- each of the three cases views its words as the case table says, a
  `TagOrBlock` word on either side of the bound included, and a marker whose key
  the schema lacks ends the process.

Every seam test that builds or drops a `CLAdt` installs a schema naming its
marker, since every operation but `from_raw` looks the case up.

Every crate test that drops a last reference wires test entries that release
the mock block through the size its header records, the inverse of the mock
allocator. The crate's sum fixtures stop allocating blocks for field-less
variants and stop freeing by hand, which is what hid the two defects.

The slots are process-global, so the seam tests' assertions hold only while no
other test re-wires a slot between its wiring and its drop. The suite runs each
test in its own process (root `AGENTS.md` §Testing), which keeps them sound; a
re-wiring in a shared process would surface as a missing release, a false
failure rather than a false pass.

**Grade.** For strings, *measured*
([evidence delta §19.37](../../tests/plan/s127-evidence-delta.md#1937-defect-1018-adequate-the-deep-release-repro-classified)):
the crate's seam test with its two plants, four print-balance cells seen red
and then green, and an alloc-parity run. The application-scale workload is
measured too: its cell reads 0 retained, unmasked
([§19.63](../../tests/plan/s127-evidence-delta.md#1963-the-run-after-the-runner-move-read-against-1942-three-cells-asked-too-much)).
For ADTs, *measured*: the two parent-with-heap-child
cells of `tests/s127_platform_adt_boundary.rs` and their two controls
([§19.67](../../tests/plan/s127-evidence-delta.md#1967-audit-leads-r1-and-r2-reproduced-attribution)).
The schema-miss ending is *measured*: cell N26 and the platform's two ending
cells observe the abort and its one line naming the key
([evidence delta §9.2](../../tests/plan/s129-evidence-delta.md#92-design-answers-this-delta-rests-on)).
The host's ending, for a key the installed schema holds and the host does not
register, has a module cell in intrinsics and no end-to-end cell
([§9.3](../../tests/plan/s129-evidence-delta.md#93-residuals-for-the-user)).
That the host side is
wired is *structural*: a `HostCallbacks` literal does not compile without each
entry, and its one production builder is intrinsics'. That the crate holds no
second release path is *asserted, with a named falsifier*: a call to a Rust
deallocator on a cranelisp heap block in the crate's production source, or a
`CLHeap` implementation other than `CLString`'s that reaches `free`.

### 4.7 The data exports: the stamp and the layout hash

`declare_platform!` is the one writer of a platform's exports. Two of them are
data the host reads without calling the platform, and both are C layouts:

| Export | Representation | Written by | Read |
|---|---|---|---|
| `__cranelisp_abi_version_<name>` | one `u32`, native byte order, at the symbol's address | every arm, from `ABI_VERSION` | first, by both loaders, through intrinsics' one function (§4.3) |
| `__cranelisp_layout_hash_<name>` | the artifact's hash text followed by one NUL byte | the schema arm, from `extract_layout_hash` | after the stamp matches, by the compiler loader and by the linked start's check |

**The stamp's form is outside `ABI_VERSION`.** Its name pattern and its
representation never change, so a platform of any version can be read safely;
a later change to how alignment is established adds a symbol and keeps this
one. The stamp follows the boundary's rule that new capability rides an
exported symbol, never manifest growth
([platform interface §1](../arch/platform-interface.md#1-overview)).
`platform_abi_version_symbol` states the name for consumers. The macro spells it
with `concat!`, because an export name must be a literal, and a unit test pins
the two equal, as one already does for the manifest symbol.

**The layout hash is bytes, not a Rust `&str`.** A `&'static str` is a fat
reference whose layout belongs to the Rust toolchain, which would leave one
boundary datum outside
[Principle 14](../arch/principles/14-ffi-layout-discipline.md)'s C discipline
([platform interface §5.5.4](../arch/platform-interface.md#554-the-layout-hash--bind-the-artifact-to-the-live-tables));
ABI 12 exported it that way. The macro's expansion computes the hash text's
length as a constant, declares a byte array one longer, copies the text in and
leaves the last byte NUL, all in const evaluation, using only
`extract_layout_hash`. It adds no public item. A const assertion refuses a hash
text containing a NUL byte, so a reader that stops at the first NUL reads the
whole hash. An artifact without a header yields an empty hash, a lone NUL, which
the gate compares as an empty hash. The stamp is checked first, so neither
reader ever meets an ABI 12 fat reference. The two readers are in the binary and
in intrinsics' start-time check; their interiors are theirs.

- *Rejected: a `#[repr(C)]` pointer-and-length struct.* A second C type and a
  public line, for a value whose length a terminator already gives.
- *Rejected: an array sized to the generator's hash width.* It ties the symbol
  to the hash function and loses the empty-hash case.

**The entry's type is stated once.** The macro binds its generated entry
function to a constant of type `PlatformManifestEntry`, so the alias and the
emitted function cannot disagree without a compile error, and the two loaders
use the alias in place of their local copies. The manifest the entry returns no
longer carries `abi_version` (§4.3).

**The entry does nothing before it is called.** Everything the entry does —
installing the callbacks, parsing the embedded schema, filling the GOT — happens
inside the call, and the stamp and the layout hash are constant data. So a
platform the host refuses has run none of the crate's code; only the library's
own initialisers have run (§4.3).

---

## 5. Bounded-context invariants

[Bounded contexts §5](../arch/bounded-contexts.md#5-platform-cratescranelisp-platform)
states the platform's contracts and its numbered invariants, and it is the only
place they are stated. This section does not restate them. It records, by name,
what the crate's interior does to keep each one that it carries, and two rules
other owners set that this crate must not weaken. Cite an invariant by its
bounded-contexts number; cite an item here by its name.

- **GOT-indirect dispatch** (invariant 1). The macro emits the GOT as a
  const-initialised table filled in manifest order inside the entry, so slot *i*
  is descriptor *i* by construction; the host wraps the exported table **in
  place, with no copy**. There is no per-entry function pointer the host
  dispatches through, no name-based JIT dispatch and no platform registry. A
  platform effect is born `Concrete { slot: manifest-order mint, realization:
  Dll }`, so "slot *i* = descriptor *i*" is a mint-order invariant the
  load-boundary uniqueness scan surfaces.
- **Aligned before use** (invariant 2). The stamp is constant data read before
  the entry is called, and the entry is the first and only crate code a loader
  runs (§4.3, §4.7).
- **The heap's surface, and no closure** (invariant 3). `HostCallbacks` holds
  `alloc`, `alloc_with_tag`, `free` and `release`, and nothing else. `free` and
  `release` take a block whose count the platform has already taken to zero;
  neither raises or lowers a count the platform holds, so the count stays on the
  platform's side (§4.6). `release` runs the host's generated release, which
  calls no program closure; it re-enters a platform only by discharging an
  `IO` field's effect thunk, as the host's own teardown does. An un-invertible
  synchronous C dispatcher, such as a comparator or a GUI loop, is handled one
  layer lower, with the callback written in the platform's own language and only
  a poll-shaped effect exposed.
- **One word per wrapper** (invariant 4). §4 gives each type's word, and §4.5
  the ADT's cases. The header size is derived from
  `cranelisp_types::HeapHeader`, and a type's case is read from the schema and
  classified by `cranelisp_types::SumRepr`; neither is restated.
- **Installed once** (invariant 5). `HostContext::init` runs inside the entry and
  fills each per-DLL slot once; nothing in the crate writes a slot afterwards.
- **No unloading** (invariant 6). It keeps GOT slot pointers valid and bounds
  the crate's deliberate leaks: the per-function manifest allocations and the
  fault-cause bytes of a caught panic.
- **Concrete signatures.** A manifest signature is fully qualified and fully
  concrete, and the load refuses a bare lowercase leaf with a located error
  naming it and the function
  ([total concreteness §3.5](../arch/total-concreteness.md)). The refusal lives
  at the load boundary, over the settlement funnel's structural check; **this
  crate adds no second predicate.**
- **Tag-licensed stamps, and no glue from the DLL.** Every store the host makes
  into a returned IO node is selected by that node's tag and is in bounds for
  its layout (§4.4). The DLL's only write to the `Pure` glue word is the `0`
  sentinel. A DLL-side write of any other value is a second release mechanism,
  and an entry added to supply one would reopen invariant 3.
- **Attributed faults on the blocking path** (invariant 9). A fault in a
  blocking effect is reported against the fully qualified function and ends
  the process; it is never returned for recovery
  ([spec §12.7.6](../../spec/12-runtime.md);
  [bounded contexts §4b](../arch/bounded-contexts.md) invariant 14). The
  fn-name travels *with* the Effect node, because the node is forced far from
  where it was produced; the panic catch is DLL-local and carries the cause as
  an `EffectOutcome` value (§4.2); intrinsics' force guard hands every fault to
  its terminator, which prints the one report. A defect in a poll function, a
  panic or a trap, ends the process without attribution: the poll path carries
  no fault value and runs outside the trap guard
  ([poll-leaf authoring §2.1](poll-leaf-authoring.md#21-failure-is-a-value-the-poll-path-has-no-fault-channel)).
  This crate carries no error value for a dispatch fault; `PlatformError` is
  load-time only.

### 5.1 No capability vocabulary

**The crate does not enumerate, match on, allow-list or otherwise know any
effect name, syscall or resource kind.** Effect names are data the DLL's manifest
supplies and `manifest_to_descriptors` copies; nothing in the crate branches on
one. `PollFn` carries an opaque state pointer and two host handles; `HostCtx`'s
readiness registration is fd-generic, so a socket, a pipe, an inotify fd and a
timerfd register identically; `ResourceRole` expresses a resource lifecycle
abstractly (`accept` is a `Produce`, `read`/`send` are `Consume`, a close is a
`Retire`) with no domain naming in the vocabulary.

The consequence is what makes the extension seam cheap: **there is no list a new
capability could be missing from**, so a platform capability nobody has written
yet costs the interface nothing. A future socket platform declares its handle
types as ordinary `.cl` modules and needs no platform-crate change — which
`exemplar/platforms/web` already demonstrates for a real `TcpListener`, `accept`,
`read` and `send`, entirely through the published facade.

Grade: **asserted with a named falsifier.** The falsifier is any `match`,
comparison or table lookup on an effect name, syscall name or resource kind
appearing inside this crate. It is stated rather than instrumented deliberately:
instrumenting it would require the manually maintained surface inventory this
document's conventions exclude.

The companion claim on the other side of the boundary — that the DLL never
writes a non-zero glue word (§4.1) — carries the same grade, with its falsifier
being any write to `IO_PURE_GLUE_OFFSET` in this crate or a `platforms/*` fixture
other than `CLIO::pure`'s `0` sentinel, or a `HostCallbacks` entry that returns
a value a DLL could write there. `free` and `release` return nothing.

---

## 6. Schema and marker binding

Platforms **do not declare ADTs**. A platform's data types are ordinary `.cl`
modules, and its signatures reference them by fully-qualified name. A DLL that
marshals ADT values embeds the compiler-generated artifact via `include_str!`;
the macro parses it once into the per-DLL `Schema`, and field access resolves
`(offset, FieldType)` **by name**, callback-free — no host round trip per read.
Only constructing a block and releasing its last reference touch host state,
through `alloc_with_tag` and `release`.

Two independent gates, which compose and neither of which subsumes the other:

| Gate | Proves | When |
|---|---|---|
| **Layout hash** — the host regenerates the schema from its live tables and compares against the DLL's exported `__cranelisp_layout_hash_<name>` | the artifact is *current* | load / link. `--run` and `--link` refuse; the REPL warns and loads |
| **`adts:` name check** — a const scan of the same embedded bytes asserts each declared marker names an entry the artifact declares | marker names *agree* with the artifact | build |

Neither proves that a `read_field("…")` field-name string exists; field names
remain runtime strings. That residual is accepted, with its trigger recorded in
`adt-marker-binding.md` §"Residual: the field-name axis".

The marker mechanism, its two rejected alternatives, and why keeping explicit
impls is the more expensive option — a mismatch on the poll path is an
unattributable process abort, because poll frames carry no fault containment — is
`adt-marker-binding.md`.

### 6.1 What a field read checks

A block's field read resolves the field's offset and declared type from the
schema, by the marker's key and the field's name. Before it reads, it checks two
things the schema already knows:

- **The block's constructor.** A sum's field is named with its constructor
  (`"Some.val"`), and the schema records each constructor's tag. The read
  compares the tag in the block with the named constructor's tag and refuses a
  mismatch, with a report naming the type, the field, the constructor asked for
  and the one the block holds. Without the check, a read against another
  constructor's block reads a word that is not that field: past the block's end
  when the other constructor has fewer fields, or a word of another type, which
  `own_field` then increments as though it were a reference. That is a wild
  write from an author's mistake that compiles. The check is one four-byte load
  and one comparison on a path that already resolves a name against the schema.
  A product has one constructor and always passes.
- **The whole field type.** The witness compares the type the caller expects
  with the field's declared type. For an ADT field it compares the marker's key
  with the declared type rendered by the renderer the parser already uses to
  produce the schema's keys, so a marker passes exactly when it is the schema key
  of the field's type. A head-only marker on an applied field is refused here,
  where the mistake is made, rather than when the owned value is next used or
  released (§4.6).

  *As built, narrower (2026-12-11).* The whole-key comparison runs only when the
  declared field is an ADT. The crate has no `Vec` witness, so a field declared
  as a `Vec`, including one whose element is an ADT, matches no witness and
  every read of it is refused. No in-tree platform declares such a field. A
  `Vec` witness is the extension, triggered by the first platform that must
  read one.

Both refusals are panics, like a field-name miss. On a blocking thunk they end
the process with an attributed report; on a poll leaf they abort unattributed
(`adt-marker-binding.md` §2). Neither changes a public line. Each has a module
cell and a control in the crate's tests: the right constructor reads and the
wrong one refuses; the full key passes and the head-only key refuses.

- *Considered: a block view typed by constructor,* so that a read against the
  wrong constructor does not compile. It needs a marker per constructor and a
  compile-time schema reader that knows constructors and fields, the same growth
  as compile-time field-name checking. It is recorded in §8 with that trigger.

### 6.2 What the schema says about a type's case

Each entry of the artifact carries its type's case as one decimal atom between
the key and the constructors:

```text
(schema
  (probe/Shade 2
    (Red 0 ())
    (Tint 1 ((v primitives/Int)))))
```

The number is `SumRepr::code` of the type's case (the `2` above is
illustrative; `cranelisp-types` owns the numbering), written by the backend's
generator from `sum_repr` for the entry's type (row SR-4); for an applied key
it is the case of the key's head type, since tags and field counts do not
depend on type arguments. The atom is mandatory, and the parser reads it with
`SumRepr::from_code`. A missing atom, or one that is not a code, is a parse
error carried by the existing `UnexpectedToken` variant, so the grammar change
adds no public line. A dedicated error variant would be a public line and
returns to `arch` if it is wanted.

- **Held privately.** The parsed schema keeps each entry's case beside its
  shape; `TypeShape` gains no field and the schema no accessor, because the
  view is the case's only reader and an author has no use for it. `TypeShape`'s
  fields stay public and constructible, as they are today.
- **Not checked against the constructors.** The parser does not verify that a
  `Tags` entry has no constructor with fields. The platform holds no policy, so
  it could check only part of the derivation, and the generator writes both from
  one table under a hash that binds them.
- **The const scanner is unaffected.** `schema_declares_type` reads only an
  entry's first token, so a second atom does not change what it finds. The
  grammar change is still made at both readers' documentation, as the parser's
  module documentation requires.
- **The generator and the parser are pinned together** by
  `tests/platform_schema_roundtrip.rs`, which runs the one through the other; the
  case joins what it compares.

**An embedded schema that does not parse is not installed** (row SR-3c). The
entry parses the embedded text and, on a failure, installs no schema and
continues; nothing else in the expansion changes, because the layout-hash
export is computed from the bytes at build time. The layout hash is then the
one judge of whether the artifact is current
([Principle 07](../arch/principles/07-single-source-of-truth.md)):

- A text that does not parse has a stale hash, since a text with a matching
  hash is the host generator's own output, which the roundtrip test pins the
  parser to read.
- `--run`, `--link` and a linked start refuse the platform at the hash gate.
- The REPL warns with the regeneration command and loads it, which is what
  lets `/platform-schema` regenerate the artifact from the loaded platform's
  signatures.
- On a loaded platform with no schema, any `CLAdt` operation but `from_raw`
  ends the process with the no-schema remedy (§4.5). A platform that marshals
  no ADT is unaffected.

So an artifact written under an earlier grammar does not stop a rebuilt
platform from loading at the REPL: the author loads it, regenerates and
rebuilds. The in-repo schemas are regenerated the same way; none is edited by
hand.

- *Declined: keeping the parse error for the report.* It needs a second slot
  or a changed `set_global_schema`, a public line, for a message whose remedy
  is the same as a missing schema's.

---

## 7. Quality attributes

| Attribute | Assessment |
|---|---|
| **Simplicity** | Strong, and structurally bounded: the crate's purpose is "stable contract", so its complexity is capped by the C-ABI surface. Six modules, six concerns, no internal cadence, no second path for any operation. |
| **Maintainability** | Strong. One version gate protects layout; the dependency story is one crate, no `libloading`, no frontend. Blast radius for a change is the boundary itself, which is exactly where the version gate sits. |
| **Testability** (Principle 5) | Strong. Nothing in the crate requires a live DLL: `manifest_to_descriptors` takes a reference and returns owned data, the schema parser is a total function over `&str`, and the const scanners are pure. The `#[repr(C)]` layout pins make a field-order change conspicuous. |
| **Observability** | Adequate. Load failures carry `PlatformError` with a location rather than a bare string, and a mismatched platform is refused with both versions before it runs (§4.3); a dispatch fault carries its cause and the effect's name to the terminator's one report (§5, *Attributed faults*). The weak axis is field reads: a field-name miss, a wrong constructor and a wrong marker are runtime panics, unattributed on the poll path (§6.1). |
| **Concurrency-safety** | The crate has no threads. Its invariants: the host-entry slots and the callbacks pointer are `AtomicPtr`/`SeqCst`; RC is `SeqCst` deliberately, because `Relaxed` is unsound here (a dec reordering before a field read is a read-after-free); the last decrement hands the block to the host from whatever thread drops the wrapper, and holds nothing across that call, which may re-enter the crate (§4.6); DLL handles are session-global (bounded contexts §5 invariant 6), which is what justifies the `unsafe impl Send + Sync` on `PlatformFn`. |
| **Performance** | `i64` passthrough where possible; only strings, ADT blocks and IO nodes allocate, and a value held as a tag is never counted; a field-less constructor allocates only in a `Blocks` type. An owned wrapper is one atomic increment on construct and one decrement on drop — the deliberate cost of RC compatibility with a concurrent runtime. A last drop adds one call into the host, the same counted release emitted code makes. Every ADT operation but `from_raw` adds one schema lookup for the type's case (§4.5); a field read adds one tag comparison to its own lookup. |

---

## 8. Potential extensions, with triggers

Recorded so the next reader knows what was left out on purpose. None is
scheduled.

| Extension | Trigger |
|---|---|
| Compile-time field-name checking for `read_field`, and with it a block view typed by constructor (§6.1) | a reported field-string mismatch or wrong-constructor read, or a platform exceeding roughly a dozen distinct field names |
| A marker that states at compile time that its type's case is `Blocks`, checked against the case the embedded schema records, so a product's view needs no tag arm (§4.5) | the rewritten platforms showing the unreachable arm to be a real cost; it grows the compile-time schema reader and is an `arch` row |
| A per-type cache of the case behind `view()` (§4.5) | a profile of a platform workload in which the schema lookup is material |
| Keeping the parse error of an uninstalled schema for the no-schema report (§6.2), at the cost of a public line | an author unable, in practice, to tell an unparsed schema from an absent one |
| Marker support for applied instantiation keys in `adts:` | the first production marker that needs one; today all are bare `module/Type`, and a hand-written marker's key must equal the schema's key exactly, which the wrapper checks at the value's first use (§4.5). No ABI change |
| A build-time concreteness check on manifest signatures | a second class of manifest-sig error surfacing only at load, or the load-time refusal's distance from the declaration proving to be the real cost |
| Removing `PlatformFn.ptr` (redundant with the GOT) | a consumer that needs the field gone. The removal is a layout change with its own `arch` row and its own `ABI_VERSION` bump; it never rides a bump taken for another cause, so each refusal has one explanation ([row HF-1](../arch/interfaces.md#the-host-free-callback-row-hf-1)) |
| Renaming `inc_rc`/`dec_rc` to match the intrinsics spelling | a consumer cascade being paid for another reason |
| A fault outcome on the poll path (`Poll` gains an attributed fault, an `arch` ABI decision; `poll-leaf-authoring.md` §2.1) | a poll leaf whose failure cannot be expressed in its result type and must end attributed rather than as a defect abort |

---

## Cross-references

- `crates/cranelisp-platform/src/lib.rs` crate-root `//!` and per-item `///` —
  the public-API contract
- `crates/cranelisp-platform/AGENTS.md` — the code's own voice: marshalling
  traps, layout invariants, the submodule seam map
- `design/arch/bounded-contexts.md` §5 — the bounded context and its invariants
- `design/arch/platform-interface.md` — the three-exports model, the generated
  schema, the v9 handle model
- `design/arch/total-concreteness.md` §3.4, §3.5 — the `Pure` glue word, the
  tag-dispatched platform-return stamp and the manifest-signature concreteness
  rule
- `design/arch/safety-invariants.md` §4 rows R19–R20 — IO-node stamp writes are
  tag-licensed, and an IO value is a reusable description of work
- `design/arch/interfaces.md` §"IO Tag Constants" — the node layouts of record
- `design/platform/platform-dlls.md` — authoring and loading mechanics
- `design/platform/poll-leaf-authoring.md` — the poll-shape leaf contract
- `design/platform/adt-marker-binding.md` — the marker mechanism decision
- `src/platform.rs` — the integration-side enactment of this contract
