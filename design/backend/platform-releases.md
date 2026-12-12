# Releases for a platform's schema

**Owner:** `design`, narrow-deployed to `cranelisp-backend`.

**Status:** built. The backend side of row HR-1
([S128 architecture review](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/s128-architecture-review.md) §4.2,
§9), approved by the user on 2026-12-11 as one ABI change at version 13 and
built in S128 as `compile_platform_releases` (`crates/cranelisp-backend/src/lib.rs`).
The public lines are `arch`'s; §6 records the one this interior uses.

**Authority:** the platform's half is
[platform design §4.6–§4.7](../platform/platform.md#46-release-through-the-host);
the host callback and its map are
[intrinsics' platform host](../intrinsics/platform-host.md) §3–§4. The release
itself is the canonical per-type drop function of
[transitive drop glue](transitive-drop-glue.md) §1 and §3; this document adds a
second set of roots to it and no second release.

---

## Overview

A platform that takes an ADT block's count to zero hands the block to the host
with the block's schema key. The host needs, for every key the platform can
name, the canonical release of that key's concrete type, callable as
`extern "C" fn(i64)` and retained while it is registered. The backend supplies
them by one entry:

- **One walk names the keys.** The schema generator's closure walk already
  holds each entry's concrete type beside the key text it renders. The release
  entry reads the same walk over the same roots, so its keys are the schema
  artifact's keys by construction, and the layout hash the loader compared
  covers exactly the set it compiles (§2).
- **One registry builds the bodies.** Each owning entry's type is requested
  from the ordinary `DropGlueRegistry`, as a compiled body's result root is.
  A type whose variants all lack fields classifies `NeverHeap` and gets no
  release (§3).
- **A release unit, never cached.** The bodies are emitted into their own
  Cranelift module under the platform's own path: a fresh JIT module at the
  session's settle before execution, an object module at each `--link`, as
  the start stub is. Successive JIT units for one platform share the path
  without colliding (§3.1). No cached object or sidecar changes, so
  `CACHE_SCHEMA_VERSION` does not step (§4).

| § | Topic |
|---|---|
| 1 | Open questions |
| 2 | The keys: one walk, one renderer |
| 3 | The release unit; §3.1 one path across JIT modules |
| 4 | The cache: no step |
| 5 | Failure behaviour |
| 6 | Public lines this interior needs |
| 7 | Evidence |
| 8 | Hand-offs |
| 9 | Potential extensions, with triggers |

## 1. Open questions

None. The release entry (§3) is not a forbidden second emission path: it
compiles no callable and emits glue only through the registry, as
[backend §1](backend.md#1-what-the-crate-is) and
[transitive drop glue §3.3](transitive-drop-glue.md#33-jit-object-cache-and-link-behaviour)
state.

## 2. The keys: one walk, one renderer

A release key must be byte-equal to the platform's `TYPE_NAME` for the type
([platform design §4.6](../platform/platform.md#46-release-through-the-host)),
which is the key text the platform's schema parser renders for an entry of the
embedded artifact. That artifact is this crate's `generate_schema` output, so
the key the backend gives must be the text `generate_schema` wrote for the
entry, not a second rendering of the type.

- **The walk is the source.** `closure_walk` in `schema.rs` keys each entry by
  `type_key_sexpr` and recovers its constructors from the entry's `Type`. Its
  crate-private output, `keyed_entry_types`, yields each entry's key text with
  that `Type`. `generate_schema`, `compute_layout_hash` and the release
  entry all read it over the caller's roots
  ([Principle 07](../arch/principles/07-single-source-of-truth.md)). No caller
  renders a key.
- **The platform's re-rendering agrees.** The parser stores a bare key as its
  atom and re-renders an applied key with `render_field_type`, which joins the
  head and arguments with one space, as `type_key_sexpr` does. The agreement is
  measured, not argued (§7 cell 1).
- **The roots are the gate's.** The entry reads the roots itself, with
  `platform_effect_roots` from the platform's table in the tables it is given,
  as the layout-hash gate does; int calls it at the settle, when every load in
  flight has settled
  ([io integration §2.7](../int/io-integration.md#27-releases-owed-at-load-registered-before-execution)).
  Where the gate ran, it covers the release set: an entry the host's walk
  skips (a type definition it cannot read) is absent from both the host's hash
  and its releases, so the loader refuses the platform in `--run` and `--link`
  before any release is needed. The settle reads finalised tables, so it skips
  no entry the gate's walk read. Where no gate ran, the cover is absent (§5).
- **The type is narrowed once.** Each entry's `Type` is narrowed to a
  `ConcreteType`, the registry's key, at this output. Schema entries come from
  monomorphic platform signatures, and the loader already refuses a signature
  with a free type variable
  ([io integration §2.4](../int/io-integration.md#24-registration)), so a
  residual variable here is a producer defect.

**Only keys the grammar renders injectively are released.** The generator
renders a function type, a residual variable or an unapplied constructor as the
placeholder `_`, which
[platform interface §5.5.2](../arch/platform-interface.md#552-the-schema-shape)'s
field grammar does not admit. Two different instantiations would share such a
key, and a release registered under it could release the wrong type. An entry
whose key contains the placeholder is refused, naming the key (§5). No in-tree
platform has one.

## 3. The release unit

**The entry.** One public entry, `compile_platform_releases`, takes the
platform's module path, which is also the unit path, the symbol tables and a
Cranelift module. It:

1. reads the platform's roots from its table, then the walk's keyed entries
   over them (§2);
2. requests canonical glue for each entry's type through
   `DropGlueRegistry::request_if_owning`, skipping a `NeverHeap` type;
3. runs the registry's completeness fence (`finish`);
4. finalises the module for code reads and projects each glue to its
   `DropGlueArtifact`, as `compile_to_module` does;
5. returns, for each owning key, the key text with its artifact, ordered by
   key.

Steps 3 and 4 are the tail `compile_to_module` already runs after its bodies.
Both entries call one private function for it, so the fence, the finalisation
and the projection cannot diverge. The entry declares the intrinsics the glue
calls, as `compile_to_module` does, and emits no GOT data, no callable and no
CLIF capture.

**What a release is.** Each artifact is the canonical `drop<T>` for the key's
type, unchanged: decrement the count, and on the last reference release each
field by its own glue and free the block through `runtime/dealloc`
([transitive drop glue §1](transitive-drop-glue.md#1-binding-outcome)).
Intrinsics enters it at zero by restoring the count to one
([platform host §4](../intrinsics/platform-host.md#4-the-release-callback-entered-at-zero));
the backend generates no at-zero variant. Two contracts follow, and both
already hold for the result owner's use of the same glue
([result owner](../int/result-owner.md)):

- *Callable as `extern "C" fn(i64)`.* Glue is declared with the module's
  default signature, which is the target's C convention, one `i64` and no
  result.
- *Mapped while its owner lives.* In JIT mode the artifact's address is valid
  while the unit's JIT is retained; in an object, the symbol is the
  executable's text. Retention is the caller's
  ([Principle 22](../arch/principles/22-published-pointers-have-retention-owners.md)).

The canonical release's shape now has a consumer outside emitted code: a change
to "decrement first, discharge on the last reference" returns to
`design`(intrinsics).

**The unit is self-contained.** The registry emits every child's glue into the
same module, so a release calls only glue in its own unit and the intrinsics.
Glue never reads a GOT. Its symbols are `drop_glue_symbol_name(unit, T)`,
module-qualified, so in a link they cannot collide with an ordinary module's
glue for the same type, provided no linked module is compiled under the unit's
path (§3.1). Two platforms whose schemas share an instantiation get two units
with one release each; intrinsics serves either
([platform host §3.2](../intrinsics/platform-host.md#32-registration)).

**Mode is the module.** The caller supplies a fresh JIT module at the settle
and an object module at link, and the emitted CLIF is the same
([Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md);
[JIT/object convergence](jit-object-convergence.md) §1). In JIT mode each
artifact carries its address; in an object only its symbol.

- *Rejected: `compile_to_module` takes release roots.* Every ordinary caller
  would pass an empty set, the entry's refusal of an empty target list would
  become conditional, and its GOT-data step would need a case for a unit with
  no targets. The caller would also join keys to a map keyed by type, where a
  miss means either "owns nothing" or a defect.
- *Rejected: releases emitted into the entry module's compilation.* The entry
  module is the one that declares platforms, but in the REPL it compiles
  incrementally, form by form, and its objects are cached. Each cached object
  would have to record which keys it carries, a sidecar change with a cache
  step, and registration would be tied to an unrelated body's compilation.
- *Rejected: releases emitted only into the start object.* The live session
  has no start object.

**Cost.** One small compilation per settled platform load and per link, of one
glue body per owning schema entry and its children. Cluster retries of one
platform compile once, because the settle follows the last of them. Releases
run only when a platform holds a block's last reference.

### 3.1 One path across JIT modules

**Glue for one unit path in two JIT modules does not collide.** Each settle
compiles `platform.<name>` into a new JIT module, so successive units for one
platform carry the same glue symbols. They share no namespace:

- *A JIT module's names are its own.* A Cranelift `JITModule` keeps its own
  declarations. A reference to a function defined in the same module resolves
  to that module's compiled address and is never looked up by name
  (`cranelift-jit` 0.116.1, `JITModule::get_address`). Every glue call in a
  unit is such a reference (§3).
- *Nothing publishes a unit's names.* A name the unit imports (the intrinsics
  and `runtime/dealloc`) resolves through the symbols `Jit::new` registers,
  the JIT's host-symbol map and the process's dynamic symbols, in that order.
  `Jit::new` registers only intrinsics, GOT bases and platform effects, and
  the host-symbol map holds only host-promised externs, so no production path
  puts one JIT's glue in another's lookup. JIT memory is not in the process's
  dynamic symbol table. `Linkage::Export` on a
  glue declaration has no effect outside its module.
- *Callers hold addresses, not names.* Int registers each release by the
  address in its `DropGlueArtifact` with the unit's handle as owner
  ([io integration §2.7](../int/io-integration.md#27-releases-owed-at-load-registered-before-execution)).
  The earlier unit's code stays mapped while any key still holds its handle.

This is the case every REPL turn already exercises: recompiling a module emits
its glue under the same `drop_glue_symbol_name` into a new JIT module, and the
session keeps both while their owners live (`fresh_jit_drop_glues`, keyed by
module and type). *Grade:* structural, from the module's private namespace;
§7 cell 6 measures it.

**In a link the path must be unique.** An object exports glue as a global
symbol, so two linked objects compiled under one path would define the same
symbol twice. The linker then refuses the link naming it; the result is never
a silent substitution. `--link` compiles one unit per platform name, and no
ordinary module is compiled under a platform's path, so no such pair arises
([io integration §2.8](../int/io-integration.md#28-the-linked-start)).

## 4. The cache: no step

`CACHE_SCHEMA_VERSION` does not step for row HR-1. Against each of the bump
rules of [module caching §14.2](module-caching.md#142-cache_schema_version-ownership):

- **Persisted bytes.** The release unit is never written to the cache, as the
  start stub is not
  ([executable generation §4](executable-generation.md#4-startup-stub-design)).
  No sidecar, manifest or module object changes shape or meaning.
- **Conventions a cached object shares.** A cached module object calls no
  release, and no release calls into a cached object. The glue body, the
  intrinsics catalog and the calling convention are unchanged; the `release`
  callback is not a catalog row
  ([platform host §4](../intrinsics/platform-host.md#4-the-release-callback-entered-at-zero)).
- **A property every frame carries.** None is added.

Rows TB-1 and VA-1 touch no emitted code either. *Grade:* asserted, with a
named falsifier: a module object cached before the change that, restored after
it, fails a platform cell its cold build passes.

## 5. Failure behaviour

| Failure | Where | Ending |
|---|---|---|
| The platform has no table | the release entry, step 1 | a `CompilationError` naming the platform; int refuses the run, or the link, at the `platform` form |
| An entry's key contains the placeholder | the release entry, step 1 | a `CompilationError` attributed to the unit, naming the key; int refuses the run, or the link, at the `platform` form |
| An entry's type is not concrete | the release entry, step 1 | the same, naming the key |
| Glue construction fails (a missing type definition or field substitution) | the registry | the registry's located error, attributed to the unit |
| The walk skips an entry | `closure_walk` | no release for it, and the host's hash omits it, so the load gate refuses in `--run` and `--link` |

Int's ending for a refusal is
[io integration §2.7](../int/io-integration.md#27-releases-owed-at-load-registered-before-execution):
the platform stays owed and every later run refuses until a load replaces it.

**The REPL's warn-and-load is the residual.** On a layout-hash mismatch the REPL
loads the platform anyway
([io integration §2.5](../int/io-integration.md#25-layout-hash-gate)). The platform's
keys then come from its stale artifact and can differ from the host's, and the
first release of such a key ends the process naming it
([platform host §6](../intrinsics/platform-host.md#6-failure-behaviour)). The
warning already names the remedy, which is to regenerate the schema and rebuild
the platform.

**A cache restore runs no gate.** A platform re-resolved on a cache hit is
loaded without the layout-hash gate
([io integration §3](../int/io-integration.md#3-open-gaps), a lead for `qa`).
If its library was rebuilt while the entry's cached artefacts stayed valid,
its keys can differ from the host's in the same way, with the same ending.
The release unit does not widen this gap; whether it is reachable is `qa`'s
attribution.

No key carries protected data: it is a type expression from the program's own
type definitions.

## 6. Public lines this interior needs

`arch` states the exact lines. As built, the backend adds one:

| Line | Shape | Row |
|---|---|---|
| `compile_platform_releases` | inputs: the platform's module path, the symbol tables, a Cranelift module that is `Module + CodeFinalizer`; output: a `BTreeMap` from key text to the existing `DropGlueArtifact`, or a `CompilationError`. The entry reads the roots itself (§2), so no roots parameter crosses and the caller cannot pass roots that differ from the gate's | HR-1c, +1 |

The result is the existing `DropGlueArtifact` in an ordered map; no named type
was added. Unchanged: `compile_to_module`, `CompilationArtifacts`,
`DropGlueArtifact`, `generate_schema`, `compute_layout_hash`,
`platform_effect_roots` and `PlatformLayoutCheck`. The walk's key-with-type
output is crate-private: its one consumer is the release entry.

## 7. Evidence

The cells this design needs, for `qa` to allocate. Each names what
discriminates.

**Module cells, in `crates/cranelisp-backend`** (the schema and release-entry
submodules, per [Principle 23](../arch/principles/23-tests-mirror-module-composition.md)):

1. **Keys are the parser's keys.** Roots reaching a bare ADT, an applied
   instantiation such as `(core/Option shapes/Rectangle)`, an instantiation
   with an applied argument, a type reached only through a `Vec` field, and an
   all-nullary type. Each key the release entry returns is found by
   `cranelisp_platform::Schema::parse(generate_schema(..)).lookup_type(key)`,
   and its `TypeShape` key is byte-equal. *Control:* the all-nullary type is
   in the parsed schema and absent from the releases; every other schema entry
   has a release.
2. **A release frees transitively, entered at one.** JIT the unit for a type
   with a `String` field. Allocate the block and its string through the host
   allocator, set the block's count to one, and call the artifact's address as
   `extern "C" fn(i64)`: the counted deallocations rise by two and neither is
   live. *Control:* at a count of two the call decrements to one and frees
   nothing.
3. **The two modes agree, and the unit owns no GOT.** The same roots on an
   object module export `drop_glue_symbol_name(unit, T)` for each owning key,
   the set the JIT run returns, and define no `__cranelisp_got_` symbol.
4. **The placeholder is refused.** A root whose instantiation has a function
   type argument is refused naming its key. *Control:* the same type at a
   concrete ADT argument compiles.
5. **Nothing to release.** Roots that reach only scalars and all-nullary types
   return an empty result without error.
6. **One path in two JIT modules.** Compile the same unit path and roots into
   two JIT modules and keep both. Each finalises, the two addresses for a key
   differ, and each release frees a block through cell 2's procedure. Then
   drop the first JIT and release once more through the second. *Control:*
   defining a body twice under one glue symbol in one module is refused as a
   duplicate definition, so names do collide where a namespace is shared.

**End to end.** The two parent-with-heap-child cells of
`tests/s127_platform_adt_boundary.rs` with their controls, in every mode and
with allocation parity, are row HR-1's grade (review §4.2). This design adds
one: a platform that holds the last reference to a block of an applied
instantiation releases it in `--run` and `--link` with allocation parity. It is
the only cell that carries an applied key's bytes through the start object's
data, so it discriminates a re-rendered or re-escaped key on that path. No
in-tree platform has an applied key today; `qa` decides the fixture.

**A diagnostic note.** The release's own decrement is tallied by the RC
statistics and the restore is not, so a platform-released block shows one more
decrement than increment in the tallies. Allocation parity is unaffected.

**Grades.**

- Release keys equal the artifact's keys: *structural*, by one walk; the
  platform's re-rendering is *measured* by cell 1.
- One unit path in successive JIT modules does not collide: *structural*, by
  the module's private namespace (§3.1); *measured* by cell 6.
- A key with no field-carrying variant gets no release: *structural*, by the
  registry's one classification.
- No cache step: *asserted, with the falsifier* of §4.

## 8. Hand-offs

**`design`(int)**: [io integration §2.7–§2.8](../int/io-integration.md#27-releases-owed-at-load-registered-before-execution)
is the caller this entry needs, and it is confirmed against §2–§3.1:

- **When.** The unit is compiled at the one settle before execution, from
  finalised tables, and at `--link`, not at load. Nothing in the entry depends
  on load timing: its inputs are the platform's path, the tables and a module. The settle
  is the stronger time, because the cache path restores the modules a schema
  type is defined in only after it re-resolves the platform, and the registry
  reads each definition it emits glue for (§5, "Glue construction fails").
- **Roots, owner and replacement.** The entry reads the roots from
  `platform_effect_roots` over the platform's table, as the gate does (§2).
  Each key registers with its address and the unit's shared JIT handle; a
  later settle for the platform replaces the keys it reaches, and an empty
  result registers nothing.
- **The unit path** is `platform.<name>` in a fresh JIT module per settle,
  which §3.1 confirms, and in one object per platform at link.
- **A refusal** from the entry is an error located at the `platform` form. It
  refuses the run, or the link, and the platform stays owed.
- **The macro-clause residual is int's.** A release that runs before the
  settle ends the process naming the key; the entry adds nothing to it.

**`design`(intrinsics)**: the release is entered as
[platform host §9](../intrinsics/platform-host.md#9-hand-offs) relies on:
canonical `drop<T>`, decrement first, `extern "C" fn(i64)`, no at-zero variant,
no release for an all-nullary type. Confirmed by §3.

**`arch`**: the lines of §6; the §1 reading of the forbidden "second compile
entry"; bounded contexts §3's account of the platform-interface codegen role,
which gains the release unit.

**`qa`**: the cells of §7.

## 9. Potential extensions, with triggers

- **Caching the unit.** Each settled platform load compiles its releases
  afresh.
  *Trigger:* a measured platform load in which that compilation is a material
  share of the time. Caching it would make the unit a persisted artefact with a
  sidecar and a cache step.
- **A structural type change in a session.** The unit is built against the
  host's type definitions at the settle. A live type is re-established only
  with an identical structure, and a changed structure takes effect at
  restart ([session transaction §2.6](../int/session-transaction.md#26-type-re-establishment-repl-185-148)),
  so a registered release cannot fall behind its type within a session.
  *Trigger:* a requirement that a session change a schema type's structure
  while a loaded platform names it. The unit would then be owed again at that
  change, and the platform's own compiled layout would need the same answer,
  which is a platform-interface question for `arch`.
