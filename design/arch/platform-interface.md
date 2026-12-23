# Platform interface — how a platform DLL exposes itself to the host

**Status.** Current cross-context contract, owned by `arch`. The user ratified
the three-exports model and the generated schema on 2026-06-07, and later ruled
per-platform export namespacing (S86), the single ABI with a single trampoline
(S96), the `ctx` vtable handle model (S97) and the closed poll-in / wake-out
boundary (S98). On 2026-12-11 the user approved the ABI 13 contract (the
version stamp, the tag-or-block view and release by type) and ruled that this
document, not the language specification, states the calling convention, the
value encodings and the callbacks (§5.6, §5.7, §6.6). On 2026-12-12 the user
approved ABI 14: the wrapper reads whether an ADT word is a tag or a block
from the type's case in the embedded schema. The document and
source state ABI 14. Open points are in §2.1. Earlier proposals and the delivery record
are in Git.

**Neighbouring authorities.** This document states the boundary; it does not
restate its neighbours.

- [Bounded contexts](bounded-contexts.md) §5 summarises the platform context and
  its invariants; §3 and §6 place the backend and binary responsibilities.
- Exact C-ABI items, their layout rules, the current `ABI_VERSION` and its
  per-version history live in rustdoc in
  `crates/cranelisp-platform/src/lib.rs`, `crates/cranelisp-platform/src/declare.rs`,
  `crates/cranelisp-platform/src/concurrency.rs` and
  `crates/cranelisp-types/src/scheduling.rs`.
- [Platform design](../platform/platform.md) and its siblings own the crate
  interior; [Writing platforms](../../user/guide/writing-platforms.md) is the
  author guide.
- [Effect concurrency](effect-concurrency.md) owns the concurrency architecture
  that §6.8 projects onto this boundary.
- Required language behaviour is in `spec/08-modules.md` (platform modules,
  search order) and `spec/10-io.md` §10.9–§10.10 (platform declarations, the
  `IO` return, no function crossing, ownership). The specification does not aim
  at platform compatibility between implementations (user ruling, 2026-12-11),
  so everything else about the boundary is this implementation's and is stated
  here.

**Section numbers are cited from source, tests and designs.** Keep them stable;
retire a number only with the incoming citations repaired in the same change.

---

## 1. Overview

A platform is a Rust crate, outside the compiler's own crates, that supplies
native effect functions to cranelisp programs. **It exports its ABI stamp and
exactly three things**, each namespaced by the platform name (§5.5.5). The stamp is the `ABI_VERSION` the
platform was built with, as data; a loader reads it before it calls the
platform or passes it anything (§5.8). The three things:

1. **Its GOT** — a function-pointer table, one slot per effect, in manifest
   order. Compiled code calls a platform effect indirectly through its slot
   (§5.1).
2. **Its manifest** — declarative data describing the platform and each effect.
   A live session builds the platform module's symbol table from it (§5.2, §5.3).
3. **Its schema and layout hash** — a compiler-generated description of the
   ADTs its signatures marshal, plus a hash binding that description to the
   host's live type tables (§5.5). A platform that marshals no ADT omits both.

The governing split:

> **The DLL builds the GOT — those are its facts. The host builds the symbol
> table — those are its invariants.**

A DLL knows its own function pointers. The host alone can decide module
mounting, sequence numbering and its Rust `SymbolTable` representation
consistently across every loaded module. So C-ABI facts cross the boundary and
the host composes the table from them (§3).

**One crate, two artifacts, two binders.** A platform crate builds a cdylib and
an rlib:

- a live session (REPL, `--run`, and the compile step of `--link`) opens the
  cdylib and resolves the exports with `dlsym`;
- `--link` statically force-links the rlib, so the same exports resolve as
  ordinary linker symbols. A linked executable contains no `dlopen`.

The two artifacts do not travel equally. The cdylib is self-contained and
meets the host only through the C layouts `ABI_VERSION` governs, so a cdylib
from any build loads when its stamp matches. The rlib is not self-contained:
it links only against the executable bundle of the Cargo build that produced
it (§2.1).

The platform's own code has no mode fork. Which platforms load is decided by the
program's `(platform name)` declaration.

**Consumers.** A linked executable reads each stamp, uses the GOT, enters each
manifest entry point once at startup (§7.3), checks the layout hash there and
registers the platform's releases (§5.7); it builds no symbol table. A stale
rlib therefore builds and refuses at run — the accepted trade against reading
symbols out of archives at build time (§5.5.4). A live session
uses all three exports.

**New capability rides an exported symbol, never manifest-struct growth.** A
platform adds an effect by adding a slot and a manifest entry.

**Vocabulary.** *GOT* is the function-pointer table (not "slab", which survives
only in source identifiers). *Manifest* is the declarative effect data. *Schema*
is the generated type-layout artifact.

## 2. Open points and settled questions

### 2.1 Open points

- **The GOT and layout-hash symbol names are formatted inline** on the emit and
  consume sides; only the manifest name has a shared helper (§5.5.5). Adding
  sibling helpers is an optional consolidation and a public-API change under the
  [gate](AGENTS.md#public-api-discipline). It is not owed.
- **A marker on a parameter or a result is the author's claim.** A field read
  is witnessed against the schema by the whole key (§5.7). A parameter's or
  result's word comes from the signature's type, and nothing compares the
  marker with it. A marker that names the wrong type reads fields wrongly and
  releases with the wrong key. For a macro-written marker the `adts:` check and
  the layout hash bound this; a hand-written marker is unchecked. Grade:
  asserted. Falsifier: an unknown-key ending, or a field-type refusal, on a
  value whose signature type is in the schema.
- **A product's author writes a tag arm that cannot be reached.** The view
  (§5.6) has two cases for every ADT, and a type with no field-less variant
  never takes the first. A marker that states this at compile time, checked
  against the embedded schema, would remove the arm. It grows the compile-time
  schema reader. Trigger: the rewritten platforms showing the arm as a
  recurring cost.
- **A macro clause runs before releases are registered.** A clause runs
  compiled code during compilation, before the settle (§5.7). A clause that
  passes a heap ADT to a platform function and drops the unforced `IO` reaches
  a release for a key the map does not yet hold, and the process ends naming
  the key. Nothing is freed wrongly. The user accepted the residual on
  2026-12-11; a `qa` cell pins the ending. Remedy, with its trigger (a program
  that needs such an expansion): a settle at clause invocation, in
  [io integration §2.7](../int/io-integration.md#27-releases-owed-at-load-registered-before-execution).
- **A platform loaded across a layout-hash mismatch has stale keys.** The REPL
  warns and loads (§4). The host registers the keys of its own regenerated
  schema, so a value whose key only the stale artifact holds ends the process
  at its last release. It fails stopped, in the one mode whose purpose is to
  regenerate the artifact.
- **`--link` binds only a platform built with the compiler.** This is a
  constraint of the delivered link step, not a requirement it fails: no
  requirement states that a platform built apart from the compiler links.
  `spec/10-io.md` §10.6.3 fixes what a program does in each mode it runs in,
  and is read here as silent on which platform builds a link accepts.
  - *What holds.* A platform's rlib refers to the platform crate and the Rust
    standard library by mangled Rust symbols, and the executable bundle, a
    static library, is what defines them. The two agree only when one Cargo
    build with one compiler produced both, as it does for every workspace
    member. An rlib from another workspace compiles its own instance of the
    platform crate, and the link fails on undefined symbols.
  - *Why it is tolerable.* The failure is at the build, with the linker's
    report, and nothing runs. The cdylib is unaffected, so the REPL and
    `--run` accept a platform built anywhere. Every platform today is a
    workspace member, and there are no external users (§6.8.0).
  - *What it leaves outside `ABI_VERSION`.* This one path joins platform and
    host by the Rust ABI, which §3 keeps off the boundary everywhere else.
    The stamp matches on such an archive; it is the link that refuses.
  - Grade: measured for the in-workspace case by the `--link` cells over the
    in-tree platforms; the refusal of an outside archive was observed once
    ([S128 evidence delta §16.2](../../tests/plan/s128-evidence-delta.md#162-cell-19-the-fixture-not-the-product))
    and has no cell.
  - *Trigger to make it a requirement:* the compiler is distributed to
    platform authors without its workspace (Phase H release), or a platform
    kept outside the workspace needs `--link`. Whether a released compiler
    must link such a platform is the user's to decide then. The remedy is a
    platform archive that is self-contained and meets the bundle only through
    the C ABI; it is undesigned.
- **Lazy reactor construction** is a workload-triggered refinement, not an
  obligation (§6.8.0a).

### 2.2 Settled implementation questions

- **q-tag-stability — settled.** Constructor tags are source-positional and
  schema entries are emitted from an ordered map, so regeneration over unchanged
  resolved source is byte-identical
  (`crates/cranelisp-backend/src/schema.rs::generate_schema`; its unit tests
  assert hash stability and change sensitivity).
- **q-schema-grammar — settled: an S-expression dialect.** The generator emits
  it and the platform crate parses it with its own replicated reader (§5.5.1).
  The grammar is stated once, in the module rustdoc of
  `crates/cranelisp-platform/src/schema.rs`. A grammar change is a named
  three-site change: the generator, that parser, and the compile-time scanner
  `crates/cranelisp-platform/src/declare.rs::schema_declares_type`.

## 3. The requirement

**A linked executable needs code pointers only.** It has no typechecker, REPL or
symbol-table scan. The exported GOT is a link-time data symbol resolved like
`__cranelisp_got_primitives` and every user module's GOT.

**A live session needs the GOT and a symbol table.** It typechecks call sites,
answers `/sig`, `/doc` and `/imports`, and dispatches GOT-indirect. The table is
host-built from the manifest.

**A DLL-built or serialised `SymbolTable` must not cross the boundary.**

- *Rust-ABI hazard.* `SymbolTable` is a generic `#[repr(Rust)]` type. Its layout
  is not a contract across compiler versions; a DLL built by another `rustc`
  would hand over a mis-laid-out value — silent corruption
  ([Principle 14](principles/14-ffi-layout-discipline.md)).
- *Serde format as ABI.* Shipping serialised bytes makes the wire format a public
  ABI every DLL author must track: heavier and more brittle than an array of
  pointers.
- *Host-owned invariants.* Slot adoption, mounting and sequence numbering must be
  decided once for all modules
  ([Principle 7](principles/07-single-source-of-truth.md)).

**Specification anchors.** `spec/08-modules.md` §8.9.3 makes a platform a
synthetic `platform.<name>` module whose functions all return `IO`; §8.11.3
orders the DLL search. `spec/10-io.md` §10.9 restricts the declaration to the
entry module. §10.10 requires three things of the boundary: every platform
function returns `IO`; no function value crosses; and a platform function
receives ownership of its arguments and gives ownership of its result, with
the implementation reclaiming a value the platform gives up and everything
that value holds. How each is met is implementation-defined, and this
document is where this implementation defines it: the calling convention and
encodings (§5.6), the ownership responsibilities (§5.7) and the callbacks
(§6.6). The specification describes the value representations and makes none
of them a stable ABI (`spec/12-runtime.md` §12.1). This document's encodings
are what make them a contract at this boundary, under `ABI_VERSION`.

An ADT's shape is declared in an ordinary module, never the DLL (§5.4).

## 3a. Application: the web-server platform

`exemplar/platforms/web/` is the first production platform to marshal
application ADTs. It applies this model without extending it.

- **Model A — cranelisp owns the serve loop.** The platform supplies leaf
  effects (`bind-listener`, `accept-conn`, `read-conn`, `send-conn`); the accept
  → handle → send → recur loop is tail-recursive cranelisp. The leaves are
  poll-shaped (§6.8), so the loop is also the seed for concurrent serving.
- **Model B — a platform-owned loop calling back into a cranelisp handler — is
  retired by design.** The platform-effect boundary is poll-in / wake-out only:
  no closure crosses it, `HostCallbacks` gains no closure-invocation entry, and
  no `CLClosure`/`CLFn` wrapper exists. The ruling and its grounds are in
  [effect concurrency](effect-concurrency.md) §12.1. An uninvertible synchronous
  C dispatcher is handled inside the platform, in Rust, exposing only a
  poll-shaped effect.
- **Platforms do not declare ADTs.** `Listener`, `Connection`, `Request` and
  `Response` are ordinary types in `exemplar/web.cl`, referenced from the
  signatures as `web/Request` and so on. The DLL reads fields by name against
  the embedded schema and constructs values through
  `HostCallbacks::alloc_with_tag` (§5.5). Request accessors are ordinary
  cranelisp field access, not platform functions.
- **Hand-rolled HTTP/1.0 over `std::net`, no external crate.** A showcase
  platform stays legible and dependency-light
  ([Principle 6](principles/06-complexity-has-a-budget.md)).
- **Integration is the ordinary path.** The crate is a workspace member building
  both artifacts; `web.cl` resolves by ordinary module resolution; the e2e link
  prerequisites build it alongside the other platforms.

## 4. The platform-author experience

The author guide is [Writing platforms](../../user/guide/writing-platforms.md).
The boundary fixes the following.

- **Effect functions** are `extern "C"` Rust functions over the `CL*` wrapper
  family, defined outside the macro. ADT fields are read **by name**, never by
  hard-coded offset, and only from a block: `r.view()` answers a tag or a
  block, and the block offers `read_field("w")` (§5.6).
- **`declare_platform!`** is invoked once per DLL. It names the platform, lists
  the effects in slot order with fully-qualified signatures, a docstring,
  parameter names and a concurrency key (§6.8.0), and — for a platform that
  marshals ADTs — embeds the generated schema with
  `schema: include_str!("<name>.platform-schema")`. There is no schema
  declaration dialect: the embedded file is machine-written and never
  hand-edited. The macro's keys are documented on
  `crates/cranelisp-platform/src/declare.rs::declare_platform`.
- **The platform's types are an ordinary `.cl` module** (§5.4), for example
  `platforms/shapes/` with `(deftype Rectangle [:Int w :Int h])` in `shapes.cl`.
- **The generate cycle** is *write signatures → build → load in the REPL →
  `/platform-schema <name>` → save the printed text as the embed file → rebuild*
  (§7.2a). It re-runs whenever a signature or a reachable `deftype` changes
  shape.
- **The REPL is the regeneration bootstrap.** Regeneration requires loading the
  platform, and the first build necessarily carries an absent or stale schema.
  So on a hash mismatch the REPL warns and loads, while `--run` and `--link`
  refuse (§5.5.4). This is the single deliberate mode asymmetry in the contract.

## 5. The language / ABI constructs

### 5.1 The exported GOT — the DLL's facts

- **Symbol and shape.** `__cranelisp_got_platform_<name>` is a static
  `[AtomicPtr<u8>; GOT_TABLE_SIZE]` in a writable data section, modelled on the
  primitives GOT (`__cranelisp_got_primitives`).
- **Manifest order is GOT slot order.** The macro emits the GOT population and
  the manifest from one declaration list, so slot *i* and manifest entry *i* are
  the same function by construction. The host adopts `got_slot = manifest index`;
  it allocates no slots for a platform module. Guarded by the macro's
  order test in `crates/cranelisp-platform/src/declare.rs`.
- **Population.** The static starts null. The manifest entry point stores each
  function pointer into its slot, so **the GOT is valid only after the manifest
  entry point has run** — at load in a live session, and from the startup stub
  in a linked executable (§7.3), in both through the host's one door (§5.8).
  A const-initialised array whose entries are
  linker relocations was the originally preferred form and is not built; it
  would change no symbol and no consumer, and is not owed.
- **The host wraps; it never copies.** A live session builds the platform
  module's `GotTable` over the exported address with
  `crates/cranelisp-types/src/got.rs::with_static_backing`. The exported table is
  the only function-pointer table ([bounded contexts](bounded-contexts.md) §5
  invariant 1). Writability is required because the `(trace …)` GOT swap reaches
  platform slots like any other slot.

### 5.2 The manifest

`PlatformManifest` and `PlatformFn` are `#[repr(C)]` layout contracts governed by
`ABI_VERSION`; rustdoc owns their exact fields. The entry point's type is
stated once, as `PlatformManifestEntry`.

- The manifest carries the facts the host cannot derive: platform name and
  version, and per effect its cranelisp name, type-erased function pointer,
  parameter count, signature
  text, docstring, parameter names and concurrency descriptor (§6.8.0).
- **No ABI version.** The version is established from the stamp before the
  manifest exists (§5.8), so the manifest holds no second copy of it
  ([Principle 7](principles/07-single-source-of-truth.md)).
- **No exported function names.** Dispatch is slot-indexed, so an effect needs no
  linker-visible name; there is no per-function mangled name in the manifest.
- **No schema field.** Neither the schema text nor the layout hash is a manifest
  field. The schema is embedded in the DLL and read DLL-side; the hash is its own
  data symbol (§5.5.4).

### 5.3 The symbol table the host builds

Per effect, the host inserts one definition into the `platform.<name>` module
(`src/platform.rs::stage_platform`):

| Field | Source |
|---|---|
| Name | The manifest's cranelisp name. |
| Scheme | The signature text, parsed and checked with **fully-qualified leaf references** (`primitives/Int`, `shapes/Rectangle`). A bare lowercase leaf is a type variable and is refused; every effect must return `IO`. |
| Origin | `CallableOrigin::PlatformEffect` carrying the scheduling class and poll shape derived from the concurrency descriptor. |
| GOT slot | The manifest index (§5.1). |
| Docstring, parameter names | Manifest metadata for REPL introspection. |
| Visibility | Public — a host invariant. |

- **No imports are injected into the platform module.** Signatures are
  fully qualified precisely so that resolution needs no injected scope.
- Everything else — sequence numbering, mount order, the GOT wrapper — is a host
  invariant.
- **The session retains the DLL handle for its lifetime**
  (`src/session_v4.rs::kept_dlls`). No DLL unloads
  mid-session, which keeps slot pointers valid.

### 5.4 ADTs are ordinary modules

- A platform's data types are ordinary `.cl` modules compiled through the normal
  pipeline. They land as ordinary type and constructor entries; a program builds
  and matches them like any user ADT. The platform declares nothing about them.
- **Discovery is ordinary module resolution** (`src/pipeline.rs::resolve_module_file`,
  `spec/08-modules.md` §8.11). There is no platform-specific discovery or
  `platform.<name>.*` mounting for type modules. The accepted cost is that the
  binary and its type module are not automatically co-located; the layout hash
  exists to catch exactly that deployment drift (§5.5.4).
- **Load-ordering invariant.** A type module is in the symbol tables before any
  signature naming it is checked. The loader drives each referenced module as a
  dependency first (§7.2).
- **Two-module rule.** Because the type module is checked before the platform
  registers, it must not import that platform. Wrappers that call the platform's
  effects live in a different module
  ([poll-leaf authoring](../platform/poll-leaf-authoring.md) §6).

### 5.5 The field-by-name design — compiler-generated schema, bound by hash

Putting the `deftype` outside the DLL leaves the DLL's Rust code with no
compile-time view of the layout. The resolution:

> **Layout truth lives in the resolved module graph. The compiler reads it,
> closes over nested types and writes the schema as a build artifact. The
> platform embeds the artifact; a layout hash binds it to the live tables.**

Rejected alternatives, and why they stay rejected:

- *A hand-authored DLL-side schema dialect* — a second, weaker type system that
  cannot compose with constructors, `match` or traits
  ([Principle 7](principles/07-single-source-of-truth.md)).
- *Embedding the `.cl` source* — `include_str!` captures lexical file content,
  but layout is whatever the resolved graph produces. The two diverge as soon as
  a type module imports or re-exports an ADT. It would also need the DLL and the
  host to agree on a canonical form without the platform crate depending on the
  frontend.
- *The host as a layout oracle* (a field-index callback plus a baked link-time
  blob) — two new channels to avoid embedding one text file.
- *Build-script-generated Rust bindings* — a second maintained copy of the
  layout, creating the drift it polices.
- *A schema pointer in the manifest, or a host schema-validation callback* —
  there is no DLL-authored schema to carry or validate.

#### 5.5.1 The `/platform-schema <name>` command

A REPL introspection-family command over a **loaded** platform
(`src/repl/commands.rs::handle_platform_schema`). It:

1. **derives the root set** — every ADT named in a platform effect's scheme;
2. **takes the transitive closure** over constructor field types — nested ADTs
   join, scalar leaves terminate;
3. **prints the schema text** with a `;; layout-hash:` header line.

`/platform-schema` is the only producer and the platform build the only
consumer. The platform crate's parser reads the artifact DLL-side for the field
name → offset map. That parser **replicates** the small grammar instead of
depending on the frontend, which would invert the dependency direction
([Principle 3](principles/03-dependency-flows-toward-stability.md)).

#### 5.5.2 The schema shape

```
Map<FQTypeName, (Case, Vec<(CtorName, tag, Vec<(Symbol, FieldType)>)>)>

FieldType ::= Scalar(FQTypeName)              ; primitives/Int, primitives/String, …
            | Adt(FQTypeName, Vec<FieldType>) ; geometry/Point, (Option shapes/Rectangle)
            | Vec(FieldType)                   ; (Vec primitives/Int)
```

- Each type maps to its constructor list; a constructor carries its name, heap
  tag and ordered **named, typed** fields. A product is the one-constructor
  case; an enum's constructors have no fields.
- **Each entry carries its type's case**, the
  [representation](interfaces.md#sum-type-representation) of the type's
  values, as the number `cranelisp_types::SumRepr::code` writes. The generator
  derives it with `sum_repr`; the wrapper reads it with `from_code`. The
  layout hash covers it, so a platform holds no policy of its own: an artifact
  generated under another policy has another hash (§5.5.4). The entry's
  syntax is
  [platform design §6.2](../platform/platform.md#62-what-the-schema-says-about-a-types-case).
- **Typed fields make nesting work.** Reading field `origin` of a `Rectangle`
  yields the field type `geometry/Point`, which is looked up in the same map.

#### 5.5.3 Concrete instantiations — keys are structured type expressions

Platform signatures are monomorphic, so the generator emits concrete
instantiations with type arguments substituted. **The map key is the structured
type expression itself** — `(Option shapes/Rectangle)` — never a human-readable
mangle. The key is machine-written and machine-read; no person pastes it.

#### 5.5.4 The layout hash — bind the artifact to the live tables

- **What is hashed.** The canonical text of the whole generated schema: one hash
  per platform. It is comment- and whitespace-insensitive by construction
  because the generator emits canonical text.
- **Where it is carried.** As the artifact's `;; layout-hash:` header and as the
  data symbol `__cranelisp_layout_hash_<name>`, extracted from the header at
  platform compile time. The symbol is the hash's bytes followed by a NUL, a
  C layout like every other boundary datum
  ([Principle 14](principles/14-ffi-layout-discipline.md)). A reader meets it
  only after the stamp has matched (§5.8), because a platform built before
  ABI 13 exports a Rust string reference under the same name. An absent or
  headerless artifact yields an empty hash, which is how a first build is
  tolerated. A platform without a `schema:` arm
  exports no hash and is not gated.
- **Which line is the header** (row LH-1). The header is the first line that
  begins with `;; layout-hash:` at its first byte; its trimmed remainder is
  the hash (`crates/cranelisp-platform/src/declare.rs::extract_layout_hash`).
  - The marker anywhere else, indented or mid-line, is the author's text.
  - The author owns the comment preamble above the generated region and must
    not begin a line of it with the marker: such a line is the header.
  - The generator writes the header at a line's start, so every generated
    artifact reads as before.
- **One generator, one hash routine, both in the compiler.** The host
  regenerates the schema from its live tables and hashes that
  (`crates/cranelisp-backend/src/schema.rs::compute_layout_hash`). The DLL's
  hash was produced by the same code at `/platform-schema` time, so agreement on
  canonical form holds by construction and the platform crate carries no
  canonicaliser.
- **The gates.**
  - *Session load* (`src/process_form/platform.rs::layout_hash_gate`): after the
    type modules are registered and the signatures checked, regenerate, hash
    and compare with the DLL's symbol. The REPL warns and loads (§4); every other run mode
    refuses with `PlatformError::LayoutHashMismatch`, naming the platform, both
    hashes and the regenerate-and-rebuild guidance. `--link` loads the cdylib
    through this gate during compilation.
  - *Linked executable start.* The compiler bakes its regenerated hash into the
    startup object; the stub compares it with the statically linked symbol
    before `main` and aborts with the same guidance
    (`crates/cranelisp-intrinsics/src/layout.rs::cranelisp_check_layout_hash`).
    This binds the **rlib**, which the load gate never sees. A stale rlib
    therefore *builds* and refuses at *run* — the accepted trade against
    teaching the compiler to read symbols out of archives at build time.

#### 5.5.5 Export naming — every per-platform export is name-suffixed

**Invariant.** Every C-ABI symbol a `declare_platform!` invocation exports
carries a `_<name>` suffix, where `<name>` is the **raw `name:` literal
verbatim** — not the hyphen-to-underscore crate form, which is used only for
rlib filenames. The host computes the same names from the platform name, so emit
and consume agree ([Principle 7](principles/07-single-source-of-truth.md)).

| Symbol | Kind | Purpose |
|---|---|---|
| `__cranelisp_abi_version_<name>` | data, one `u32` | The ABI stamp (§5.8). Its name pattern and representation are outside `ABI_VERSION` and never change. |
| `__cranelisp_got_platform_<name>` | data | The GOT (§5.1). |
| `cranelisp_platform_manifest_<name>` | `extern "C"` function | The manifest entry point (§5.2). |
| `__cranelisp_layout_hash_<name>` | data | The layout hash (§5.5.4); present only with a `schema:` arm. |

- **Why.** Several platforms force-link into one executable; an un-suffixed
  export is a duplicate definition at link.
- **The manifest name and the stamp name each have one source of truth:**
  `crates/cranelisp-platform/src/lib.rs::platform_manifest_symbol` and
  `platform_abi_version_symbol` beside it. The macro cannot call a function
  inside an `export_name` attribute, so it concatenates the same literal, and
  a unit test pins each pair equal. Host consume sites call the helper and
  never format the name inline.
- **The host knows the name before it reads the manifest.** It comes from the
  `(platform name)` declaration, which is also the DLL lookup key.
- The GOT and hash names are formatted inline on both sides (§2.1).

#### 5.5.6 A schema key names one concrete type

Only concrete types cross, so only concrete types have keys. A key is the
generator's text for one concrete type, bare (`shapes/Rectangle`) or an
applied structured expression (§5.5.3); a parametric type is never a key. One text
serves three uses, compared as bytes:

- the schema lookup behind a field read;
- the field witness: a field read through a marker passes exactly when the
  marker's `CLAdtType::TYPE_NAME` equals the field's declared type as the
  schema parser renders it;
- the release key (§5.7).

The `adts:` list of `declare_platform!` writes markers for bare keys. A marker
for an applied key is written by hand.

### 5.6 The calling convention and the value encodings

`spec/10-io.md` §10.10 leaves both to the implementation. This section is
their one statement, and `ABI_VERSION` governs it: a change to what a crossing
word denotes steps the version even when no offset moves.

**The call.** A platform effect is called with the C calling convention of the
host target. Every parameter is one 64-bit word, in declaration order, and the
result is one 64-bit word. The declared type of each position fixes how its
word is read; nothing in the word says its type. A blocking effect is such a
function returning an `IO` node; a poll-shaped leaf has the `PollFn` shape of
§6.8.

**The encodings.** The platform crate supplies one transparent wrapper per
row, and the wrapper is the supported way to read or build the word.

| Language type | The word | Wrapper | Counted |
|---|---|---|---|
| `Int` | The value, 64-bit two's complement. | `CLInt` | no |
| `Bool` | `0` for false, `1` for true. | `CLBool` | no |
| `Float` | The IEEE 754 binary64 bit pattern. It is not a numeric conversion. | `CLFloat` | no |
| `String` | The allocation base of a string block. | `CLString` | yes |
| An ADT value held as a tag | The constructor's tag. | `CLAdt<T>`, viewed as `CLAdtView::Tag` | no |
| An ADT value held as a block | The allocation base of a tagged block whose fields are words encoded by this table. | `CLAdt<T>`, viewed as `CLAdtView::Block` | yes |
| `IO a`, as a result | The allocation base of an IO node the platform built with a `CLIO` constructor. | `CLIO<CL>` | yes |

- **Tags.** A type's constructors are tagged from zero in definition order.
- **The type decides whether a word is a tag or a block.** `cranelisp-types`
  derives one case for each sum type
  ([sum-type representation](interfaces.md#sum-type-representation)): every
  value a tag; every value a block, where a field-less constructor is a block
  with no fields; or a tag for a field-less constructor and a block
  otherwise. Emitted code, the generated releases, intrinsics, the binary and
  the wrapper all ask that case
  ([Principle 7](principles/07-single-source-of-truth.md)). Only the third
  case compares the word, with a bound `cranelisp-types` keeps private.
- **What a platform compiles in.** The word below which no block's base lies,
  and the numbering of the cases, both through `cranelisp_types::SumRepr`. A
  change to either steps `ABI_VERSION`. The policy that chooses a type's case
  is not compiled in: the case arrives in the schema (§5.5.2).
- **The wrapper's type carries the two ADT cases.** `CLAdt<T>` holds the word.
  `view()` reads `T`'s case from the embedded schema, and it answers
  `Tag(u32)` or `Block(CLAdtBlock<T>)`. The field readers exist only on the
  block, so a field read on a tag has no receiver and does not compile
  ([Principle 20](principles/20-model-invariants-by-representation.md)).
  `read_tag`, the count operations and `construct` work on either case.
  `construct` builds only a value of its type: it refuses a tag and field
  count that name no constructor of `T`. For a field-less constructor it
  returns the tag and calls no host entry when the type holds such a
  constructor as a tag, and builds a block with no fields otherwise.
- **A platform that uses `CLAdt` embeds a schema.** A view of a type the
  embedded schema does not hold ends the process. An embedded schema that
  does not parse is not installed, and the layout hash is then the one judge
  of the stale artifact (§5.5.4).
- **A heap word is always an allocation base**, the address of the block's
  header, never a payload address. The header holds the block's size and its
  reference count. Block layouts are stated in rustdoc: the tagged block at
  `HostCallbacks::alloc_with_tag`, the string beside `CLString`, and the IO
  nodes a platform builds beside `CLIO`. Which IO nodes are governed is
  [platform design §4.3](../platform/platform.md#43-version-discipline)'s
  rule: a node layout is governed when a platform constructs or reads it.
- **A type with no row has no wrapper.** `Vec` and any other type cross as
  their one-word representation, and the crate offers no reading of that
  word.
- **No function type appears** in a platform signature or in any type it
  reaches (`spec/10-io.md` §10.10), so no closure has an encoding here.
- **The wrappers do not make a forged word safe.** None of the crate's typed
  constructors accepts an IO node as a value, and `CLType` is public and
  unsealed. Those are properties of the supplied wrappers. A word an author
  forges, through `from_raw` or a raw field, is the author's defect.

**Declined, and not to return:**

- *A tag test inside one-case wrapper methods.* It stops the crash on a
  tag and leaves a field read on a tag as a runtime refusal. A helper that
  returns the block or panics is the same refusal.
- *A public constant for the block floor.* A platform that compared a word
  with it would decide without the type's case.
- *The host converts at the crossing.* It gives a value a second
  representation, and it cannot reach a field-less variant held in a field of
  the value that crosses.

### 5.7 Ownership and release: who does what

`spec/10-io.md` §10.10 states the responsibility: a platform function receives
ownership of its arguments and gives ownership of its result, and when the
platform gives up a value the implementation reclaims it and everything it
holds. This section assigns the work. The split is chosen so that the common
operation is local and each fact has one owner: **the platform counts, and the
host allocates, releases and frees.**

| Party | Responsibility |
|---|---|
| The caller (emitted code) | Transfers one reference to every counted argument and does not release it after the call. Owns the one reference the result arrives with. |
| The platform | Owns each counted argument. Keeps it, moves it into its result (for example into an `Effect` thunk's captures), or gives it up. Counts for itself: the wrapper increments and decrements the block's count directly, with the atomicity emitted code uses, and no count operation crosses the boundary. Gives up a value by dropping its `CLOwned`. When that decrement takes the count from 1 to 0, hands the value to the host exactly once and does not touch it again. Builds every heap value through the host's allocation entries. Never deallocates a block, and never walks a value to release what it holds. |
| The host | Allocates every block. Frees every block, through the allocator's one counted free. Holds the one releaser for each concrete type, the release the backend generates for that type, and no other. Registers a platform's releases before any compiled code that can call the platform runs. |

**What "hands the value to the host" means, by encoding.**

| The value | The last reference goes to | Why |
|---|---|---|
| A `String` | `free(base)` | A string refers to nothing, so its one block is the whole value. |
| An ADT block | `release(base, key)`, with the schema key of its concrete type (§5.5.6) | A block can hold strings and other values. The host's generated release for that type releases each and frees the block. |
| An ADT tag, or an uncounted scalar | nowhere | There is nothing to reclaim. |

A wrapper's drop does this; an author writes no release code and no key.

**Why this split.**

- *Correct.* A value has one way out of the heap in every mode, and one body
  of code per concrete type decides what it holds
  ([Principle 7](principles/07-single-source-of-truth.md)). The allocator's
  ledger sees every block, so the diagnostic modes hold for platform-freed
  values. A platform need not share the host's allocator.
- *Simple.* The platform crate holds no type knowledge beyond field names. It
  does not learn which fields are counted, and it carries no releaser.
- *Performant.* Counting is a local atomic operation. The boundary is crossed
  once in a value's life, at its last reference, with one key lookup.

**Declined, and not to return:**

- *The host performs every decrement.* Each would cross the boundary with a
  key lookup, and the entry would be a reference-count entry
  ([effect concurrency](effect-concurrency.md) §12.1).
- *The platform walks its schema to release fields,* or *the host walks schema
  data.* Either is a second releaser beside the generated one.
- *The author releases the fields.* Every platform would repeat it by hand,
  and a missed field is a silent leak.
- *`release` falls back to `free` for a key it cannot serve.* That frees one
  block and leaks the rest silently.

**Registration.** The host holds a platform's releases in one map, by key
text, and registers them before any compiled code that can call the platform
runs: a live session at one settle before each driver run, a linked executable
before `main` (§6.4, §7.3). The contract is the order, not a moment. Grade:
structural for the driver paths, because the one readiness step every driver
run requires performs the settle; the residual is the macro clause of §2.1.

**Field reads are witnessed.** `read_field` and `own_field` refuse, with a
panic naming the type and the field, a read whose marker key differs from the
field's declared type (§5.5.6), and a read that names one constructor against
a block of another.

### 5.8 Version alignment before any exchange

A platform and a host exchange C layouts that `ABI_VERSION` governs, so they
establish that they agree before either uses one.

1. `declare_platform!` exports `__cranelisp_abi_version_<name>`: one `u32`, in
   native byte order, holding the `ABI_VERSION` the platform was built with.
2. A loader reads that symbol first. The read is the whole bootstrap: nothing
   is called and nothing is passed.
3. A loader refuses a platform whose stamp is absent or differs from the
   host's `ABI_VERSION`. The entry point is not called.
4. Only then does the host build its callbacks and call the entry.

- **One door.** Steps 3 and 4 are one function, intrinsics'
  `platform_host::load_platform_manifest`. It takes the stamp's value and the
  entry, and it is the only way either loader obtains a manifest; the
  callbacks builder is private to it. The compiler's loader and the linked
  start therefore cannot call the entry before the comparison, and cannot
  differ ([Principle 18](principles/18-enforce-invariants-structurally.md),
  [Principle 11](principles/11-single-pipeline-mode-parameters.md)). Grade:
  structural by convergence for the order. The entry remains a function
  pointer that unsafe code could call directly; no type prevents that.
- **There is one ABI and no accepted range** (§6.8.0). A platform built at
  ABI 12 or earlier exports no stamp and is refused for that reason, with
  rebuild guidance.
- **The stamp is outside `ABI_VERSION`.** A later change to how alignment is
  established adds a symbol and keeps this one.
- **A refused platform contributes nothing:** no callbacks reach it, no
  manifest is read, and no table wraps its GOT.
- **What the stamp does not cover.** Opening a dynamic library runs its
  initialisers before any symbol is read. The stamp aligns layouts between
  cooperating builds; it is not a defence against a hostile library.

---

## 6. The implementation — mapped onto crates

### 6.0 The schema generator and the `/platform-schema` command — placement

- **The command is binary/REPL dispatch.** It looks up the loaded platform's
  table, calls the generator and prints the text.
- **The generator lives in `cranelisp-backend`**
  (`crates/cranelisp-backend/src/schema.rs`), for two reasons: the closure walk
  with concrete-instantiation substitution is the walk the trace
  display-descriptor baker already needs ([tracing](tracing.md)), and the
  link-time hash computation runs where no REPL exists, so the generator cannot
  be a REPL-only module. Backend already depends on the
  types crate, so no dependency edge is added.
- **One generator, three callers:** the command, the session-load gate and the
  link-time hash bake.
- **Share the walk, not the serialisation.** The schema module is the single
  home of the substitution primitives; the trace baker consumes them. The baker
  emits a program-lifetime binary descriptor and the generator emits
  build-artifact text. Forcing one output format on consumers with different
  lifetimes would over-couple them
  ([Principle 6](principles/06-complexity-has-a-budget.md)).

### 6.1 Platform crate (`cranelisp-platform`)

`declare_platform!` emits the stamp and the three exports (§5.5.5) and, inside
the manifest entry point: initialises the host context from the supplied
`HostCallbacks`, parses and installs the embedded schema when present,
populates the GOT (§5.1) and returns the manifest. The schema parser, the view
and the name-based field readers on `CLAdtBlock` are this crate's;
construction goes through the host allocator, and the last reference goes back
to the host (§5.7, §6.6). Interior:
[platform design](../platform/platform.md).

### 6.2 Backend (`cranelisp-backend`)

Backend does not emit the platform's GOT — the DLL exports it. A call to a
platform effect emits **GOT-indirect dispatch** against
`__cranelisp_got_platform_<name>` at the entry's slot, imported as a data symbol
and resolved by `dlsym` (JIT) or the linker (`--link`)
(`crates/cranelisp-backend/src/compiler/apply.rs`). This is structurally the
dispatch used for a user-module function. Backend also owns the schema generator
(§6.0), the release unit (below), the effect-name stamp ([bounded contexts](bounded-contexts.md) §5
invariant 9) and poll-node construction (§6.8).

**The release unit.** `compile_platform_releases` compiles, for one loaded
platform, the canonical release of every owning entry of its regenerated
schema, and returns each key's text with its release artefact. The set is the
schema's, not the signatures': a platform can hold the last reference to a
field it took with `own_field`. The keys come from the walk that generates the
schema, and every body from the one drop-glue registry, so a release reached
from a platform is the release emitted code calls for that type
([bounded contexts](bounded-contexts.md) §3 invariant 1). The unit is never
cached. Interior: [platform releases](../backend/platform-releases.md).

### 6.3 Why platform dispatch is GOT-indirect

Direct imports of per-function exported names were rejected as the dispatch
mechanism for three reasons, which are why they must not return:

1. **No GOT swap.** A direct call is fixed at link and cannot take part in the
   `(trace …)` copy-swap.
2. **Two dispatch paths for one concept.** Platform effects would dispatch by
   name while user, stdlib and primitive functions dispatch by slot
   ([Principle 7](principles/07-single-source-of-truth.md),
   [Principle 11](principles/11-single-pipeline-mode-parameters.md)).
3. **A flat-namespace hazard.** Exported effect names squat in the runtime's
   `cranelisp_*` prefix, collide between platforms at link, and require a
   hand-kept agreement between an attribute and a manifest string that a live
   session never exercises — so a typo surfaces only under `--link`.

Slot-indexed dispatch through a per-platform-named GOT removes all three, in all
three run modes.

### 6.4 Binary (`src/`) — load path

The platform load path belongs to the binary
(`src/process_form/platform.rs`, `src/platform.rs`); its interior is
[integration design](../int/int.md). The boundary obligations, in order:

1. Resolve the DLL by the specified search order and open it.
2. Read the stamp and enter the platform through the host's one door (§5.8).
   An absent stamp is `PlatformError::LoadFailed` with rebuild guidance; a
   different one is `PlatformError::AbiVersionMismatch`. Lift the manifest
   into owned descriptors.
3. Drive every type module a signature references as an ordinary dependency
   before any signature is checked (§5.4).
4. Build the symbol table (§5.3) aside from the session's tables.
5. Apply the layout-hash gate to that table (§5.5.4).
6. In one step: retain the DLL handle for the session, wrap the exported GOT
   in place, publish the table and owe the platform's releases.
7. Register the owed releases at one settle before the next driver run, each
   with what keeps its code mapped (§5.7;
   [Principle 22](principles/22-published-pointers-have-retention-owners.md)).

**A refused platform leaves nothing behind.** After a refusal at any step, no
table in the session wraps the platform's GOT and no release is registered for
it. The library is closed on a refusal, so a table left wrapping its GOT
would point at unmapped memory. The table is therefore published only in
step 6, after every refusal point; the interior is
[io integration §2.4](../int/io-integration.md#24-registration-checked-aside-published-with-the-library).

A cache hit re-runs this same path for each persisted platform declaration; a
load failure is a cache miss.

### 6.5 Cache

A platform adds nothing to the persisted module metadata. Its types cache as
ordinary modules, there is no schema literal to round-trip, and function
pointers are re-established by re-running the load path (§6.4). The cache
version history in `crates/cranelisp-backend/src/cache/mod.rs` records the
removed field.

A platform is a member of the dependency record of every module that reaches
it, keyed by the interface the session staged for it: each effect's name,
slot, signature, scheduling class and the other staged facts, in manifest
order. A library rebuilt with an effect moved, retyped or reclassified
therefore invalidates its cached importers with no source edit; the
layout-hash gate (§5.5.4) alone does not, because it binds the library to its
type modules and reads no cached object. The record and the key are private
to the binary ([int §7.6.6](../int/int.md#766-platform-members-act-1139)).
The cell `tests/cache.rs::rebuilt_platform_with_reordered_effects_rebuilds_its_importer_run`
measures it.

### 6.6 Host callbacks and retired surface

- **`HostCallbacks` is the host heap's surface and nothing else:** two
  allocation entries (`alloc`, `alloc_with_tag`), a free of one block by its
  base (`free`), and a release of one value by its type (`release`). It is
  built in one place, private to intrinsics' `platform_host`, and reaches a
  platform only through the door of §5.8. Any other capability rides exported
  symbols, so the struct does not grow for one; layout changes bump
  `ABI_VERSION` freely, with no reserved-slot hedging. Rustdoc owns each
  entry's signature.
- **No entry calls a closure, and none raises or lowers a count the platform
  holds.** `free` and `release` take a block whose count the platform has
  already taken to zero. This is what keeps the boundary poll-in, wake-out
  ([effect concurrency](effect-concurrency.md) §12.1).
- **The allocation entries.** `alloc` serves the strings and IO nodes a
  platform builds; `alloc_with_tag` builds a tagged ADT block from a tag and
  its field words. The host is never asked for a block with no fields: a
  field-less variant is its tag (§5.6). Every block starts with a count of
  one, which the platform owns.
- **`free(base)`: one block.**
  - *Caller.* The argument is the block's allocation base. The block came
    from this host and its header is intact. The caller's decrement took its
    count from 1 to 0; the caller calls once for it and does not read or
    write the block afterwards. The platform crate calls it for a string
    only.
  - *Host.* The block leaves the heap by the same path as a free made by
    emitted code: it is counted, it leaves the debug live set, and the
    quarantine and scrub modes apply to it. It frees the block named and
    nothing the block refers to. It returns nothing, does not re-enter the
    platform, and is safe from any thread on which a wrapper is dropped.
- **`release(base, type_key, type_key_len)`: one value.**
  - *Caller.* As `free`. The key is the schema key of the block's concrete
    type (§5.5.6), which the wrapper takes from its marker.
  - *Host.* Releases everything the block refers to and frees the block, by
    the generated release for that concrete type, through the same counted
    free. It is safe from any thread on which a wrapper is dropped. The host
    holds no lock of its own while the release runs.
  - *It can re-enter a platform, through one path.* A released value can hold
    an `IO` whose effect node discharges a platform thunk, and that thunk's
    captures can release in turn. That is why no lock is held. The host's own
    teardown discharges platform thunks the same way.
  - *An unknown key ends the process,* with a report naming the key
    ([bounded contexts](bounded-contexts.md) §4b invariant 13). The host
    never frees the one block and continues.
  - *How the host enters its release is its interior:* it restores the count
    of the block it was given to one and calls the canonical release, so no
    second release body exists per type
    ([platform host §4](../intrinsics/platform-host.md#4-the-release-callback-entered-at-zero)).
    It counts nothing for the platform, which holds no count on a block it
    has handed over.
- **Before a host is installed** each slot holds a crate-private fallback
  that ends the process. Once a host has entered the manifest entry point,
  every call goes to that host. The fallbacks are the platform crate's
  interior ([platform design](../platform/platform.md)).
- **Grades.** *Measured* for `free`: the balance cells of defect 1018 and a
  `CRANELISP_ALLOC_PARITY` run read the host's ledger after a platform
  function has dropped the last reference
  ([S126 evidence plan §2](../../tests/plan/s126-evidence-delta.md#2-attribution-of-1018-cranelisp-platform)).
  *Measured* for `release`: the cells of condition 57 in the
  [S128 evidence delta](../../tests/plan/s128-evidence-delta.md) observe that
  a parent whose child is on the heap balances, and that an unknown key ends
  the process. They were red at ABI 12, which is their detection proof, and
  pass in the S128 acceptance runs (delta §17 and §20).
- **Retired, and not to be reintroduced:** the schema declaration dialect with
  its DLL-side marker and lookup plumbing; the host schema-validation callback
  (superseded by the layout-hash gate); per-function exported names and
  name-registered JIT symbols; injected imports in the platform module; a schema
  literal in the cache; a per-type `/abi` emitter and mangled instantiation
  names (subsumed by `/platform-schema` and structured keys).

### 6.7 Per-platform export namespacing (DEF-5)

Two force-linked platforms each defining a bare manifest symbol failed to link
with a duplicate definition. The manifest entry point therefore follows the
invariant the other two exports already followed (§5.5.5). This is naming only:
manifest content, the schema and the three-exports model are unchanged. Emit and
consume flip together, so an export rename is one atomic change across the
platform crate, the binary and every platform rebuild, with an `ABI_VERSION`
bump. The binary's startup emission is naming-agnostic: it imports the names
`src/exe.rs::declare_platform_imports` derives from the platform names
through the shared helpers.

### 6.8 The async-leaf ABI

[Effect concurrency](effect-concurrency.md) §12–§13 changes the *effect-call
shape*: a platform effect is either a blocking `extern "C"` function or a
poll-shaped async leaf driven by the host reactor. The three-exports model, the
two artifacts, GOT-indirect dispatch and export namespacing carry over
unchanged. §6.8.0 states the single platform ABI, §6.8.0a the single trampoline
with its always-present reactor, and §6.8.0b the `ctx` vtable handle model. The
reactor substrate and its placement in `cranelisp-intrinsics` are in effect
concurrency Appendix B; the interior is
[reactor design](../intrinsics/reactor.md).

#### 6.8.0 One platform ABI

User direction (2026-06-29): there are no external users, so there is one ABI
and no backward-compatible second channel.

- **One manifest type, one macro, one GOT export, one loader path.** Each effect
  is independently blocking or poll-shaped through its `ConcurrencyDescriptor`:
  `blocking == 1` is a blocking `CLIO`-returning function, `blocking == 0` a
  `PollFn`. One manifest may mix both, as `stdio` does.
- **Dispatch is shape-agnostic.** The slot holds a type-erased pointer; backend
  reads the origin's poll shape to decide which IO node to build. The host
  derives both the scheduling class and the poll shape from the descriptor.
- **Per-effect concurrency key.** The author writes either `scheduling:` — sugar
  that lowers to a blocking descriptor — or `descriptor:` for a poll-shaped
  leaf. This is a per-function choice inside one macro, not two macros.
- **The ABI types are core and ungated.** `ConcurrencyDescriptor`, `Poll`,
  `PollFn`, `HostCtx`, `Waker` and `WakerVTable` are present in every build; no
  cargo feature selects them.
- The linked startup stub is unaffected in shape: it enters each namespaced
  manifest entry point, through the door of §5.8, for its initialisation
  effect.

#### 6.8.0a Single trampoline, always-present reactor

**The obligation is the collapse, not the construction timing.** One ABI, one
async trampoline and no feature split are the user-directed end-state (S96), and
they hold in source: the IO drive has one async body, and `mio`, `futures` and
`rayon` are plain `cranelisp-intrinsics` dependencies. There is no non-reactor
build, so a poll-shaped effect always works and no "rebuild with the runtime
feature" error arm exists. Carrying two `#[cfg]`-selected trampolines would have
been an interim
([Principle 8](principles/08-no-interim-implementations.md)). When the
`mio::Poll` is built is a performance position inside that end-state.
[Effect concurrency](effect-concurrency.md) §6 owns the statement of what a
program without concurrent effects pays; this section records the platform-ABI
consequence and defers to it.

**Delivered form: eager-cheap.** Each top-level drive constructs its reactor
first — `block_on_reactor_capped` calls `Reactor::new()` as its first statement
— building one `mio::Poll` and one bridge waker. The executor drives the top future
on the **calling thread**; there is no dedicated reactor thread, and only
`rayon::spawn` uses other threads. A pure-blocking program therefore pays two
syscalls and two descriptors per top-level drive, spawns no thread and never
turns the reactor. Eager-cheap is a permanently valid behaviour, **not a
correctness interim**, and it is the conservative side: it carries no lost-wake
obligation.

**What the source establishes** (`crates/cranelisp-intrinsics/src/io.rs`,
`crates/cranelisp-intrinsics/src/reactor.rs`):

1. **A pure-blocking tree completes with no reactor activity.** The async
   stepper forces blocking effect thunks synchronously and walks `Pure`/`Bind`
   purely. Only a poll effect that would block, a `Par` rayon bridge or a
   capacity park returns `Pending`. For a pure-blocking tree the first poll
   returns `Ready` and the drive returns before any turn. This no-turn property
   follows from the drive loop's order; no executing check measures it
   (effect concurrency §6 names its falsifier).
2. **The sequential blocking path needs no reactor.** A blocking effect runs
   inline. Only a `Par` with a blocking branch spawns rayon, and it is woken
   back through the bridge waker. The synchronous per-branch driver
   `run_io_trampoline` is retained as the rayon-worker run-to-completion body.
3. **A linked executable runs the same always-linked reactor.** The reactor's
   `HostCtx` is built at one site inside intrinsics, separate from
   `HostCallbacks` (§6.6). Reactor construction therefore has one site and
   cannot diverge between modes.

**Lazy construction is a workload-triggered refinement, not delivered and not
owed.** Deferring the `Poll` and bridge waker to the first `Pending` would save
the two syscalls per drive. No lazy path and no construction counter exist in
source.

- *Trigger:* a measured per-drive construction cost that matters to a delivered
  workload.
- *Wake condition:* **every** source of `Pending` must force construction, on
  the calling thread, before it parks. That set is fd registration
  (`register_fd`), timer registration (`register_timer`), the `Par` blocking
  bridge (before `rayon::spawn`), and the capacity park. The capacity park is
  the case a happens-before argument over registrations alone omits: a
  permit-release wake of a parked acquire travels through the executor waker to
  the bridge `mio::Waker`, so a lazy form that leaves that path unforced can
  lose a wake.
- *Unchanged by it:* the ABI, the single trampoline, the feature set and binary
  size. The refinement's interior belongs to `design` for intrinsics
  ([reactor design](../intrinsics/reactor.md) §5); `qa` allocates its evidence
  if and when the trigger fires.

**Evidence position.** The one-ABI / one-trampoline obligation is structural:
the features and a second drive arm do not exist to select, and the default test
lane drives the reactor. The existing reactor and `Par`-overlap e2e rows
exercise the eager reactor. A "pure-blocking program constructs no `Poll`"
assertion was proposed with the lazy form and never built; it is not delivered
evidence and is not owed while construction is eager.

**Public surface.** The reactor and strand modules are crate-private to
intrinsics; the cutover adds no reactor item to any public-API baseline.

**Launch-and-continue, supervision, backpressure, cancellation and the
combinators** build on the single async trampoline. Construction timing is not
part of their substrate.

#### 6.8.0b The `ctx` vtable handle model

The canonical model is [effect concurrency](effect-concurrency.md) §4.1.1; this
section is its ABI projection.

**Scheduling state never rides on user values.** It flows through a
trampoline-owned `ctx` vtable that the platform's poll functions call.

- **Resource handles are tramp-opaque, user-readable ADTs.** A handle such as
  `web/Connection` carries the platform's descriptor in an ordinary field. The
  trampoline never inspects it; the program may destructure it; only the
  platform interprets it. It is not a hidden header slot and not a sealed value,
  so `CLAdt::construct` mints a normal object.
- **Why.** Stamping a per-value descriptor into a header slot failed
  structurally: a handle minted inside the DLL had no room for the slot, and
  reserving it would have been an undesigned cross-crate allocation interface.
  Keeping scheduling off values removes the slot altogether.
- **The poll-function skeleton is uniform:**
  `acquire(token, capacity, waker)` → syscall → *would block?* register the
  waker and return `Pending` : return `Ready`. A commutative leaf omits
  `acquire`. Leaf signatures carry no token or capacity parameters.
- **The token is a platform-computed projection of the handle** — by default the
  descriptor, split per direction for full duplex, `0` for commutative. The
  manifest imposes no shared-token constraint between distinct effects.
- **The manifest carries compile-time facts; the vtable carries all runtime
  scheduling.** `ConcurrencyDescriptor.role` (`ResourceRole`) grounds inference
  and documents the leaf. The trampoline never branches on it at runtime.
- **A singleton resource** such as stdin declares a manifest-static serial
  token; its poll function acquires that constant, so it is single-in-flight by
  construction.

**`HostCtx`** carries `register_readable`, `register_writable`,
`register_timer`, `acquire`, `retire` and the opaque `host` pointer. `acquire`
returns `Acquire` (`Acquired` or `Parked`). `PollFn` takes the state, the
`HostCtx` and the `Waker` and returns `Poll`; it has no descriptor out-parameter.

| Operation | Caller | When |
|---|---|---|
| `acquire(token, capacity, waker)` | platform poll function | Start of each poll, when the token is non-zero. |
| `register_readable` / `register_writable` / `register_timer` | platform poll function | On would-block. |
| `retire(token)` | a retire leaf such as `close` | After closing the resource. |
| **release** of the permit | **host trampoline** | On the effect's `Ready`, or on cancel or drop. |

- **`acquire` takes the waker.** On `Parked` the host queues it on the token's
  permit-wait queue and the strand suspends. The reactor thread never blocks in
  `acquire`; a permit is a counter, so parking cannot deadlock.
- **`acquire` is idempotent per in-flight effect** — the host keys held permits
  by the effect's identity, so a re-poll does not double-count.
- **There is no `release` entry.** Release is trampoline-owned, and cancellation
  never re-enters the poll function.
- **`retire` is idempotent.** A double close, or a close while waiters are
  parked, retires once and wakes the waiters to observe the closed resource
  through their own failing syscall. There is no drain barrier.
- **Forward axis.** Degree and backpressure ride the reserved
  `ConcurrencyDescriptor.global_budget`; they need no reshape of this model.

The backend poll node is uniform and the host implements the vtable's permit
map; those interiors are [IO trampoline design](../backend/io-trampoline.md) and
[reactor design](../intrinsics/reactor.md).

---

## 7. Data structures, functions and sequence

### 7.1 Shapes

```
__cranelisp_abi_version_<name>     : u32, native byte order
                                   ; the ABI_VERSION the platform was built with (§5.8)
                                   ; read before anything else; never changes shape

__cranelisp_got_platform_<name>    : [AtomicPtr<u8>; GOT_TABLE_SIZE]
                                   ; exported by the DLL; slot i = manifest.functions[i]
                                   ; populated by the manifest entry point (§5.1)

cranelisp_platform_manifest_<name> : PlatformManifestEntry
                                   ;   = unsafe extern "C" fn(*const HostCallbacks) -> PlatformManifest
                                   ; entered only through load_platform_manifest (§5.8)
                                   ; initialises the host context, installs the schema,
                                   ; populates the GOT, returns the manifest

__cranelisp_layout_hash_<name>     : the layout hash of the embedded schema, NUL-terminated (§5.5.4)
                                   ; present only with a schema: arm

embedded schema artifact           : not a link symbol — /platform-schema text baked into
                                   ; the DLL and parsed DLL-side for read_field (§5.5.2)
```

`PlatformManifest`, `PlatformFn`, `HostCallbacks`, `HostCtx` and
`ConcurrencyDescriptor` are stated field-by-field in rustdoc only.

### 7.2 REPL / `--run` load sequence

```
(platform <name>) in the entry module
  → resolve the DLL by the specified search order; dlopen
  → dlsym the stamp __cranelisp_abi_version_<name>; absent → refuse (rebuild)
  → load_platform_manifest(stamp, entry)                 ; §5.8
        ; stamp ≠ ABI_VERSION → refuse; the entry is not called
        ; otherwise build the callbacks and call the entry
        ; DLL side: init host context, install schema, populate GOT
  → manifest → owned descriptors
  → dlsym the GOT base and, if present, the layout hash
  → for each type module a signature references, not yet loaded:
        drive it as an ordinary dependency; block and retry from the top
  → build the table for platform.<name> aside from the session's tables:
    for i, descriptor:
        scheme = check(parse(descriptor.type_sig))     ; FQ leaves; must return IO
        insert Def { scheme, PlatformEffect{class, poll_shape}, got_slot = i, metadata }
  → layout-hash gate on that table (§5.5.4): REPL warns and loads; otherwise refuse
  → in one step: retain the DLL handle for the session; wrap the GOT in place
    (no copy); publish the table; owe the platform's releases
  ; a refusal above publishes nothing, so no table wraps the GOT (§6.4)
  ; call sites dispatch GOT-indirect at got_slot

before each driver run, once every load has settled:
  → for each owed platform:
        compile_platform_releases(platform.<name>, tables, a fresh JIT)   ; §6.2
        register each key with its release and the unit's retention owner ; §5.7
```

### 7.2a The schema generate cycle (`/platform-schema`)

```
author: FQ signatures in declare_platform! + the .cl type module(s)
  → build the platform           ; embedded schema absent or stale — tolerated
  → REPL: load the platform      ; hash mismatch → warn and load
  → /platform-schema <name>
        roots   = ADTs named in platform-effect schemes
        closure = transitive walk over field types
        entries = key (FQ name | structured type expression) → [(ctor, tag, [(field, type)])]
        print   ";; layout-hash: <hash>" + canonical schema text
  → save the text as <name>.platform-schema; rebuild the platform
  → --run and --link now accept
```

### 7.3 `--link` sequence

```
compile: the session loads the platform's cdylib exactly as §7.2 (non-REPL gate:
         refuse on mismatch) and emits GOT-indirect dispatch against
         __cranelisp_got_platform_<name>, imported as a data symbol.
         Type modules compile like any source.
         Per platform that exports a hash: regenerate + hash from the compiled
         tables and bake the expected hash into the startup object.
         Per platform: compile_platform_releases into an object of its own,
         never a cached module artefact, and bake each key's text.
link:    ld resolves the stamp, GOT, manifest, hash and release symbols against
         the force-linked platform rlib and the release objects. No
         name-registered symbols, no symbol table. An archive with no stamp
         fails here, on the undefined stamp symbol.
start:   for each platform, the stub loads the archive's stamp and passes it,
         the entry and the platform's name to cranelisp_init_platform, which
         enters through load_platform_manifest (§5.8) — installing the host
         callbacks and the schema and populating the GOT — or reports both
         versions and aborts;
         then compares each baked hash with the linked symbol and aborts with
         rebuild guidance on mismatch;
         then registers each key with its release through
         cranelisp_register_platform_release;
         then runs main.
```
