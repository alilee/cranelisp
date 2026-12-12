# Platform DLLs — authoring and loading mechanics

Subordinate to `platform.md`, which carries the crate's shape and its
invariants. This document carries the *mechanics*: what a DLL author works in,
what the host does with the result, and why each mechanism is the one chosen.

Canonical per-item truth is the source rustdoc. Struct fields, constructor
signatures and constant values are named here only where a shape is being
explained; the source is authoritative and this document does not mirror it.
This document describes ABI 14, the built contract; the status paragraph at
the head of `platform.md` records where the source is narrower.

## Architectural context

Platform DLLs are how a Cranelisp program performs side effects. The IO model
(`spec/10-io.md`) defines IO as a deferred task tree; platform DLLs supply the
leaf nodes that do work when the trampoline forces them.

```
cranelisp (binary) ─┬─> cranelisp-backend ──> cranelisp-intrinsics
                    │                         cranelisp-primitives
                    │                              │
                    │                              v
                    │                          cranelisp-types
                    │                              ^
                    │                              │
                    └─> cranelisp-platform <───────┘

platforms/*/            ──> cranelisp-platform
exemplar/platforms/web/ ──> cranelisp-platform
```

Both the host binary and every platform DLL depend on `cranelisp-platform`; that
is its purpose. It depends only on `cranelisp-types` — notably not on
`libloading`, which is int-side, and not on the typechecker.

---

## 1. The version gate

A platform is built against one `ABI_VERSION`, and `declare_platform!` exports
that number as a data symbol beside the platform's other exports. The host reads
it before it calls anything in the platform or passes it anything, and refuses a
platform whose stamp is absent or different. A refused platform contributes
nothing, and none of this crate's code has run in it. An author does nothing to
earn this but use the macro and rebuild against the current crate.

How the stamp is represented, why it is read first and what it does not cover
are `platform.md` §4.3 and §4.7. What obliges a bump is stated as a property in
`platform.md` §4.3; the enumerated rules and the history are the `ABI_VERSION`
rustdoc's. The standing refusal fixture is `platform.md` §4.3's.

---

## 2. The C-ABI contract types

Four `#[repr(C)]` types carry the boundary, all governed by `ABI_VERSION`:

| Type | Carries |
|---|---|
| `PlatformManifest` | the platform's name, version and its array of function descriptors; the ABI stamp is a separate export, read first (§1) |
| `PlatformFn` | one function: its cranelisp name, its JIT symbol name, its fully-qualified type signature, parameter names, docstring and scheduling facts |
| `HostCallbacks` | the host heap's entries, and no other service: `alloc`, `alloc_with_tag`, `free` and `release` (`platform.md` §4.6; bounded contexts §5 invariant 3) |
| `EffectOutcome` | a forced thunk's result, or the fault a DLL-local panic catch converted into a value |

Strings ride as raw pointer + length pairs for C compatibility. The manifest and
everything it points at must stay valid for the process lifetime, which
`declare_platform!` achieves with leaked allocations — bounded by the no-unload
invariant (bounded contexts §5 invariant 6). The entry point's type is
`PlatformManifestEntry`, stated once and bound to the macro's generated entry
(`platform.md` §4.7).

`jit_name` is derived from the cranelisp name mechanically: prepend `cranelisp_`
and replace `-` with `_`, so `read-line` becomes `cranelisp_read_line`.

**`type_sig` is a string, deliberately.** Carrying the signature as an
S-expression rather than a structured type is what keeps this crate free of a
dependency on the typechecker's vocabulary; the host parses it. Every signature
must be fully qualified and fully concrete, and the load refuses one that is not
(`platform.md` §5, *Concrete signatures*).

### Scheduling facts

A function declares either a `SchedulingClass` — `Sequential`, `Commutative` or
`ResourceSerial` — or, for a poll-shape leaf, a `ConcurrencyDescriptor` carrying
the token, capacity, the blocking bit and a `ResourceRole`. The host lifts these
onto the callable at load; at runtime every scheduling decision flows through the
trampoline-owned `HostCtx` vtable, never on a value. What a role obliges a leaf
author to do is `poll-leaf-authoring.md` §3.

### The marshalling trap

**The two allocation callbacks do not agree on what they return.** `alloc`
returns the **payload** pointer, so every scalar, string and IO constructor
subtracts the header size to recover the base; `alloc_with_tag` returns the
**base** already and `CLAdt::construct` passes it through (`platform.md` §4.5).
Every heap `CL*` wrapper stores a base pointer. This is the crate's sharpest
trap, and the crate's own `AGENTS.md` carries the citation-level detail.

**Why the heap and nothing else?** A cranelisp heap block is allocated and
released by the host, which counts both. The platform crate counts references
with the atomicity emitted code uses, and when a wrapper's drop takes a count to
0 it hands the block back: a string to `free`, an ADT block to `release` with its
type, so the host's generated release disposes of what the block refers to
(`platform.md` §4.6;
[platform interface §6.6](../arch/platform-interface.md#66-host-callbacks-and-retired-surface)).
No platform code deallocates a block itself. Nothing else the boundary needs is
a host service, and an entry beyond the heap's is how a closure-callback
capability would re-enter, which bounded contexts §5 invariant 3 forbids.

---

## 3. Safe wrapper types

An author works in `CL*` wrappers rather than raw `i64`; all `unsafe` is
encapsulated in this crate.

| Type | Represents | Notes |
|---|---|---|
| `CLInt` | `i64` | direct passthrough |
| `CLBool` | `0` / `1` | |
| `CLFloat` | `f64` bit pattern | |
| `CLString` | base pointer to `[header][len: i64][bytes…]` | RC-participating |
| `CLAdt<T>` | a tag, or the base pointer of a tagged block, as the type's case in the embedded schema says (`platform.md` §4.5) | RC-participating when a block; `T` is the marker; `view()` tells the cases apart |
| `CLIO<T>` | base pointer to a heap IO node | **not** a `CLType` |

`CLIO<T>` is not a `CLType`. What that exclusion guarantees, and what it does
not, is stated once, in the `CLType` and `CLIO` rustdoc.

### Reading and building an ADT

A platform that handles any ADT value embeds its generated schema with the
macro's `schema:` arm, and every marker it uses names an entry of that schema.
Every `CLAdt` operation except `from_raw` reads the type's case from the
schema, and a type the schema lacks ends the process at its first use
(`platform.md` §4.5). Markers written by `adts:` are checked at build time; a
hand-written marker for an applied key is not, so its key is copied from the
artifact exactly.

An author dispatches on the constructor with `read_tag`, which answers for
every value, and reaches fields through the view: `CLAdtView::Block` carries a
block whose `read_field` and `own_field` read fields by name, and
`CLAdtView::Tag` carries a value held as a tag. A field read on a tag does not
compile. Which constructors are held as tags is the type's case, not a
property the author can rely on from the constructor alone: a field-less
constructor of a type held as blocks views as a block with no fields. Code
that matches `Tag` to mean "a field-less constructor" is therefore wrong for
such a type; matching on `read_tag` is right for every type. A read names a
sum's field with its constructor (`"Tint.v"`), and a read against a block of
another constructor is refused at runtime (`platform.md` §6.1).

`CLAdt::construct(tag, fields)` refuses unless `tag` names a constructor of the
type with exactly `fields.len()` fields. With fields it asks the host for a
block. With none it returns the tag, or asks the host for a block with no fields
when the type is held as blocks. Either way the result is an owned value; a platform hands it back to
the program with `CLOwned::into_raw`, which gives up the wrapper without
releasing, so the word carries the reference.

After a change to the schema grammar, such as ABI 14's case atom, an old
artifact does not parse and is not installed. The REPL still loads the platform,
with its stale-hash warning, so the author regenerates with `/platform-schema`
and rebuilds; until then a `CLAdt` operation ends the process with that remedy
(`platform.md` §6.2).

### Constructing an IO node

`CLIO::pure(value)` builds a `Pure` node and writes the `0` sentinel into the
payload-glue word. That sentinel is the **only** value a DLL may write there: a
DLL cannot name a host `drop<T>` address and must not try, and the host adopts
the node with the real glue when it crosses back (`platform.md` §4.1, §4.4). The
DLL implements no part of the force or teardown rule.

The `effect` family builds an `Effect` node around a double-boxed closure — the
double box is what produces a thin pointer from a trait object. Two of that
node's fields the constructor does not fill with a meaningful value:

- **`fn_name`** is left null, because the DLL cannot know the cranelisp-level
  name. The host stamps it after the call under the tag licence of `platform.md`
  §4.4, and an unstamped node degrades to `"<unknown>"` in a dispatch diagnostic
  rather than crashing.
- **`capacity`** defaults to serial-within-token and is supplied explicitly by
  the capacity-carrying sibling constructor.

The closure is **repeatable**: `call_effect_thunk` borrows it, and forcing a
node again runs it again, possibly concurrently from two `Par` branches. It
must therefore be `Fn() -> CL + Send + Sync + 'static`. It lives as long as
the node, and `drop_effect_thunk` drops it and its captures once, when the host
frees the node. `platform.md` §4.2 records the ownership and the DLL-local
fault catch on both paths. For an author, this means:

- A closure that consumes a capture must clone it on each call.
- `Rc`, `RefCell` and `Cell` captures become `Arc`, `Mutex` or atomics.
- A closure's side effect happens once per force, not once per node.

---

## 4. The capture-RC protocol

**This is a correctness requirement, not a convention.**

A platform function is an extern, so it owns every heap parameter: the caller
has transferred the reference
([bounded contexts §5](../arch/bounded-contexts.md#5-platform-cratescranelisp-platform)). The function
releases each parameter it does not return; the per-parameter fates are
[RC discipline](../backend/ring2-rc.md) §3.3.

An effect closure runs *later*, when the node is forced, so a parameter it reads
must keep its reference until the node is freed. `CLHeap::into_owned_consuming(self)`
moves the transferred reference into a `CLOwned<T>` without incrementing; the
closure captures the `CLOwned`, which releases the reference when the node, and
with it the closure, is dropped. The shipped `platforms/stdio` `print_string`:

```rust
pub extern "C" fn print_string(s: CLString) -> CLIO<CLInt> {
    let owned = s.into_owned_consuming(); // the transferred reference; no +1
    CLIO::effect(move || {                // `owned` releases it when the node is freed
        println!("{}", owned.as_str());
        CLInt::from(0i64)
    })
}
```

When the `CLOwned` holds the last reference, its drop releases the whole value:
a string's one block, or an ADT block together with everything it refers to,
through the host's release for that type (`platform.md` §4.6). A value held as
a tag releases nothing. Whether a field-less constructor is held as a tag is
the type's case, not the constructor's: in a type held as blocks it is a block
with no fields and owns an allocation (`platform.md` §4.5). An author therefore
releases every ADT value it owns, through its `CLOwned`, whatever its
constructor; the drop does nothing for a tag.

`CLHeap::own(&self)` increments, so its `CLOwned` holds a reference of its own.
It is correct only for a reference the function does not own, such as a heap
field read out of a borrowed structure (`CLAdtBlock::own_field`). On a
transferred parameter it leaks one reference per call. An owned reference leaves
the wrapper only by being dropped or through `CLOwned::into_raw`, which hands it
on as a value.

**Rule:** a closure captures a transferred heap parameter only as the
`CLOwned` from `into_owned_consuming`. A bare `CLHeap` capture holds no
reference: released at return, the closure reads freed memory; never released,
it leaks. A function that captures nothing, such as the parameterless
`read-line`, needs no owned handle.

**Grade.** The two helpers' RC effects are measured by the
`into_owned_consuming`/`own` contrast tests and the balanced capture-effect test
in `crates/cranelisp-platform/src/tests.rs`. Each function's choice between them
is *asserted*: `own()` on a transferred parameter compiles. Candidate falsifier:
an M3 alloc/free parity run ([diagnostic modes](../intrinsics/diagnostic-modes.md)
§3) over a program that calls a capturing platform function repeatedly, showing
allocations exceeding deallocations by the call count. The run can discriminate
because the crate releases through the host (`platform.md` §4.6), so a correct
capture's release is counted.

**Rejected: `own()` plus an explicit release before return.** It balances, but
only while every author remembers the release; `into_owned_consuming` makes the
release part of the capture.

RC operations are `SeqCst`, matching the backend's Cranelift `atomic_rmw`
semantics. `Relaxed` on the decrement is unsound here: it permits the decrement
to be reordered before a field read, which is a read-after-free.

**Why not automatic?** The `CLString` copy in a function signature is a raw
pointer copy with no RC semantics. An inc-on-copy `Clone` would fire on every
parameter pass including non-capturing ones, and would put a side effect behind
an implicit operation. The explicit call documents the intent and pays only where
the risk exists.

---

## 5. `HostContext` and `declare_platform!`

Each DLL has one static `HostContext` holding the host callbacks. The macro's
generated entry point initialises it before anything else, which is what makes
the per-DLL heap slots valid. Each loaded DLL gets its own copy of those slots
because it is a separate compilation unit — and that is correct: every DLL's
allocation and release goes through the *host*, not its own allocator.

`declare_platform!` emits every export the boundary needs from one declaration:
the ABI stamp, the manifest entry point, the GOT slab and, where a schema is
embedded, the layout hash (`platform.md` §4.7). It has two arms, with and without an embedded schema; the
schema arm additionally accepts the `adts:` marker key (`adt-marker-binding.md`).
The macro's own rustdoc is the authority on its keys.

Two shapes are deliberate:

- **Author functions live outside the macro.** It handles registration only, so
  implementations stay ordinary `extern "C"` functions that are readable and
  testable on their own.
- **One macro invocation per DLL, emitting everything.** Folding the schema
  embed, the marker emission and the marker/schema agreement check into the call
  every DLL already makes exactly once is what makes the check unforgettable.

---

## 6. Reference and fixture platforms

| Platform | What it is for |
|---|---|
| `platforms/stdio` | the reference console platform: a blocking `print` and a poll-shape `read-line` in one manifest — the mixed-shape witness |
| `platforms/test-capture` | the general-purpose behavioural fixture: buffers substituted for stdio, effects across all three scheduling classes, and the `Pure`-returning pair that gives the platform-return adoption stamp its only in-tree traffic |
| `platforms/shapes` | the reference ADT platform — one marker, read on a blocking thunk |
| the ABI-refusal fixture | two dependency-free platforms, one stamped with the literal 999 and one unstamped, whose entries write a sentinel if called (`platform.md` §4.3); never entered. They live under `platforms/abi-refusal/` beside a compatible control |
| `platforms/pool-demo` | the capacity carrier on **blocking** effects: pool sizing, first-writer-wins reconciliation, parking |
| `platforms/async-demo`, `platforms/poll-pool` | the poll-shape leaves — see `poll-leaf-authoring.md` §7 |
| `exemplar/platforms/web` | the full shape: typed handles, `Produce`/`Consume` leaves, an embedded schema |

A fixture's declared function list is not enumerated here; that is exactly the
kind of census that decays silently. What belongs here is the shape: a
behavioural fixture grows a function when a boundary needs observing, and
additions are **appended**, so no existing manifest index — and therefore no GOT
slot — moves.

`test-capture` also exports a handful of utility functions for direct use by Rust
test code. They are deliberately *not* in the manifest: they are test-harness
controls, not platform effects, and putting them in the manifest would make them
callable from cranelisp source.

**Rejected alternative: subprocess capture only.** Running `cranelisp --run` and
diffing stdout needs no extra crate, and some e2e lanes still work that way. It
was rejected as the *only* mechanism because it cannot drive an input-consuming
effect without piping stdin, cannot assert on an individual effect, and —
decisively — gives no way to exercise an ABI shape that produces no output at
all, which is what the `Pure`-returning pair exists for.

---

## 7. Loading

The load sequences are the boundary's:
[platform interface §7.2](../arch/platform-interface.md#72-repl----run-load-sequence)
for a live session and
[§7.3](../arch/platform-interface.md#73---link-sequence) for a linked executable.
The binary owns the compiler loader and the bundle the linked start
(`src/platform.rs`, `crates/cranelisp-exe-bundle/`). What a platform can rely on
at load, from its own side:

1. The stamp and, where a schema is embedded, the layout hash are read as
   constant data. Nothing in the platform runs to produce them (`platform.md`
   §4.7).
2. Its entry point is called once, through intrinsics' one function, only after
   the stamp matched, with a `HostCallbacks` of the layout it was built against.
   The entry installs the callbacks, parses and installs the embedded schema,
   fills the GOT in manifest order and returns the manifest. An artifact that
   does not parse is not installed; the layout hash, compared after the entry,
   judges it stale (`platform.md` §6.2).
3. The host then lifts the descriptors into owned values with
   `manifest_to_descriptors`, wraps the GOT in place, and keeps the library
   loaded for the session (bounded contexts §5 invariant 6).

Load failures are `PlatformError` values carrying a location, not bare strings;
the variants are `cranelisp-types`' to define. There is no dispatch-time variant:
a fault while forcing an effect ends the process with one report naming the
function (`platform.md` §5, *Attributed faults*).

Only the entry module may carry a `(platform …)` declaration (spec §10.9.1).
Other modules reach the effects by importing `platform.<name>`.

---

## 8. Finding the DLL

The search order is required behaviour:
[spec §8.11.3](../../spec/08-modules.md#8113-platform-dll-resolution-search-order).
It includes Cargo's `libcranelisp_<name>` file name, which lets a
workspace-member platform be found straight out of the build directory. The
binary realises it in `src/platform.rs`.

---

## 9. Rejected alternatives

**A Rust `Platform` trait.** Trait objects add vtable indirection, a Rust trait
cannot be implemented by a non-Rust platform, and — decisively — a trait cannot
carry the metadata the manifest does: type signatures, docstrings, parameter
names and scheduling facts. The C ABI is the portable contract.

**Linking the reference effects into the binary.** It would violate the spec's
platform abstraction, and it would make fixture substitution impossible. The DLL
path is the production design, not interim architecture.

**Per-function `dlsym` with no manifest.** No metadata at the ABI level, no
version check, and no way to validate that the DLL provides what was expected.

---

## References

- `design/platform/platform.md` — the master design: the crate's shape, its ABI
  and node layouts, and its bounded-context invariants
- `design/platform/poll-leaf-authoring.md` — the poll-shape leaf contract
- `design/platform/adt-marker-binding.md` — the marker-binding mechanism
- `crates/cranelisp-platform/AGENTS.md` — the code's own voice: marshalling
  traps, layout invariants, the submodule seam map
- `design/arch/bounded-contexts.md` §5 — the platform bounded context
- `design/arch/platform-interface.md` — the exports, the load sequences and the
  generated schema
- `design/arch/interfaces.md` — `PlatformEffect`, `PlatformDecl`, the IO tag
  constants
- `spec/10-io.md`, `spec/12-runtime.md` — the IO model and runtime value
  representation
- `src/platform.rs` — the integration-side load, path resolution and
  type-signature parsing
- `spec/08-modules.md` §8.11.3 — the platform DLL search order
