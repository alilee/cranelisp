# The host side of the platform boundary

**Owner:** `design`, narrow-deployed to `cranelisp-intrinsics`.

**Status:** built. The host side of rows HR-1 and VA-1, approved by the user on
2026-12-11 as one ABI change at version 13 and built in S128 as the
`platform_host` module (`crates/cranelisp-intrinsics/src/platform_host.rs`)
and the layout-hash reader (`layout.rs`). The public lines are `arch`'s
([S128 architecture review](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/s128-architecture-review.md) §11.1,
rows VA-1 and HR-1b); §7 lists them as built.

**Authority:** the platform's half is
[platform design §4.3–§4.7](../platform/platform.md#43-version-discipline);
the boundary is [platform interface §6.6](../arch/platform-interface.md#66-host-callbacks-and-retired-surface)
and [bounded contexts §4b](../arch/bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics)
and §5. The canonical per-type release is the backend's
([transitive drop glue §1](../backend/transitive-drop-glue.md#1-binding-outcome)).
When releases are registered is the binary's
([io integration §2.7](../int/io-integration.md#27-releases-owed-at-load-registered-before-execution)).

---

## Overview

Intrinsics is the host runtime every platform enters and is entered by. It
holds three things at that boundary, each once, in one public module,
`platform_host`:

- **The door into a platform** (§2). `load_platform_manifest` compares the
  platform's stamp with the host's `ABI_VERSION` and, only on a match, builds
  the host's callbacks and calls the platform's entry. It is the only way
  either loader obtains a manifest; the callbacks builder becomes private to
  this crate.
- **The release map and its callback** (§3–§4). A platform that takes an ADT
  block's count to zero calls the host's `release` with the block's base and
  its schema key. The callback looks the key up in a process-wide map from key
  text to the backend's canonical release for that concrete type, and enters
  that release at zero by restoring the count to one. Two typed fronts fill the
  map through one insert: a Rust entry that always takes a retention owner, for
  the live session, and an `extern "C"` door that takes none, for the linked
  start.
- **The layout-hash reader** (§5). The linked start's check reads the
  platform's hash as a NUL-terminated string.

| § | Topic |
|---|---|
| 1 | Open questions |
| 2 | Entering a platform: `load_platform_manifest` |
| 3 | The release map and its registration |
| 4 | The `release` callback, entered at zero |
| 5 | The layout-hash reader |
| 6 | Failure behaviour |
| 7 | Public lines |
| 8 | Evidence |
| 9 | Hand-offs |
| 10 | Potential extensions, with triggers |

## 1. Open questions

None in this interior. The map takes a key, an address and an owner from the
backend's release entry, `compile_platform_releases` (row HR-1c), and depends
on nothing else about it. §4 hands the retention to the release drain as a
Rust-path caller
([ownership and disposal §4.1](ownership-and-disposal.md#41-the-release-drain-row-dg-1)).

## 2. Entering a platform: `load_platform_manifest`

The function takes the stamp's value, which the loader read from the
platform's `__cranelisp_abi_version_<name>` data symbol, and the platform's
entry ([platform design §4.7](../platform/platform.md#47-the-data-exports-the-stamp-and-the-layout-hash)).

1. It compares the stamp with `cranelisp_platform::ABI_VERSION`. On a
   difference it returns no manifest. It has built no callbacks and called
   nothing.
2. On a match it builds the callbacks table on its own stack, calls the entry
   with a pointer to it and returns the manifest. The platform's
   `HostContext::init` copies the four entries into its slots during the call,
   so the table need not outlive it.

It is `unsafe` because it calls a raw entry: the caller vouches that the entry
and the stamp were read from the same library.

The caller owns everything around the call: reading the stamp, refusing a
platform that exports none, and reporting a refusal with both versions. The
loader has the stamp it passed and can read `ABI_VERSION` itself, so the
function returns no reason. `None` means exactly one thing: the entry was not
called.

**The callbacks builder is crate-private.** Its only callers are this
function and the crate's own tests, so no loader can build the table and call
an entry by hand
([Principle 18](../arch/principles/18-enforce-invariants-structurally.md)). It
carries the fourth entry, `release` (§4). The test-only `Effect` builder in
`io.rs` wires a `HostContext` the same way and keeps using it inside the crate.

**What the order does not prevent.** The entry is still a raw function pointer,
and the stamp is a value the caller passes. A caller that passes a stamp it did
not read from the platform, or an entry from another platform, defeats the
check. Both loaders read both symbols from the one library in adjacent lines,
so the residual is a local coding error that review sees, not a structural
gap the function could close.

## 3. The release map and its registration

### 3.1 The map

One process-wide map from key text to an entry. An entry holds the canonical
release for one concrete type, an `extern "C" fn(i64)`, and what keeps that
release's code mapped, as one value: the map has no way to hold an address
without its retention
([Principle 22](../arch/principles/22-published-pointers-have-retention-owners.md)).

- **The key is the schema key, compared as bytes.** It is the structured type
  expression the platform's marker names as `TYPE_NAME`
  ([platform interface §5.5.3](../arch/platform-interface.md#553-concrete-instantiations--keys-are-structured-type-expressions)),
  such as `shapes/Rectangle` or `(core/Option shapes/Rectangle)`. Intrinsics
  never parses or normalises it; it is opaque text that one generator writes on
  both sides. The crate learns no type: it maps text to a function, as the
  catalog maps names to functions (bounded contexts §4b invariant 10).
- **The map is process state, like the platform's slots.** A platform's
  callbacks are process-global per loaded library, and a released block names
  no session, so the map is not per session. It is empty at start and is
  never cleared.
- **Only ADT keys with a block are reachable.** A type whose variants are all
  field-less never has a block, so the platform never calls `release` for it.
  Registering a release for such a key is harmless and not required.

### 3.2 Registration

Every entry reaches the map through one private insert, which inserts or
replaces the key's entry. Two public fronts call it, split by what the caller
can state ([Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md):
one mechanism with the mode as data).

- **`register_platform_release(key, release, owner)`**, the Rust entry. The
  owner is a shared, type-erased handle, `Arc<dyn Send + Sync>`, to whatever
  keeps the release's code mapped; intrinsics cannot name the binary's `Code`
  and does not need to. It is the only way a release with an owner reaches the
  map. It is `unsafe`: a wrong address is called as code, and no type ties an
  address to the code that holds it.
- **`cranelisp_register_platform_release(key, key_len, release)`**, the
  linked start's door, an `extern "C"` symbol exported by this crate. Its
  release is in the executable's own text, which is never unmapped, so it
  takes no owner. It is emitted-code-facing only: the startup stub imports it,
  as it imports `cranelisp_check_layout_hash`. The bundle keeps it in the
  archive with a force-link line and adds no logic.

**Retention has two cases, and both are private.** Inside the map an entry's
retention is either a clone of a shared handle or the process image. The
second case is constructed only behind the C door, so no Rust caller can
register an address with "process image" as its retention. A JIT address
registered that way would have no retention owner, the state Principle 22
forbids; the public surface therefore has no owner type to construct it with
([Principle 20](../arch/principles/20-model-invariants-by-representation.md)).

**Caller obligations.** `release` is the canonical release of the concrete
type whose schema key is `key`, entered with a count of one. It stays callable
while the owner, or any clone of it, lives. `key` is the generator's text,
unaltered. The owner's last clone can be dropped on any thread, including one
a platform started.

- **Replacement is a move.** A key registered again replaces its entry. The
  map drops the old retention after its lock is released, and a release
  already in flight holds its own clone (§4), so a replacement never unmaps
  code a running release is executing. This is the un-publish event
  Principle 22 requires: the binary registers the new release when it replaces
  the code that held the old one, and the map's move is the only displacement.
- **Two registrations for one key are equivalent in meaning.** Each is the
  canonical release of the one concrete type the key names, so the later one
  wins and nothing is refused. Two platforms whose schemas share an
  instantiation, such as `(core/Option core/Int)`, register the same type
  twice and are served correctly by either.

- *Rejected: a public owner type with two cases, the process image or a shared
  handle, and a door in the bundle that passes the first.* Any Rust caller
  could then register a JIT address with the process image as its owner, which
  is an address with no retention owner (review §11.2).
- *Rejected: one `extern "C"` registration entry for both modes, with the
  binary holding retention beside it.* It splits the address from its owner.
  The binary's own copy would then have to outlive every release in flight,
  which it can show only by a quiescence argument about every thread a
  platform can drop a value on, including threads a platform starts itself.
- *Rejected: an owner passed through `extern "C"` as a raw pointer with a drop
  function.* It puts an ownership protocol into a C signature for a value only
  the Rust caller has.

**Registration precedes use.** A platform's releases are registered before any
compiled code that can call the platform runs. The contract is the order, not a
moment (review §11.4.1):

- *In the live session* the binary settles the platforms whose releases are
  owed once, after every load in flight and before the driver next runs
  compiled code
  ([io integration §2.7](../int/io-integration.md#27-releases-owed-at-load-registered-before-execution)).
  The settle sits in the one readiness step every driver path takes, so a
  driver run without it does not compile.
- *In a linked executable* the start initialises the platform, checks its
  layout hash and registers each release through the C door, then calls
  `main` ([io integration §2.8](../int/io-integration.md#28-the-linked-start)).
- *The residual is a macro clause.* A clause runs compiled code outside the
  driver while loads are in flight. One that passes a heap ADT to a platform
  function and drops the unforced `IO` releases before the settle. The first
  release of that key ends the process naming it (§6): it fails stopped and
  frees nothing wrongly.

## 4. The `release` callback, entered at zero

The callback is the fourth `HostCallbacks` entry, crate-private and wired only
through the builder, as `platform_free` is. It is not a catalog row: emitted
code never calls it ([intrinsics table §2](intrinsics-table.md#2-shape)).

**Its precondition is `free`'s** (review §4.1 point 2). The platform's
decrement took the block's count from 1 to 0, so the caller held the only
reference, calls once and does not touch the block again. The key's bytes are
valid for the call only.

**The walk.**

1. Look the key up. Under the map's lock, copy the release's address and clone
   its retention, then release the lock. A miss ends the process (§6).
2. Restore the block's count to one, with one relaxed atomic store to the
   header's count word at the offset `cranelisp_types::HeapHeader` defines.
3. Call the canonical release with the base. It decrements 1 → 0, fences,
   releases each field and frees the block through the allocator's counted
   `dealloc`, in place or through the thread's drain, exactly as for a value
   emitted code releases.
4. Drop the retention clone after the release's work is done: once the drain
   has taken every pair the release recorded (below).

**Steps 3 and 4 run through the release drain**
([ownership and disposal §4.1](ownership-and-disposal.md#41-the-release-drain-row-dg-1)).
The canonical release of a type whose fields own values hands its block to
the thread's drain. When a drain is already active on the thread, as when a
platform thunk's captures are dropped inside a discharge, the release records
the block and returns at once, and a clone dropped then would leave the
block's discharge pending with nothing keeping its code mapped while the
binary may replace it on another thread. So steps 3 and 4 run as one pair:

- The callback boxes the base, the release's address and the retention clone,
  and calls `runtime/drain_discharge` with the box and a private discharge.
- That discharge always runs inside a drain. It first records the box again
  with a second private discharge that drops the clone and frees the box, then
  calls the release with the base.
- The release's own pair is recorded after the retention's, so it and
  everything it records are taken first, and the clone is dropped last.

One path serves both cases: on a thread with no active drain the callback's
call is the outermost drain and is complete when it returns. The
cost is one Rust allocation for each release the callback serves, outside the
counted heap. The box is not a heap block; the drain reads nothing of the
words it carries, and its guarantees are stated over pairs, so they hold for
this pair as for an emitted one
([ownership and disposal §4.1](ownership-and-disposal.md#41-the-release-drain-row-dg-1)).
The hand-off exists only because generated glue defers.

**Entry at zero.** The canonical release decrements first
([transitive drop glue §1](../backend/transitive-drop-glue.md#1-binding-outcome)),
so a block entered at zero must be given back the reference the platform just
gave up. The store cannot race: the platform held the only reference and has
handed it over, so no other thread can read or write the count. A relaxed store
is enough: the store and the release's decrement are on one thread in program
order, and the platform's own sequentially consistent decrement already ordered
this thread after every other thread's last use. No second release body is
generated per type, and the count stays with the side that decrements it. The
restore crosses nothing: the platform holds no count on the block, so it is not
a reference-count entry for the platform (review §11.4.4).

- *Rejected: a second, at-zero release body per type.* It is a second release
  identity for the same concrete type, which transitive drop glue §1.1
  retired.
- *Rejected: the callback releases the fields itself from schema data.* It is
  a host-side walker beside the canonical release (review §4.2, declined).

**The allocator's checks see an ordinary release.** The block is live, its
count is one, and its free is the counted `dealloc`, so the A1–A4 seam checks,
M1–M3 and the live set treat it as any release ([diagnostic modes](diagnostic-modes.md)).
They are also the restore's falsifier. A release entered without it decrements
zero to −1, never sees its last reference and frees nothing: the emitted dec
check reports the zero count when `CRANELISP_RC_DEC_CHECK` is set, and the
allocation-parity check (M3) reports the leak otherwise. Neither is on by
default, which is why §8 cell 1 observes the count directly.

**No lock is held across the release.** A released block can hold an `IO` whose
`Effect` node's teardown discharges a platform thunk; the thunk's captures are
dropped in the platform and can call `release` again, on this thread or
another ([platform design §4.6](../platform/platform.md#46-release-through-the-host)).
The map's lock covers step 1 only, so a nested release, and a registration
made while a release runs, each take it afresh. The callback holds no borrow of
crate state and no reference into the block across step 3.

**Any thread.** The callback runs on whatever thread drops the platform's last
reference: a worker, a strand, or a thread the platform started. It needs no
reactor, session or trap context, and a fault inside the release ends the
process as a fault in any release does.

**Cost.** One lookup of a short key per release of a block whose last
reference a platform holds. Emitted code's releases do not pass through it.

## 5. The layout-hash reader

`cranelisp_check_layout_hash(linked, expected, name)` keeps its line and its
meaning for `expected` and `name`. `linked` is the address of the
platform's `__cranelisp_layout_hash_<name>` data, a NUL-terminated byte string
([platform design §4.7](../platform/platform.md#47-the-data-exports-the-stamp-and-the-layout-hash)),
and the reader reads it as one, as it reads `expected`. An empty hash is a
lone NUL and compares as an empty hash.

**The stamp is checked first.** A platform built at ABI 12 exports its hash as
a fat reference, which this reader would read as a string up to whatever NUL
follows the pointer's bytes. The start must therefore initialise the platform,
which checks the stamp, before it checks the layout hash. That order is the
start stub's (§9).

The mismatch ending stays as it is: a guidance line and `abort`, before any
language frame.

## 6. Failure behaviour

| Failure | Where | Ending |
|---|---|---|
| Stamp differs | `load_platform_manifest` | no manifest; the caller refuses and reports both versions |
| Key not in the map | `release`, step 1 | the terminator, with a report naming the key; status 1 |
| Layout hash differs | `cranelisp_check_layout_hash` | guidance line, `abort` |

**An unknown key ends the process; it never frees the one block and
continues.** Freeing would leak everything the block refers to and hide a
missing registration or a wrong marker behind a leak no test sees. The callback
enters the terminator of [process lifecycle §1.1](process-lifecycle.md#11-one-terminator)
with a crate-private fault kind of its own, whose report is one line naming the
key (review §11.4.3). It is not a dispatch fault, which names an effect, and a
Rust panic in the callback would end the process without the key. The key
passes through the terminator's one-line escaping like every inserted text;
bytes that are not UTF-8 are shown lossily. A schema key is a type expression
from the platform's own schema and carries no protected data. The terminator's
other properties apply unchanged: one report under concurrency, any thread,
buffered output flushed first.

The callback is not an exported symbol, and it ends the process only on a
broken precondition, so "intrinsics exports no entry that ends the process"
stays true.

The map's lock is never held while anything that can panic or end the process
runs, so it cannot be poisoned by a release.

## 7. Public lines

The lines are `arch`'s (review §11.1). For intrinsics, as built:

| Line | Row |
|---|---|
| `pub mod platform_host` | HR-1b, +1 |
| `pub unsafe fn platform_host::load_platform_manifest(abi_version: u32, entry: PlatformManifestEntry) -> Option<PlatformManifest>` | VA-1, +1 |
| `pub unsafe fn platform_host::register_platform_release(key: &str, release: extern "C" fn(i64), owner: std::sync::Arc<dyn Send + Sync>)` | HR-1b, +1 |
| `#[export_name = "cranelisp_register_platform_release"] pub extern "C" fn platform_host::cranelisp_register_platform_release(key: *const u8, key_len: usize, release: extern "C" fn(i64))` | HR-1b, +1 |
| `host_callbacks` is crate-private (removed from the surface) | VA-1, −1 |
| `cranelisp_check_layout_hash`: line unchanged; `linked` changes meaning (§5) | VA-1 |

- **No facade re-export.** Each function has one path, through
  `platform_host`, and one baseline line.
- **Crate-private, no line:** the map and its entry, the retention's two
  cases, the `release` callback, the count restore, the callbacks builder and
  the new fault kind. No catalog row is added.
- **The bundle's line** is `pub use cranelisp_intrinsics::platform_host;`
  (row HR-1d), which keeps the C door in the archive.

## 8. Evidence

The cells this design needs, for `qa` to allocate. Each names what discriminates.

**Module cells, in `crates/cranelisp-intrinsics`:**

1. **Release of a registered key.** A block allocated by the host, its count
   taken to zero as a platform would, released through the callback with a
   registered test release. The release is called once with the base, sees a
   count of one on entry, and the block is freed through the counted
   `dealloc` (deallocation count up by one, no longer live). *Control:* the
   test release asserts the count it receives, so an entry that skipped the
   restore fails.
2. **Through the platform crate.** The existing cross-crate test that a
   `CLString`'s last release reaches the counted free gains its ADT twin: a
   `CLAdt` block constructed by the platform crate against the wired host,
   dropped, reaches the registered release once with its `TYPE_NAME`, and
   `free` is not called.
3. **Unknown key.** In a child process, a release with an unregistered key
   ends the process with status 1 and a report line naming the key. *Control:*
   the same child with the key registered exits cleanly.
4. **In-flight retention.** An owner that records its drop; a release whose
   body re-registers its own key. The old owner is not dropped while the
   release runs and is dropped once it returns.
5. **Re-entrance.** A release whose body calls the callback for a second
   registered key, and one whose body registers a key, both complete without
   deadlock.
6. **The door.** A stamp that differs returns no manifest, and an entry that
   records its calls was not called. A matching stamp calls the entry once with
   callbacks whose four entries are the host's, by function identity, which
   extends the existing builder identity test to `release`.
7. **The C door.** A release registered through
   `cranelisp_register_platform_release` is served by the callback as cell 1's
   is, and a later Rust registration of the same key replaces it.
8. **The layout-hash reader.** The existing compare and abort cells read a
   NUL-terminated `linked`; an empty hash matches an empty `expected`.
9. **In-flight retention under a drain** (§4's hand-off). A test
   discharge, running inside a drain, calls the callback for a registered key
   whose release records a further pair through the drain; the owner records
   its drop. The owner's drop is observed after the recorded pair has run, and
   the ledger balances. *Detection proof:* a plant that drops the clone when
   the release returns, seen red.

**End to end:** the two parent-with-heap-child cells of
`tests/s127_platform_adt_boundary.rs` and their controls, in every mode, with
allocation parity, are the grade of row HR-1 (review §4.2). Row VA-1's refusal
cells, the force-link falsifier (an undefined
`cranelisp_register_platform_release` at `ld` time in the linked parent cells)
and the macro-clause residual's cell (review §11.4.1) are `qa`'s.

**Grades.**

- The order of check and call: *structural*, by convergence on one function.
- Entry at zero: *measured*, by cell 1's control and the end-to-end cells.
- A registered address cannot outlive its owner: *structural*, by holding the
  address and its retention in one value and cloning the retention across the
  call; cell 4 measures the in-flight case, and cell 9 the case where a
  drain defers the release. No public value registers a JIT
  address without an owner: *structural*, by the shape of §3.2.
- Registration precedes use: *structural* for the three driver paths, by the
  readiness step (io integration §2.7). For a macro clause, *asserted, with a
  named falsifier*: an unknown-key report for a key the platform's schema
  contains.

## 9. Hand-offs

**`design`(backend)** depends on how release is entered:

- The host calls the canonical `drop<T>` for the key's concrete type with the
  block's base and a count of one. The backend generates no at-zero variant,
  and the canonical release's shape (decrement, then on the last reference
  release the fields and free, in place or through the drain) is what this
  design relies on. A change to that shape returns here.
- The registered release must be callable as `extern "C" fn(i64)` and must stay
  mapped while its owner lives.
- The key text the backend gives with each release must be byte-equal to the
  platform's `TYPE_NAME` for that type: the one generator, no normalisation on
  either side.
- A key whose type has no variant with fields needs no release.

**`design`(int)**:

- At the settle, register each of a platform's releases through
  `register_platform_release`, with a clone of the shared handle to the code
  holding the releases as owner; register again when that code is replaced.
  The map's replacement is the displacement; the binary keeps no separate copy
  of the address.
- The linked start: initialise the platform through the bundle (which checks
  the stamp) before `cranelisp_check_layout_hash`, and register each release
  through intrinsics' `cranelisp_register_platform_release` before `main`. The
  bundle force-links that symbol and carries no registration door of its own.
- Both loaders read the stamp and the entry from one library and pass both to
  `load_platform_manifest`; `None` is a refusal to report with both versions.

**`arch`**: applies the §11.7 drafts of bounded contexts §4b (the in-scope
list, the release-map invariant and invariant 13's new kind) with the
change-sets. This design assumes them as drafted.

**`qa`**: the cells of §8.

## 10. Potential extensions, with triggers

- **Several builds of one platform in one process.** The map is keyed by type
  text alone, so two sessions in one process loading different builds whose
  schemas give one key different layouts would share the later registration.
  The platform's own slots are already per library and process-wide, so this
  is the existing condition, not a new one. *Trigger:* a host that runs two
  sessions with different platform builds concurrently in one process.
- **A release key carrying the platform.** The callback cannot tell which
  platform released. *Trigger:* a need to attribute an unknown-key ending to a
  platform, which would change the entry's signature and return to `arch`.
- **A settle at clause invocation.** It would close the macro-clause residual
  of §3.2. *Trigger:* an in-tree or reported program whose clause hands a heap
  ADT to a platform function; the remedy is the binary's (review §11.4.1).
- **Typing an address to its code.** The Rust entry stays `unsafe` because
  `DropGlueArtifact` carries a bare address. *Trigger:* a backend change to
  that artefact type, which returns to `arch`.
