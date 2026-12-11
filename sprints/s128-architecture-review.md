# Sprint 128 architecture review (Phase 2)

Working packet for the Phase 2 → Phase 3 checkpoint. `arch`, 2026-12-11, at
`main` `7f59af95`. Retired at the S128 close, when its rows are reported. The
rows are listed in
[the public-API batch record](../design/arch/interfaces.md#approved-changes-not-yet-in-source-s124)
and cited by label: TB-1, HR-1, VA-1.

- Nothing was run: no suite, no build, no probe. Every source reading below
  was made by opening the file named.
- The reds and controls cited are `qa`'s measurements
  ([S127 evidence delta §19.67](../tests/plan/s127-evidence-delta.md#1967-audit-leads-r1-and-r2-reproduced-attribution)),
  not `arch`'s.

## Verdict

Signed off for Phase 3, subject to the user's decisions in §7. All three rows
are escalated: each changes what a platform author compiles against, and each
changes a statement in
[bounded contexts §5](../design/arch/bounded-contexts.md#5-platform-cratescranelisp-platform).
`arch` recommends approval of all three.

- **One ABI step, 12 → 13, carries R2 and R3.** R1 changes no layout. It is a
  source change to the wrapper and can land first (§2).
- **R1, row TB-1.** The wrapper's type carries the tag and the block as two
  cases. Stated exactly; the platform crate only.
- **R2, row HR-1.** The three open points are settled (§4.1). The C-ABI entry
  is stated exactly. The host side reaches intrinsics, backend, the bundle and
  the binary; its exact lines follow `design` in Phase 3, and no host-side
  implementation starts before `arch` states them.
- **R3, row VA-1.** A version stamp exported as data, read before anything is
  called. Both loaders enter the platform through one host function. Stated
  exactly.
- **A finding beyond ACT-0993.** The linked executable makes no version check
  at all today (§1.3).
- **R4.** `CLType` is not sealed and should not be; the claim is narrowed.
  Invariant 9 is narrowed to the blocking path. Routing for the rest is §6.
- **Two questions go to `spec`** for the user (§7 item 6).

## 1. What the source says

### 1.1 R1: the wrapper has one case

- `crates/cranelisp-platform/src/adt.rs`: `CLAdt<T>` is one word, documented
  as a block's base. `read_tag`, `read_field` and `own_field` add the header
  size and dereference. `CLAdt<T>` takes `CLHeap`'s default `inc_rc` and
  `dec_rc`, which write at the word plus 8. `construct` always calls the
  host's `alloc_with_tag`, with any field count.
- `crates/cranelisp-backend/src/compiler/apply.rs::emit_adt_construct` emits
  a bare tag for an empty field list, as spec §12.1.4 requires.
- Emitted code, the generated release and intrinsics all tell the two cases
  apart by `cranelisp_types::NULLARY_TAG_THRESHOLD`. The platform crate
  depends on `cranelisp-types` and never reads the constant.
- The loss is in the wrapper's type, as
  [platform interface §2.1](../design/arch/platform-interface.md#21-open-points)
  says. Nothing is lost in transit.

### 1.2 R2: one block is freed, and the type is known

- `CLHeap::dec_rc` in `crates/cranelisp-platform/src/lib.rs` calls the host's
  `free` with the base when its decrement takes the count from 1 to 0. Row
  HF-1 promises one block and delivers it.
- The backend already emits one release per concrete owning type
  (`crates/cranelisp-backend/src/drop_glue.rs`,
  [transitive drop glue](../design/backend/transitive-drop-glue.md) §1). Its
  body decrements, and on the final reference releases each field and frees
  the block. Its key is the concrete type.
- The binary already holds releases for one consumer outside emitted code:
  the program's result (`src/result_owner.rs`, with its retention owner for
  each release). That is the precedent the host side of R2 follows.
- The platform names a type by its marker's `TYPE_NAME`, which is the key it
  already uses for every field read against the embedded schema.

### 1.3 R3: two loaders, one late check and one missing check

| | Compiler loader | Linked executable |
|---|---|---|
| Site | `src/platform.rs::load_platform_dll` | `crates/cranelisp-exe-bundle/src/lib.rs::cranelisp_init_platform` |
| Builds the callbacks | `cranelisp_intrinsics::host_callbacks()` | the same |
| Calls the entry | with the callbacks, receiving `PlatformManifest` by value | the same |
| Checks the version | after the call, from the returned struct (`check_abi_version`) | **never**: the returned manifest is discarded |

- ACT-0993's claim holds for the compiler loader: the callbacks are read by
  the platform, and the manifest is written into the host's return storage,
  before the version is compared.
- The linked executable is worse than the action says. A platform archive
  built against another ABI version is initialised and run with no check.
  The layout-hash check at start covers type layouts only.
- The entry's type is written three times: in the macro
  (`crates/cranelisp-platform/src/declare.rs`), and as a local `ManifestFn`
  alias in each loader.
- `platforms/shapes-badabi` returns a current-shape manifest with a stale <!-- doc-check: literal reason="Phase 2 reading of source at 7f59af95; the file was retired in S128 Waves 1 and 2" -->
  number. Its refusal shows the comparison works. It does not show that
  nothing was exchanged first.

### 1.4 Other observations in the same code

- **Two platforms hand-roll the same helper.** `platforms/adt-probe` and
  `exemplar/platforms/web` each forget a `CLOwned` to hand a constructed
  value back as a result. The facade offers no way to do it (§3).
- **`CLHeap::raw_ptr` duplicates `CLType::to_raw`** for both implementors.
  Once a `CLAdt` can be a tag, the name is also untrue (§3).
- **A field read is unchecked against the block's constructor.**
  `read_field("Tint.v")` on a block of another constructor reads that
  constructor's word as the wrong type. The schema holds each constructor's
  tag. This is the interior's to decide (§8 item 7).
- **`ABI_VERSION`'s bump rules omit two constants a platform compiles in:**
  `GOT_TABLE_SIZE`, which sizes the exported table the host wraps, and
  `NULLARY_TAG_THRESHOLD`, which row TB-1 makes the wrapper read.

## 2. How the three ship

- **One version step, 12 → 13.** Rows HR-1 and VA-1 each change a layout a
  platform is built against, so each needs the step
  ([Principle 14](../design/arch/principles/14-ffi-layout-discipline.md)).
  Both layouts live in the platform crate. They land in one platform-crate
  change-set that carries the step, and the consumers follow under the
  [callee-first rule](METHOD.md#23-gates-that-are-cranelisps-own).
- **Row TB-1 needs no step.** It changes wrapper source that is compiled
  into each platform, and no layout the host and a platform share. Its
  rustdoc rule (v) already says so.
- **Recommended order.** TB-1 first: the platform crate, then the four
  platforms and the crate's fixtures. It turns the three nullary cells green
  alone. Then the platform-crate change-set for HR-1 and VA-1 with the step,
  then intrinsics, backend, the bundle and the binary. HR-1's platform side
  depends on TB-1: a release must not count a tag. `sprint` organises the
  waves.
- **A platform author migrates once.** No release exists between the
  change-sets, so an out-of-tree author sees version 13 with all three rows.
- **Transition.** There is one ABI and no range of accepted versions
  ([platform interface §6.8.0](../design/arch/platform-interface.md#680-one-platform-abi)).
  Every in-tree platform rebuilds. A platform built at version 12 or earlier
  exports no stamp and is refused for that reason, with rebuild guidance.

## 3. Row TB-1: a tag or a block (R1)

**Escalated; `arch` recommends approval.** The platform crate only.

- **Delta, added.**
  - `pub enum CLAdtView<T: CLAdtType> { Tag(u32), Block(CLAdtBlock<T>) }`.
  - `pub struct CLAdtBlock<T: CLAdtType>`, with private fields and no public
    constructor. It implements `Clone`, `Copy` and `Debug`, as `CLAdt` does.
    It does not implement `CLType`, `CLHeap` or `CLTypeWitness`: it is not a
    value that crosses, and a field or argument may be a tag.
  - `CLAdt<T>::view(&self) -> CLAdtView<T>`, the one producer of a
    `CLAdtBlock`. It reads `NULLARY_TAG_THRESHOLD`.
  - `CLOwned<T>::into_raw(self) -> T`: gives up the wrapper without
    releasing, so the returned word carries the reference. It is the inverse
    of `into_owned_consuming`. It replaces the helper two platforms write by
    hand (§1.4). This line is separable: the row stands without it.
- **Delta, moved.** `read_field` and `own_field` move from `CLAdt<T>` to
  `CLAdtBlock<T>`, with unchanged signatures.
- **Delta, removed.** `CLHeap::raw_ptr`. The default methods read
  `CLType::to_raw`. One caller exists outside the crate, a test in
  `crates/cranelisp-intrinsics/src/lib.rs`.
- **Delta, changed in meaning with the line unchanged.**
  - `CLAdt<T>::construct` with no fields returns the tag and does not call
    the host. The host is never asked for a block with no fields.
  - `CLAdt<T>::read_tag` answers for either case.
  - `CLAdt<T>::from_raw` takes the word, which is a tag or a base.
  - `CLAdt<T>` overrides `inc_rc` and `dec_rc`: a tag counts nothing.
- **Producers and consumers.** Producer: the platform crate. Consumers:
  `platforms/shapes`, `platforms/shapes-badabi`, `platforms/adt-probe`, <!-- doc-check: literal reason="Phase 2 reading of source at 7f59af95; the file was retired in S128 Waves 1 and 2" -->
  `exemplar/platforms/web`, and the crate's own tests. Every field read
  changes source to go through the view.
- **Compatibility, schema and ABI.** Source-breaking for a platform that
  reads a field. No layout changes and no cache effect.
- **Expected baseline.** Platform, in distinct lines: +14 (the enum and its
  two variants, the struct, its impl header and two readers, its `Clone`,
  `Copy` and `Debug` rows, `view`, `into_raw`) and −5 (the two readers on
  `CLAdt`, the trait's `raw_ptr` and its two implementations). The file
  lists each trait implementation twice, so its raw line count is higher.
  Every other baseline +0. `dev` reports the actual items against this list;
  an item absent from it returns to `arch`.
- **The three questions.**
  - *Bounded context:* yes. The wrapper states the representation the
    language already has. No datum changes owner and no dependency is added;
    the threshold stays single-sourced in `cranelisp-types`
    ([Principle 07](../design/arch/principles/07-single-source-of-truth.md)).
  - *Simple API:* yes. One path to a field, through the view. `into_raw`
    and the `raw_ptr` removal each delete a second copy.
  - *Strongly typed:* yes for the defect. A field read on a tag has no
    receiver, so it does not compile
    ([Principle 20](../design/arch/principles/20-model-invariants-by-representation.md)).
    Two limits remain and are not this row: a product's author must still
    write the tag arm, which is unreachable for that type; and a read
    against the wrong constructor of a block is unchecked (§1.4).
- **Grade.** Structural for "no field read on a tag". The settling target
  asks for a planted read that fails to compile; its negative leg is the
  same read through the block arm compiling.
- **Declined.** A helper that returns the block or panics. It is the
  runtime refusal the user's approved direction withdrew.
- **Not built, recorded.** A marker that says at compile time that a type
  has no field-less variant, checked against the embedded schema, would
  remove the unreachable arm for products. It grows the compile-time schema
  reader and is a later row if the rewritten platforms show the need.
- **Returns to `arch` if** the block type must cross as a value, the view
  needs a third case, or a consumer needs `raw_ptr`.

## 4. Row HR-1: release by type (R2)

**Escalated; `arch` recommends approval.** The C-ABI part is exact. The
host-side lines are bounded here and stated in Phase 3.

### 4.1 The three open points

1. **Naming the concrete type: the schema key.** The user's remark decides
   it. Only concrete types cross: platform signatures are monomorphic, and
   the schema holds one entry per concrete type, keyed by the structured type
   expression (`(Option shapes/Rectangle)`,
   [platform interface §5.5.3](../design/arch/platform-interface.md#553-concrete-instantiations--keys-are-structured-type-expressions)).
   A release exists for each such entry and for nothing else. A parametric
   type is never a key and never has a release.
   - The platform passes its marker's `TYPE_NAME`, the key its field reads
     already use. The host maps the same canonical text, which it
     regenerates from its own tables with the one generator.
   - The marker macro's `adts:` list accepts bare keys only. That limits
     which markers the macro can write, not which keys the entry accepts. An
     instantiation's marker is written by hand today and stays so; widening
     `adts:` is `design`(platform)'s and needs no ABI change.
2. **Entering release after the decrement: yes, at zero.** The entry's
   precondition is `free`'s: the caller's decrement took the count from 1 to
   0, so the caller holds the only reference, calls once and does not touch
   the block again. The count stays with the side that decrements it.
   - *How the host enters its release is the host's interior.* The generated
     release decrements first. `arch` recommends that the host entry restore
     the count of the block it is given to one and call the canonical
     release. No other reference exists, so the store cannot race, and no
     second release body is generated per type
     ([Principle 07](../design/arch/principles/07-single-source-of-truth.md)).
     `design`(backend) and `design`(intrinsics) confirm or return.
   - *Grade:* asserted. *Falsifier:* the two parent cells of
     `tests/s127_platform_adt_boundary.rs`, or the allocator's debug checks,
     failing on a block entered this way.
   - *Declined: the platform does not decrement, and the host does all of
     it.* Every decrement of a value would cross the boundary with a key
     lookup, and the entry would be the reference-count entry that spec
     §10.10.1 and invariant 3 exclude.
3. **Invariant 3 and the callbacks sentence.** Draft wording is in §7 item
   2. The reason for invariant 3 is kept: neither `free` nor `release`
   raises or lowers a count the platform holds, and no closure is called.

### 4.2 The row

- **Delta, platform crate (exact).**
  - `HostCallbacks` gains a fourth and last field:
    `pub release: extern "C" fn(base: i64, type_key: *const u8, type_key_len: usize)`.
  - `CLAdt<T>`'s `dec_rc`, on a block whose count it takes to 0, calls
    `release` with the base and `T::TYPE_NAME`. It never calls `free`.
    `CLString` keeps `free`.
  - The slot's fallback before a host is installed is crate-private and
    ends the process, as `free`'s does.
  - `ABI_VERSION` 12 → 13 (§2), with its rustdoc history entry. Rule (ii)
    gains `GOT_TABLE_SIZE` and `NULLARY_TAG_THRESHOLD` (§1.4).
- **Contract of the entry.**
  - *Caller.* As `free` (§4.1 point 2). The key is the schema key of the
    block's concrete type.
  - *Host.* Releases everything the block refers to and frees the block, by
    the generated release for that concrete type and through the
    allocator's counted free. Safe from any thread on which a wrapper is
    dropped. The host holds no lock of its own while the release runs,
    because a released value can hold an `IO` whose effect node discharges a
    platform thunk, and that thunk's captures can release in turn.
  - *An unknown key* ends the process with a report naming the key. It never
    frees one block and continues.
  - *Correction to platform interface §2.1.* "Does not re-enter the
    platform" holds except through such an `IO` field. The host's own
    teardown already discharges platform thunks that way.
- **Delta, host side (shape; exact lines in Phase 3).**
  - *Intrinsics* owns the map from key text to release, the `release`
    callback over it, and one registration entry that the live session and
    the linked start both call
    ([Principle 11](../design/arch/principles/11-single-pipeline-mode-parameters.md)).
    Expected +1 or +2.
  - *Backend* generates the canonical release for every entry of a declared
    platform's regenerated schema. The set is the schema's, not the
    signatures': a platform can hold the last reference to a field it took
    with `own_field`. The schema generator gains a way to give each key with
    its concrete type. Expected +1 to +3.
  - *The binary* registers each release when a platform loads, with a named
    retention owner for the code
    ([Principle 22](../design/arch/principles/22-published-pointers-have-retention-owners.md)),
    and replaces the registration when that code is replaced
    ([Principle 26](../design/arch/principles/26-record-from-settled-state.md)).
    The linked start imports the same release symbols and registers them
    before `main`. `src/result_owner.rs` is the pattern.
  - *The bundle* keeps the registration entry in the archive. Expected +0 or
    +1.
- **Schema and ABI.** `ABI_VERSION` as above. `CACHE_SCHEMA_VERSION` steps
  if a cached module must carry releases it did not carry before;
  `design`(backend) states which.
- **Expected baseline.** Platform +1, the field line. Intrinsics, backend
  and the bundle as estimated above. Types, frontend, typecheck and
  primitives +0.
- **The three questions.**
  - *Bounded context:* yes. The host owns the one releaser and the type
    knowledge; the platform supplies which type and keeps its own count. The
    callbacks struct widens from the allocator's surface to the heap's
    surface, which is the statement the user approves.
  - *Simple API:* yes. A value has one way out of the heap, and an author
    writes no release code and no key: the wrapper's drop supplies both.
  - *Strongly typed:* yes at the level the wrapper holds. The key comes from
    the wrapper's type parameter. A marker that names the wrong type
    releases wrongly, exactly as it reads fields wrongly today; the
    `adts:` check and the layout hash bound that for macro-written markers.
- **Grade.** Measured: the two parent cells with their two controls. The
  unknown-key ending needs its own planted cell.
- **Declined, as in platform interface §2.1.** The platform walks its
  schema, or the author releases the fields. Also declined: a host-side
  walker over schema data. It is a second releaser on the host's side.
- **Returns to `arch` if** the entry must take anything but the base and
  the key, a second field is needed, the generated release cannot be entered
  as §4.1 point 2 recommends without a second body per type, or the
  registration cannot name a retention owner.

## 5. Row VA-1: the version before anything else (R3)

**Escalated; `arch` recommends approval.** Resolves
[ACT-0993](https://github.com/alilee/cranelisp/blob/7f59af952124f45094b9024c5a3baae0de0f599e/sprints/actions/ACT-0993-platform-dll-version-alignment-protocol.md)
(deleted at the S128 close, its completion evidence met).

- **The protocol.**
  1. `declare_platform!` exports one more data symbol,
     `__cranelisp_abi_version_<name>`: a `u32` holding the `ABI_VERSION` the
     platform was built with.
  2. A loader reads that symbol first. A read of four bytes is the whole
     bootstrap; nothing is called and nothing is passed.
  3. An absent stamp or a different number is refused. The entry point is
     not called.
  4. Only then does the host build its callbacks and call the entry.
- **The stamp is outside `ABI_VERSION`.** Its name pattern and its
  representation, one `u32` in native byte order at the symbol's address,
  never change. A later change to how alignment is established adds a symbol
  and keeps this one.
- **It follows the boundary's own rule:** new capability rides an exported
  symbol, never manifest growth
  ([platform interface §1](../design/arch/platform-interface.md#1-overview)).
- **Delta, platform crate (exact).**
  - The macro's fourth export, as above. No baseline line: the macro's line
    is unchanged.
  - `pub fn platform_abi_version_symbol(name: &str) -> String`, beside
    `platform_manifest_symbol`.
  - `pub type PlatformManifestEntry = unsafe extern "C" fn(*const HostCallbacks) -> PlatformManifest`,
    the one statement of the entry's type (§1.3).
  - `PlatformManifest::abi_version` is removed. The version is established
    before the manifest exists, and a second copy read afterwards is the
    claim this row retires
    ([Principle 07](../design/arch/principles/07-single-source-of-truth.md)).
- **Delta, intrinsics (exact).**
  - `pub unsafe fn load_platform_manifest(abi_version: u32, entry: PlatformManifestEntry) -> Option<PlatformManifest>`.
    It compares the stamp with `ABI_VERSION`, and on a match builds the
    callbacks and calls the entry. `None` means the entry was not called.
    It is the only way either loader obtains a manifest.
  - `host_callbacks` becomes crate-private. After this row no other crate
    calls it, and a loader cannot build the table to pass by hand.
- **Delta, the bundle (exact).** `cranelisp_init_platform` takes the entry,
  the stamp's value and the platform's name:
  `(manifest_fn: i64, abi_version: u32, name: *const u8)`. On a refusal it
  reports the platform and both versions and ends the process, as the
  layout-hash refusal does.
- **Delta, the binary (no baseline).** `load_platform_dll` resolves the
  stamp before the entry. An absent stamp is `PlatformError::LoadFailed`
  with rebuild guidance; a different one is the existing
  `AbiVersionMismatch`. The start stub imports each platform's stamp and
  passes its value. `cranelisp-types` gains nothing.
- **Producers and consumers.** Producer: each platform, through the macro.
  Consumers: the two loaders, through the one intrinsics function.
- **Compatibility.** Every platform rebuilds (§2).
- **Expected baseline.** Platform +2, −1. Intrinsics +1, −1. The bundle one
  changed line. Every other baseline +0.
- **The three questions.**
  - *Bounded context:* yes. The platform crate still owns the ABI's
    definition, and the host runtime owns entering a platform. The loaders
    lose a responsibility they each held a copy of.
  - *Simple API:* yes. One host door replaces two call sequences, three
    spellings of the entry's type and one public builder.
  - *Strongly typed:* yes for the order. The check and the call are one
    function, so neither loader can make the call first
    ([Principle 18](../design/arch/principles/18-enforce-invariants-structurally.md)).
    The entry remains a raw function pointer that unsafe code could call
    directly; no type prevents that.
- **Grade.** Structural by convergence for the order, in both modes.
  Measured for the wiring: `qa`'s mismatched cases (§9).
- **What it does not cover.** Opening a dynamic library runs its
  initialisers before any symbol is read. The stamp aligns layouts; it is
  not a defence against a hostile library.
- **Alternative declined: the version in the entry's name.** A mismatch
  becomes a missing symbol and, in a linked build, a link error, which is
  the strongest refusal. It cannot report the version it found, and it
  cannot tell a mismatched platform from a file that is not a platform.
- **Alternative declined: a second, stable query function.** A call where a
  read suffices.
- **Returns to `arch` if** the stamp must be anything but a `u32`, a loader
  needs the callbacks outside the one function, or the linked start cannot
  read the stamp before the entry.

## 6. R4: the structural claims, and routing

### 6.1 `CLType` is not sealed, and is not to be

- The claim: excluding `CLIO` from `CLType` makes a nested IO node
  unconstructable. It appears in
  [platform design §2](../design/platform/platform.md),
  [platform DLLs](../design/platform/platform-dlls.md), the `CLIO` rustdoc
  and [total concreteness](../design/arch/total-concreteness.md) §3.
- The trait is public with a public `to_raw`, so a downstream type can
  implement it. Sealing would not deliver the claim either: `CLInt::from`
  wraps any word, and `construct` takes raw words as fields. An author who
  forges a word is not stopped by any trait bound.
- **Decision.** No sealing. It would change the public trait for a property
  it cannot give. The truthful statement is: none of the crate's typed
  constructors accepts an IO node as a value; that is a property of the
  supplied wrappers, and a forged word is the author's defect.
- **Grade of the old claim.** Not a grade. The narrowed statement is true by
  reading the five implementations and needs no check.
- **Carriers.** The `CLType` and `CLIO` rustdoc state it once
  (`dev`(platform)). `arch` corrects total concreteness. `design`(platform)
  replaces its two copies with a link.

### 6.2 Invariant 9 claims more than the poll path does

- Bounded contexts §5 invariant 9 says every fault in platform code ends the
  process with a report. [Poll-leaf authoring](../design/platform/poll-leaf-authoring.md)
  says a panic in a poll function aborts with no attribution, and that the
  trap guard wraps the effect thunk only. Source agrees with the poll design.
- Spec §12.7.6 makes the report implementation behaviour, not a requirement.
  No guard is owed.
- **Decision.** Narrow the invariant to what holds. Draft wording is in §7
  item 2.

### 6.3 The rest of R4, by owner

| Finding | Owner |
|---|---|
| Worked-example manifest returns non-IO scalars and calls itself what authors write | `dev`(platform), with `qa` on whether the fixture stays |
| `CLAdtType` rustdoc describes `adts:` as future; descriptor rustdoc's `Arc` claim | `dev`(platform) |
| `crates/cranelisp-platform/tests/baseline.rs`: old scope, source-text version pin, export substrings | `qa` for its value beside the generated baseline and the layout tests; `dev`(platform) for the edit | <!-- doc-check: literal reason="Phase 2 reading of source at 7f59af95; the file was retired in S128 Waves 1 and 2" -->
| Sum fixtures that allocate blocks for field-less variants; manual frees that hide R2 | `dev`(platform), with rows TB-1 and HR-1 |
| Crate memory: stale locations, allocator text repeated from rustdoc | `dev`(platform) |
| Master design §4.3 and authoring design §1: "refused before the host calls anything" | `design`(platform), true once row VA-1 is built; until then it says what is |
| Master design §4.6: the exemplar cell described as masked | `design`(platform) |
| The capture protocol presenting `CLOwned` as a full release | `design`(platform), with row HR-1 |
| The author guide's ABI number and ADT limits | `docs`, in Phase 6 |

## 7. For the user

1. **The three rows (escalation).** Approve rows TB-1, HR-1 and VA-1 as one
   platform ABI change at version 13. Each answers yes to the three
   questions. They are escalated because each changes what a platform author
   compiles against and a bounded-contexts statement. Recommended.
   - *What it costs.* Row HR-1 is the large one. Its host side crosses four
     surfaces to fix a leak no shipped platform reaches. The cheaper routes
     are a second releaser or a documented author duty, and both were
     declined when the direction was approved.
   - *What is not yet exact.* Row HR-1's host-side lines. `arch` states them
     after `design` in Phase 3, and they come back to the user at the
     checkpoint with the regenerated baselines.
2. **Bounded contexts §5, draft wording.** Applied with the change-sets, not
   before.
   - *The three exports:* "A platform exports its ABI stamp and exactly
     three things: its GOT, its manifest and its schema with a layout hash."
   - *Heap values:* "A heap value crosses as its allocation base. An ADT
     word is a tag below the nullary threshold for a field-less variant and
     a block's base otherwise; the wrapper's view carries the two cases."
   - *Callbacks:* "`HostCallbacks` is the host heap's surface and nothing
     else: two allocation entries, a free of one block by its base, and a
     release of one value by its type."
   - *The host frees:* add "A value that can refer to others goes back
     through the release entry with its schema key. The host's generated
     release for that concrete type releases what it refers to and frees
     it."
   - *Invariant 2:* "Stable C ABI, aligned before use. Contract structs are
     `#[repr(C)]`. A platform exports its ABI version as data in a form that
     never changes. Each loader reads it first and refuses a platform whose
     stamp is absent or different, before it calls the platform or passes it
     anything."
   - *Invariant 3:* replace the free-entry clause with "the free and release
     entries take a block whose count the platform has already taken to
     zero, and neither raises or lowers a count the platform holds."
   - *Invariant 9:* "A fault in a blocking effect ends the process with a
     report, never a raw signal." The mechanism sentences stay. Add "A
     defect in a poll function, a panic or a trap, ends the process without
     attribution: the poll path carries no fault value and runs outside the
     trap guard."
3. **"Do parametric types matter?"** No. The key of a release is the schema
   key of a concrete type, and only concrete types have releases (§4.1
   point 1).
4. **The layout-hash symbol, optionally in the same step.** It is exported
   as a Rust `&'static str`, the one boundary datum outside the C layout
   discipline
   ([platform interface §2.1](../design/arch/platform-interface.md#21-open-points)).
   Row VA-1 promises safe refusal for platforms built elsewhere, which is
   the case that open point's falsifier names. Re-representing it as a
   NUL-terminated byte string changes the macro and two readers and adds no
   baseline line. Taking it now costs little because platforms rebuild
   anyway; taking it later costs another version step. It is outside the
   approved scope. `arch` recommends adding it to row VA-1.
5. **`CLOwned::into_raw` (row TB-1).** A line beyond the audit's finding,
   included because two platforms already write it by hand. Strike it and
   the row stands.
6. **Two questions `spec` will bring.**
   - Spec §10.10.1 lists how `Int`, `Bool`, `String` and `IO` cross and has
     no row for an ADT or a `Float`. The cells cite §12.1.4 for the
     representation. Should §10.10.1 state the ADT row?
   - §10.10.1 says the host callback interface provides no reference-count
     entry. `arch` reads the release entry as consistent with that sentence
     (§4.1 point 2). The reading is the user's to confirm.

## 8. Scope adjustments

1. **The linked executable's missing check** (§1.3) is inside R3 as the
   scope words it. It is a larger gap than ACT-0993 records.
2. **`PlatformManifest::abi_version` is removed** (row VA-1). ACT-0993 did
   not ask for it.
3. **`host_callbacks` leaves the intrinsics surface** (row VA-1).
4. **`CLHeap::raw_ptr` is removed and `CLOwned::into_raw` added** (row
   TB-1).
5. **Row HR-1 touches backend, intrinsics, the bundle and the binary.** The
   clean-house rule asks whether their carried defects come in. `arch`'s
   reading: the row adds a root set to an existing mechanism and does not
   touch the long-list release path or the `src/` carries, so the scope's
   exclusions stand. `sprint` decides.
6. **`CACHE_SCHEMA_VERSION` may step** with row HR-1 (§4.2).
7. **A lead for `design`(platform) and `qa`, not a row:** `read_field`
   against the wrong constructor of a block (§1.4). A check against the
   schema's tag is interior and changes no line.
8. **`adts:` stays bare-key only** (§4.1 point 1).
9. **The layout-hash symbol** is in scope only if the user says so (§7
   item 4).
10. **ACT-0993** is `arch`'s to delete when row VA-1's evidence lands.

## 9. Phase 3 work this review creates

| Role | Item |
|---|---|
| `arch` | Row HR-1's exact host-side lines after `design` returns; the contract text for platform interface §2.1, §5.2, §5.5.5, §6.4, §6.6 and §7; bounded contexts §5 as approved; total concreteness §3; the auto-trait fence text in the `arch` memory for the two new types |
| `spec` | The two questions this review sends to the user through it (item 6 of the user's list above) |
| `design`(platform) | Rows TB-1, HR-1 and VA-1 interior: the view, the fallback, the macro's stamp; the `read_field` lead; R4's interior prose (§6.3) |
| `design`(intrinsics) | The release map, its callback and registration entry; entry at zero (§4.1 point 2); `load_platform_manifest` |
| `design`(backend) | Releases for a platform's schema entries; the key-with-type output of the schema generator; the cache question |
| `design`(int) | Registration at platform load and at linked start, with the retention owner and replacement; both loaders through the one function; the start stub's stamp import |
| `qa` | Evidence for row VA-1 in every mode: a stamp that differs, a platform with no stamp, and a platform whose entry would return a larger manifest, each with an entry point that shows whether it was entered; a module cell at the one function; compatible platforms still loading. The planted compile failure for row TB-1 with its negative leg. The unknown-key cell for row HR-1. What `platforms/shapes-badabi` becomes. R4's evidence economy | <!-- doc-check: literal reason="Phase 2 reading of source at 7f59af95; the file was retired in S128 Waves 1 and 2" -->
| `test` | The fixtures and cells `qa` allocates |
| `dev` | Nothing before Phase 5 |
| `docs`, `training` | Phase 6: the author guide's ABI number, the view, release and the stamp |

## 10. Phase 3 rulings: the platform interior (2026-12-11)

`arch`, on `design`(platform)'s return
([platform design §4.3–§4.7, §6.1, §8](../design/platform/platform.md)), after
the user approved rows TB-1, HR-1 and VA-1. Nothing was run. Each source
reading was made by opening the file named.

**Outcome.** Both questions are changes of meaning under the gate, both are
approved, and neither is escalated. The interior needs no public line beyond
the rows. The expected baselines are unchanged: platform +14 and −5 (TB-1), +1
(HR-1), +2 and −1 (VA-1).

### 10.1 Row HR-1a: the field witness compares the whole key

- **Is it a change of meaning under the gate? Yes.** At ABI 12
  `ExpectedFieldType::matches` in `crates/cranelisp-platform/src/adt.rs`
  compares an ADT marker's key with the head of the declared field type and
  ignores its arguments. The public readers therefore accept a marker for
  `core/Option` on a field declared `(core/Option shapes/Rectangle)`. After the
  change they refuse it. No line changes: `matches` is private, and
  `ExpectedFieldType::Adt(&'static str)` and `CLTypeWitness::check_witness`
  keep their signatures.
- **Approved, as an amendment to row HR-1.**
- **Delta, changed in meaning with the line unchanged.** `read_field` and
  `own_field`, through `CLTypeWitness::check_witness` for `CLAdt<T>`: an ADT
  witness passes exactly when `T::TYPE_NAME` equals the declared field type
  rendered by `crates/cranelisp-platform/src/schema.rs::render_field_type`. That function is the one the
  parser renders every applied schema key with, so the witness, the key lookup
  and the release key are one text
  ([Principle 07](../design/arch/principles/07-single-source-of-truth.md)).
  `render_field_type` becomes `pub(crate)`.
- **Rustdoc owed with it** (`dev`(platform)). `CLAdtType::TYPE_NAME` is the
  schema key of one concrete type, bare or applied, in the generator's text;
  it keys field reads and release. `ExpectedFieldType::Adt` holds that whole
  key.
- **Producers and consumers.** Producer: the platform crate. Consumers: every
  in-tree marker is a bare key on a bare field
  (`platforms/shapes`, `platforms/shapes-badabi`, `platforms/adt-probe`, <!-- doc-check: literal reason="Phase 2 reading of source at 7f59af95; the file was retired in S128 Waves 1 and 2" -->
  `exemplar/platforms/web`, the crate's tests), so none changes. An
  out-of-tree head-only marker on an applied field is refused at the read.
- **Compatibility, schema and ABI.** No layout and no cache effect. It lands
  no later than row HR-1's platform-crate change-set, and may land with row
  TB-1, which already rewrites every field read.
- **The three questions.**
  - *Bounded context:* yes. No owner changes; the schema's key stays the
    crate's one name for a type.
  - *Simple API:* yes. `TYPE_NAME` has one meaning at every use. At ABI 12 it
    was a head at a field witness and a whole key at a lookup.
  - *Strongly typed:* yes, at the level the witness holds. The check is a
    runtime refusal, as every witness check is. A compile-time check needs the
    compile-time schema reader that
    [platform design §8](../design/platform/platform.md#8-potential-extensions-with-triggers)
    records with its trigger.
- **Why it is not escalated.** Each answer is yes, no bounded-contexts
  statement changes, and nothing an author compiles against changes. It
  follows from the key the user approved for release (§4.1 point 1): without
  it a head-only marker that passed the read would end the process at its
  last release.
- **Grade.** Measured, by the module cell and its control that the design
  names: the whole key passes and the head-only key refuses.
- **What it leaves.** A marker on a parameter or a result is not witnessed:
  the word comes from the signature's type, and the marker is the author's
  claim about it. Row HR-1's third answer already states that limit.

### 10.2 Row TB-1a: `construct` refuses a field-less tag at the threshold

- **Is it inside row TB-1's approved change? Not as the row is worded.** The
  row states the outcome of `construct` with no fields and names no
  precondition. A panic on a tag at or above `NULLARY_TAG_THRESHOLD` is a
  change of meaning the row did not state.
- **Approved, as an amendment to row TB-1.**
- **Delta, changed in meaning with the line unchanged.**
  `CLAdt<T>::construct(tag, &[])` panics, naming the tag and the type, when
  `tag` is at or above `cranelisp_types::NULLARY_TAG_THRESHOLD`. With fields
  the tag is stored in the block and the precondition does not apply.
- **Why.** Such a word reads back as a block's base, so every count operation
  on it writes through a wild address. The refusal is one comparison on a
  path that otherwise does no work.
- **The three questions.**
  - *Bounded context:* yes. The crate keeps the representation's own rule and
    reads the constant from `cranelisp-types`.
  - *Simple API:* yes. No path is added.
  - *Strongly typed:* yes, by the stated fallback of
    [Principle 20](../design/arch/principles/20-model-invariants-by-representation.md).
    `tag: u32` can still express the invalid value. A tag checked at compile
    time changes `construct`'s signature for every author. That is a larger
    change and the row is not widened; a platform that reaches the panic
    reopens it.
- **It is not the refusal the user's direction withdrew.** That was a field
  read on a tag, which no longer compiles. This guards a tag no program value
  carries.
- **Why it is not escalated.** As §10.1.
- **Grade.** Measured, by the seam test the design names: a field-less tag at
  the threshold refuses, and one below it returns the tag without calling the
  host.

### 10.3 Row TB-1b: a field read checks the block's constructor

- §8 item 7 called this interior, and it changes no line. It is also a change
  of meaning of `CLAdtBlock::read_field` and `own_field`: a read that names
  one constructor against a block of another panics. Before, the behaviour
  was undefined. It is recorded so that review compares it with a row.
- **Approved, as an amendment to row TB-1.** Each answer is yes: the schema
  already holds each constructor's tag, no path is added, and the check
  refuses a wild read. Typing the block by constructor is the larger change
  the design records in its §8.
- **Grade.** Measured, by the module cell and control the design names.

### 10.4 No public line beyond the rows

Checked against `crates/cranelisp-platform/public-api.txt` and the source:

- **The count overrides add no line.** The baseline already lists `inc_rc`
  and `dec_rc` under `impl CLHeap for CLAdt<T>`, as it lists every provided
  method of an implementation.
- **The release slot and its fallback are crate-private,** as
  `get_host_free` and `null_free` are. `null_alloc_with_tag` is public today;
  the new fallback does not follow it.
- **The macro's new expansion names only public items:** `ABI_VERSION`,
  `extract_layout_hash`, and row VA-1's `PlatformManifestEntry`. The
  layout-hash bytes and the NUL assertion are const evaluation in the
  expansion.
- **The one shared decrement, the constructor check and the renderer** are
  crate-private.
- **Returns to `arch` if** `qa`'s refusal fixtures need the macro to write a
  stamp other than `ABI_VERSION`. A hand-written export needs no line; a
  macro key for it is a grammar change.

### 10.5 Two corrections for `design`(platform)

- **The threshold comparison is not the same at every site.**
  [Platform design §4.5](../design/platform/platform.md#45-adt-words-a-tag-or-a-block)
  says the wrapper uses "the same signed comparison" as emitted code. Emitted
  code's one guard is unsigned (`crates/cranelisp-backend/src/heap.rs`,
  `icmp ult`); intrinsics compares signed
  (`crates/cranelisp-intrinsics/src/drop.rs`). They agree on every word a
  program holds. `arch` recommends the unsigned form for the view: a word
  below the threshold then always fits `Tag(u32)` exactly. The choice is the
  interior's.
- **"The language never assigns such a tag" is ungraded.** No reader of
  `NULLARY_TAG_THRESHOLD` was found in typecheck, though the constant's
  rustdoc says typecheck validates against it, and no specification limit on
  constructor count was found. A type with more than 1,024 constructors would
  give a field-less variant a tag that emitted code reads as a pointer. That
  is a host-side lead, outside these rows. `qa` decides whether it is a
  defect and whose. The platform refusal in §10.2 is correct either way.
  *Outcome, 2026-12-12:* `qa` confirmed it as a defect for a type with a
  parameter (§11.5's correction).

### 10.6 Held

- **The contract text**: platform interface §2.1, §5.2, §5.5.5, §6.4, §6.6
  and §7, and bounded contexts §5. It waits for the user's ruling on spec
  appendix D S128-Q1 and S128-Q2, reopened. Neither ruling above depends on
  where the encodings are stated.
- **Row HR-1's host-side lines.** They wait for `design`(intrinsics),
  `design`(backend) and `design`(int).
- **Not in this dispatch, still `arch`'s from §9:** total concreteness §3,
  and the auto-trait fence text for `CLAdtView<T>` and `CLAdtBlock<T>`.

## 11. Phase 3 rulings: the host side of row HR-1 (2026-12-11)

`arch`, on the returns of `design`(intrinsics)
([platform host](../design/intrinsics/platform-host.md)), `design`(backend)
([platform releases](../design/backend/platform-releases.md)) and `design`(int)
([io integration §2.2–§2.11](../design/int/io-integration.md#27-releases-owed-at-load-registered-before-execution)),
and on `qa`'s attribution
([S128 evidence delta §9](../tests/plan/s128-evidence-delta.md#9-the-constructor-count-lead-not-a-defect-today-an-ungraded-invariant)).
Nothing was run. Each source reading was made by opening the file or baseline
named.

**Outcome.**

- Row HR-1's host side is four public lines beyond row VA-1's: three in
  intrinsics and one in backend, with one force-link line in the bundle.
  Intrinsics and the bundle are approved (rows HR-1b and HR-1d).
- **The backend line is escalated** (row HR-1c). Each answer is yes, but it
  changes bounded contexts §3 invariant 1, which says `compile_to_module` is
  the sole emission entry. `arch` recommends approval (§11.6 item 1).
- Two lines differ from what the designs asked for, each by the gate's
  "better-typed or simpler at similar cost" rule:
  - the linked start's registration door is intrinsics', not the bundle's, and
    no retention-owner type is public (§11.2);
  - the backend entry takes the platform's module path and no roots (§11.3).
- Int's timing is approved: releases are registered at one settle before
  execution (§11.4.1).
- Row TT-1, the tag-threshold assertion with its rustdoc, is approved as one
  types change-set (§11.5). Scheduling it into S128 is a scope decision.

### 11.1 The lines

| Row | Crate | Line | State |
|---|---|---|---|
| VA-1 (path stated) | intrinsics | `pub unsafe fn platform_host::load_platform_manifest(abi_version: u32, entry: PlatformManifestEntry) -> Option<PlatformManifest>` | approved by the user with row VA-1; the module path is new here |
| HR-1b | intrinsics | `pub mod platform_host` | approved |
| HR-1b | intrinsics | `pub unsafe fn platform_host::register_platform_release(key: &str, release: extern "C" fn(i64), owner: std::sync::Arc<dyn Send + Sync>)` | approved |
| HR-1b | intrinsics | `#[export_name = "cranelisp_register_platform_release"] pub extern "C" fn platform_host::cranelisp_register_platform_release(key: *const u8, key_len: usize, release: extern "C" fn(i64))` | approved |
| HR-1c | backend | `pub fn compile_platform_releases<M, C, L>(platform: &ModuleFullPath, tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>, module: &mut M) -> Result<BTreeMap<String, DropGlueArtifact>, CompilationError>` with `M: Module + CodeFinalizer, C: CodeStore, L: LinkerStore`, at the crate root beside `compile_to_module` | **escalated**; recommended |
| HR-1d | bundle | `pub use cranelisp_intrinsics::platform_host;` | approved |
| VA-1 | bundle | `cranelisp_init_platform(manifest_fn: i64, abi_version: u32, name: *const u8)` | approved by the user; unchanged |

- **No facade re-export.** The three intrinsics functions are named through
  `platform_host` only, so each has one path and one baseline line.
- **Crate-private, no line:** the release map and its entry, the `release`
  callback, the count restore, the callbacks builder, the new fault kind
  (intrinsics); the walk's key-with-type output and the shared finishing tail
  (backend); the owed set, the settle, the readiness step, the per-platform
  link record and the release objects (the binary, which has no baseline).
- **Unchanged and read by the binary:** `DropGlueArtifact`,
  `platform_effect_roots`, `compute_layout_hash`, `PlatformLayoutCheck`,
  `build_isa`, `drop_glue_symbol_name`, `cranelisp_check_layout_hash` (line
  unchanged; `linked` is read as NUL-terminated, row VA-1).

### 11.2 Row HR-1b: intrinsics' registration (approved)

**The Rust entry.** `register_platform_release` inserts or replaces the
entry for `key`. It is the only way a release with an owner reaches the map.

- *Caller obligations, for the rustdoc.* `release` is the canonical release
  of the concrete type whose schema key is `key`, entered with a count of
  one. It stays callable while `owner`, or any clone of it, lives. `key` is
  the generator's text, unaltered. The owner's last clone can be dropped on
  any thread, including one a platform started.
- *Guarantees.* A later registration of the same key replaces the earlier
  one. The replaced owner is dropped outside the map's lock, and a release in
  flight holds its own clone. The map is never cleared.
- *It is `unsafe`* because a wrong address is called as code. No type ties an
  address to the code that holds it: intrinsics cannot name the backend's
  `Code`, and `DropGlueArtifact` carries a bare address. Tying them is a
  change to the backend's artefact type, which is larger and is not taken
  here.

**The linked start's door.** `cranelisp_register_platform_release` registers
a release that is in the executable's own text. Such code is never unmapped,
so the door takes no owner. It is emitted-code-facing only: the startup stub
imports it, as it imports `cranelisp_check_layout_hash` from
`crates/cranelisp-intrinsics/src/layout.rs`.

**Why the door is intrinsics' and no owner type is public.** The designs
asked for a public owner type with two cases, the process image or a shared
handle, and a third `#[no_mangle]` hook in the bundle that passes the first
case.

- With that shape any Rust caller can register an address with "process
  image" as its owner. A JIT address registered that way has no retention
  owner, which is the state
  [Principle 22](../design/arch/principles/22-published-pointers-have-retention-owners.md)
  forbids. The approved shape has no such value: the Rust entry always takes
  an owner, and the owner-less case exists only behind the C symbol
  ([Principle 20](../design/arch/principles/20-model-invariants-by-representation.md)).
- The bundle stays linker discipline: it gains a force-link line and no
  logic, and its link surface keeps two hooks. This is also what review §4.2
  told the user: "the bundle keeps the registration entry in the archive".
- It costs two fewer intrinsics lines (no enum, no variants) and the same
  one bundle line.
- Inside intrinsics an entry still holds its address and its retention as
  one value; the two-case representation the design describes is private.

**Does this satisfy a single registration entry? Yes.**
[Principle 11](../design/arch/principles/11-single-pipeline-mode-parameters.md)
asks for one mechanism with the mode as data, not for one symbol. One map,
one insert and one replacement rule serve both modes. The two functions are
two typed fronts of that insert, split by what the caller can state: a Rust
caller has an owner to give, and emitted code has none and needs none. One
`extern "C"` entry for both modes was rightly rejected by the design: it
separates the address from its owner.

**The three questions (intrinsics).**

- *Bounded context:* yes. Intrinsics already owns the callbacks and the
  runtime every platform enters; the map belongs with the callback that reads
  it. No dependency is added. The key is opaque text that the crate never
  parses, so invariant 10 (no type names at the surface) holds. Each consumer
  exists now: the binary's settle and the startup stub.
- *Simple API:* yes. One path per caller class to one insert; the binary
  keeps no second copy of an address; no test-only access is needed.
- *Strongly typed:* yes at the level available. An owner is required where
  one can exist. The remaining claim, that the address is the release for the
  key, is the `unsafe` contract.

**Grade.** A registered address cannot outlive its owner: structural, by one
value and a clone across the call; the design's cell 4 measures the in-flight
case. Registration precedes use: §11.4.1.

**Returns to `arch` if** the door needs an owner, a third owner case
appears, a test needs to read or clear the map from another crate, or the
bundle needs logic to keep the door in the archive. *Falsifier for the
force-link line:* an undefined `cranelisp_register_platform_release` at `ld`
time in `qa`'s linked parent cells.

### 11.3 Row HR-1c: the backend's release entry (escalated, recommended)

**The line.** `compile_platform_releases` compiles the canonical release of
every owning entry of one loaded platform's schema into the module it is
given, and returns each key's text with its artefact, ordered by key.

- *It takes the platform's module path, not a unit path and roots.* The
  design asked for both. The unit path the designs chose is the platform's
  own module path, `platform.<name>`
  ([platform releases §8](../design/backend/platform-releases.md#8-hand-offs)),
  and the roots are `platform_effect_roots` of that module's table, which the
  entry reaches through `tables`. A caller therefore cannot pass roots that
  are not the platform's, and the gate's roots and the release set have one
  source ([Principle 07](../design/arch/principles/07-single-source-of-truth.md)).
  The entry holds no table guard across the walk. The module cells that need
  arbitrary roots call the crate-private function beneath it
  ([Principle 05](../design/arch/principles/05-testability-is-structural.md)).
- *The result is the existing `DropGlueArtifact` in a `BTreeMap`.* No named
  type: the map is used as given. An empty map means nothing to release.
- *The key is plain text.* It is machine-written artefact text compared as
  bytes on both sides of a C boundary. A newtype would be built by the
  backend and unwrapped by intrinsics with no check between.
- *A refusal is the existing `CompilationError::ModuleFailed`,* naming the
  key in its cause. No variant is added. The binary locates it at the
  `platform` form.
- *`jit_address` is absent on an object module,* as it is for every glue
  artefact today. Typing the two modes apart is a change to
  `DropGlueArtifact` and `CodeFinalizer`; it is larger and is not taken here.

**The backend's reading of the S118 ban: correct as to the hazard, and not
`arch`'s to adopt alone.**

- At `7f59af95`, transitive drop glue §3.3 forbids "a second compile entry",
  and bounded contexts §3 invariant 1 says `compile_to_module` is the sole IR
  emission entry.
- What both protect is one emitter per body and no mode-forked path. The
  release entry keeps both: every body comes from the one `DropGlueRegistry`,
  the fence, finalisation and projection are one private function shared with
  `compile_to_module`, and mode is the module.
- It is still a second public entry that emits IR, so the statements as
  written forbid it. The reading changes a bounded-contexts invariant, and
  that is the user's.
- `design`(backend) has already re-worded its master's opening and the
  drop-glue design's forbidden list to its reading. Those texts are "S128
  design, not in source" and wait on the same decision.

**The three questions (backend).**

- *Bounded context:* yes in substance. Platform codegen is already in scope
  (the schema generator, the layout hash), and a release is glue the crate
  already emits. No dependency is added, and the binary needs the entry now.
  The invariant's wording changes, which is why the row is escalated.
- *Simple API:* yes. One call per platform returns what registration needs.
  The alternatives each cost more: a roots parameter on `compile_to_module`
  has one non-empty caller; emission with the entry module ties releases to
  the cache.
- *Strongly typed:* yes at the level the existing artefact holds, with the
  `jit_address` limit above.

**Cache.** `CACHE_SCHEMA_VERSION` does not step: the unit is never cached and
no cached object calls or is called by a release. *Grade:* asserted, with the
design's falsifier; int's warm-run cell
([io integration §2.10](../design/int/io-integration.md#210-evidence)) is the
measurement.

**Returns to `arch` if** the unit path must differ from the platform's module
path, a consumer needs releases for roots that are not a loaded platform's,
or the entry needs a CLIF-capture or mode parameter.

### 11.4 Rulings on what the designs returned

#### 11.4.1 Int's timing: one settle before execution (approved)

- **The contract is order, not a moment.** A platform's releases are
  registered before any compiled code that can call it runs. Review §4.2's
  "when a platform loads" was one way to meet that, and it is withdrawn.
- **Why the settle is right.** The unit is compiled from finalised tables,
  after every load in flight has settled, and a platform whose form is
  re-processed by cluster retries compiles once. A cache restore that
  re-resolved a platform before the modules that define its schema types
  would also need it; `qa` reads that leg as unreached with a platform to
  load (§12.4), so it is not relied on. Every load path reaches one settle
  over finalised tables
  ([Principle 26](../design/arch/principles/26-record-from-settled-state.md);
  [Principle 11](../design/arch/principles/11-single-pipeline-mode-parameters.md)).
  Registering at load on the fresh path and at the settle on the restore
  would be two timings for one fact, and is declined.
- **The grade improves.** "At load" was asserted. The settle sits in the one
  readiness step that every driver path must take, so a driver run without it
  does not compile
  ([Principle 18](../design/arch/principles/18-enforce-invariants-structurally.md)).
  *Structural* for the three driver paths. `--run` gains the readiness
  requirement it lacks today.
- **The residual: a macro clause.** A clause runs compiled code outside the
  driver while loads are in flight. One that passes a heap ADT to a platform
  function and drops the unforced `IO` releases before the settle, and the
  process ends naming the key. It fails stopped; nothing is freed wrongly.
  Today the same program leaks silently. *Grade:* asserted. *Falsifier:* an
  unknown-key report for a key the platform's schema contains. It goes to the
  user as an untested residual (§11.6 item 2) and to `qa` for a cell.
- **The linked start** is unchanged by this ruling: init, layout check,
  registration, then `main`.
- **No line changes.** `design`(intrinsics) and the held contract text take
  the new wording (§11.8).

#### 11.4.2 The bundle door

Decided in §11.2: the door is intrinsics', and one mechanism serves both
modes.

#### 11.4.3 The new fault kind (approved)

- An unknown key is a fault kind of its own, crate-private, entering the one
  terminator. Its report is one line naming the key. Row HR-1 already states
  the behaviour and the user approved it; this is its realisation.
- It is not a dispatch fault, which names an effect, and a Rust panic in the
  callback would end the process without the key.
- **Not escalated.** Invariant 13's rule is unchanged and the new kind obeys
  it. Its list of kinds gains a member; draft wording is in §11.7.
- "Intrinsics exports no entry that ends the process" stays true: the
  callback is not an exported symbol, and it ends the process only on a
  broken precondition.

#### 11.4.4 The count restore needs no row in §5 invariant 3

- Invariant 3 is about what crosses: no closure, and no entry that counts
  for the platform. The restore crosses nothing. The platform took the count
  to zero and handed the block over, so it holds no count on it. The wording
  approved in §7 item 2 already says so: neither entry "raises or lowers a
  count the platform holds".
- The restore is intrinsics' interior and is recorded there: one relaxed
  store, on the only thread that can reach the block, immediately before the
  canonical release. Draft wording for §4b is in §11.7.
- *Grade:* measured, by the design's cell 1 and its control, with the
  end-to-end parent cells.
- **It does bear on S128-Q2.** Spec §10.10.1 says the callback interface
  provides no reference-count entry. The host now writes a count inside the
  release entry. `arch`'s reading stands: the entry counts nothing for the
  caller. The user confirms that reading with Q2.

#### 11.4.5 Smaller returns

- **`CACHE_SCHEMA_VERSION`:** no step (§11.3).
- **Intrinsics' scope lists.** "The single `host_callbacks()` builder"
  leaves §4b's in-scope list with row VA-1. "Platform DLL loading (binary)"
  stays out of scope and stays true: the binary opens the library and
  resolves symbols; intrinsics owns entering it. Draft in §11.7.
- **Int's lead: a cache restore runs no layout-hash gate.** It is `qa`'s to
  reproduce and attribute. If it reproduces, it is the class the restore
  parity rule already names: a restore must not accept what a fresh build
  refuses. Under row HR-1 its face is an unknown-key ending.
- **The placeholder key.** A schema entry whose key contains `_` is refused
  by the release entry, so a platform with such an entry loads and then
  refuses every run. That is the binary's interior. It is consistent with
  platform interface §5.5.2, whose grammar does not admit the placeholder.

### 11.5 Row TT-1: the tag threshold (approved as one change-set)

> **Corrected 2026-12-12.** This section first graded "every tag is below the
> threshold" as structural arithmetic over an asserted premise: every
> constructor of a type takes a slot in one module's table. The premise is
> false. A constructor of a type with a parameter takes no slot, and `qa`
> reproduced a field-less constructor at position 1,024 that ends the program
> on signal 11
> ([evidence delta §18](../tests/plan/s128-evidence-delta.md)). The falsifier
> this section named, "a constructor that takes no slot", is the one observed;
> the Phase 3 probe used only types without a parameter. The assertion stands
> as an arithmetic fence. The text below is corrected in place, and
> [safety register row R25](../design/arch/safety-invariants.md#4-the-foundational-invariant-register)
> carries the open correction.

**Verified against source.** `crates/cranelisp-types/src/pipeline.rs` defines
`GOT_TABLE_SIZE` and `NULLARY_TAG_THRESHOLD` separately, both 1,024. No file
under `crates/cranelisp-typecheck` or `crates/cranelisp-frontend` reads the
threshold. Its rustdoc says the typechecker validates against it, and says
values "above" it are pointers where every reader treats the threshold itself
as a pointer.

**The change-set, types only.**

1. `const _: () = assert!(GOT_TABLE_SIZE <= NULLARY_TAG_THRESHOLD);` beside
   the two constants.
2. The threshold's rustdoc states what is true: a word below it is a
   field-less variant's tag, and a word at or above it is a block's base. Its
   readers are emitted code, intrinsics, primitives, the binary's display and
   the platform wrapper. As corrected: it also states that nothing
   establishes that every tag is below the threshold, and names the defect.
3. `GOT_TABLE_SIZE`'s rustdoc names the assertion as a second reason the
   size cannot be raised alone. As corrected: it states that the assertion
   does not bound constructor tags.

- **No line, no schema step, no ABI step.** It is a change of meaning: two
  public constants gain a stated relation. Row HR-1 already adds both to
  `ABI_VERSION`'s rule (ii).
- **The three questions.** *Bounded context:* yes; types owns both
  constants. *Simple API:* yes; nothing is added. *Strongly typed:* yes for
  the arithmetic only. The tag itself is an unbounded `usize`, so a tag at or
  above the threshold is expressible and is produced.
- **Grade of "every tag is below the threshold": none.** The relation between
  the two constants is *structural*. The property is falsified by `qa`'s
  reproduction and has no grade until register row R25's correction lands.
  For a type without a parameter the fence keeps tags below the threshold as
  a side effect of slot capacity.
- **Detection proof, in the change-set.** `dev` plants `GOT_TABLE_SIZE` at
  1,025, records the compile failure, and restores it.
- **Declined: a capacity test.** `qa`'s cost reading is right.
- **Not taken in this row: a constructor-count check where tags are
  assigned.** It adds a diagnostic the specification does not require, so it
  needs a ruling and an appendix C limit, as row NL-1 did. It is now one of
  the two corrections open with the user under register row R25. The trigger
  first recorded here, a change that moves constructors off the table, had
  already occurred: constructors of a type with a parameter were never on it.
- **Built by** `dev`(types), in one change-set with its planted failure.

### 11.6 For the user

**1. A second emission entry in the backend (escalation; `arch` recommends
approval).**

The backend's first invariant is that `compile_to_module` is the only entry
that emits code. Row HR-1 needs the host to hold a release for every type a
platform's schema names, and those releases must be compiled somewhere. The
design adds one public function, `compile_platform_releases`, which compiles
them into a small unit of their own, at the settle in a live session and at
link.

What the invariant protects survives: every release body still comes from the
one registry that emits all drop glue, the same finishing code runs, and the
function takes no mode. What changes is the sentence. Proposed: "One emission
path for each kind of body. `compile_to_module` is the sole entry that emits a
callable. `compile_platform_releases` emits only canonical releases, from the
same registry and through the same finishing code. Neither takes a mode."

The alternatives keep the sentence and cost more elsewhere. A roots parameter
on `compile_to_module` is empty at every call but one and makes its refusal of
an empty target list conditional. Emitting releases with the entry module's
own compilation puts them in cached objects, which needs a sidecar field and
a cache step, and ties registration to an unrelated body. Declining both and
the new entry returns to a host-side walker over schema data, which the user
already declined as a second releaser.

The cost of approving is that "one entry" becomes "one entry per kind of
body", and a third kind would be easier to argue for. `arch` would hold that
line at the gate: a new entry must emit through an existing emitter and take
no mode.

**2. Registration timing changed from what was approved, with one untested
residual (no decision needed unless the residual is unacceptable).**

The review the user approved said the binary registers releases when a
platform loads. They are instead registered once, just before compiled code
next runs, because a session restored from the cache does not yet have the
type definitions at load. Every ordinary run is covered by construction.

One case is not: a macro clause that calls a platform function with a heap
ADT argument and discards the result. It runs during compilation, before the
settle, and the process ends with a report naming the type key. Today that
program leaks instead. No in-tree program does it and `arch` knows no reason
to write one, since a clause cannot run the effect. The remedy, a settle at
clause invocation, is recorded with its trigger. `arch` recommends accepting
the residual with a `qa` cell that pins the ending.

**3. Row TT-1 is outside the approved scope.** It is one assertion and two
rustdoc paragraphs in `cranelisp-types`, and it retires `qa`'s residual 7.
`sprint` puts the scope addition to the user or carries it as an action.

### 11.7 Draft wording, applied with the change-sets

Bounded contexts records what is in source, so none of this is applied
before its change-set. §5's text stays held (§11.9).

- **§3, in scope, platform codegen:** add "and the release unit: the
  canonical release of each owning entry of a platform's schema, keyed by the
  schema's own key text".
- **§3 invariant 1:** as §11.6 item 1, if approved.
- **§3, what crosses, out:** add "for a platform, each schema key with its
  release artefact".
- **§4b, in scope:** replace "and the single `host_callbacks()` builder"
  with "The one door into a platform: the version stamp is compared before
  the callbacks are built or the entry is called. The platform release map,
  its registration and the `release` callback."
- **§4b, new invariant:** "A platform's release is served from one map, by
  schema key. An entry holds the release and what keeps its code mapped as
  one value, and a release in flight holds that retention for its own
  duration. The callback takes a block whose count the platform took to
  zero, restores the count to one and enters the canonical release. It holds
  no lock while the release runs. The key is opaque text and is never
  parsed."
- **§4b invariant 13, the kinds:** add "a platform release for a key the map
  does not hold".
- **§6:** "The binary owes each loaded platform's releases and registers
  them at one settle, before any driver run; the linked start registers them
  before `main`. A macro clause runs before the settle."
- **§5, when its text is released:** the §7 item 2 drafts stand. One clause
  is added to *The host frees*: "The host registers that release before any
  compiled code can call the platform." It names no encoding, so it holds
  under either answer to S128-Q1.
- **Safety register:** R12 gains the release map as a retention structure,
  with the grade of §11.2.

### 11.8 Corrections and handoffs

| To | What |
|---|---|
| `design`(intrinsics) | Its registration and public-lines sections: the Rust entry always takes an owner, the C door is this crate's and takes none, and no owner type is public. "At platform load in the session" becomes "at the settle before execution". Its two open questions are closed by this review's §11.2 and §11.4.3. The three functions live in `platform_host` |
| `design`(backend) | Its release-entry and public-lines sections take the signature of this review's §11.1, with arbitrary roots through the crate-private function. Its open question, and the re-worded opening of its master and forbidden list of its drop-glue design, are marked as waiting on the user's decision (item 1 of this review's §11.6) |
| `design`(int) | Its releases, linked-start and needed-lines sections: the registration door is intrinsics' symbol and the bundle only force-links it; the stub's call is unchanged. The settle calls the backend entry with the platform's path. Its timing gap is closed by this review's §11.4.1 |
| `qa` | The held host cells can now be settled against §11.1. Add a cell for the macro-clause residual (§11.4.1). Int's cache-restore lead (§11.4.5). Row TT-1 resolves residual 7 if scheduled |
| `sprint` | §11.6 to the user. Schedule row TT-1 or carry it. Build order: the platform crate, intrinsics, backend, the bundle, the binary; backend does not start row HR-1c before the user's decision |
| `dev` | Nothing before Phase 5. Each surface reports its lines against §11.1 and does not regenerate a baseline |

### 11.9 Expected baselines, and what is held

| Crate | Host side of HR-1 | With rows TB-1, HR-1, VA-1 as approved |
|---|---|---|
| platform | +0 | +17, −6 |
| intrinsics | +3 (the module, the entry, the door) | +4, −1 |
| backend | +1, if approved | +1 |
| exe-bundle | +1 | +1 and 1 changed |
| types | +0 (row TT-1 has no line) | +0 |
| frontend, typecheck, primitives | +0 | +0 |

- `ABI_VERSION` 12 → 13, once, as approved. `CACHE_SCHEMA_VERSION` does not
  step.
- **Released in Wave 0 (§12):** the contract text, row HR-1c, total
  concreteness §3 and the auto-trait fence text. No line of §11.1 needs a
  fence.

## 12. Phase 5 Wave 0 rulings (2026-12-11)

`arch`, on the user's Phase 3 → 4 rulings ("decisions approved - move
forwards") and the items the designs and `qa` returned. No source was edited,
no suite or build was run, and nothing was committed. The document checker
was run and exits 0. Each source reading was made by opening the file named.

### 12.1 The contract text is applied

**It is applied before source, with its differences listed.** §11.7 said
bounded contexts takes none of this before its change-set. The coordinator's
Wave 0 brief asks for it now, so that `dev` and `review` build against one
stated contract. Each ABI 13 statement in bounded contexts is marked "not in
source", and
[platform interface](../design/arch/platform-interface.md) §2.3 (deleted at the S128 close)
lists every difference from ABI 12 in one table. `arch` removes the table and
the markers at the Phase 5 checkpoint, against the regenerated baselines.

**The user's ruling on S128-Q1 and S128-Q2 moved the home.** The language
specification keeps the `IO` return, no function crossing and the ownership
responsibility (`spec/10-io.md` §10.10). The calling convention, every
encoding and the callbacks are stated in the platform contract as this
implementation's, governed by `ABI_VERSION`.

| Carrier | What changed |
|---|---|
| [Platform interface](../design/arch/platform-interface.md) | New §5.5.6 (a key names one concrete type), §5.6 (calling convention; encodings for `Int`, `Bool`, `Float`, `String`, ADT tag and block, `IO`; the unsigned tag-or-block test), §5.7 (who does what: the platform counts, the host allocates, releases and frees; why; what is declined), §5.8 (the stamp protocol and the one door), §2.3 (differences from source). §2.1 loses the two settled proposals and the layout-hash point and gains the residuals. §1, §3, §4, §5.2, §5.5.4, §5.5.5, §6.1, §6.2, §6.4, §6.6, §6.8.0 and §7 are restated for ABI 13 |
| [Bounded contexts](../design/arch/bounded-contexts.md) | §3: scope, what crosses, invariant 1 as the user approved it, with the rule for a further entry. §4b: scope (the door, the release map), invariant 13's kinds, new invariant 20. §5: the exports, the contracts, invariants 2, 3 and 9. §6: the load path, the owed releases and the settle, the bundle |
| [Batch record](../design/arch/interfaces.md#approved-changes-not-yet-in-source-s124) | Row HR-1c approved by the user; row TT-1 scheduled; rows TP-1 and DS-1 (below) |
| [Total concreteness](../design/arch/total-concreteness.md) §3.4 | The "unconstructable through the facade" claim narrowed to a property of the supplied wrappers (§6.1) |
| [Safety register](../design/arch/safety-invariants.md) R12 | The release map as a retention structure |
| [`arch` memory](../design/arch/AGENTS.md#baseline-diff-discipline-sprint-67-close) | The fence text for `CLAdtView<T>` and `CLAdtBlock<T>` |
| [Effect concurrency](../design/arch/effect-concurrency.md), the scheduler sequence source | The `drop_state` claims narrowed to "reserved; no host calls it" (§12.5 item 1) |

**Three statements are firmer than the drafts in §7 and §11.7.**

- *A refused platform leaves no table wrapping its GOT* (platform interface
  §6.4). This is the boundary's statement of the cell 22 defect. The order
  that keeps it is `design`(int)'s.
- *A further emission entry returns to `arch`,* admitted only if it emits
  through an existing emitter and takes no mode (bounded contexts §3
  invariant 1). This is the line §11.6 item 1 said `arch` would hold.
- *Invariant 9's poll sentence cites the specification:* the report is
  implementation behaviour, so no guard is owed on the poll path.

**Not done here.**

- `design/arch/sequences/concurrency-scheduler.svg` was not re-rendered:
  `mmdc` cannot start its browser in this environment. Its source is
  corrected. One note in the image still says cancellation calls a
  `drop_state` export.
- The execution-flow diagrams and
  [Principle 14](../design/arch/principles/14-ffi-layout-discipline.md)'s
  consequence line describe the ABI 12 load path. The diagrams change with
  the source at the checkpoint; the principle's line is a close-time
  amendment.

### 12.2 Row TP-1: one unsigned tag-or-block test (approved)

`design`(intrinsics) asked whether its change of meaning on negative words is
a gate row or a recorded note
([ownership and disposal §2.1](../design/intrinsics/ownership-and-disposal.md#21-the-tag-or-block-test)).

**It is a gate row.** The root gate counts "a change of meaning the baseline
cannot represent". `Owned::is_nullary_tag` is a public line of the intrinsics
baseline, read by the binary at `src/marshal.rs::take_clause_result`, and the
public consuming entries document the same skip.

- **Verified against source.** `crates/cranelisp-intrinsics/src/handle.rs`,
  `rc.rs`, `drop.rs` and `trace.rs` compare signed; `trace_format.rs`
  compares unsigned; `crates/cranelisp-backend/src/heap.rs` emits `icmp ult`.
  `crates/cranelisp-primitives/src/marshal.rs` and `src/marshal.rs` each keep
  a signed copy of the threshold; `src/display.rs` and the test runner
  compare unsigned.
- **Delta, changed in meaning with the line unchanged.**
  `Owned::is_nullary_tag` and intrinsics' consuming and counting entries
  class a word as a tag exactly when, read as unsigned, it is below
  `NULLARY_TAG_THRESHOLD`. A negative word, which only corruption produces,
  was skipped as a tag and is now treated as a block: a debug build's
  liveness check reports it, and otherwise the first header access faults.
  Primitives' `marshal.rs` takes the same form (in scope by the user's
  ruling).
- **Producers and consumers.** Producer: intrinsics. Consumers: emitted code,
  which already guards unsigned before it calls; the binary's macro
  marshalling; primitives.
- **Schema, ABI and baseline.** None. Emitted code does not change, so
  `CACHE_SCHEMA_VERSION` does not step. Every baseline +0.
- **The three questions.** *Bounded context:* yes; no owner changes, and the
  constant stays in `cranelisp-types`. *Simple API:* yes; one form of one
  test replaces two. *Strongly typed:* yes; the public value has one meaning
  from every producer, and no register grade drops. A corrupt word now fails
  stopped where it was silently skipped.
- **Not escalated.** Each answer is yes, no bounded-contexts statement
  changes, and no program observes the difference.
- **Where the rule is stated.** Once, in the threshold's rustdoc (row TT-1):
  a word that, read as unsigned, is below the threshold is a tag. Platform
  interface §5.6 states it for the boundary.
- **Grade.** Asserted, with the design's falsifier (a comparison against the
  threshold outside the crate's predicate), per crate. The predicate's
  verdict is measured by its module cell.
- **A fourth site, outside the row: the binary.** `src/marshal.rs` holds its
  own signed copy and uses it at six places. It is the same alignment and
  one constant's worth of change. It is not in the approved scope (§12.5
  item 2).
- **Declined now: a public predicate in `cranelisp-types`.** The design set
  its trigger at "a third Rust crate needs the test", and that is already
  met: intrinsics, primitives, the binary and the platform wrapper each make
  the comparison. `arch` still declines it this sprint. The copies disagree
  only on words no program holds, the falsifier is a source search, and a
  shared function would reopen four settled designs for no observable
  difference. It adds one types line when taken. *Trigger:* a site found to
  disagree on a word a program can hold, or the S128 `cranelisp-types` audit
  recommending it.

### 12.3 The release owner is `Arc<Code>` (confirmed)

`design`(int) passes an `Arc` of the backend's `Code` as the `owner` of
`register_platform_release`
([io integration §2.7](../design/int/io-integration.md#27-releases-owed-at-load-registered-before-execution)).

- **Verified.** `crates/cranelisp-backend/public-api.txt` lists explicit
  `Send` and `Sync` rows for `Code`, and `crates/cranelisp-backend/src/code.rs`
  states why: the handle supports only cloning after finalisation. So
  `Arc<Code>` is an `Arc<dyn Send + Sync>` with no new type and no new line.
- **It is the right owner.** `Code` is the value whose last drop unmaps the
  unit, so the map retains exactly what keeps each address valid
  ([Principle 22](../design/arch/principles/22-published-pointers-have-retention-owners.md)).
  The binary builds it, as bounded contexts §3 requires; the backend names
  it and never constructs it.
- **One sentence in `code.rs` becomes narrower than the use.** Its safety
  note says callable addresses are read from the GOT, not from `Code`. A
  release address comes from the returned artefact, because glue has no
  slot. The note's conclusion holds: `Code` still supplies retention only.
  `dev`(backend) widens the sentence with row HR-1c.
- **The last clone can drop on a thread a platform started.** That unmaps a
  JIT there. `Code: Send` is the promise that covers it, and intrinsics drops
  a replaced owner outside the map's lock (§11.2).
- **No binary line.** The root crate has no baseline, and no public item of
  it changes.

### 12.4 Smaller rulings

- **`qa`'s note on §11.4.1** ([evidence delta §13.1](../tests/plan/s128-evidence-delta.md#131-the-lead)).
  Accepted. The restore leg is read as unreached with a platform to load, so
  it no longer carries the ruling, and §11.4.1 is reworded. The settle
  stands on what remains: finalised tables, one compile across cluster
  retries, and the structural grade of the readiness step. If the leg is
  confirmed unreachable it is dead code, which is `design`(int)'s to retire.
- **Total concreteness §3.** Applied as §6.1 decided.
- **The fence for `CLAdtView<T>` and `CLAdtBlock<T>`.** Both take `CLAdt<T>`'s
  conditional promise: `Send` when `T` is `Send`, `Sync` when `T` is `Sync`.
  Each is that wrapper's word with its marker, so one rule covers the family.
  `dev`(platform) adds both to the existing compile fence in the TB-1
  change-set. Neither conveys ownership: an effect closure captures the
  `CLOwned` and takes the view inside.
- **Spec §12.8** still says platform functions use the C calling convention
  with `i64` parameters and results. `spec` is editing; it is `spec`'s to
  reconcile with §10.10 as ruled.

### 12.5 For the user

**1. The `drop_state:` key compiles and does nothing (escalation; `arch`
recommends removing it).**

A poll-shaped platform effect can declare `drop_state:` in
`declare_platform!`, naming a function that frees state the leaf keeps for
itself. The macro stores it in the manifest. No host code reads that field:
`qa` searched the workspace, and `arch` confirmed it
([evidence delta §14](../tests/plan/s128-evidence-delta.md#14-the-drop_state-lead-a-stale-claim-not-a-defect)).
An author who declares the key gets a clean build and a leak. No in-tree
platform declares it. The field was reserved ahead of need to avoid a later
ABI step, which the "bump freely, no reserved slots" rule of platform
interface §6.6 no longer asks for.

The claims are corrected whatever is decided: `arch` has narrowed its own
(platform interface, effect concurrency, the scheduler diagram's source), and
`dev`(platform) and `design`(platform) narrow theirs under R4.

*Proposed, row DS-1:* remove the macro key and the `PlatformFn::drop_state`
field in the platform change-set that already carries ABI 13. A key that
cannot work then does not compile, which is this sprint's goal for the
boundary. It costs one baseline line (platform −1), the macro's grammar
arms for the key and two layout tests. A leaf that later
needs private teardown gets a designed hook and its own version step.

*The alternative:* keep both and say plainly that they are reserved. That
costs nothing now and leaves the trap for an author who does not read the
note. It also keeps a field with one value in use, which is why `arch`
cannot answer yes to the strongly-typed question for it.

*Not offered:* wiring the hook. It is a backend and intrinsics change to the
state closure's glue with no consumer, outside this sprint.

It is escalated because it changes what a platform author compiles against
and is outside the approved scope. Until the ruling, the platform change-set
is built without it.

**2. The binary repeats the signed tag test (scope; `arch` recommends
including it).**

The user added primitives' `marshal.rs` alignment to scope. `src/marshal.rs`
holds the same signed copy of the threshold, used at six places in macro
marshalling. It differs from the unsigned form only on a negative word, as
primitives' did. Aligning it is a one-constant change in the `src/`
change-set of Wave 3, with a module cell at the predicate. Leaving it means
one Rust reader keeps the other form; platform interface §2.3 lists it as a
difference until it is aligned.

### 12.6 Handoffs

| To | What |
|---|---|
| `spec` | §10.10 is cited by section from platform interface §3, §5.6 and §5.7 and from bounded contexts §5; a renumbering inside §10.10 returns to `arch`. §12.8 restates the calling convention (§12.4) |
| `design`(platform) | Its two "rejected" bullets in platform design §4.5 cite platform interface §2.1 for the withdrawn alternatives; they are now in §5.6. Its §4.6 cites §6.6 for the `release` contract, which holds. The `drop_state` sentence of poll-leaf authoring §1 (R4) |
| `design`(intrinsics) | Row TP-1 is approved as designed. Bounded contexts §4b invariant 20 states the map |
| `design`(primitives) | Row TP-1 covers its alignment; no line |
| `design`(int) | `Arc<Code>` confirmed (§12.3). Platform interface §6.4 states the cell 22 outcome: a refused platform leaves no table wrapping its GOT. The binary's signed copy (§12.5 item 2), if the user includes it. The unreached restore leg |
| `design`(backend) | Row HR-1c is approved; its master's opening and the drop-glue design's forbidden list stop waiting. The `code.rs` safety sentence (§12.3) for `dev` |
| `qa` | Refresh the delta for the spec citations. `release`'s grade in platform interface §6.6 is asserted until condition 57's cells pass. A cell at the binary's predicate if item 2 is included |
| `dev`(platform) | The fence gains the two types with TB-1. The `drop_state` rustdoc claims (R4). Row DS-1 only if the user approves it |
| `sprint` | §12.5 to the user. The scheduler `.svg` needs a render where `mmdc` runs |

### 12.7 Expected baselines

Unchanged from §11.9, with row HR-1c now approved: platform +17, −6;
intrinsics +4, −1; backend +1; exe-bundle +1 and 1 changed; every other
crate +0. Row TP-1 adds no line. Row DS-1, if approved, makes platform
+17, −7.

## 13. Phase 5 Wave 3: documents at the as-built state (2026-12-11)

Documents only. No source was edited, nothing was built or run, and the
baselines were not regenerated.

### 13.1 What the user ruled since §12

Both items of §12.5 are decided
([sprint notes, Wave 3 rulings](archive/sprint-128.md#notes)): row DS-1 is approved, and
the binary's tag test is aligned in Wave 3. The expected platform baseline is
therefore +17, −7; the other crates are as §12.7 states.

### 13.2 What was read, and what changed

`arch` read each row of platform interface §2.3 against the working tree. All
nine hold in source, so the table is gone and §2.3 says so until the
checkpoint deletes it. A reading is not a grade: the acceptance run is the
measurement.

| Document | Change |
|---|---|
| [Platform interface](../design/arch/platform-interface.md) | §2.3 reduced to its checkpoint note. The `drop_state` open point, manifest field and macro key are removed (row DS-1). §5.3, §6.7 cite the functions that exist. §6.4 and §7.2 state the order as built: the table is built aside, gated, and published in the one step that retains the library. §5.6 no longer lists primitives as a reader of the threshold. §6.6 states `release`'s grade against condition 57. New open point: `--link` and a platform built apart from the compiler (§13.3) |
| [Bounded contexts](../design/arch/bounded-contexts.md) | The eight "not in source" markers of the S128 rows are removed (§3, §4b, §5, §6) |
| [Boundary types](../design/arch/interfaces.md) | Rows TB-1, HR-1, VA-1 are recorded as built; row DS-1 as approved and built; row TP-1 notes that primitives keeps no test |
| [Effect concurrency](../design/arch/effect-concurrency.md), [safety invariants](../design/arch/safety-invariants.md) | The `drop_state` claims follow row DS-1; the release map's "not in source" is removed |
| The runtime and link sequence sources | The platform is entered through the one door; `HostCallbacks` has four entries; the linker's inputs and the stub's order are as built |

**Not done here.**

- Three images are not rendered: the scheduler, runtime and link diagrams.
  The renderer's browser does not start in this environment. Their sources
  are current.
- [Principle 14](../design/arch/principles/14-ffi-layout-discipline.md)'s
  consequence line still names a loader function that does not exist. A
  principle is revised at sprint close, so the amendment waits for Phase 7.
  Proposed wording: "`ABI_VERSION` is established before any governed layout
  is exchanged: a platform exports its version as data in a form outside the
  version's own governance, and one host function compares it before it
  builds the callbacks or calls the entry (platform interface §5.8). A
  mismatch is a clean refusal, not silent corruption."

### 13.3 Ruling: `--link` and a platform built apart from the compiler

`qa` observed that a platform crate built in a workspace of its own does not
link ([evidence delta §16.3](../tests/plan/s128-evidence-delta.md#163-lead-an-out-of-tree-platform-under---link)).

**It is a constraint, and the contract now states it. It is not a requirement
the link step fails.**

- *Mechanism.* The executable bundle is a static library that contains the
  platform crate. A platform's rlib refers to that crate, and to the Rust
  standard library, by mangled Rust symbols. The names agree only when one
  Cargo build with one compiler produced both. `qa`'s control discriminates:
  the same fixture links as a root workspace member.
- *No requirement `arch` can find asks for more.* `spec/10-io.md` §10.6.3
  requires a program to do the same thing in every mode it runs in; it is
  stated over a program that executes, and says the mode determines how the
  program is built. `arch` reads it as silent on which platform builds the
  link step accepts. That reading is `arch`'s, and a stronger one is the
  user's to make. The contract's own "out-of-tree" described who writes a
  platform, and it overstated what `--link` binds. Platform interface §1 and
  §2.1 now say what holds.
- *Residual.* The link fails at the build with the linker's report, and
  nothing runs. The REPL and `--run` take a cdylib from any build. Every
  platform today is a workspace member.
- *This path joins platform and host by the Rust ABI,* outside `ABI_VERSION`.
  That is the cost of the constraint, and it is why the stamp cannot report
  it.
- *Carried, with a trigger:* the compiler is distributed to platform authors
  without its workspace, or a platform kept outside the workspace needs
  `--link`. Whether a released compiler must link such a platform is the
  user's decision at Phase H release scoping. The remedy is undesigned.
- *No cell.* The refusal of an outside archive is one observation. `qa`
  decides whether a constraint that fails at the build earns a cell.

### 13.4 Handoffs

| To | What |
|---|---|
| `sprint` | The three renders, where `mmdc` runs. The Principle 14 amendment at Phase 7. §13.3 to the user as a Phase H scoping question |
| `docs` | [Writing platforms](../user/guide/writing-platforms.md) says an rlib ships beside the modules for `--link`. State the constraint of platform interface §2.1 there in Phase 6 |
| `qa` | §13.3 answers the lead of delta §16.3 |
