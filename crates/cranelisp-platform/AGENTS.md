# cranelisp-platform — local conventions

The voice of the code: FFI/ABI marshalling gotchas, heap-layout invariants, the
`declare_platform!` exports contract, schema/layout-hash discipline, and the
submodule seam map. This crate is the C-ABI ground-truth between the host binary
and every platform DLL; it depends only on `cranelisp-types` (no `libloading` —
DLL open/retention is `int`-side). Owned by `/dev` when narrow-deployed here.

## Two host allocators, two return conventions (marshalling trap)

The `HostCallbacks` rustdoc is the canonical statement of each entry. The trap:

- `alloc` returns the **payload** pointer; every string and IO constructor
  subtracts `HEAP_HEADER_SIZE` to store the base.
- `alloc_with_tag` returns the **base**; `CLAdt::construct` uses it unchanged.
  Do not "fix" it by subtracting 16; that double-offsets.
- A last reference goes to the host once, after the 1→0 decrement: a
  `CLString` to `free(base)`, a `CLAdt<T>` block to
  `release(base, T::TYPE_NAME)`. Never `free` an ADT block (it leaks what the
  block holds) and never release a cranelisp heap block with Rust's
  deallocator in this crate (defect 1018). The one decrement, `heap_dec_rc`,
  returns `Decrement`; the wrapper decides where the last reference goes and
  holds nothing across the call, which can re-enter the crate.
- Unit tests that drop a last reference wire test `free` and `release` entries
  through `HostContext::init`; unwired, `null_free` or `null_release` aborts.

Every heap wrapper stores a **base** pointer (Decision 0013): `[total_size][rc]`
then the payload. The count is at base+8 and the payload at base+16.

## An ADT word is a tag or a block

- `CLAdt<T>` holds one word: a constructor's tag, or a block's base
  (`design/arch/platform-interface.md` §5.6). Which one is decided by the
  type's case, a `cranelisp_types::SumRepr` the schema entry carries
  (`design/platform/platform.md` §4.5). `CLAdt::view` is the one place the word
  is classed, by the case's `classify`. Hold no policy and compare against no
  bound in this crate: the case is read from the schema, never derived here.
- Every `CLAdt` operation but `from_raw` looks `T::TYPE_NAME` up in the
  installed schema. A miss (no schema installed, or a key it lacks) ends the
  process through the crate-private `extern "C"` `end_on_schema_miss`, so it
  cannot unwind into a contained capture drop. Keep the message one line.
- Field reads live on `CLAdtBlock<T>` only, so a field read on a tag does not
  compile. Do not add a reader, or a "block or panic" helper, to `CLAdt<T>`.
- `CLAdt<T>` overrides `inc_rc`/`dec_rc`: a tag is never counted, and a
  block's last reference goes to `release`. Every count reaches the
  crate-private `heap_inc_rc`/`heap_dec_rc`; add no second copy.
- `construct` panics unless the tag names a constructor of `T` whose field
  count is `fields.len()` (row SR-3a). With no fields it returns the tag when
  the case's `fieldless_is_tag()` says so, and otherwise builds a block of no
  fields through `alloc_with_tag`.
- A field read checks the block's constructor tag, then the witness. An ADT
  witness passes only on the field type's whole schema key, rendered by
  `src/schema.rs::render_field_type`, the same renderer that produces the keys.

## ABI_VERSION is the single layout-discipline gate (Principle 14)

`ABI_VERSION` (currently **14**) is the only host↔DLL compatibility
mechanism — there is no `#[non_exhaustive]` on any `#[repr(C)]`/`#[repr(transparent)]`
boundary type (they are exempt; a field change IS a breaking change → bump). The
bump-rule enumeration lives in the `ABI_VERSION` rustdoc; read it before touching any
layout. The block floor and the case numbering in `cranelisp-types` are under
rule (ii); `src/tests.rs::block_floor_is_1024` pins the floor beside the version
pin because the layout hash cannot see it. A node layout is ABI-governed when a DLL constructs or reads it. Thus
`Pure` and `Effect` changes require a bump; host-only `EffectPoll`, `Launch`, and
`Select` changes do not. **History caveat**: the numeric version and the doc
"v4 async-leaf" label diverge — v7 is "the ABI-v4 cascade, recorded numerically as 6→7."
Do not read "v4" in effect-concurrency docs as a numeric ABI version.

## DLL-visible IO-node layouts are append-only; offsets never move

The IO Pure node payload is `[tag][payload][payload_glue]` = 24 bytes.
`IO_PURE_GLUE_OFFSET` is payload-relative 16 (absolute base+32). A DLL writes
only the unpublished `0` sentinel; the backend crossing adopts it as scalar `0`
or canonical `drop<T>`, and the runtime claims it after publication.

The IO Effect node payload is `[tag][thunk_ptr][resource_token][fn_name_handle][capacity]`
= 40 bytes, built by `effect_on_resource_with_capacity`. Offsets are
**append-only across every widening** (24→32 FIXME 0327, 32→40 slice-3 S95), so
`IO_EFFECT_RESOURCE_OFFSET`=16, `IO_EFFECT_FN_NAME_OFFSET`=24 (backend stamps this
post-call; DLL inits it **null** — a null handle degrades to `fn_name: "<unknown>"`,
not a crash), `IO_EFFECT_CAPACITY_OFFSET`=32 all stay put. A new field appends; nothing
reorders. Because DLLs construct `Pure` and `Effect`, widening either is an
`ABI_VERSION` bump. Host-only nodes remain backend↔intrinsics conventions.

**The Effect thunk is repeatable and borrowed (ABI 11; `design/platform/platform.md` §4.2).**

- The node's `thunk_ptr` word is the thunk's sole owner. One private alias,
  `StoredEffectThunk`, names what it points to; the constructor,
  `call_effect_thunk` and `drop_effect_thunk` all use it. Never restate the
  representation elsewhere: a wrong stored type compiles and is UB at the cast.
- `call_effect_thunk` borrows — any number of forces, possibly concurrent.
  `drop_effect_thunk` discharges exactly once, when intrinsics teardown frees
  the node. Captures live until then.
- The author closure is `Fn + Send + Sync + 'static`; that bound, not a lock or
  runtime check, makes concurrent forcing sound.
- Unit tests that build an Effect node must discharge its thunk themselves.

**DLL-local catches (FIXME 0327 Option A).** Both `catch_unwind`s run INSIDE the
DLL, monomorphised at the `CLIO::effect*` call site, because a DLL statically links
its own panic runtime — a foreign unwind reaching host frames aborts.

- Force: the wrapper catches a panic in the closure and returns it as an
  `EffectOutcome` value, NOT a thread-local (DLLs have their own thread-locals).
  Host-side `call_effect_thunk` merely **forwards** it; it does NO catch of its own.
- Discharge: `ContainedCaptureDrop` drops the closure under `catch_unwind` and
  leaks the payload. It is instantiated in the generic constructor, so its drop
  entry is DLL code. Do not move the holder out of the generic path.

## IO_TAG_* — which cross the ABI, which do not

`IO_TAG_PURE`(0)/`EFFECT`(1)/`BIND`(2)/`PAR`(3) are the DLL↔host node tags. But
`IO_TAG_EFFECT_POLL`(4), `IO_TAG_LAUNCH`(5), `IO_TAG_SELECT`(6) are
**host-built and host-interpreted only** — they never cross the platform DLL ABI, so
adding them was NO `ABI_VERSION` bump. Don't assume a new tag needs a bump; check
whether a DLL ever constructs it.

## declare_platform! — the exports emitter (declare.rs)

Every DLL invokes `declare_platform!` once. Its exports are all suffixed by the raw
`name:` literal (§5.5.5): the stamp `__cranelisp_abi_version_<name>` (one `u32`, in
every arm), the GOT `__cranelisp_got_platform_<name>`, the manifest entry
`cranelisp_platform_manifest_<name>`, and (optional `schema:` arm)
`__cranelisp_layout_hash_<name>`.

- The stamp's name pattern and `u32` representation are outside `ABI_VERSION` and
  never change; a loader reads it before calling the entry. The manifest carries
  no version.
- The layout hash is exported as its bytes plus one NUL, built in const evaluation;
  a header-less artifact exports a lone NUL, and a NUL in the hash text is a
  compile error.
- The generated entry is bound to `PlatformManifestEntry`, the entry's one type.

- **Load-bearing invariant: manifest order IS GOT slot order** (slot `i` ←
  `functions[i].ptr`; the host dispatches at `got_slot = manifest index`).
  Guarded by `declare.rs::tests::declare_platform_manifest_order_is_got_slot_order`.
- The manifest and stamp symbol names each have **one source of truth**:
  `platform_manifest_symbol(name)` and `platform_abi_version_symbol(name)`. The
  macro's `concat!` strings must match them exactly; unit tests pin the
  equality. Use the raw `name:` literal, NOT the `replace('-','_')`
  rlib-filename form.
- Concurrency key per fn is EITHER `scheduling:` (blocking sugar →
  `ConcurrencyDescriptor::from_scheduling_class`) OR `descriptor:` (poll-shape,
  `blocking=0`), lowered by `__platform_concurrency!`.
- There is no `drop_state:` key and no `PlatformFn::drop_state` (ABI 13, row
  DS-1): a poll leaf has no teardown hook. A future one is a designed hook with
  its own version step.
- `extract_layout_hash` is a `const fn` byte-scanner for the `;; layout-hash:`
  header — matches the EXACT marker (with the space and the colon); near-misses
  return `""`, and `""` is tolerated (first-build).
- With `schema:`, an optional `adts:` list emits documented marker types and
  `CLAdtType` implementations. Its const `schema_declares_type` check accepts
  bare fully-qualified keys only and proves each key is an entry in those exact
  embedded bytes. The scanner and runtime parser cite each other; any artifact
  grammar change must update both readers. A marker for an applied key is
  written by hand.

## Schema is a GENERATED artifact, read by name, callback-free

Platforms do not declare ADT layouts (the Sprint 71 layout DSL is retired, FIXME 0286).
A DLL embeds the `/platform-schema`-generated artifact via `include_str!`; the macro
parses it once into a per-DLL `Schema` installed as the process-global
`GLOBAL_SCHEMA` (`OnceLock`). A block's field read resolves `(offset, FieldType)`
**by name** — no host round-trip per read. Only `construct` with fields touches
host state (`alloc_with_tag`).

- Each entry is `(<key> <case> <ctor>…)`; the case atom is `SumRepr::code`,
  read with `SumRepr::from_code`, and is kept privately beside the shape.
- An embedded text that does not parse is not installed, and the entry
  continues (row SR-3c): the host's layout-hash gate is the one judge of a
  stale artifact. Do not restore a parse-or-abort in the entry.
- Field offset rule: u32 tag at payload+0 (+4 pad), field `i` at `8 + i*8`
  (`Schema::field_offset_of_index`). Sum fields are dot-qualified (`"Some.val"`);
  a product self-qualifier (`"Rectangle.w"`) strips to the bare field.
- The schema parser **replicates** a tiny S-expr grammar rather than depend on
  `cranelisp-frontend` (would invert the DAG, Principle 3). Emit (backend
  `generate_schema`) and this parser agree by construction — a parse error
  signals generator/parser drift, not author error.
- Layout-hash gate: the host regenerates the schema from its live tables and compares
  its hash against the DLL's exported `__cranelisp_layout_hash_<name>`. This SUPERSEDED
  the removed `validate_schema` callback (FIXME 0288) — do not re-add a validation callback.

## Uninitialized-host fallbacks are permanent gates, not scaffolds

`get_global_alloc` **panics** if `HostContext::init` hasn't run;
`get_host_alloc_with_tag` returns `null_alloc_with_tag`, and `get_host_free` and
`get_host_release` return the crate-private `null_free` and `null_release`, each of
which panics on call. These fire only in
`cranelisp-platform` unit tests that construct or release without a wired host — such a
test installs a synthetic callback via `HostContext::init` first. Do not treat these as
migration TODOs.

## RC ordering is SeqCst, deliberately

`heap_inc_rc`/`heap_dec_rc` use `Ordering::SeqCst` to match Cranelift's
`atomic_rmw`. `Relaxed` is **unsound** (dec reorders before field reads → read-after-free).
Don't relax it for "performance."

## Submodule seam map + where each `#[cfg(test)]` lives

| Submodule | Concern | Unit tests |
|---|---|---|
| `lib.rs` | CL* wrappers, `CLIO`, `CLOwned`, `HostContext`, manifest→descriptors, ABI consts | `src/tests.rs` |
| `declare.rs` | `declare_platform!` + `extract_layout_hash` | inline `#[cfg(test)] mod tests` (reads the stamp and hash back by linked name) |
| `schema.rs` | generated-artifact parser + lookups | `src/schema/tests.rs` |
| `adt.rs` | `CLAdt<T>`, its view and block, `CLTypeWitness`, field-by-name | `src/adt/tests.rs` |
| `concurrency.rs` | host-reactor C-ABI (`HostCtx`/`Waker`/`PollFn`) — pure `#[repr(C)]` | inline `mod tests` — LAYOUT-STABILITY pins (offset/size/align) |
| `poll_support.rs` | poll-leaf ergonomics (`PollEnv`/`Reactor`/`PollState`) | inline `mod tests` |

The crate-root `src/tests.rs` is intentionally a **single flat marshaling-boundary file**
(audit-blessed one-concern, S106 — not split per the S101 reorg). Additionally,
`crates/cranelisp-platform/tests/*.rs` are the crate's own **integration** tests
(macro end-to-end expansion, `CLAdt` products and sums, and in its own binary the
entry of a platform whose schema does not parse) — these belong to this crate,
distinct from the project-root `tests/`. The real worked examples are
`platforms/shapes` and `platforms/adt-probe`, which cross the real loader.

## Known asymmetries a reader would misread as bugs

- **`inc_rc`/`dec_rc`, not `rc_inc`/`rc_dec`** — intentional, matches the
  `cranelisp-intrinsics` name (audit F5); renaming triggers a consumer cascade, deferred.
- **`HostContext` has no `Default`, and `CLType` is `to_raw`-only** — deliberate
  deletions of speculative facade items (audits F2/F7, S67/S71); do not re-add.
- **`CLOwned::into_raw` hands a reference back** — it is the inverse of
  `into_owned_consuming`, for a constructed value returned to the program. Do not
  hand-roll it with `mem::forget` in a platform.
- **`CLType` is public and unsealed.** No crate constructor accepts an IO node as a
  value; a forged word is the author's defect (`CLType` rustdoc). Do not claim sealing.
