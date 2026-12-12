//! Shared interface crate for the cranelisp platform ABI — the C-ABI
//! ground-truth that lives between the cranelisp host binary and every
//! platform DLL.
//!
//! # Dual audience
//!
//! Both consumers link against this crate:
//!
//! - **The host binary** (`cranelisp`) calls [`manifest_to_descriptors`]
//!   to load a DLL's manifest into safe Rust shapes, owns the
//!   [`HostContext`] / [`HostCallbacks`] init-time bridge, and dispatches
//!   platform-fn calls via the per-symbol GOT slot (Decision 0026).
//! - **Each platform DLL** (out-of-tree crates like `cranelisp-stdio`,
//!   `cranelisp-fs`, etc.) calls the [`declare_platform!`] macro to
//!   emit its [`PlatformManifest`] static, defines `extern "C"` functions
//!   that take/return CL wrapper types ([`CLInt`], [`CLBool`], [`CLFloat`],
//!   [`CLString`], [`CLIO`], [`CLAdt`]), and accesses host allocation through
//!   the host-installed [`HostCallbacks`]. Schema validation is the separate
//!   layout-hash gate; RC operates on the shared heap header.
//!
//! Per Principle 15's **external-audience exception**, this crate's
//! facade lives with its source rustdoc (after Sprint 71 the standalone
//! `design/arch/facades/platform.md` retired into this rustdoc plus
//! `design/arch/bounded-contexts.md` §5 — the 3rd data point of the
//! facade-retirement pattern after `types.md` (S69) and `frontend.md`
//! (S70)). DLL author crates need only depend on `cranelisp-platform`;
//! re-exports from `cranelisp-types` (currently [`SchedulingClass`] and
//! [`PlatformError`]) are surfaced here so DLL authors avoid a
//! `cranelisp-types` dep.
//!
//! # CL wrapper family — the value-marshaling surface
//!
//! Every cranelisp value crosses the DLL boundary as a `#[repr(transparent)]`
//! `i64` wrapped in a typed handle. The wrapper makes the boundary
//! type-safe in Rust while preserving the bare-`i64` C ABI.
//!
//! | Wrapper | Underlying `i64` is | Heap? |
//! |---|---|---|
//! | [`CLInt`] | Cranelisp integer (passthrough) | No |
//! | [`CLBool`] | 0 = false, 1 = true | No |
//! | [`CLFloat`] | IEEE 754 `f64` bit-cast | No |
//! | [`CLString`] | Base pointer to `[total_size][rc][len][bytes...]` | Yes ([`CLHeap`]) |
//! | [`CLIO<CL>`] | Base pointer to an IO node (`Pure`/`Effect`/`Bind`/`Par`) | Yes |
//! | [`CLAdt<T>`] | A constructor's tag, or the base pointer to `[total_size][rc][tag][pad][fields...]`; [`CLAdt::view`] says which, from the type's case in the schema | A block is ([`CLHeap`]); a tag is never counted |
//!
//! [`CLOwned<T>`] is the host-side RAII wrapper that holds a heap-typed
//! value with correct RC discipline across multiple host-callback
//! invocations: it inc's on construction (via [`CLHeap::own`]) and
//! dec's on drop. The consuming variant [`CLHeap::into_owned_consuming`]
//! takes the caller's transferred ref directly without re-inc'ing — used
//! by platform externs that capture a heap parameter into an Effect
//! closure (Decision 0024 — consuming capture-RC protocol; see
//! `design/platform/platform-dlls.md` §4).
//!
//! # RC discipline at the boundary
//!
//! Cross-cutting reference-counting rules govern heap values:
//!
//! - All heap CL types store **base pointers** (the address of the
//!   `[total_size][rc][...]` allocation header), NOT payload pointers.
//!   Decision 0013 sets the allocator's payload-base convention; Decision
//!   0024 specifies the consuming calling convention; Decision 0026
//!   determines where the per-fn `code_ptr` lives.
//! - [`CLHeap::inc_rc`] / [`CLHeap::dec_rc`] use `Ordering::SeqCst`
//!   to match Cranelift's `atomic_rmw` semantics — `Relaxed` is unsound
//!   because it allows the dec to be reordered before object-field reads
//!   (potential read-after-free).
//! - Drop with old RC = 1 hands the value to the host once: a string's base
//!   to [`HostCallbacks::free`], an ADT block's base and its marker's schema
//!   key to [`HostCallbacks::release`]. The host allocated the block, and the
//!   host releases what it holds and frees it. The crate holds no other
//!   release path (`design/platform/platform.md` §4.6).
//!
//! # ABI versioning
//!
//! [`ABI_VERSION`] is the single layout-discipline gate between host
//! and DLL. Per Principle 14 (FFI layout discipline), any
//! layout-affecting change to a `#[repr(C)]` struct or a const the DLL
//! reads by hard-coded offset bumps the version. Every platform exports the
//! version it was built with as the data symbol
//! [`platform_abi_version_symbol`] names; a loader reads it before calling
//! the platform and refuses an absent or different stamp
//! (`design/arch/platform-interface.md` §5.8). See [`ABI_VERSION`]'s rustdoc
//! for the bump-rule enumeration.
//!
//! # Schema mechanism — embedded generated artifact (Sprint 76, FIXME 0286)
//!
//! Platforms **do not declare ADTs**. A platform's data types are ordinary
//! `.cl` modules; its function signatures reference them by fully-qualified
//! name (`(Fn [shapes/Rectangle] primitives/Int)`). For DLLs that marshal ADT
//! values, the [`declare_platform!`] macro's `schema:` arm embeds the
//! **compiler-generated schema artifact** (`/platform-schema`-produced text,
//! typically `schema: include_str!("<name>.platform-schema")`). The macro
//! parses that artifact once into the per-DLL [`Schema`] and installs it via
//! [`set_global_schema`]; it also exports the artifact's `;; layout-hash:`
//! header as the data symbol `__cranelisp_layout_hash_<name>` for the host's
//! load/link staleness gate (`design/arch/platform-interface.md` §5.5).
//!
//! An ADT word is a constructor's tag or a block's base, and [`CLAdt::view`]
//! says which, from the case the schema records for the type. Field reads exist only on the block
//! ([`CLAdtBlock::read_field`]), so a field read on a tag does not compile:
//!
//! ```ignore
//! let CLAdtView::Block(rect) = r.view() else { unreachable!("a product") };
//! let w: CLInt = rect.read_field("w");
//! ```
//!
//! Field reads are **callback-free**: the block resolves the field's byte
//! offset and declared [`FieldType`] **by name** from the embedded schema — no
//! host round-trip per access. Construction of a block ([`CLAdt::construct`])
//! routes through [`HostCallbacks::alloc_with_tag`].
//!
//! The Sprint 71 schema *declaration* dialect (the `LazyLock<Schema>`-as-DSL
//! static, marker-type auto-emission, `GetSchema`, `schema_types:`) is
//! **retired** — the schema is one machine-generated artifact, never
//! hand-authored. See `design/arch/platform-interface.md` §6.6 for the
//! retirement table.
//!
//! # `#[non_exhaustive]` discipline
//!
//! Per Principle 14, FFI boundary types are governed by layout discipline
//! (`ABI_VERSION`), not source-level evolution guards. Layout-contract
//! types ([`PlatformManifest`], [`PlatformFn`], [`HostCallbacks`] —
//! `#[repr(C)]`; [`CLInt`]/[`CLBool`]/[`CLFloat`]/[`CLString`]/[`CLIO`]/[`CLAdt`]
//! — `#[repr(transparent)]`) are **exempt**: any field change is a
//! breaking change requiring an `ABI_VERSION` bump, and a `#[non_exhaustive]`
//! annotation would not catch a `#[repr(transparent)]` underlying-type
//! swap anyway. Plain Rust structs that don't cross the C ABI
//! ([`OwnedPlatformFnDescriptor`], [`PlatformError`] via cranelisp-types)
//! carry `#[non_exhaustive]` under the standard facade convention.
//!
//! # Consumed surface
//!
//! Depends only on `cranelisp-types` (for [`SchedulingClass`],
//! [`PlatformError`], `Symbol`, `Span`, layout helpers). The external
//! `libloading` dep that opens the DLL handles lives on the `int` side
//! per the bounded-context allocation (see
//! `design/arch/bounded-contexts.md` §5).
//!
//! # See also
//!
//! - `design/arch/bounded-contexts.md` §5 — Platform bounded-context
//!   full statement (cross-surface narrative + invariants).
//! - `design/platform/platform.md` — current platform interface and ABI rules.
//! - `design/platform/poll-leaf-authoring.md` — poll-shaped platform leaves.
//! - Principles 6, 8, 14, 15, 18 — design budget, no-interim, FFI
//!   layout, facade-types-live-with-behaviour, structural invariants.

use std::ops::Deref;
use std::sync::atomic::{AtomicPtr, Ordering};

mod schema;
pub use schema::{Ctor, Field, FieldType, ParseLoc, Schema, SchemaParseError, TypeShape};

mod adt;
pub use adt::{
    CLAdt, CLAdtBlock, CLAdtType, CLAdtView, CLTypeWitness, ExpectedFieldType, set_global_schema,
};

// Host-reactor C-ABI (effect-concurrency track) — the host-owned reactor vtable
// (`HostCtx`), the C-ABI `Waker`/`WakerVTable`, and the poll-shape `PollFn`. Under
// the single-ABI cutover (`design/arch/platform-interface.md` §6.8.0) these are
// CORE (ungated): the `ConcurrencyDescriptor` is part of every manifest entry and
// any platform may declare a poll-shape leaf, so the formerly-dormant
// `concurrency` feature is RETIRED. The host *reactor implementation* (mio/futures)
// lives in `cranelisp-intrinsics` and is always linked post-streamline.
mod concurrency;
pub use concurrency::{
    Acquire, ConcurrencyDescriptor, HostCtx, Poll, PollFn, ResourceRole, Waker, WakerVTable,
};

// The `poll_support` ergonomics suite (S96 Chunk A item 2) — the typed
// state-closure env accessor (`PollEnv`), the fd/timer readiness scaffold over the
// host/waker vtable (`Reactor`), and the first-poll/re-poll phase scaffold
// (`PollState`/`PollStep`). Extracted evidence-first from the in-tree poll leaves
// (`async-demo`, `poll-pool`) that hand-rolled the same env offset math + vtable
// indirection + result-slot-as-phase-sentinel idiom. CORE (ungated) under the
// single-ABI cutover.
pub mod poll_support;

// The `declare_platform!` three-exports emitter + its compile-time artifact
// readers. The macros are `#[macro_export]` (crate-root resolution); the readers
// are re-exported so the macro's `$crate::…` paths and callers resolve alike.
mod declare;
pub use declare::{extract_layout_hash, schema_declares_type};

/// GOT table size — re-exported from `cranelisp-types` so the
/// [`declare_platform!`] macro can size the exported platform GOT
/// (`__cranelisp_got_platform_<name>`) without the caller crate depending on
/// `cranelisp-types`. One slot per manifest function; the rest stay null
/// (the primitives `__cranelisp_got_primitives` precedent, FIXME 0280).
pub use cranelisp_types::GOT_TABLE_SIZE;

/// Re-exported so the macro's exported-GOT static can name the slot type
/// (`[AtomicPtr<u8>; GOT_TABLE_SIZE]`) hygienically in the caller crate.
#[doc(hidden)]
pub use std::sync::atomic::AtomicPtr as MacroAtomicPtr;

/// Platform ABI version — bump on any layout-affecting change to the
/// platform DLL boundary.
///
/// **Bump rules** (per `design/platform/platform.md` §4.3 / A4):
///
/// (i)  Any field added/removed/reordered in `HostCallbacks`,
///      `PlatformFn`, `PlatformManifest`: BUMP.
/// (ii) Any change to `HEAP_HEADER_SIZE`, `STRING_HEADER_BYTES`, `IO_TAG_*`,
///      `GOT_TABLE_SIZE`, the block floor or the case numbering in
///      `cranelisp-types`, or a node layout that a DLL constructs or reads
///      (including `IO_PURE_GLUE_OFFSET` and the `IO_EFFECT_*_OFFSET`
///      family): BUMP. A platform compiles each in: the GOT size fixes the
///      table the host wraps in place; the floor, which
///      [`cranelisp_types::SumRepr::classify`] reads and no schema text
///      carries, separates a tag from a block under `TagOrBlock`; and the
///      numbers [`cranelisp_types::SumRepr::code`] writes are how a platform
///      reads each type's case from its schema. The crate's tests pin the
///      floor beside this version. The inline policy is not on this list: a
///      platform compiles in none, and a type whose case changes has another
///      schema text and layout hash.
/// (iii) Any new `CL_TYPE_TAG_*` const value: BUMP (DLLs built against
///       the old ABI don't know to populate the new tag).
/// (iv) Adding a new pub `CL<T>` wrapper variant — alone — does NOT
///      bump (Principle 14 `#[repr(transparent)]` exemption).
/// (v)  Adding a method on `CLAdt` (no new `HostCallbacks` field, no new
///      const) does NOT bump.
///
/// Every bump rides with a `public-api.txt` regeneration and a narrative
/// update naming the changed item (S67 close baseline-diff discipline).
///
/// The stamp a platform exports to carry this value is outside it: its name
/// pattern ([`platform_abi_version_symbol`]) and its representation, one `u32`
/// in native byte order, never change.
///
/// **History**: v1 (Sprint 67-and-prior) — initial ABI; v2 (Sprint 71) —
/// `HostCallbacks` grows `alloc_with_tag` + `validate_schema` for the
/// ADT-marshaling surface; v3 (Sprint 76, FIXME 0286 / platform-interface.md
/// §6.1) — the `declare_platform!` macro reworked to the three-exports model
/// (exported GOT `__cranelisp_got_platform_<name>` + manifest + embedded
/// generated schema with `__cranelisp_layout_hash_<name>`); the schema
/// *declaration* dialect retired (platforms stop declaring ADTs — their types
/// are ordinary `.cl` modules), `read_field` is now name-based against the
/// embedded generated artifact. `HostCallbacks::validate_schema` /
/// `null_validate_schema` and `PlatformFn.jit_name` / `derive_jit_name` /
/// `OwnedPlatformFnDescriptor.jit_name` are **removed** (FIXME 0288 — the int
/// load path now dispatches GOT-indirect against the exported GOT, so platform
/// fns need no exported linker name and the host injects no schema-validation
/// callback). The v3 ABI surface is `HostCallbacks { alloc, alloc_with_tag }` +
/// the jit_name-free `PlatformFn`. v4 (Sprint 81, FIXME 0327 — the
/// fault-guarded dispatch funnel, step 1/4) — the `IO_TAG_EFFECT` node widens
/// from 24 → 32 bytes with a **fourth `i64` field** ([`IO_EFFECT_FN_NAME_OFFSET`])
/// carrying a baked fn-name handle (rule (ii) — an `IO_TAG_*` / Effect-node
/// layout change). The DLL's [`CLIO::effect`] / [`CLIO::effect_on_resource`]
/// constructors reserve the field (allocate 32 bytes, init field-3 to **null**);
/// the backend stamps the statically-known fn-name into it after the
/// platform-fn call returns (step 2), and the intrinsics trampoline reads it
/// in the fault guard (step 3). An unstamped node (or an out-of-tree DLL
/// building nodes itself) degrades to a null name → `fn_name: "<unknown>"`,
/// not a crash. v5 (Sprint 81, FIXME 0327 Option A — the dispatch-funnel
/// fault-catch is DLL-local) — [`call_effect_thunk`]'s return contract changes
/// from bare `i64` to [`EffectOutcome`] (the force-return shape), and the
/// `CLIO::effect*` thunk wrapper now runs the user closure under a DLL-local
/// `std::panic::catch_unwind` so a panic is caught by the DLL's own runtime and
/// carried back across the C-ABI as a value (rule (i) — a host-DLL
/// layout-contract / force-return change). A v4 DLL is rejected against a v5
/// host: the force-return shape differs. The `IO_TAG_EFFECT` node layout (the
/// v3-to-4 field-3 widen) is UNCHANGED. See `design/arch/bounded-contexts.md`
/// §5 invariant 9. v6 (Sprint 86, DEF-5 / platform-interface.md §6.7) — the
/// manifest fn export is **namespaced** by platform name
/// (`cranelisp_platform_manifest_<name>`, was bare
/// `cranelisp_platform_manifest`), honouring the §5.5.5 invariant the GOT and
/// layout-hash exports already followed; this resolves the
/// `multiple definition of cranelisp_platform_manifest` collision when two
/// platforms link into one binary (rule (i) — an exported-symbol-name change to
/// a layout-discipline-governed boundary: a v5 host looks up the bare name, a v6
/// DLL exports the suffixed name, neither finds the other). The shared
/// [`platform_manifest_symbol`] helper computes the suffixed name on the consume
/// side. The three-exports model, manifest content, and schema are unchanged —
/// naming only. See `design/arch/platform-interface.md` §5.5.5 / §6.7.
///
/// v7 (Sprint 93, effect-concurrency track slice 2 — `design/arch/effect-concurrency.md`
/// §12 + `design/arch/platform-interface.md` §6.8) — the **ABI-v4 cascade**, recorded
/// numerically as 6→7 (the "v4" is the doc-label for the async-leaf model, NOT the
/// numeric version). v7 reserves the poll-shape async-leaf boundary: blocking
/// `extern "C"` effect fns become poll-shape ([`PollFn`] / the since-deleted
/// `ConcurrentPlatformFn`, dispatched GOT-indirect exactly as before — only the
/// *signature shape* changes);
/// `scheduling_class: u32` is subsumed by [`ConcurrencyDescriptor`] (token +
/// cardinality + global_budget + blocking, §5); and the new host-reactor C-ABI
/// ([`HostCtx`] vtable + C-ABI [`Waker`]) is the one genuinely new designed artifact.
/// The three-exports deployment model (GOT + manifest + schema+layout-hash) is
/// unchanged. **The v7 layout types are landed-and-dormant behind the off-by-default
/// `concurrency` feature**; the `declare_platform!` macro + host loader still emit /
/// read the v6 `PlatformFn` shape until the slice-2 reactor wires the migration
/// (`/dev`). Bumping the stamp now keeps in-workspace host + DLLs (which rebuild
/// together) consistent and signals the cascade target.
/// v8 (Sprint 96, the SINGLE-ABI CUTOVER — `design/arch/platform-interface.md`
/// §6.8.0/§6.8.0a) — the v6/v7 split is collapsed into ONE ABI. [`PlatformFn`]
/// absorbs the former `ConcurrentPlatformFn`: `scheduling_class: u32` is replaced
/// by `concurrency: ConcurrencyDescriptor` (each effect is independently blocking
/// or poll-shape via `concurrency.blocking`), and a `drop_state` poll-leaf
/// teardown hook is added. `ConcurrentPlatformFn` / `ConcurrentPlatformManifest`
/// / `concurrent_manifest_to_descriptors` / `declare_concurrent_platform!` are
/// **deleted**; there is ONE manifest type, ONE macro, ONE GOT export, ONE loader
/// path. The host-reactor ABI types (`HostCtx`/`Waker`/`PollFn`/`Poll`/
/// `ConcurrencyDescriptor`) graduate to the default (ungated) edge — the
/// `concurrency`/`concurrency-runtime` features are RETIRED. Layout-affecting
/// (Principle 14): the `PlatformFn` field set changed. With no out-of-tree DLLs
/// every in-tree platform rebuilds against v8 in the cutover change-set.
/// v9 (Sprint 97, the ctx-vtable handle-model cutover —
/// `design/arch/platform-interface.md` §6.8.0b /
/// `design/arch/effect-concurrency.md` §4.1.1) — scheduling moves off values
/// into the trampoline-owned ctx vtable. [`HostCtx`] gains **`acquire`**
/// (token + capacity + [`Waker`] → [`Acquire`]) and **`retire`** (token)
/// fn-ptrs; the new [`Acquire`] result enum (`Acquired`/`Parked`) lands; and
/// [`ConcurrencyDescriptor`] gains a `role` byte ([`ResourceRole`], carved
/// from a reserved byte — descriptor size unchanged). [`PollFn`] / [`Poll`]
/// are UNCHANGED. Resource handles are opaque ADTs carrying their own genuine
/// fields — no header admission slot, no `desc_out` out-param — and all
/// runtime scheduling (permit acquire/release/retire) flows through the
/// trampoline-owned ctx vtable; the backend's poll-node leading-pair
/// injection pass is deleted (the poll node stays v8-uniform, its admission
/// slots inert). Layout-affecting (Principle 14, rule (i) analogue at the
/// host-reactor edge): the `HostCtx` vtable and `ConcurrencyDescriptor` field
/// sets changed. With no out-of-tree DLLs the cutover landed as one atomic
/// in-tree change-set, every in-tree platform rebuilding against v9.
/// v10 (Sprint 121, FIXME 0934) — the DLL-constructed [`IO_TAG_PURE`] node
/// appends its payload-drop-glue witness word. A v9 DLL returns a shorter node,
/// so the host must reject it before reading the v10-only word.
/// v11 (Sprint 122) — the [`IO_TAG_EFFECT`] node's `thunk_ptr` word denotes a
/// **repeatable, borrowed** thunk: [`call_effect_thunk`] forces it by reference
/// any number of times, and [`drop_effect_thunk`] discharges it once, when the
/// node is freed. The layout is unchanged; the pointer's contract is not
/// (rule (i)): a v10 DLL's single-shot box cannot be called by reference.
/// v12 (Sprint 127, defect 1018, row HF-1) — [`HostCallbacks`] appends a third
/// field, `free`, and [`CLHeap::dec_rc`] releases a last reference through it
/// instead of Rust's deallocator, so every platform free is counted by the host
/// allocator. A v11 DLL reads a two-field table and frees with its own
/// allocator, bypassing the host's ledger (rule (i)).
/// v13 (Sprint 128, rows TB-1, HR-1, VA-1, DS-1) — four changes, one step.
/// An ADT word is a field-less variant's tag or a block's base ([`CLAdt::view`]),
/// where a v12 DLL counted every word as a block (rule (ii)). [`HostCallbacks`]
/// appends `release`, and a [`CLAdt`] block's last reference goes to it with
/// the marker's schema key, where a v12 DLL frees the one block (rule (i)).
/// The version moves out of [`PlatformManifest`] into the exported stamp, read
/// before the entry is called, and [`PlatformFn`] loses its `drop_state` hook,
/// which no host called (rule (i)). The layout-hash export becomes the hash's
/// bytes and a NUL, where a v12 DLL exports a Rust `&str`.
/// v14 (Sprint 129, rows SR-3 to SR-3c) — whether an ADT word is a tag or a
/// block is read from the type's case, which each schema entry now carries as
/// a [`cranelisp_types::SumRepr::code`], where a v13 DLL compared every word
/// with one threshold (rule (ii)): a field-less constructor of a type held as
/// blocks is a block with no fields. The floor and the case numbering join
/// rule (ii) in place of the threshold. [`CLAdt::construct`] refuses a tag and
/// field count that name no constructor of its type, and an embedded schema
/// that does not parse is not installed rather than ending the process.
pub const ABI_VERSION: u32 = 14;

/// The exported-symbol name of a platform's manifest entry point, namespaced by
/// the platform's raw `name:` literal (`cranelisp_platform_manifest_<name>`).
///
/// This is the **single source of truth** for the manifest symbol name on BOTH
/// sides of the platform boundary (Principle 7): the `declare_platform!` macro
/// emits the same string via `concat!("cranelisp_platform_manifest_", name)` in
/// `#[unsafe(export_name = …)]` (it cannot call a runtime fn there), and the
/// host consume sites — the `--run`/REPL dlopen lookup and the `--link`
/// startup-stub import list — call this helper rather than inlining a
/// `format!`, so emit and consume cannot drift. A unit test pins the macro's
/// `concat!` string equal to this helper's output.
///
/// `name` is the **raw platform name verbatim** (the `name:` literal — NOT the
/// crate-name `replace('-', '_')` form, which is only used for rlib filenames).
/// See `design/arch/platform-interface.md` §5.5.5.
pub fn platform_manifest_symbol(name: &str) -> String {
    format!("cranelisp_platform_manifest_{name}")
}

/// The exported-symbol name of a platform's ABI stamp,
/// `__cranelisp_abi_version_<name>`: one `u32` holding the [`ABI_VERSION`] the
/// platform was built with.
///
/// A loader reads the stamp first, with no call, and refuses the platform when
/// it is absent or differs from the host's version. Only then is the entry
/// called (`design/arch/platform-interface.md` §5.8). The name pattern and the
/// representation are outside [`ABI_VERSION`] and never change.
///
/// This is the single source of the name, as [`platform_manifest_symbol`] is
/// for the entry's: [`declare_platform!`] spells the same string with `concat!`,
/// and a unit test pins the two equal. `name` is the raw `name:` literal.
pub fn platform_abi_version_symbol(name: &str) -> String {
    format!("__cranelisp_abi_version_{name}")
}

/// The type of a platform's manifest entry point,
/// `cranelisp_platform_manifest_<name>`.
///
/// [`declare_platform!`] binds the entry it generates to this type, so the
/// two cannot disagree without a compile error. The entry installs the
/// callbacks it is given and returns the manifest. A host calls it only after
/// the platform's stamp has matched (`design/arch/platform-interface.md` §5.8).
pub type PlatformManifestEntry = unsafe extern "C" fn(*const HostCallbacks) -> PlatformManifest;

/// IO task tree tags -- shared between platform DLLs and the host trampoline.
pub const IO_TAG_PURE: i64 = 0;
pub const IO_TAG_EFFECT: i64 = 1;
pub const IO_TAG_BIND: i64 = 2;
/// Parallel IO dispatch: branches run concurrently with resource token serialization.
/// See spec §10.12 (Automatic IO Scheduling).
pub const IO_TAG_PAR: i64 = 3;

/// Poll-shape effect node (the effect-concurrency seam, S94 R1). Field-0 is a
/// host-built **state-closure** (`code_ptr` = the GOT-loaded poll-fn,
/// `drop_glue_ptr` = state teardown, env = result-slot + marshaled i64 args +
/// scratch); the trampoline's async Effect arm `.await`s an `EffectPoll` over it.
/// Distinct from [`IO_TAG_EFFECT`] (= 1, the blocking-thunk node): the poll node
/// is constructed for poll-shape (`concurrency.blocking == 0`) effects, the
/// blocking node for `blocking == 1` effects — a single manifest may mix both.
/// CORE (ungated) under the single-ABI cutover (`platform-interface.md`
/// §6.8.0/§6.8.0a) — poll-shape effects exist in every build and the reactor that
/// drives them is always linked; lean-default is a runtime property (a
/// pure-blocking program builds no `EffectPoll`), not a `#[cfg]` split. See
/// `design/arch/effect-concurrency.md` Appendix B §"ratified backend↔intrinsics
/// seam" + `platform-interface.md` §6.8.
pub const IO_TAG_EFFECT_POLL: i64 = 4;

/// Launch-and-continue node (the effect-concurrency launch slice, S96 Chunk B).
/// A thin IO node: field-0 is the **launched IO sub-tree**, field-1 its detached
/// result disposer. The node owns one counted reference to the sub-tree for its
/// whole life. Each force of the trampoline's `IO_TAG_LAUNCH` arm mints a new
/// counted reference for a supervised strand, writes nothing to the node, and
/// yields `Pure Unit`, so the continuation runs without awaiting the strand
/// (fire-and-forget, spec §10.12.7) and a later force can launch the sub-tree
/// again. The node keeps its sub-tree until teardown releases it
/// (`design/intrinsics/ownership-and-disposal.md §6.3`). Constructed by the backend's
/// `compile_launch` (the literal `5`), consumed by the reactor trampoline +
/// `consume_io_tree`. An in-process backend↔intrinsics convention — the node is
/// host-built and host-interpreted, never crossing the platform DLL ABI (no
/// `ABI_VERSION` bump), mirroring [`IO_TAG_EFFECT_POLL`]. See
/// `design/backend/io-trampoline.md §15` + `design/intrinsics/reactor.md §2.11`.
pub const IO_TAG_LAUNCH: i64 = 5;

/// Race/select combinator node (the control-layer slice, S96 Chunk C, slice 7).
/// A thin single-field IO node: field-0 is the **branch carrier** — a `Vec (IO a)`
/// of the N candidate sub-trees (`race a b` builds a 2-element Vec; `select [..]`
/// passes its Vec literal through). The trampoline's `IO_TAG_SELECT` arm runs all
/// branches concurrently on the reactor, yields the **first-ready** winner's value,
/// and **drops the losers** (cancellation = future-drop, releasing their permits +
/// reactor interest). The node owns the Vec for the whole tree lifetime and a
/// force writes nothing to it, so its drop glue is a plain
/// `consume_vec_with(field0, consume_io_tree)`. Constructed by the backend's
/// `compile_select`/`compile_race` (the literal `6`), consumed by the reactor
/// trampoline + `consume_io_tree`. An in-process backend↔intrinsics convention —
/// host-built and host-interpreted, never crossing the platform DLL ABI (no
/// `ABI_VERSION` bump), mirroring [`IO_TAG_LAUNCH`]. See
/// `design/backend/io-trampoline.md §16` + `design/intrinsics/reactor.md §2.15`.
pub const IO_TAG_SELECT: i64 = 6;

/// Payload-relative byte offset of a `Pure` node's payload-drop-glue witness.
///
/// A platform DLL initializes this appended word to `0` while the node is fresh
/// and unpublished. The host adopts a returned node by replacing that sentinel
/// with `0` for a scalar payload or the canonical `drop<T>` address for a heap
/// payload. Published nodes are claimed atomically by the runtime.
pub const IO_PURE_GLUE_OFFSET: i64 = 16;

const _: () = assert!(HEAP_HEADER_SIZE + IO_PURE_GLUE_OFFSET == 32);

/// Byte offset of the resource token within an Effect node payload.
/// Effect layout (current ABI-governed node):
/// `[tag i64][thunk_ptr i64][resource_token i64][fn_name_handle i64][capacity i64]`
/// -- 40 bytes (widened 32 → 40 by the slice-3 capacity append, itself widened
/// from 24 by FIXME 0327, the dispatch funnel). All offsets are append-only — no
/// existing field moves — so `resource_token` stays at offset 16.
pub const IO_EFFECT_RESOURCE_OFFSET: i64 = 16;

/// Byte offset of the baked fn-name handle within an Effect node payload
/// (the fourth `i64` field, ABI v4 / FIXME 0327). The DLL's [`CLIO::effect`]
/// constructors init this to **null** (the DLL cannot know the cranelisp-level
/// fn-name); the backend stamps the statically-known name handle here after
/// the platform-fn call returns (step 2), and the intrinsics IO trampoline
/// reads it in the fault guard (step 3). A null handle ⇒ `fn_name: "<unknown>"`.
pub const IO_EFFECT_FN_NAME_OFFSET: i64 = 24;

/// Byte offset of the **resource capacity** within an Effect node payload (the
/// fifth `i64` field — the token's safe-concurrency ceiling, "this token
/// correctly sustains ≤ N concurrent ops"). Appended by the effect-concurrency
/// slice-3 capacity carrier (S95, `effect-concurrency.md` §8.1 / `io-trampoline.md`
/// §13.2): the node widens **32 → 40 bytes, append-only** — `resource_token` (16)
/// and `fn_name_handle` (24) do not move, so the backend's fn-name stamp is
/// unaffected.
///
/// Capacity rides **with the token, dynamically, on the node** — platform-supplied
/// at the effect site via [`CLIO::effect_on_resource_with_capacity`] — exactly as
/// the token already does (NOT a static `DefKind` field). `effect_on_resource(token,
/// f)` ⇒ `…_with_capacity(token, 1, f)`, so a plain [`CLIO::effect_on_resource`]
/// node carries `capacity = 1` (today's serial-within-token / `ResourceSerial`).
/// The trampoline reads `(token, capacity)` off the node and runs a
/// `Semaphore(capacity)` keyed by token (the (capacity+1)th parks); `token == 0`
/// ⇒ no acquire (unrestricted). `capacity` is a plain `NeverHeap` i64 — the
/// blocking node's DLL-side drop glue is unchanged.
///
/// This node is constructed by platform DLLs and read by the host, so any layout
/// change requires an [`ABI_VERSION`] bump. See `design/platform/platform.md` §4.3.
pub const IO_EFFECT_CAPACITY_OFFSET: i64 = 32;

/// Scheduling class for a platform function, declared in the platform manifest.
///
/// Re-exported from `cranelisp-types` (Sprint 57 Wave 3 step A, Decision 26).
/// The canonical definition lives at the bottom of the dependency DAG
/// (`cranelisp_types::scheduling::SchedulingClass`) because it must appear
/// both on `PrimitiveKind::PlatformEffect` (a `cranelisp-types` variant
/// field) and in the C-ABI-adjacent surface here. A `cranelisp-types ->
/// cranelisp-platform` edge would invert the DAG and violate Principle 3.
///
/// External consumers (platform DLLs, `declare_platform!` macro users)
/// continue to import `cranelisp_platform::SchedulingClass` unchanged.
pub use cranelisp_types::SchedulingClass;

use cranelisp_types::ErrorLocation;
/// Platform-boundary error type, re-exported from `cranelisp-types`.
///
/// Per Decision 0042 / FIXME 0104, `PlatformError` lives in
/// `cranelisp-types` (so all crates can construct + match), with
/// `ErrorLocation` carriers per variant. Its variants are load-time
/// failures — `LoadFailed`, `ManifestNotFound`, `AbiVersionMismatch` and
/// `LayoutHashMismatch` — each carrying a uniform `location: ErrorLocation`.
/// See `cranelisp_types::error::PlatformError` for the canonical definition.
///
/// A fault in DLL code while an effect is forced is not a `PlatformError`:
/// it ends the process (`spec/12-runtime.md` §12.7.6).
///
/// Platform-origin failures construct `PlatformError` and surface via
/// `CranelispError::Platform(PlatformError)`; `int`'s `Sess::format_error`
/// consumes through Decision 39's mode-conditional source-resolution
/// path. The `(platform "name")` form's span flows into the `location`
/// field so a missing DLL produces
/// `lib/main.cl:42:7: error: platform "stdio" not found in search path`
/// rather than a free-floating string.
///
/// Re-exported here per Principle 15's external-audience exception —
/// out-of-tree DLL author crates depend only on `cranelisp-platform`
/// and would not otherwise see `cranelisp-types`.
pub use cranelisp_types::PlatformError;

/// Heap header size: `[i64 total_size][i64 rc]` = 16 bytes.
/// The host allocator returns payload pointer = base + HEAP_HEADER_SIZE.
/// The trampoline expects base pointers for IO nodes.
/// Derived from `cranelisp_types::HeapHeader::SIZE` to avoid duplication.
pub const HEAP_HEADER_SIZE: i64 = cranelisp_types::HeapHeader::SIZE as i64;

/// String layout: `[i64 len][u8 bytes...]` at payload pointer.
/// Payload pointer = alloc base + 16 (after size + rc headers).
pub const STRING_HEADER_BYTES: usize = 8;

// -- C-ABI contract types --

/// A single platform function descriptor in the C ABI.
///
/// One element of [`PlatformManifest::functions`]. Crosses the DLL
/// boundary as a `#[repr(C)]` byte-shape; both the DLL author (writing
/// the descriptor via [`declare_platform!`]) and the host (loading the
/// manifest via [`manifest_to_descriptors`]) see identical layout.
///
/// # Length-prefixed strings (not null-terminated)
///
/// Every string-shaped field is a `(ptr, len)` pair (`name` +
/// `name_len`, `type_sig` + `type_sig_len`,
/// `docstring` + `docstring_len`). Length prefixing — rather than
/// null-termination — avoids forcing every DLL author's toolchain to
/// guarantee null-termination across the C-ABI surface. The host reads
/// `(ptr, len)` pairs and constructs UTF-8 slices via
/// `std::slice::from_raw_parts` + `std::str::from_utf8`, failing fast
/// on malformed bytes.
///
/// # Parameter names — parallel arrays
///
/// `param_names` + `param_name_lens` + `param_name_count` form a
/// parallel-arrays representation of the function's parameter-name
/// list. The names surface in `/sig` and `/doc` REPL introspection on
/// the host side. The DLL author writes the names in the `params: [...]`
/// arm of [`declare_platform!`]; the macro emits the parallel arrays
/// alongside the function pointer.
///
/// # Concurrency descriptor
///
/// The per-effect concurrency contract rides as a [`ConcurrencyDescriptor`]
/// (`concurrency`), a `#[repr(C)]` POD of `i64`/`u8` fields (token +
/// cardinality + global_budget + blocking). Under the single-ABI cutover
/// (§6.8.0) this REPLACES the former v6 `scheduling_class: u32` discriminant:
/// the host derives both `scheduling_class =
/// concurrency.nearest_scheduling_class()` and the dispatch shape
/// (`poll_shape = concurrency.blocking == 0`) from it. Keeping the descriptor a
/// flat POD lets the DLL author's `cbindgen`-generated header match the layout
/// exactly. (Scheduling-class semantics: 0 = Sequential, 1 = Commutative, 2 =
/// ResourceSerial — per Decision 0026; spec §10.10.1.)
///
/// # ABI versioning
///
/// Any field added/removed/reordered in this struct is a layout-affecting
/// change that bumps [`ABI_VERSION`] (per Principle 14).
///
/// # Cross-thread invariants — `Send` + `Sync`
///
/// `unsafe impl Send` and `unsafe impl Sync` are below this declaration
/// because `PlatformFn` carries raw pointers (`name`, `ptr`,
/// etc.). Safety: every pointer is read-only data with `'static`
/// lifetime — string-literal byte arrays in the DLL's read-only
/// segment, `Box::leak`'d descriptors from [`declare_platform!`], or the
/// function pointer itself. None of the data behind the pointers is
/// mutable, so concurrent reads from any thread are sound. Per BC §5
/// invariant 6 ("no DLL unloading mid-session"), DLL pages stay mapped
/// for the session, so pointer validity is bounded by the session
/// lifetime. The IO trampoline (in `cranelisp-intrinsics` per Decision
/// 0043) reads platform-fn descriptors from multiple threads when
/// dispatching `IO_TAG_EFFECT` nodes.
#[repr(C)]
pub struct PlatformFn {
    /// Name as seen by cranelisp code (e.g. "print").
    pub name: *const u8,
    pub name_len: usize,
    /// Type-erased effect fn pointer. A blocking `extern "C"` `CLIO`-returning
    /// effect fn when `concurrency.blocking == 1`, or a [`PollFn`] poll-shape
    /// async leaf when `concurrency.blocking == 0` — GOT-indirect dispatch is
    /// shape-agnostic (the backend reads `DefKind::PlatformEffect.poll_shape` to
    /// decide which node to build). The manifest's fn-pointer order IS the GOT
    /// slot order (platform-interface.md §5.1); the host adopts `got_slot =
    /// manifest index` and dispatches GOT-indirect against
    /// `__cranelisp_got_platform_<name>`.
    pub ptr: *const u8,
    /// Number of i64 parameters.
    pub param_count: u32,
    /// Fully-qualified, fully concrete type signature as an S-expression
    /// (for example `(Fn [primitives/String] (primitives/IO primitives/Int))`).
    /// A bare lowercase leaf parses as a type variable and the host refuses the
    /// manifest with a located error; a hand-written C-ABI body cannot provide a
    /// checkable polymorphic implementation.
    pub type_sig: *const u8,
    pub type_sig_len: usize,
    /// Docstring for the function.
    pub docstring: *const u8,
    pub docstring_len: usize,
    /// Array of parameter name pointers.
    pub param_names: *const *const u8,
    /// Array of parameter name lengths (parallel to param_names).
    pub param_name_lens: *const usize,
    /// Number of parameter names.
    pub param_name_count: usize,
    /// The per-effect concurrency contract (token + cardinality + global_budget +
    /// blocking). REPLACES the v6 `scheduling_class: u32` (§6.8.0): the host
    /// derives both `scheduling_class = concurrency.nearest_scheduling_class()`
    /// and `poll_shape = concurrency.blocking == 0` from it.
    pub concurrency: ConcurrencyDescriptor,
}

// Safety: PlatformFn is a C-ABI struct with raw pointers; it is only
// constructed and accessed within unsafe blocks during DLL loading.
// The pointers must remain valid for the lifetime of the manifest.
unsafe impl Send for PlatformFn {}
unsafe impl Sync for PlatformFn {}

/// Host callbacks provided to the platform at init time — what platform
/// DLL code can call back into the host runtime for.
///
/// `#[repr(C)]` layout-contract type; layout governed by [`ABI_VERSION`]
/// per Principle 14. The host builds the table and passes it to a platform's
/// [`PlatformManifestEntry`], only after the platform's stamp has matched;
/// [`HostContext::init`] stores it for the DLL's lifetime.
///
/// # Current shape (ABI v13)
///
/// The struct is the host heap's surface and nothing else: `alloc`,
/// `alloc_with_tag` (consumed by [`CLAdt::construct`]), `free` (a string's
/// last reference) and `release` (an ADT block's last reference). Neither
/// `free` nor `release` raises or lowers a count the platform holds, and no
/// entry calls a closure. Any other capability rides an exported symbol
/// (`design/arch/platform-interface.md` §6.6). The former `validate_schema`
/// channel is **gone** (FIXME 0288): the layout-hash gate supersedes it.
#[repr(C)]
pub struct HostCallbacks {
    /// Allocate `size` bytes, returns payload pointer (base + 16).
    pub alloc: extern "C" fn(i64) -> i64,

    /// Allocate a tagged heap ADT and write the variant tag + fields.
    ///
    /// Called by `CLAdt::<T>::construct(...)`. The host:
    /// 1. Allocates `total_size` bytes via the runtime allocator (`alloc`).
    /// 2. Writes the 16-byte heap header (`[total_size: i64][rc: i64]`).
    /// 3. Writes the 4-byte tag at payload+0 (payload = alloc_base + 16).
    /// 4. Writes `field_count` i64 values from `fields_ptr` at sequential
    ///    8-byte offsets starting payload+8 (8-byte align after the u32 tag
    ///    with 4 bytes pad). `field_count` may be zero: a field-less
    ///    constructor of a type held as blocks is a block of header, tag and
    ///    pad only.
    /// 5. Returns the **alloc base pointer** as i64 (matching `CLString`'s
    ///    base-pointer convention — `CLAdt<T>::from_raw` expects alloc base).
    ///
    /// The host wires this to the real intrinsic at DLL load
    /// ([`HostContext::init`]); it has been wired since Sprint 76. When no
    /// host has called `init` — e.g. a `cranelisp-platform` unit test
    /// exercising a construction path directly — this field is left at its
    /// uninitialized-host fallback [`null_alloc_with_tag`], which panics on
    /// call. Install a synthetic callback via `HostContext::init` to exercise
    /// construction without a real host.
    pub alloc_with_tag: extern "C" fn(tag: u32, field_count: u32, fields_ptr: *const i64) -> i64,

    /// Release a heap block whose reference count has reached zero.
    ///
    /// Receives the block's **alloc base pointer** — the same base every
    /// heap `CL*` wrapper holds — and returns nothing. The host reads the
    /// block's size from its header and frees it through its own allocator,
    /// so the free is counted, leaves the host's live set and passes through
    /// its diagnostic modes. [`CLHeap::dec_rc`] calls it exactly once per
    /// block, when its decrement takes the count from 1 to 0, and touches the
    /// block no further. The crate calls it for a [`CLString`] only.
    pub free: extern "C" fn(base: i64),

    /// Release one value by its type: everything the block refers to, then
    /// the block.
    ///
    /// Receives the block's **alloc base pointer** and the schema key of its
    /// concrete type, as UTF-8 bytes and their length. The caller's
    /// precondition is `free`'s: its decrement took the count from 1 to 0, it
    /// calls once and does not touch the block again. A [`CLAdt`] block's last
    /// reference reaches it with the marker's [`CLAdtType::TYPE_NAME`].
    ///
    /// The host releases through the generated release for that type and
    /// frees through its counted free, from any thread on which a wrapper is
    /// dropped. It can re-enter a platform: a released `IO` field discharges a
    /// platform thunk whose captures release in turn. An unknown key ends the
    /// process naming the key (`design/arch/platform-interface.md` §6.6).
    pub release: extern "C" fn(base: i64, type_key: *const u8, type_key_len: usize),
}

/// Permanent uninitialized-host fallback for `HostCallbacks::alloc_with_tag`.
///
/// The host wires the real `alloc_with_tag` intrinsic at DLL load via
/// [`HostContext::init`] (wired since Sprint 76). This fallback is what the
/// `alloc_with_tag` slot reads **before any host has called `init`** — the
/// legitimate uninitialized-host path. It is a permanent safety gate, not a
/// migration scaffold: it fires only when `CLAdt::construct` runs without a
/// wired host, which in practice means a `cranelisp-platform` unit test
/// exercising a construction path directly. Such a test installs a synthetic
/// `alloc_with_tag` callback via `HostContext::init` before constructing.
pub extern "C" fn null_alloc_with_tag(
    _tag: u32,
    _field_count: u32,
    _fields_ptr: *const i64,
) -> i64 {
    panic!(
        "CLAdt construction requires HostCallbacks::alloc_with_tag, but no host \
         has called HostContext::init to wire it (uninitialized-host fallback).\n\
         \n\
         If you are running tests inside cranelisp-platform, install a synthetic \
         callback via HostContext::init in test setup."
    )
}

/// Platform manifest returned by the DLL's entry point.
///
/// Returned by the [`PlatformManifestEntry`] that [`declare_platform!`]
/// emits, when the host calls into the loaded DLL. Carries the platform
/// name, its version string and an array of [`PlatformFn`] descriptors.
///
/// # No ABI version
///
/// The ABI version is established before the manifest exists, by the stamp
/// [`platform_abi_version_symbol`] names, so the manifest carries no copy.
/// Any field added/removed/reordered in this struct is a layout-affecting
/// change requiring an [`ABI_VERSION`] bump (per Principle 14 — see
/// [`ABI_VERSION`] for the bump rules).
///
/// # Length-prefixed strings
///
/// Same convention as [`PlatformFn`]: `name` / `version` are
/// `(ptr, len)` pairs, not null-terminated. See [`PlatformFn`]'s rustdoc
/// for the rationale.
///
/// # Cross-thread access
///
/// `PlatformManifest` is `!Send + !Sync` by auto-projection (raw
/// pointers; no `unsafe impl`). The host reads it once on the load
/// thread via [`manifest_to_descriptors`], copies the bytes into safe
/// owned shapes ([`OwnedPlatformFnDescriptor`]), and then discards the
/// manifest reference. Concurrent reads from background threads are
/// not part of the contract — the descriptor data is what crosses
/// threads.
#[repr(C)]
pub struct PlatformManifest {
    /// Platform name (e.g. "stdio").
    pub name: *const u8,
    pub name_len: usize,
    /// Platform version string.
    pub version: *const u8,
    pub version_len: usize,
    /// Array of function descriptors.
    pub functions: *const PlatformFn,
    pub function_count: usize,
}

// -- Safe wrapper types --
//
// These `#[repr(transparent)]` wrappers over i64 provide type-safe
// conversions for platform authors. All `unsafe` is encapsulated here.

/// A cranelisp integer value — `i64` passthrough.
///
/// `#[repr(transparent)]` over `i64`. ABI: the `i64` is the value
/// directly; no boxing, no header. Conversions: `From<i64>` /
/// `From<CLInt> for i64`. JIT-emitted code that returns an integer
/// returns the bare `i64`; the DLL author wraps in `CLInt` for type
/// safety at the Rust source level.
#[repr(transparent)]
#[derive(Clone, Copy, Debug)]
pub struct CLInt(i64);

/// A cranelisp string value — alloc-base pointer to a heap-allocated
/// `[total_size][rc][len][bytes...]` shape.
///
/// `#[repr(transparent)]` over `i64`. The stored `i64` is the
/// **alloc base** of the heap allocation (NOT the payload pointer);
/// the string payload begins at `base + HEAP_HEADER_SIZE` and consists
/// of an `[i64 len][u8 bytes...]` shape. This matches the compiler's
/// `HeapString` convention (Decision 0012 + Decision 0043 — string
/// layout owned by `cranelisp-intrinsics`).
///
/// `CLString` implements [`CLHeap`]; the host-side allocator returns
/// the alloc base via [`HostCallbacks::alloc`] (which itself returns
/// `base + HEAP_HEADER_SIZE`; `CLString::from(&str)` then subtracts
/// the header size to land on the base). [`CLString::as_str`] adds
/// `HEAP_HEADER_SIZE` to reach the payload and reads `len` + bytes.
#[repr(transparent)]
#[derive(Clone, Copy, Debug)]
pub struct CLString(i64);

/// A cranelisp boolean value — 0 = false, 1 = true.
///
/// `#[repr(transparent)]` over `i64`. ABI: the `i64` is 0 or 1.
/// Conversions: `From<bool>` / `From<CLBool> for bool`.
#[repr(transparent)]
#[derive(Clone, Copy, Debug)]
pub struct CLBool(i64);

/// A cranelisp float value — IEEE 754 `f64` bit-cast into the `i64`.
///
/// `#[repr(transparent)]` over `i64`. ABI: the `i64` carries the
/// native-endian bit pattern of an `f64` (via
/// `i64::from_ne_bytes(f.to_ne_bytes())`). Conversions: `From<f64>` /
/// `From<CLFloat> for f64`.
#[repr(transparent)]
#[derive(Clone, Copy, Debug)]
pub struct CLFloat(i64);

// -- CLInt conversions --

impl From<i64> for CLInt {
    fn from(v: i64) -> Self {
        CLInt(v)
    }
}

impl From<CLInt> for i64 {
    fn from(v: CLInt) -> Self {
        v.0
    }
}

// -- CLBool conversions --

impl From<bool> for CLBool {
    fn from(v: bool) -> Self {
        CLBool(v as i64)
    }
}

impl From<CLBool> for bool {
    fn from(v: CLBool) -> Self {
        v.0 != 0
    }
}

// -- CLFloat conversions --

impl From<f64> for CLFloat {
    fn from(v: f64) -> Self {
        CLFloat(i64::from_ne_bytes(v.to_ne_bytes()))
    }
}

impl From<CLFloat> for f64 {
    fn from(v: CLFloat) -> Self {
        f64::from_ne_bytes(v.0.to_ne_bytes())
    }
}

// -- CLType trait --

/// A cranelisp value type that crosses the DLL boundary as one
/// `#[repr(transparent)]` `i64`.
///
/// The crate implements it for [`CLInt`], [`CLBool`], [`CLFloat`], [`CLString`]
/// and [`CLAdt<T>`]. [`CLIO<T>`] does not implement it, so none of the crate's
/// typed constructors accepts an IO node as a value: a `CLIO` cannot be the
/// payload of [`CLIO::pure`] or a field of [`CLAdt::construct`] through these
/// wrappers. That is a property of the supplied wrappers, not of the trait.
/// `CLType` is public and unsealed, and a word an author forges — through
/// `from_raw`, `CLInt::from` or a raw field — is the author's defect
/// (`design/arch/platform-interface.md` §5.6).
pub trait CLType: Copy {
    fn to_raw(self) -> i64;
}

impl CLType for CLInt {
    fn to_raw(self) -> i64 {
        self.0
    }
}
impl CLType for CLString {
    fn to_raw(self) -> i64 {
        self.0
    }
}
impl CLType for CLBool {
    fn to_raw(self) -> i64 {
        self.0
    }
}
impl CLType for CLFloat {
    fn to_raw(self) -> i64 {
        self.0
    }
}

/// The result of forcing a platform Effect thunk, carried across the C-ABI
/// from the DLL back to the host.
///
/// `#[repr(C)]` layout-contract type governed by [`ABI_VERSION`] (Principle 14
/// — FFI layout discipline; **no** `#[non_exhaustive]`, since the ABI gate, not
/// source-level evolution guards, governs compatibility). Introduced at ABI v5
/// (Sprint 81, FIXME 0327 Option A — the dispatch-funnel fault-catch is
/// DLL-local).
///
/// # Why a value, not a thread-local
///
/// A platform `cdylib` statically links its **own** copy of the Rust panic
/// runtime AND its own copy of `cranelisp-platform`'s thread-locals. A
/// `panic!` raised inside the DLL must be caught by the DLL's own runtime (a
/// foreign unwind reaching the host's `catch_unwind` aborts), so the catch
/// happens in the [`CLIO::effect`] thunk wrapper — DLL-compiled code. Because
/// the DLL's thread-locals are not the host's, the caught fault cannot be
/// recorded in any host-side state; it travels back to the host as this
/// **return value**, the only transport across the boundary.
///
/// # Transport, not recovery
///
/// The catch exists so a DLL-originated unwind stops inside the DLL's own
/// panic runtime and its cause crosses as a value the host can attribute. A
/// faulted outcome is not an error for the caller to handle: in the standard
/// runtime, intrinsics' force guard is its sole consumer and hands every
/// fault to the process terminator, which reports it against the effect's
/// fully qualified name and ends the process (`spec/12-runtime.md` §12.7.6;
/// `design/platform/platform.md` §4.2; `design/arch/bounded-contexts.md` §5
/// invariant 9). A host caller of
/// [`call_effect_thunk`] must treat a non-null `fault_cause` the same way.
///
/// # Field discipline
///
/// - `fault_cause == null` ⇒ **clean**; `value` is the thunk's result.
/// - `fault_cause != null` ⇒ **faulted**; `fault_cause` points at DLL-owned
///   UTF-8 panic-cause bytes `fault_len` long, leaked for the session (bounded
///   by §5 invariant 6 "no DLL unloading mid-session", mirroring the existing
///   `declare_platform!` `Box::leak`s); `value` is unused.
///
/// The host's [`call_effect_thunk`] merely *forwards* this struct — the catch
/// already happened DLL-side in the wrapper; the host does NO `catch_unwind` of
/// its own (`design/platform/platform.md` §4.2).
#[repr(C)]
pub struct EffectOutcome {
    /// The thunk's result value when clean (`fault_cause` null); unused on fault.
    pub value: i64,
    /// Null = clean. Non-null = DLL-owned, session-leaked UTF-8 panic-cause bytes.
    pub fault_cause: *const u8,
    /// Length of `fault_cause` in bytes when non-null; 0 when clean.
    pub fault_len: usize,
}

// -- CLIO -- IO-wrapped return value --

/// IO-wrapped return value — base pointer to a heap-allocated IO node.
///
/// `#[repr(transparent)]` over `i64` with a zero-sized `PhantomData<CL>`
/// for compile-time witness binding. The stored `i64` is the
/// **alloc base** of a heap allocation whose payload is an IO node
/// (one of `Pure` / `Effect` / `Bind` / `Par`, tagged by the first
/// `i64` of the payload — see [`IO_TAG_PURE`], [`IO_TAG_EFFECT`],
/// [`IO_TAG_BIND`], [`IO_TAG_PAR`]).
///
/// Platform DLL fns return `CLIO<CL>` to defer effects per spec
/// §10.10.1; the IO trampoline (in `cranelisp-intrinsics` per Decision
/// 0043) drives the tree at the appropriate scheduling point. See
/// [`CLIO::pure`] / [`CLIO::effect`] / [`CLIO::effect_on_resource`] for
/// the three constructors.
///
/// A platform function returns `CLIO<CL>` where `CL: CLType`. `CLIO` itself
/// does not implement [`CLType`], so the crate's typed constructors build no
/// nested `Pure (IO a)` payload and take no IO node as an ordinary argument.
/// A forged word is outside that guarantee ([`CLType`]).
#[repr(transparent)]
#[derive(Debug)]
pub struct CLIO<CL: CLType>(i64, std::marker::PhantomData<CL>);

impl<CL: CLType> CLIO<CL> {
    /// Wrap a completed value in IO by allocating a Pure node on the heap.
    ///
    /// Returns a base pointer (not payload pointer) because the IO trampoline
    /// reads fields at base + HEAP_HEADER_SIZE offsets. The platform writes the
    /// required `0` payload-glue sentinel; the host adopts that witness before
    /// publishing a platform-returned node.
    pub fn pure(val: CL) -> Self {
        let alloc = get_global_alloc();
        let payload = alloc(24); // 3 x i64: tag + value + payload glue
        // SAFETY: `payload` is a valid pointer returned by the host allocator for
        // at least 24 bytes. We write three i64 fields (tag at offset 0, value at
        // offset 8, glue sentinel at offset 16) within that allocation. The
        // allocator guarantees 8-byte alignment.
        unsafe {
            *(payload as *mut i64) = IO_TAG_PURE;
            *((payload + 8) as *mut i64) = val.to_raw();
            *((payload + IO_PURE_GLUE_OFFSET) as *mut i64) = 0;
        }
        // Return base pointer (payload - header) for trampoline compatibility.
        CLIO(payload - HEAP_HEADER_SIZE, std::marker::PhantomData)
    }

    /// Wrap a Rust closure as a deferred IO Effect node with no resource token.
    ///
    /// Resource token is 0 (unrestricted). The closure's contract is that of
    /// [`effect_on_resource_with_capacity`](Self::effect_on_resource_with_capacity).
    pub fn effect(f: impl Fn() -> CL + Send + Sync + 'static) -> Self {
        Self::effect_on_resource(0, f)
    }

    /// Wrap a Rust closure as a deferred IO Effect node with a resource token.
    ///
    /// The `token` identifies a shared resource. Two Effect nodes with the same
    /// non-zero token in a Par group will be serialized by the trampoline.
    ///
    /// This is exactly [`effect_on_resource_with_capacity`](Self::effect_on_resource_with_capacity)
    /// with `capacity = 1` — today's serial-within-token (`ResourceSerial`)
    /// semantics, preserved by construction. The node it builds is byte-identical
    /// to the pre-slice-3 node at offsets 0–24 and carries `capacity = 1` at the
    /// appended offset 32 ([`IO_EFFECT_CAPACITY_OFFSET`]).
    pub fn effect_on_resource(token: i64, f: impl Fn() -> CL + Send + Sync + 'static) -> Self {
        Self::effect_on_resource_with_capacity(token, 1, f)
    }

    /// Wrap a Rust closure as a deferred IO Effect node carrying a
    /// `(token, capacity)` pair — the effect-concurrency slice-3 capacity carrier
    /// (S95, `effect-concurrency.md` §8.1 / `io-trampoline.md` §13.2).
    ///
    /// `capacity` is the token's safe-concurrency *ceiling*: the platform asserts
    /// "this resource correctly sustains ≤ `capacity` concurrent ops." It is
    /// appended to the node at payload [`IO_EFFECT_CAPACITY_OFFSET`] (offset 32) —
    /// **append-only**, so `resource_token` (16) and the backend-stamped
    /// `fn_name_handle` (24) do not move; the node widens 32 → 40 payload bytes.
    /// The trampoline reads `(token, capacity)` off the node and runs a host-owned
    /// `Semaphore(capacity)` keyed by token (effects **sharing** a token share one
    /// pool — the DB connection-pool case; the (capacity+1)th **parks**). `token ==
    /// 0` ⇒ no acquire (unrestricted); `capacity == 1` ⇒ `ResourceSerial`
    /// (exclusion + within-token source order); `capacity == N` ⇒ the bounded
    /// pool. Capacity rides *with the token, dynamically, on the node* — exactly
    /// the way the token already does — NOT a static per-effect/`DefKind` field.
    ///
    /// Additive sibling of [`effect_on_resource`](Self::effect_on_resource), which
    /// is `…_with_capacity(token, 1, f)`.
    ///
    /// # The closure is repeatable (ABI 11)
    ///
    /// An `Effect` node is a reusable IO value, so `f` may run any number of
    /// times, including concurrently from `Par` branches on different threads:
    /// hence `Fn + Send + Sync`. A closure that consumes a capture must clone it
    /// per call; interior mutability must be thread-safe (`Mutex`, atomics).
    /// Captures live until the node is freed, when the host discharges the
    /// thunk with [`drop_effect_thunk`]. A panic in `f` is caught on the DLL's
    /// own runtime and returned as a faulted [`EffectOutcome`]; that catch is
    /// transport only. The runtime's force guard hands the fault to the process
    /// terminator, which reports it and ends the process, so no later force
    /// follows a panic: do not write `f` to be retried after one. The closure
    /// itself survives the catch, which is a property of the wrapper, not a
    /// retry path (`design/platform/platform.md` §4.2). A panic in a capture's
    /// destructor at discharge is likewise contained DLL-side and leaked; it
    /// never unwinds into the host.
    pub fn effect_on_resource_with_capacity(
        token: i64,
        capacity: i64,
        f: impl Fn() -> CL + Send + Sync + 'static,
    ) -> Self {
        // DLL-LOCAL catches (FIXME 0327 Option A; platform.md §4.2). This wrapper
        // and the holder's destructor are monomorphised here — INTO the DLL that
        // owns `f` — so both `catch_unwind`s run on the DLL's own panic runtime.
        // A DLL-originated unwind reaching host frames would abort.
        let held = ContainedCaptureDrop(std::mem::ManuallyDrop::new(f));
        let wrapper: StoredEffectThunk = Box::new(move || {
            match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| (held.0)().to_raw())) {
                Ok(value) => EffectOutcome {
                    value,
                    fault_cause: std::ptr::null(),
                    fault_len: 0,
                },
                Err(payload) => {
                    // Recover the panic-cause message and LEAK it for the
                    // session (no DLL unloading mid-session — §5 invariant 6),
                    // yielding a stable `*const u8` + len the host can read.
                    let cause: String = if let Some(s) = payload.downcast_ref::<String>() {
                        s.clone()
                    } else if let Some(s) = payload.downcast_ref::<&str>() {
                        (*s).to_string()
                    } else {
                        "unknown panic in platform effect".to_string()
                    };
                    let leaked: &'static str = String::leak(cause);
                    EffectOutcome {
                        value: 0,
                        fault_cause: leaked.as_ptr(),
                        fault_len: leaked.len(),
                    }
                }
            }
        });
        let thunk_ptr = Box::into_raw(Box::new(wrapper)) as i64;

        let alloc = get_global_alloc();
        // 5 x i64: tag + thunk_ptr + resource_token + fn_name_handle + capacity.
        // The first four are the ABI-v4 node (widened 24 → 32 by FIXME 0327, the
        // dispatch funnel); `capacity` is the slice-3 append (S95) at payload
        // offset 32 (IO_EFFECT_CAPACITY_OFFSET) — append-only, node widens 32 → 40,
        // so no existing offset moves. Field-3 (the baked fn-name handle) is
        // RESERVED here and init to null: the DLL cannot know the cranelisp-level
        // fn-name, so the backend stamps it post-call (step 2) and the intrinsics
        // trampoline reads it (step 3).
        let payload = alloc(40);
        // SAFETY: `payload` is a valid pointer returned by the host allocator for
        // at least 40 bytes. We write five i64 fields (tag, thunk_ptr, token,
        // fn_name_handle, capacity) at offsets 0, 8, 16, 24, 32 within that
        // allocation. The `thunk_ptr` word becomes the thunk's sole owner: forced
        // by reference any number of times, discharged exactly once by
        // `drop_effect_thunk` when the node is freed. Field-3 is null — the
        // backend stamps the real handle after this node is returned.
        unsafe {
            *(payload as *mut i64) = IO_TAG_EFFECT;
            *((payload + 8) as *mut i64) = thunk_ptr;
            *((payload + IO_EFFECT_RESOURCE_OFFSET) as *mut i64) = token;
            *((payload + IO_EFFECT_FN_NAME_OFFSET) as *mut i64) = 0; // fn_name — reserved, null
            *((payload + IO_EFFECT_CAPACITY_OFFSET) as *mut i64) = capacity;
        }
        // Return base pointer (payload - header) for trampoline compatibility.
        CLIO(payload - HEAP_HEADER_SIZE, std::marker::PhantomData)
    }
}

/// What an Effect node's `thunk_ptr` word points to: `Box::into_raw` of a box
/// around this one (the outer box makes the trait-object pointer thin). The
/// constructor, [`call_effect_thunk`] and [`drop_effect_thunk`] all name this
/// one type, so they cannot disagree about the representation.
type StoredEffectThunk = Box<dyn Fn() -> EffectOutcome + Send + Sync>;

/// Holds an author closure so that its destructor — the capture destructors —
/// runs under `catch_unwind`. Instantiated in the generic `CLIO::effect*`
/// constructor, so the drop entry reached through the trait object is
/// monomorphised into the DLL and the catch runs on the DLL's panic runtime.
struct ContainedCaptureDrop<F>(std::mem::ManuallyDrop<F>);

impl<F> Drop for ContainedCaptureDrop<F> {
    fn drop(&mut self) {
        let dropped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            // SAFETY: `self.0` is dropped exactly once, here, and never used after.
            unsafe { std::mem::ManuallyDrop::drop(&mut self.0) }
        }));
        if let Err(payload) = dropped {
            // Leaked, not dropped: a payload whose destructor panics must not
            // escape either. Bounded like the fault-cause bytes (§5 invariant 6).
            std::mem::forget(payload);
        }
    }
}

/// Force an Effect node's thunk (built by [`CLIO::effect`] and siblings).
///
/// The thunk is **borrowed**: it may be forced any number of times, including
/// concurrently from several threads. Its captures are destroyed only by
/// [`drop_effect_thunk`].
///
/// Returns an [`EffectOutcome`] (ABI v5, FIXME 0327 Option A). The thunk is the
/// DLL-local wrapper that already ran the user closure under `catch_unwind`
/// inside the DLL — so this host-side copy merely **forwards** the wrapper's
/// `EffectOutcome`; it does NO `catch_unwind` of its own (the catch already
/// happened DLL-side, the only place a DLL-origin panic can be caught). A clean
/// force yields `{ value, fault_cause: null, fault_len: 0 }`; a faulted force
/// yields a non-null `fault_cause` pointing at DLL-owned, session-leaked
/// panic-cause bytes.
///
/// # Safety
/// `thunk_ptr` must be the `thunk_ptr` word of an Effect node built by
/// `CLIO::effect*`, not yet passed to [`drop_effect_thunk`].
pub unsafe fn call_effect_thunk(thunk_ptr: i64) -> EffectOutcome {
    // SAFETY: per the contract, `thunk_ptr` points at a live `StoredEffectThunk`;
    // the wrapper is `Sync`, so a shared borrow may be called from any thread.
    let thunk: &StoredEffectThunk = unsafe { &*(thunk_ptr as *const StoredEffectThunk) };
    thunk()
}

/// Discharge an Effect node's thunk: free it and run its capture destructors.
///
/// Call exactly once per node, when the node is freed, after its last force
/// (or with no force at all). A panic in a capture destructor is contained
/// DLL-side and leaked; this function does not unwind.
///
/// # Safety
/// `thunk_ptr` must be the `thunk_ptr` word of an Effect node built by
/// `CLIO::effect*`, not previously discharged, with no force in progress or
/// to follow.
pub unsafe fn drop_effect_thunk(thunk_ptr: i64) {
    // SAFETY: per the contract, `thunk_ptr` came from `Box::into_raw` of a
    // `Box<StoredEffectThunk>`, and ownership is reclaimed exactly once.
    drop(unsafe { Box::from_raw(thunk_ptr as *mut StoredEffectThunk) });
}

impl<CL: CLType> From<CLIO<CL>> for i64 {
    fn from(v: CLIO<CL>) -> Self {
        v.0
    }
}

// Explicit From impls for lifting natural types through CL* into CLIO:
impl From<i64> for CLIO<CLInt> {
    fn from(val: i64) -> Self {
        CLIO::pure(CLInt::from(val))
    }
}
impl From<String> for CLIO<CLString> {
    fn from(val: String) -> Self {
        CLIO::pure(CLString::from(val))
    }
}
impl From<bool> for CLIO<CLBool> {
    fn from(val: bool) -> Self {
        CLIO::pure(CLBool::from(val))
    }
}
impl From<f64> for CLIO<CLFloat> {
    fn from(val: f64) -> Self {
        CLIO::pure(CLFloat::from(val))
    }
}
// CL* -> CLIO directly:
impl From<CLInt> for CLIO<CLInt> {
    fn from(val: CLInt) -> Self {
        CLIO::pure(val)
    }
}
impl From<CLString> for CLIO<CLString> {
    fn from(val: CLString) -> Self {
        CLIO::pure(val)
    }
}
impl From<CLBool> for CLIO<CLBool> {
    fn from(val: CLBool) -> Self {
        CLIO::pure(val)
    }
}
impl From<CLFloat> for CLIO<CLFloat> {
    fn from(val: CLFloat) -> Self {
        CLIO::pure(val)
    }
}

// -- CLString conversions --

/// Global allocator function pointer, set by `HostContext::init()`.
/// Each DLL gets its own copy of this static (separate compilation unit).
static GLOBAL_ALLOC: AtomicPtr<()> = AtomicPtr::new(std::ptr::null_mut());

/// Global tagged-ADT allocator pointer (Sprint 71). Set by
/// `HostContext::init()` from `HostCallbacks::alloc_with_tag`. Defaults
/// to `null_alloc_with_tag` (R1 wired-or-panic gate) when no init has run.
static GLOBAL_ALLOC_WITH_TAG: AtomicPtr<()> = AtomicPtr::new(std::ptr::null_mut());

/// The host's free, set by `HostContext::init()` from `HostCallbacks::free`.
/// Reads as [`null_free`] until a host is installed.
static GLOBAL_FREE: AtomicPtr<()> = AtomicPtr::new(std::ptr::null_mut());

/// Uninitialized-host fallback for `HostCallbacks::free`.
///
/// Reached only when a last reference is dropped before any host has called
/// [`HostContext::init`] — in practice a crate unit test that did not wire a
/// free. `extern "C"`, so the panic ends the process instead of unwinding
/// through the dropping wrapper.
pub(crate) extern "C" fn null_free(_base: i64) {
    panic!(
        "releasing a cranelisp heap block requires HostCallbacks::free, but no \
         host has called HostContext::init to wire it (uninitialized-host \
         fallback).\n\
         \n\
         If you are running tests inside cranelisp-platform, install a test \
         free via HostContext::init in test setup."
    )
}

fn get_host_free() -> extern "C" fn(i64) {
    let ptr = GLOBAL_FREE.load(Ordering::SeqCst);
    if ptr.is_null() {
        return null_free;
    }
    // SAFETY: pointer set by `HostContext::init()` from `HostCallbacks::free`,
    // which is the canonical `extern "C" fn(i64)`.
    unsafe { std::mem::transmute(ptr) }
}

/// The host's release, set by `HostContext::init()` from
/// `HostCallbacks::release`. Reads as [`null_release`] until a host is
/// installed.
static GLOBAL_RELEASE: AtomicPtr<()> = AtomicPtr::new(std::ptr::null_mut());

/// The type of `HostCallbacks::release`.
pub(crate) type HostRelease = extern "C" fn(i64, *const u8, usize);

/// Uninitialized-host fallback for `HostCallbacks::release`.
///
/// Reached only when an ADT block's last reference is dropped before any host
/// has called [`HostContext::init`] — in practice a crate unit test that did
/// not wire a release. `extern "C"`, so the panic ends the process instead of
/// unwinding through the dropping wrapper.
pub(crate) extern "C" fn null_release(_base: i64, _type_key: *const u8, _type_key_len: usize) {
    panic!(
        "releasing a cranelisp ADT block requires HostCallbacks::release, but \
         no host has called HostContext::init to wire it (uninitialized-host \
         fallback).\n\
         \n\
         If you are running tests inside cranelisp-platform, install a test \
         release via HostContext::init in test setup."
    )
}

pub(crate) fn get_host_release() -> HostRelease {
    let ptr = GLOBAL_RELEASE.load(Ordering::SeqCst);
    if ptr.is_null() {
        return null_release;
    }
    // SAFETY: pointer set by `HostContext::init()` from
    // `HostCallbacks::release`, which has the type `HostRelease`.
    unsafe { std::mem::transmute(ptr) }
}

/// Get the global allocator function. Panics if not initialized.
fn get_global_alloc() -> extern "C" fn(i64) -> i64 {
    let ptr = GLOBAL_ALLOC.load(Ordering::SeqCst);
    assert!(
        !ptr.is_null(),
        "platform not initialized: HostContext::init() not called"
    );
    // SAFETY: The pointer was stored by `HostContext::init()` which cast a valid
    // `extern "C" fn(i64) -> i64` to `*mut ()`. We transmute it back to the
    // original function pointer type. The assert above ensures it is non-null.
    unsafe { std::mem::transmute(ptr) }
}

/// Get the host's tagged-ADT allocator (Sprint 71). When no
/// `HostContext::init` has been called (e.g. inside cranelisp-platform
/// unit tests for read paths), falls back to `null_alloc_with_tag` so
/// the R1 gate fires with a clear FIXME-0229 message on attempted
/// construction.
pub(crate) fn get_host_alloc_with_tag() -> extern "C" fn(u32, u32, *const i64) -> i64 {
    let ptr = GLOBAL_ALLOC_WITH_TAG.load(Ordering::SeqCst);
    if ptr.is_null() {
        return null_alloc_with_tag;
    }
    // SAFETY: pointer set by `HostContext::init()` from
    // `HostCallbacks::alloc_with_tag`, which is the canonical
    // `extern "C" fn(u32, u32, *const i64) -> i64`.
    unsafe { std::mem::transmute(ptr) }
}

impl CLString {
    /// View the string contents as a `&str`.
    ///
    /// CLString stores a **base pointer** (matching the compiler's convention).
    /// The string payload starts at base + HEAP_HEADER_SIZE:
    /// `[alloc_size(8) | rc(8) | len(8) | bytes...]`
    pub fn as_str(&self) -> &str {
        // SAFETY: `self.0` is a base pointer to a heap allocation with layout
        // `[alloc_size: i64][rc: i64][len: i64][bytes: u8...]`. Adding
        // HEAP_HEADER_SIZE yields the payload pointer. The length field at the
        // payload start was written by `CLString::from(&str)` or the compiler,
        // and the subsequent `len` bytes are valid UTF-8 (guaranteed by
        // construction — only Rust `&str` data is ever stored).
        unsafe {
            let payload = self.0 + HEAP_HEADER_SIZE;
            let len = *(payload as *const i64) as usize;
            let bytes = std::slice::from_raw_parts(
                (payload + STRING_HEADER_BYTES as i64) as *const u8,
                len,
            );
            std::str::from_utf8_unchecked(bytes)
        }
    }
}

impl From<CLString> for String {
    fn from(v: CLString) -> Self {
        v.as_str().to_string()
    }
}

impl From<String> for CLString {
    fn from(s: String) -> Self {
        CLString::from(s.as_str())
    }
}

impl From<&str> for CLString {
    fn from(s: &str) -> Self {
        let bytes = s.as_bytes();
        let size = (STRING_HEADER_BYTES + bytes.len()) as i64;
        let alloc = get_global_alloc();
        let payload = alloc(size);
        // SAFETY: `payload` is a valid pointer returned by the host allocator for
        // `STRING_HEADER_BYTES + bytes.len()` bytes. We write the length as an i64
        // at offset 0, then copy the UTF-8 bytes at offset STRING_HEADER_BYTES.
        // `bytes` is a valid slice from a Rust `&str`, so the copy source is sound.
        unsafe {
            *(payload as *mut i64) = bytes.len() as i64;
            std::ptr::copy_nonoverlapping(
                bytes.as_ptr(),
                (payload + STRING_HEADER_BYTES as i64) as *mut u8,
                bytes.len(),
            );
        }
        // Store base pointer (payload - header) to match compiler convention.
        CLString(payload - HEAP_HEADER_SIZE)
    }
}

// -- CLOwned -- RAII RC wrapper for heap CL* types --

/// Trait for CL types that are heap-allocated with RC headers — the
/// platform's view of the cranelisp heap-RC discipline.
///
/// # Allocation layout
///
/// `[total_size: i64][rc: i64][payload...]` — 16-byte header
/// ([`HEAP_HEADER_SIZE`]) followed by the type-specific payload. All
/// CL\* types store **base pointers** (the address of the allocation
/// header), NOT payload pointers. This matches the compiler's
/// convention (Decision 0013) — JIT-emitted code and `CLString` /
/// `CLAdt` value wrappers agree on what an `i64` "heap reference"
/// means.
///
/// # Method receiver shape — authoritative source names
///
/// The receiver shape is `&self` for RC operations; the method names
/// are [`inc_rc`](Self::inc_rc), [`dec_rc`](Self::dec_rc),
/// [`own`](Self::own), and
/// [`into_owned_consuming`](Self::into_owned_consuming). The block's base is
/// the wrapper's word, [`CLType::to_raw`]. The spelling `inc_rc` / `dec_rc`
/// (rather than `rc_inc` / `rc_dec`) is intentional: it matches
/// `cranelisp-intrinsics`, and renaming it is a cascade through every
/// platform and test that uses `CLHeap` (audit F5, S71).
///
/// # RC ordering — `SeqCst`, not `Relaxed`
///
/// [`inc_rc`](Self::inc_rc) and [`dec_rc`](Self::dec_rc) use
/// `Ordering::SeqCst` to match the backend's Cranelift `atomic_rmw`
/// semantics (arch decision 13). `Relaxed` is unsound for both:
///
/// - **`inc_rc` Relaxed** — allows the increment to be reordered
///   relative to field reads; concurrent readers may see the inc'd
///   refcount before the field initialisation that motivated the inc.
/// - **`dec_rc` Relaxed** — allows the dec to be reordered before
///   reads of object fields, potentially producing read-after-free
///   when the dec races a concurrent dec that frees the allocation.
///
/// # Conventionally sealed
///
/// Currently only [`CLString`] and [`CLAdt<T>`] implement `CLHeap`.
/// `CLInt` / `CLBool` / `CLFloat` are value types (no heap allocation,
/// no RC). `CLAdt<T>` overrides the two count operations, because its word
/// may be a tag, which is never counted
/// ([`CLAdt::view`]). DLL authors do not implement `CLHeap` directly —
/// they use the existing wrappers.
pub trait CLHeap: CLType + Copy {
    /// Atomically increment the reference count.
    ///
    /// Uses `Ordering::SeqCst` to match the backend's Cranelift `atomic_rmw`
    /// semantics (arch decision 13). `Relaxed` is unsound because it allows
    /// reordering of the increment relative to field reads.
    fn inc_rc(&self) {
        heap_inc_rc(self.to_raw());
    }

    /// Atomically decrement the reference count.
    /// If the old RC was 1 (now 0), hands the block to the host's
    /// [`HostCallbacks::free`] and touches it no further. [`CLAdt`] overrides
    /// this to hand a block to [`HostCallbacks::release`] instead.
    ///
    /// Uses `Ordering::SeqCst` -- `Relaxed` for dec is unsound because it
    /// allows the dec to be reordered before reads of object fields,
    /// potentially reading freed memory.
    fn dec_rc(&self) {
        let base = self.to_raw();
        if let Decrement::LastReference = heap_dec_rc(base) {
            get_host_free()(base);
        }
    }

    /// Create an owned handle that increments RC and decrements on drop.
    fn own(&self) -> CLOwned<Self> {
        CLOwned::new(*self)
    }

    /// Consuming-convention version of `own()` (Decision 24): take ownership
    /// of the caller's transferred reference and wrap it in a `CLOwned`
    /// without incrementing RC. The returned `CLOwned` will `dec_rc` on drop,
    /// releasing the caller's transferred reference. Net effect per call:
    /// caller +1 (transfer) → CLOwned drop -1 = balanced.
    ///
    /// Use this in platform externs that capture a heap-typed parameter into
    /// an Effect-thunk closure instead of `own()`. `own()` is still correct
    /// when the caller did NOT transfer ownership (e.g. when the extern
    /// takes a borrow / the ref is reused after the extern returns).
    ///
    /// See `design/platform/platform-dlls.md` §4 for the rationale.
    fn into_owned_consuming(self) -> CLOwned<Self> {
        // No inc — the caller's transferred ref becomes the CLOwned's ref.
        // Construct the wrapper directly, bypassing `CLOwned::new`'s inc.
        CLOwned { inner: self }
    }
}

impl CLHeap for CLString {}

/// The one increment every heap wrapper's count reaches.
pub(crate) fn heap_inc_rc(base: i64) {
    let rc_addr = (base + 8) as *const std::sync::atomic::AtomicI64; // rc at base+8
    // SAFETY: `base` is a live heap block's base, with layout
    // `[alloc_size: i64][rc: i64][payload...]`. The RC field at base+8 is an
    // 8-aligned i64, valid for atomic access while the block is live (RC >= 1).
    unsafe { (*rc_addr).fetch_add(1, Ordering::SeqCst) };
}

/// What [`heap_dec_rc`] did to the count.
#[must_use]
pub(crate) enum Decrement {
    /// The count went from 1 to 0: the caller held the last reference, hands
    /// the block to the host once and touches it no further.
    LastReference,
    /// Another reference remains.
    Shared,
}

/// The one decrement every heap wrapper's release reaches. Where a last
/// reference goes is the wrapper's: the decrement holds nothing across that
/// call, which can re-enter the crate.
pub(crate) fn heap_dec_rc(base: i64) -> Decrement {
    let rc_addr = (base + 8) as *const std::sync::atomic::AtomicI64; // rc at base+8
    // SAFETY: as `heap_inc_rc`.
    let old_rc = unsafe { (*rc_addr).fetch_sub(1, Ordering::SeqCst) };
    if old_rc == 1 {
        Decrement::LastReference
    } else {
        Decrement::Shared
    }
}

/// RAII wrapper for heap-allocated CL\* values — host-side RC
/// discipline across multiple host-callback invocations.
///
/// Lets platform DLL code hold a heap-typed cranelisp value across
/// multiple host-callback invocations with correct reference-counting.
/// [`new`](Self::new) inc's via [`CLHeap::own`]; `Drop` dec's via
/// [`CLHeap::dec_rc`]. The consuming variant
/// [`CLHeap::into_owned_consuming`] takes the caller's transferred ref
/// directly (no inc on wrap) — used by platform externs capturing a
/// heap parameter into an Effect closure per Decision 0024.
///
/// [`into_raw`](Self::into_raw) is the inverse of
/// [`CLHeap::into_owned_consuming`]: it gives up the wrapper without
/// releasing, for a value handed back to the program.
///
/// # `#[non_exhaustive]` — deliberately absent
///
/// `CLOwned<T>` is plain Rust (host-side only; does not cross the DLL
/// ABI). The pre-S71 facade speculated `#[non_exhaustive]` on it; per
/// audit F7 (S71): the actual source carries no `#[non_exhaustive]`.
/// The struct has one field (`inner: T`) that doesn't need source-level
/// evolution gating because callers construct via [`new`](Self::new)
/// and access via [`Deref`], not via direct struct-literal
/// construction.
pub struct CLOwned<T: CLHeap> {
    inner: T,
}

impl<T: CLHeap> CLOwned<T> {
    /// Create a new owned handle, incrementing the reference count.
    pub fn new(val: T) -> Self {
        val.inc_rc();
        CLOwned { inner: val }
    }

    /// Give up the wrapper without releasing. The returned word carries the
    /// wrapper's reference, so the caller must hand it to an owner — a
    /// platform effect's result, which the program then owns — or the block
    /// leaks.
    pub fn into_raw(self) -> T {
        std::mem::ManuallyDrop::new(self).inner
    }
}

impl<T: CLHeap> Drop for CLOwned<T> {
    fn drop(&mut self) {
        self.inner.dec_rc();
    }
}

impl<T: CLHeap> Deref for CLOwned<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.inner
    }
}

// -- HostContext --

/// Initialization handle for platform DLLs — the runtime ↔ platform
/// bridge.
///
/// Exists solely to receive and store host callbacks at manifest time.
/// Platform authors declare a static instance (`static HOST: HostContext
/// = HostContext::new();`); the [`declare_platform!`] macro calls
/// [`init`](Self::init) automatically when the host invokes the
/// DLL's `cranelisp_platform_manifest` entry point.
///
/// # Why no centralised dispatch wrapper
///
/// `HostContext` does NOT expose a `dispatch()` method. Platform-fn
/// invocation reads the fn pointer from `SymbolTable.got()` indexed by
/// `ModuleEntry::Def.got_slot` (per Decision 0026, S66 amendment +
/// rollback `1dc57ae` — GOT is the single source of truth for callable
/// addresses) and calls through it directly. Adding a `dispatch`
/// wrapper would re-introduce a parallel call path (Principle 7
/// violation) without buying anything the per-entry GOT slot doesn't
/// already provide.
///
/// # Cross-thread invariants
///
/// `HostContext` is `Send + Sync` by auto-derivation (the only field,
/// `callbacks: AtomicPtr<HostCallbacks>`, is itself `Send + Sync`). BC
/// §5 invariant 5 holds: [`init`](Self::init) is called exactly once
/// per session by `int`; subsequent platform-fn calls observe the same
/// callbacks for the session's lifetime.
///
/// # Default — deliberately absent
///
/// Per audit F2 (S69) and design §8 (S71), `HostContext` does NOT
/// implement `Default`. The pre-S71 `impl Default for HostContext` was
/// an unannounced facade item with zero callers; deletion is a
/// source-move with no consumer cascade. Use [`new`](Self::new)
/// directly.
pub struct HostContext {
    callbacks: AtomicPtr<HostCallbacks>,
}

impl HostContext {
    /// Create a new uninitialized context.
    ///
    /// Note: `HostContext` intentionally does NOT implement `Default`
    /// per audit F2 / design §8 — Default's `Self::new()` body was an
    /// unannounced public-surface item with zero callers. Use `new()`
    /// directly.
    #[allow(clippy::new_without_default)]
    pub const fn new() -> Self {
        HostContext {
            callbacks: AtomicPtr::new(std::ptr::null_mut()),
        }
    }

    /// Initialize from host callbacks.
    ///
    /// Stores a leaked copy of the callbacks and sets the crate-global
    /// allocator used by `From<String> for CLString`.
    ///
    /// # Safety
    /// `callbacks` must point to a valid `HostCallbacks` struct.
    pub unsafe fn init(&self, callbacks: *const HostCallbacks) {
        let cb_copy = unsafe { Box::new(std::ptr::read(callbacks)) };
        let raw = Box::into_raw(cb_copy);
        self.callbacks.store(raw, Ordering::SeqCst);

        // Set the global allocator for CLString conversions.
        let alloc_fn = unsafe { (*raw).alloc };
        GLOBAL_ALLOC.store(alloc_fn as *mut (), Ordering::SeqCst);

        // Sprint 71: also set the global tagged-ADT allocator used by
        // CLAdt::<T>::construct(...). The host passes the real intrinsic
        // here (wired since Sprint 76); the `null_alloc_with_tag`
        // uninitialized-host fallback only stands in before any host has
        // called init.
        let alloc_with_tag_fn = unsafe { (*raw).alloc_with_tag };
        GLOBAL_ALLOC_WITH_TAG.store(alloc_with_tag_fn as *mut (), Ordering::SeqCst);

        let free_fn = unsafe { (*raw).free };
        GLOBAL_FREE.store(free_fn as *mut (), Ordering::SeqCst);

        let release_fn = unsafe { (*raw).release };
        GLOBAL_RELEASE.store(release_fn as *mut (), Ordering::SeqCst);
    }
}

// -- Owned descriptors (safe Rust types) --

/// Safe Rust descriptor for a platform function, converted from C-ABI.
///
/// The host-side typed form of [`PlatformFn`] — string fields are owned
/// `String`s, `scheduling_class` is the typed [`SchedulingClass`] enum
/// (lifted from the C-ABI `u32` via `SchedulingClass::from(u32)`),
/// `param_names` is an owned `Vec<String>`. Produced by
/// [`manifest_to_descriptors`] and consumed by the host's platform-load
/// path on `int` (which writes the descriptor into the per-platform
/// synthetic module's `SymbolTable` per spec §8.9.3).
///
/// # Auto-projection — `!Send + !Sync`
///
/// The raw `ptr: *const u8` field makes this struct `!Send + !Sync`, and no
/// wrapper changes that: `Arc<T>` is itself `Send` only when `T` is
/// `Send + Sync`. A caller that needs the data on another thread copies out
/// the owned fields it needs. The fn pointer is valid for the session (BC §5
/// invariant 6 — no DLL unloading mid-session).
///
/// # `#[non_exhaustive]`
///
/// Plain Rust struct (not crossing the C ABI; not layout-contract). The
/// standard facade convention applies — additional fields may be added
/// in a non-breaking source-evolution step.
#[non_exhaustive]
pub struct OwnedPlatformFnDescriptor {
    pub name: String,
    pub ptr: *const u8,
    pub param_count: usize,
    pub type_sig: String,
    pub docstring: String,
    pub param_names: Vec<String>,
    /// The conflict-domain axis the host keeps on `DefKind::PlatformEffect`,
    /// derived from [`concurrency`](Self::concurrency) via
    /// [`ConcurrencyDescriptor::nearest_scheduling_class`].
    pub scheduling_class: SchedulingClass,
    /// The per-effect concurrency contract lifted verbatim from the unified
    /// [`PlatformFn::concurrency`] by [`manifest_to_descriptors`]. Always
    /// populated under the single-ABI cutover (§6.8.0); the loader reads
    /// `concurrency.blocking == 0` to set `DefKind::PlatformEffect.poll_shape`.
    pub concurrency: ConcurrencyDescriptor,
}

/// Convert a C-ABI manifest into safe Rust descriptors.
///
/// The C-ABI → typed-Rust bridge: given a raw [`PlatformManifest`]
/// (already located in a loaded DLL by the caller), copies the
/// descriptor list into safe Rust shapes and returns
/// `(platform_name, platform_version, descriptors)`. The two leading
/// strings come from `PlatformManifest.name` / `PlatformManifest.version`
/// (each `(ptr, len)` pair lifted to an owned `String`); the descriptor
/// vector comes from `PlatformManifest.functions`.
///
/// # DLL lifecycle is not this crate's concern
///
/// Per `bounded-contexts.md` §5 — DLL lifecycle orchestration (`dlopen`
/// via `libloading::Library` retention) is `int`'s job; the
/// `cranelisp-platform` crate has no `libloading` dep and does not own
/// DLL handles. The DLL handle lands on the synthetic platform module's
/// `SymbolTable.dll: Option<D>` field per spec §8.9.3, keyed by
/// `symbol_tables["platform.<name>"]`; dropping the SymbolTable drops
/// the DLL.
///
/// `parse_type_sig` (the platform-fn type-signature lifter) and
/// `load_manifest` (the `libloading` open path) are NOT public surface
/// here. Per FIXME 0155 resolution, `parse_type_sig` lives `int`-side
/// because it requires `cranelisp-typecheck` vocabulary that platform
/// must not depend on (Principle 3); `load_manifest`'s DLL-handle
/// retention is `int`-side per the BC allocation.
///
/// # Safety
/// All pointers in the manifest must be valid and point to UTF-8 data.
///
/// # Errors
/// UTF-8 validation failures construct [`PlatformError::LoadFailed`]
/// with `ErrorLocation::unknown()`. The caller — `int::load_platform_dll`
/// — rewrites `dll` and `location` at the call site (using the
/// `(platform "name")` form's span) before surfacing via
/// `CranelispError::Platform`. Per Decision 0042 / FIXME 0104.
pub unsafe fn manifest_to_descriptors(
    manifest: &PlatformManifest,
) -> Result<(String, String, Vec<OwnedPlatformFnDescriptor>), PlatformError> {
    let utf8_err = |what: &str, e: std::str::Utf8Error| PlatformError::LoadFailed {
        dll: std::path::PathBuf::new(),
        cause: format!("invalid UTF-8 in {what}: {e}"),
        location: ErrorLocation::unknown(),
    };

    let name = unsafe {
        let bytes = std::slice::from_raw_parts(manifest.name, manifest.name_len);
        std::str::from_utf8(bytes)
            .map_err(|e| utf8_err("platform name", e))?
            .to_string()
    };
    let version = unsafe {
        let bytes = std::slice::from_raw_parts(manifest.version, manifest.version_len);
        std::str::from_utf8(bytes)
            .map_err(|e| utf8_err("platform version", e))?
            .to_string()
    };

    let functions =
        unsafe { std::slice::from_raw_parts(manifest.functions, manifest.function_count) };

    let mut descriptors = Vec::with_capacity(manifest.function_count);
    for func in functions {
        let func_name = unsafe {
            let bytes = std::slice::from_raw_parts(func.name, func.name_len);
            std::str::from_utf8(bytes)
                .map_err(|e| utf8_err("function name", e))?
                .to_string()
        };
        let func_type_sig = unsafe {
            let bytes = std::slice::from_raw_parts(func.type_sig, func.type_sig_len);
            std::str::from_utf8(bytes)
                .map_err(|e| utf8_err("function type_sig", e))?
                .to_string()
        };
        let func_docstring = unsafe {
            let bytes = std::slice::from_raw_parts(func.docstring, func.docstring_len);
            std::str::from_utf8(bytes)
                .map_err(|e| utf8_err("function docstring", e))?
                .to_string()
        };

        let mut param_names = Vec::with_capacity(func.param_name_count);
        if func.param_name_count > 0 {
            let name_ptrs =
                unsafe { std::slice::from_raw_parts(func.param_names, func.param_name_count) };
            let name_lens =
                unsafe { std::slice::from_raw_parts(func.param_name_lens, func.param_name_count) };
            for i in 0..func.param_name_count {
                let pname = unsafe {
                    let bytes = std::slice::from_raw_parts(name_ptrs[i], name_lens[i]);
                    std::str::from_utf8(bytes)
                        .map_err(|e| utf8_err(&format!("param name {i}"), e))?
                        .to_string()
                };
                param_names.push(pname);
            }
        }

        descriptors.push(OwnedPlatformFnDescriptor {
            name: func_name,
            ptr: func.ptr,
            param_count: func.param_count as usize,
            type_sig: func_type_sig,
            docstring: func_docstring,
            param_names,
            // Single-ABI cutover (§6.8.0): derive the conflict-domain class from
            // the unified descriptor; carry the descriptor verbatim.
            scheduling_class: func.concurrency.nearest_scheduling_class(),
            concurrency: func.concurrency,
        });
    }

    Ok((name, version, descriptors))
}

// ---------------------------------------------------------------------
// Decision 24 — consuming capture-RC protocol (Sprint 59 Workstream C-i).
//
// These tests verify that `into_owned_consuming` preserves the caller's
// transferred-reference contract: one caller-transfer in, one CLOwned::drop
// dec out, net zero. `own()` vs `into_owned_consuming()` differ by whether
// they inc for the capture (former) or take the caller's transferred ref
// directly (latter). Regression guard for `design/platform/platform-dlls.md` §4.
// ---------------------------------------------------------------------

#[cfg(test)]
mod tests;
