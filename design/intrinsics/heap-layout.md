# Heap layout owners

**Owner:** `design`, narrow-deployed to the primitives + intrinsics surface.

**Status:** in source since `da459feb` (read 2026-11-22). This document is
intrinsics' half of row R10-9 of the retired S124 API packet
(Part B; recoverable from Git at `d4e930a7`), approved by the user on 2026-11-17; §2 is its intrinsics listing. §2
also carries row R10-10, approved on 2026-11-17: the Vec offset readers that
R10-9's deletion of the backend `HeapVec` leaves. R10-9 supersedes S123 row
R10-6.

**Authority:** [BC §4b](../arch/bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics)
invariants 2 (representation containment) and 5 (closures embed their drop
glue); the R10-9 position that intrinsics owns these layouts and the backend
reads its constants, as primitives already does for strings; R10-10, which
extends that to the Vec offsets for the backend and the binary.

---

## 1. One defining module per layout

**Rule.** Each runtime heap layout is defined once, in its owning module. Every
other reader, in this crate, the backend, primitives or the binary, reads that
module's constants and writes no offset of its own.

| Layout | Words | Owner | Readers |
|---|---|---|---|
| Header | `alloc_size`, `rc` | `cranelisp_types::HeapHeader` | everything below |
| String | header, `len`, bytes | `heap_string::HeapString`, `pub(crate)` under row SL-1 (§2) | `heap_string` only; every other reader, in this crate, primitives, the backend, the platform or the binary, goes through its functions (`alloc_string`, `read_string_as_str`), never its offsets |
| Vec | header, `len`, `cap`, `data_ptr`; separate buffer | `vec_runtime` | `drop`, `io`, `trace_format`, the backend, the binary's display and test runner; primitives only through `vec_runtime`'s functions, never its offsets |
| Data-constructor ADT | header, `tag`, fields; none for a field-less constructor of a type held as blocks | `alloc::HeapAdt` (§2) | `alloc_with_tag`, `drop`, `io` (IO nodes have this shape), `trace`, `trace_format`, the backend, primitives' marshalling, the binary's display, test runner and macro marshalling |
| Closure | header, `code_ptr`, `drop_glue_ptr`, captures | `alloc::HeapClosure` (§2) | `drop`, `ivar`, `io`, the backend, the binary's test runner |
| IVar cell | header, `state`, `value`, `thunk` | `ivar`, private | `ivar` only |
| `TraceCall` | an ADT with five fields | `trace`, derived from `HeapAdt::field_offset` | `trace` only |

- **The ADT and closure layouts belong to `alloc`.** `alloc` already builds the
  ADT layout for host-built values: `cranelisp_alloc_with_tag` must produce
  what an emitted constructor produces. Under row SR-3 a platform calls it
  with a field count of zero for a field-less constructor of a type its schema
  holds as blocks, and it builds a header and a tag. Its rustdoc's statement
  that a field-less constructor is never built through it is stale. BC §4b invariant 2 names the allocator
  module as a layout owner. A new module would add a home without a distinct
  invariant. Rejected:
  - *`drop`*, which holds the ADT offsets and the closure drop-glue offset
    informally today. It reads layouts in order to tear them down, so
    publishing representation from it would put the public face in the
    teardown module.
  - *`cranelisp-types`*. BC §4b places representation in intrinsics; types
    holds only the header and the IO glue facts.
- **The form is the `HeapString` form:** a `#[repr(C)]` struct whose
  associated constants are derived with `offset_of!` and locked with
  `const _: () = assert!(…)`. The names and integer types match the backend's
  current items, so the backend's deletion is mechanical. The fields are
  public. An explicit ABI layout is the `#[non_exhaustive]` exception, and a
  private field that is never read would fail the zero-warning gate.
- **The IVar cell and `TraceCall` stay private to their modules.** Each has one
  owner and no reader outside it. BC §4b invariant 2's text lists only the
  allocator, string and vector modules, so `arch` words it as "one defining
  module per layout".

## 2. The constant list (R10-9, intrinsics' half)

**Added to `cranelisp_intrinsics::alloc`:**

| Item | Value |
|---|---|
| `#[repr(C)] pub struct HeapAdt { pub header: HeapHeader, pub tag: i64 }` | — |
| `HeapAdt::TAG_OFFSET: i32` | 16 |
| `HeapAdt::FIELDS_START: usize` | 24 |
| `const fn HeapAdt::field_offset(i: usize) -> i32` | 24 + 8i |
| `const fn HeapAdt::payload_size(field_count: usize) -> usize` | 8 + 8n |
| `#[repr(C)] pub struct HeapClosure { pub header: HeapHeader, pub code_ptr: i64, pub drop_glue_ptr: i64 }` | — |
| `HeapClosure::CODE_PTR_OFFSET: i32` | 16 |
| `HeapClosure::DROP_GLUE_PTR_OFFSET: i32` | 24 |
| `HeapClosure::CAPTURES_START: usize` | 32 |
| `const fn HeapClosure::capture_offset(i: usize) -> i32` | 32 + 8i |
| `const fn HeapClosure::payload_size(capture_count: usize) -> usize` | 16 + 8n |

**Added to `cranelisp_intrinsics::vec_runtime`:** `pub const PAYLOAD_SIZE:
usize` (24). It replaces the private `VEC_PAYLOAD_SIZE` and is the backend's
replacement for `HeapVec::payload_size`.

- **The String layout leaves the public surface (row SL-1).**
  [Row SL-1](../arch/interfaces.md#the-string-layout-made-private-row-sl-1)
  makes `HeapString`, its fields `header` and `len`, `LEN_OFFSET`,
  `DATA_OFFSET` and `payload_size` `pub(crate)`; values and layout do not
  change. It follows the
  [String read edge](../arch/interfaces.md#the-string-read-edge), after which
  primitives names none of them. The two offsets' rustdoc, which calls them a
  public layout ABI read by primitives, is restated to name `heap_string` as
  the one reader, and the crate-level primitives paragraph drops them. In
  the uncommitted tree (read 2026-12-01: `heap_string.rs` declares
  `pub(crate) struct HeapString`).
- **Unchanged in value and signature:** `vec_runtime::{LEN_OFFSET,
  CAP_OFFSET, DATA_PTR_OFFSET}` (`usize`). Outside
  this crate, no source names the three Vec constants at `4b58ab93`;
  primitives reaches Vecs only through `vec_runtime`'s functions, and its own
  source guard (`string/tests.rs`) asserts that it names none of the offsets.
  The backend converts the Vec offsets to `i32` from these constants in a
  constant context; it does not restate them (R10-10).
- **Rustdoc corrected (R10-10).** Each of the three Vec constants' rustdoc
  names its real outside readers, the backend and the binary, in place of
  the claim that primitives reads it. The crate-level rustdoc's primitives
  paragraph is corrected with it: it lists the Vec offsets among the
  heap-layout constants primitives reads, which is equally false. This is a
  documentation change only and has no `public-api.txt` effect.
- **Removed from the public surface by R10-9:** nothing. No root re-export is
  added, as for the Vec constants.
- **Expected `public-api.txt` effect, intrinsics:** about +33 lines in the
  current format, counting the seven auto-trait rows each struct prints:
  `HeapAdt` 15, `HeapClosure` 17, `PAYLOAD_SIZE` 1; about +19 in K11-a's
  format. The regenerated diff is the exact figure.
- **The consumer edges the row approves.** Backend → `alloc::{HeapAdt,
  HeapClosure}` and `vec_runtime::PAYLOAD_SIZE`; root → `alloc::HeapAdt`
  (`src/display.rs`, `src/session_v4/test_runner/run.rs`, `src/marshal.rs`) and
  `alloc::HeapClosure` (`src/session_v4/test_runner.rs`, which writes the
  closure layout as literals today); primitives → `alloc::HeapAdt`
  (`marshal.rs`). Each crate already depends on intrinsics.
- **The Vec offset edges (R10-10).** Backend → `vec_runtime::{LEN_OFFSET,
  CAP_OFFSET, DATA_PTR_OFFSET}` (`heap.rs`, for `compiler/vec_codegen.rs`),
  replacing `HeapVec`'s copies; root → `vec_runtime::{LEN_OFFSET,
  DATA_PTR_OFFSET}` (`src/display.rs`, replacing `HeapVec`'s copies, and
  `src/session_v4/test_runner.rs`, replacing its literal 16 and 32). No
  primitives edge to them is approved or needed.
- **The backend's half is `design`(backend)'s:** deleting `HeapAdt`,
  `HeapClosure` and `HeapVec` from `heap.rs`. R10-9 supersedes R10-6, so the
  backend `HeapClosure` is deleted, not narrowed.

## 3. Interior convergence

These changes land in the same change-set as §2 and have no public effect:

- `trace.rs` and `trace_format.rs`: the local payload and field offsets, and the
  `TraceCall` field offsets, derive from `HeapAdt`.
- `drop.rs`: its ADT offsets derive from `HeapAdt`, and
  `CLOSURE_DROP_GLUE_OFFSET` is deleted in favour of `HeapClosure`.
- `io.rs`: its tag and field offsets derive from `HeapAdt::field_offset`; its
  closure code-pointer and environment offsets come from `HeapClosure`; its
  local Vec length and data-pointer copies are deleted in favour of
  `vec_runtime`.
- `ivar.rs`: its closure code-pointer offset comes from `HeapClosure` and its
  RC offset from `HeapHeader::RC_OFFSET`. Its cell offsets stay private.
- `alloc.rs`: `cranelisp_alloc_with_tag` writes through `HeapAdt`.

## 4. Assurance

- **Values agree structurally.** The owner's constant locks fix each value,
  and each reader holds a name, not a number.
- **One definition is measured.** A crate-wide census fails on a layout offset
  constant defined outside its owner
  (`crates/cranelisp-intrinsics/src/alloc/tests.rs::no_layout_offset_is_defined_outside_its_owner`).
  Its detection proof is a planted definition the census rejects
  (`crates/cranelisp-intrinsics/src/alloc/tests.rs::the_layout_census_rejects_a_planted_offset`),
  with a clean control
  (`crates/cranelisp-intrinsics/src/alloc/tests.rs::the_layout_census_accepts_derived_and_owned_definitions`).
- **Residual, asserted with a named falsifier:** an offset written inline as a
  literal evades a census of named constants. *Falsifier:* a `heap_access`
  call or pointer addition with a literal 16, 24 or 32 against an ADT, closure
  or Vec base.
- **Outside this crate.** The backend defines no copy. The binary's test
  runner and macro marshaller read `HeapAdt` and `vec_runtime`; the
  marshaller's tests `cell_offsets_are_the_heap_adt_layout` and
  `marshalled_cells_have_the_heap_adt_layout` (in `src/marshal.rs`) pin it to
  the owner. Primitives builds and reads its ADT nodes in one module on
  `HeapAdt` (R10-9's edge), and its own census confines memory addressing to
  that module ([primitives design §2.4](../primitives/primitives.md#24-typed-abi-boundary)).

## 5. Order

- The migration is callee first: this crate's additions and §3, then the
  backend's deletion and the binary's readers.
- No layout value changes, so emission and the golden corpus are unaffected,
  and the change-set may sit anywhere relative to the concreteness chain.
  It lands before K11-a.
