# Heap layout owners

**Owner:** `design`, narrow-deployed to the primitives + intrinsics surface.

**Status:** built, under the user-approved rows R10-9 and R10-10 of the
retired S124 API packet (Part B; recoverable from Git at `d4e930a7`) and row
SL-1. §2 is the intrinsics listing.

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

- **The ADT and closure layouts belong to `alloc`.** `alloc` already builds
  the ADT layout for host-built values: `cranelisp_alloc_with_tag` must
  produce what an emitted constructor produces. Under row SR-3 a platform
  calls it with a field count of zero for a field-less constructor of a type
  its schema holds as blocks, and it builds a header and a tag. BC §4b
  invariant 2 names the allocator module as a layout owner. A new module would
  add a home without a distinct invariant. Rejected:
  - *`drop`*. It reads layouts in order to tear them down, so publishing
    representation from it would put the public face in the teardown module.
  - *`cranelisp-types`*. BC §4b places representation in intrinsics; types
    holds only the header and the IO glue facts.
- **The form is the `HeapString` form:** a `#[repr(C)]` struct whose
  associated constants are derived with `offset_of!` and locked with
  `const _: () = assert!(…)`. The integer types are the ones the backend
  addresses with. The fields are public. An explicit ABI layout is the
  `#[non_exhaustive]` exception, and a private field that is never read would
  fail the zero-warning gate.
- **The IVar cell and `TraceCall` stay private to their modules.** Each has one
  owner and no reader outside it. BC §4b invariant 2's text lists only the
  allocator, string and vector modules, so `arch` words it as "one defining
  module per layout".

## 2. The constant list (R10-9, intrinsics' half)

**In `cranelisp_intrinsics::alloc`:**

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

**In `cranelisp_intrinsics::vec_runtime`:** `pub const PAYLOAD_SIZE: usize`
(24), and the three offsets below.

- **The String layout is not on the public surface**
  ([row SL-1](../arch/interfaces.md#the-string-layout-made-private-row-sl-1)).
  `HeapString`, its fields, its offsets and `payload_size` are `pub(crate)`,
  and `heap_string` is their one reader.
- **The Vec offsets:** `vec_runtime::{LEN_OFFSET, CAP_OFFSET,
  DATA_PTR_OFFSET}` (`usize`). Their readers outside this crate are the
  backend and the binary; primitives reaches Vecs only through
  `vec_runtime`'s functions, and its own source guard (`string/tests.rs`)
  asserts that it names none of the offsets. The backend converts them to
  `i32` from these constants in a constant context; it does not restate them
  (R10-10).
- **No root re-export.** Each constant has one path, through its module.
- **The approved consumer edges.** Backend → `alloc::{HeapAdt, HeapClosure}`
  and all four Vec constants; root → `alloc::{HeapAdt, HeapClosure}` and the
  Vec length and data-pointer offsets; primitives → `alloc::HeapAdt`. No
  primitives edge to the Vec offsets is approved or needed. The backend
  defines no layout of its own.

## 3. Interior convergence

Inside this crate every other module derives its offsets from the owners:

- `trace.rs`, `trace_format.rs` and `io.rs` take ADT offsets, the `TraceCall`
  and IO node fields included, from `HeapAdt`.
- `drop.rs` takes its ADT offsets from `HeapAdt`, and `drop.rs`, `io.rs` and
  `ivar.rs` take closure offsets from `HeapClosure`. A module may keep a
  private alias in the integer type it addresses with, derived from the
  owner's constant.
- `ivar.rs`'s RC offset is `HeapHeader::RC_OFFSET`. Its cell offsets stay
  private.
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
