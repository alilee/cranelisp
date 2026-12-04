# The published Import catalog

Owner: `/design` (intrinsics). The design of `intrinsics_table()` — this crate's
published flat catalog of backend-emitted-call targets
([intrinsics bounded context](../arch/bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics), invariant 11). Implemented at
`crates/cranelisp-intrinsics/src/catalog.rs`.

**Status.** §2's register classes are row
[B18](../arch/interfaces.md#the-typed-intrinsics-batch-row-b18)'s part 3 and,
with rows B18 and TR-2's row-set changes and
[row TR-3](../arch/interfaces.md#the-swap-owns-the-sites-buffers-row-tr-3)'s
sixth swap parameter, are in the uncommitted tree (read 2026-12-01). Not yet
built: [row PN-1](../arch/interfaces.md#the-panic-entry-removed-row-pn-1)'s
removal of `runtime/panic` (§3).

## 1. Purpose

The catalog makes the crate self-describing so the single JIT-setup boundary
derives its whole symbol set from one source per owner: GOT data symbols from
`symbol_tables`, and intrinsic Import targets from here. No consumer names a
`cranelisp_intrinsics::*` Rust path to find a target, so the three resolution
points of §4 cannot diverge on the set.

## 2. Shape

`pub fn intrinsics_table() -> &'static [IntrinsicEntry]` — a function returning a
`'static` slice literal, **not** a `pub static`. `IntrinsicEntry` carries a raw
`*const u8`, so a `pub static` of them would require an `unsafe impl Sync`,
while a function handing out a shared `&'static` needs none. Consumers iterate;
no keyed lookup is needed at any resolution point, because all of them register
every entry unconditionally.

`IntrinsicEntry` fields (row B18):

| Field | Role |
|---|---|
| `name: &'static str` | the emitted-call ABI string — the catalog key and the load-bearing agreement of §5 |
| `ptr: *const u8` | the registered function pointer |
| `params: &'static [AbiClass]` | each parameter's register class, in order |
| `result: Option<AbiClass>` | the result's register class, or none |

`AbiClass` is the closed sum `Word`, `Float`, `Bool`: a 64-bit integer
register, a 64-bit float register, and a truth value in an integer register.
The arity and the return flag are the slice's length and the option, so they
are not kept beside the classes
([Principle 07](../arch/principles/07-single-source-of-truth.md)). The sum is
not `#[non_exhaustive]`: the backend's exhaustive match on it is the safety
contract.

**The signature is register classes, not a `cranelisp-types` type.** Invariant
10 forbids type names at this surface. What the backend needs to declare a
call is where each value travels, and every value crosses in one register;
what a word means is stated by the entry's Rust signature, which the backend
does not read.

### 2.1 The classes are derived from the function's type

- **Each row is written once.** It gives the name, the function path and the
  function's `extern "C"` pointer type. A crate-private row constructor casts
  the function to that type and derives `params` and `result` from it.
  Casting a function item to a pointer type with any other signature does not
  compile, so the type cannot disagree with the function, and the classes
  cannot disagree with the type.
- **A crate-private trait gives each admitted parameter type its class**, and
  a type with no implementation does not compile in a row:
  - `Word`: `i64`, `usize`, raw pointers, `NonNull<T>`, function pointers such
    as `ElemFn`, and the crate's `#[repr(transparent)]` word types — `Owned`,
    `Borrowed<'_>`, `SavedGot` and `TraceForm`;
  - `Float`: `f64`;
  - `Bool`: `bool`.

  A narrower integer has no class and must not compile.
- **The result** is `None` for `()` and `!`, and the parameter class of any
  admitted type otherwise.
- **The derivation is implemented once per arity** up to the largest in the
  catalog, which row TR-3 makes six (the swap entry, with `originals`). The
  classes are
  associated constants, so the table stays a promoted `'static` slice.
- **A row whose function takes a borrow** casts to the pointer type with the
  borrow's lifetime written `'static`, for example
  `extern "C" fn(Borrowed<'static>, NonNull<DisplayDescriptor>)`. A function
  generic in a lifetime coerces to that instance; the class is the same for
  every lifetime, and the cast does not change the entry.
- **`Owned` crosses the C ABI as its word in every profile.** It is
  `#[repr(transparent)]` over `i64`, and its debug-only `Drop` changes who
  releases the value, not how it is passed. A compile-time layout assertion
  beside the class trait pins size and alignment; a debug build in which an
  entry drops an `Owned` it was handed aborts with the leak message, which is
  the drop bomb doing its job. If a lint or a profile difference appears, row
  B18 returns to `arch`, as the row states.
- **Detection proof:** compile-fail cells in the catalog's module tests plant
  rows that disagree on arity, on a class (an `i32` parameter, an `f32`
  parameter) and on the result, and each must be refused. A matched control
  per class must compile. A module row pins the derived classes of one entry
  per class combination in use.

### 2.2 Address-only rows: the runtime poll leaf

`runtime/sleep_pollfn` is not a call target. The backend takes its address
with `func_addr` and stores it as a poll node's `code_ptr`. The trampoline
calls it through `PollFn`, whose return is the 32-bit `repr(i32)` `Poll`. Its
row exists for two reasons. JIT construction and the cache-hit load must
register its pointer under its name (§4). The backend also needs a Cranelift
`Import` declaration to take the address from.

- **The row is built by a second crate-private constructor, the poll-leaf
  row.** It accepts a function only through a cast to
  `cranelisp_platform::PollFn`: the leaf must have exactly the ABI that
  `io.rs::await_poll_node` transmutes its `code_ptr` to.
- **Its classes are a fixed constant of that constructor: three `Word`
  parameters and a `Word` result.** This is the uniform-word declaration that
  the address is taken from. It does not describe a call ABI: the `Poll`
  return is not a word. §4's promise is therefore scoped to call-target rows,
  and `AbiClass` gains no address-only variant (row B18).
- **The general derivation stays strict.** `Poll` has no class. Admitting it
  would make a narrow return look like a word, and an emitted call would read
  the upper bits of the return register, which are undefined.
- **Invariant, asserted with a named falsifier: emitted code never calls a
  poll-leaf row.** The falsifier is an emitted `call` whose callee is the
  `FuncId` of `runtime/sleep_pollfn`, or a CLIF dump of a `sleep` lowering
  that shows one. It becomes structural when the backend takes this row's
  `FuncId` from the catalog declaration as an address-only handle; that change
  is `design`(backend)'s.
- **Rejected:** changing the leaf's signature (the trampoline's `PollFn` fixes
  it); removing the row (a second roster would be needed, which Principle 07
  forbids); a public field marking a row as address-only (a public change for
  one row whose misuse has a named falsifier; reopen with `arch` if a second
  address-only row appears).

## 3. Contents

The entries are this crate's backend-emitted-call targets, each naming an
in-crate Rust path. **The inventory lives in source, pinned by the closed-set
guard `crates/cranelisp-intrinsics/src/catalog/tests.rs::name_set_is_exactly_the_expected_names`**
— do not keep a second copy here.

The S126 rows change the set in the change-set that changes each entry, with
the guard's expected list in the same change-set:

- **Row PN-1:** `runtime/panic` leaves, built last.
- **Row B18:** the trace family becomes the begin, swap and restore bracket,
  `cranelisp_trace_enter`, four param, four exit and four collect entries, and
  the five field readers; `cranelisp_trace_format` and the untyped exit and
  collect leave. The Vec copy and drop entries split into scalar and counted
  entries under new export names.
- **Row TR-2:** `cranelisp_trace_begin` joins.
- **Row TR-3:** no name changes; the swap row's type gains `*mut *const u8`
  for `originals`.

Deliberately excluded:

- **The int-owned externs that physically live in `src/`** — currently the
  host-promised `discover-tests`, which must name `Code` and so cannot live
  here. Int registers it directly through `Jit::define_symbol`.
- **Primitives**, which are GOT-dispatched through `PRIMITIVES_TABLE` and never
  `JITBuilder::symbol`-registered (invariant 9).
- **Rust-path operations with no emitter**, such as
  `heap_string::read_string_as_str`, the Vec-of-String pair and
  `panic::install_trap_handlers`. A row
  is admitted only with an emitting site and a module test
  ([Principle 08](../arch/principles/08-no-interim-implementations.md)).

## 4. Consumer contract

Three resolution points, none of them at codegen:

1. **Backend JIT construct** — `JITBuilder::symbol(e.name, e.ptr)` per entry, and
   `declare_intrinsics_generic` builds each Cranelift `Import` declaration from
   `params` and `result`: `Word` is `I64`, `Float` is `F64`, and `Bool` is the
   integer type a Rust `bool` is passed in.
2. **Int cache-hit load** — `Linker::register_symbol(e.name, e.ptr)` per entry.
3. **`--link`** — no code reads the catalog; the linker resolves the same `name`
   strings against the `cranelisp-intrinsics` archive.

From this crate's side the contract is: the table is iterable, every `name` is
the exact emitted-call ABI string, every `ptr` is a valid function address for
the process lifetime, and `params` and `result` exactly describe the entry's
register use, by construction (§2.1). That promise covers call-target rows.
The address-only poll-leaf row is governed by §2.2.

**A `Bool` argument must be 0 or 1.** A Rust `bool` with any other bit pattern
is undefined behaviour, so the emitting site produces it from a comparison,
never by truncating a word (row B18). That obligation is the backend's.

## 5. The ABI name agreement

Three independent things must agree on each entry's string: the per-module
extern's `#[export_name]`/`#[no_mangle]` attribute (the archive symbol), the
catalog's `name` (the JIT / cache-hit registration name), and the name the
backend emits its `Import` against (driven by the catalog).

Authoring a catalog row must **not** touch the per-module export attributes or
`pub` paths: the table references the same functions and republishes their
already-established names. A typo in a `name` is an unresolved-symbol failure at
JIT finalize or link time, not a compile error, which is why the closed-set
guard compares literal strings.

## 6. One half of the backend import roster

The compiler's by-name import surface has two halves, and conflating them is the
recurring error:

| Half | What it holds | Home | Closure |
|---|---|---|---|
| **Runtime targets** | this catalog's rows, emitted as `Linkage::Import` | `cranelisp-intrinsics` | **measured**: the §3 closed-set guard fails on a silent addition |
| **Slot-less generic user callables** | `bind`, `race`, `select` — host-promised, mounted in the synthetic `primitives` module by `src/bootstrap.rs`, backend-intercepted by name | `src/` | **measured**: `src/bootstrap.rs::bootstrap_generic_uniform_body_roster_is_closed` fails on an added or reclassified member |

Each catalog row also carries **declared representation dependencies**: facts
about the layouts it reads (the uniform value word, the IO node tag
discipline, the closure drop-glue offset, the `Result` tag order, the Vec
header offsets). Those
constants are intrinsics-owned and structurally pinned by
`const _: () = assert!(…)` layout locks, so recording a dependency is a
citation, not a new guard.

**`vec-len` belongs to neither half.** It is an inline primitive declaration
that backend lowers to one length-word load; it has no runtime target and no
by-name import. A `vec-len` row here is a `/review` reject.

## 7. Cross-references

- [intrinsics bounded context](../arch/bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics), invariants 9, 10 and 11 — Import dispatch,
  the surface's type rules, and the catalog obligation.
- [primitives bounded context](../arch/bounded-contexts.md#4a-primitives-cratescranelisp-primitives),
  invariant 3 and "Rejected shapes" — the precedent this applies to intrinsics.
- [`ownership-and-disposal.md`](ownership-and-disposal.md) §9 — deriving the
  hand-written extern shims from this catalog is a triggered extension.
