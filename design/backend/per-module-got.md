# Per-module GOT

> **Owner**: `design` (backend). **Status**: implemented; this is the standing
> record of the emitted shape and of *why* it is that shape. §5, where the
> symbol's name comes from, is built in this crate (S130, uncommitted); the
> binary's step of the same row is not.
>
> Authoritative on Decision 23's two-GOT model as the backend emits it. The
> boundary statement is `design/arch/bounded-contexts.md` §3 invariant 6; the
> per-module GOT table itself (`GotTable`, slot bounds, atomic slots) belongs to
> `cranelisp-types`. Read alongside `compile-to-module.md` §5.

## 1. The constraint: ADRP cannot reach a heap-allocated table

On aarch64, a PIC `global_value(DataId)` lowers to ADRP+LDR with ±4GB of reach.
A live GOT table is heap-allocated and may sit further than that from loaded
object code, so codegen cannot address the table directly. Everything below
follows from working around that, which is why the shape looks indirect.

## 2. The emitted shape — one load, two resolvers

**The symbol `__cranelisp_got_{M}` IS the slab base.** Not a pointer cell
holding the base; the address of the symbol is the address of the slab. That
collapses what was once a two-load sequence into one, and — because both modes
resolve the *same* data-symbol reference — it is what makes the CLIF
mode-agnostic.

The call sequence at every GOT-indirect site:

```
slab_base = global_value(__cranelisp_got_{M})   # the slab's address
slot_addr = slab_base + slot * 8
fn_ptr    = load(slot_addr)
call_indirect(fn_ptr)
```

On aarch64 that is ADRP+LDR (materialising the slab address through the
system's own GOT-load relocation) + LDR (the slot) + BLR. The backend emits
this identically in both modes; it does not know which `Module` impl will
resolve the symbol.

| Mode | Resolver |
|---|---|
| JIT | The symbol is registered with the JIT builder at the module's live `got().base_ptr()`, so the `Linkage::Import` data reference resolves straight to the slab. |
| Object | `CodeFinalizer::define_module_got_data` defines the symbol as `Linkage::Export` data of `slot_count * 8` bytes with function-address relocation initialisers at offset `slot * 8`. The system linker (`--link`) or the in-process cache `Linker` materialises them at load. |

Decision 36's bare names make the object-mode initialisers safe: they point at
intra-`.o` `Linkage::Local` function symbols, which cannot collide across
objects.

**Object mode must use regular `__DATA`, never `__bss`.** macOS `ld` segfaults
on a `.o` carrying relocations in an `S_ZEROFILL` section — BSS has no file
content for the linker to patch, so the bytes must land in `__DATA,__data`.
Define the symbol with explicit zero bytes; a zero-init definition produces the
wrong section affinity. This is a live trap, not history: the failure is a
linker crash, not a diagnosable error.

## 3. Mutability

- **The slab is immovable.** Its base is fixed once — at module build in JIT
  mode, at load in object mode — because finalized machine code has baked the
  address. Movement would dangle it.
- **Slot contents are mutable.** Slots are atomic pointers, swapped on REPL
  redefinition so every existing caller picks up the new target through the same
  indirection. This is what buys redefinition of object-loaded functions.
- Only contents mutate. Nothing rewrites the slab's address.

## 4. Consequences worth knowing

- A cached or linked function is still redefinable, because callers reach it
  through the slot rather than a relocation against its symbol.
- An AOT release mode can fold the base materialisation away when the slab base
  is a link-time constant, reducing dispatch to one absolute-address load. Not
  done, and not scheduled.
- Parallel codegen needs no coordination: slot *indices* are assigned before any
  codegen runs, so workers only write disjoint contents.

## 5. Where the symbol's name comes from (row GS-1)

**Built in this crate on 2026-12-16 (S130, uncommitted); read in source the same
day.** The binary's step follows, and the workspace builds after it. The
contract is
[row GS-1](../arch/interfaces.md#a-table-names-its-own-got-symbol-row-gs-1):
a module's table answers its own GOT symbol, and no function answers one for a
path. This section is the backend's part. It adds no public line.

**Why the path is not enough.** A root module may be named `platform-x` or
`platform_x`, and the old mint gave each the export of a platform (`hx`, `_x`).
No source module lies under `platform.`: the user ruled on 2026-12-16 that
"platform is an illegal name for a module" (language §8.1.2). The mechanism
does not depend on that refusal. The table answers for whatever path it has.

### 5.1 The sites

Seven production sites name a GOT symbol. Each holds the symbol-table map the
table is in, or the table itself.

| Site | Module it names | What it holds |
|---|---|---|
| `compiler/apply.rs::compile_moded_family_target_call`, a selected overload arm | the arm's owner | the context's map; it has just read the slot from that table |
| `compiler/apply.rs::compile_direct_call`, every other slotted call, slotted extern primitives and blocking platform effects included | the callee's storage module | the context's map; the keyed fetch has succeeded |
| `compiler/apply.rs::compile_poll_effect`, the poll function's load | the effect's platform | the context's map, as above |
| `compiler/control_flow/fn_as_value.rs::emit_got_slot_call`, a function value's wrapper | the target's module, which may be the compiling module | the context's map |
| `compiler/trace_codegen.rs::compile_trace`, one swap per covered module | the covered module | the context's map; discovery has refused a module with no table |
| `jit.rs::Jit::new`, the registration | every module in the map | the table itself, from the iterator |
| `crates/cranelisp-backend/src/lib.rs::emit_module_got_data`, a module's own definition | the compiling module | the table's guard |

- **No site holds only a path.** The first five pass a path inside the
  function, and the context beside it has the map.
- **An extern primitive has no site of its own.** A slotted one takes the
  direct call. A host-promised one is imported by its function name and
  touches no GOT. `compiler/extern_call.rs` names the symbol only in a test.
- **The release unit names no GOT**
  ([platform releases](platform-releases.md)).
- **The cache linker reads symbols, not modules.** `cache/linker.rs`
  recognises a GOT atom by the prefix `__cranelisp_got_`, so that an object's
  own slab never shadows the live one. The prefix is part of the contract
  between the mint and the linker.

### 5.2 The mechanism

- **One reader serves the five codegen sites**,
  `CompileContext::import_module_got`. It takes a module and a span, reads the
  table in the context's map, and returns the module's GOT as an imported data
  symbol. It releases the table's guard before anything is emitted.
- **A missing table is a codegen error at the span, naming the module.** The
  reader never falls back to the path. A correct build does not reach the
  error, because each site has read the same table already.
- **`Jit::new` asks the table the iterator yields.** It binds that answer to
  that table's base, so the name and the address come from one value.
- **The object definition reads the symbol under the guard it already
  holds**, with the slot count. `CodeFinalizer::define_module_got_data` takes
  it as a string; that is a published line, and changing it would return to
  `arch`.

Definition and reference agree because both ask one table.

**Two facts this relies on.**

- *A clone or staged copy of a table answers the same symbol.* Copies share
  the GOT through its `Arc`, and the symbol sits in the GOT's static backing.
- *A table decoded from a cache sidecar answers its path's escape*, because
  decoding gives it a fresh heap GOT. That is right for every cached module:
  neither `primitives` nor a loaded platform is cached. *Asserted; falsifier:*
  a sidecar written for either.

### 5.3 The cache step

`CACHE_SCHEMA_VERSION` went from 47 to 48 with this change. The serialised
shape is unchanged. A cached object's imports and its own definition are symbol
names, and an old object can hold one that no table answers ([module caching §14.2](module-caching.md#142-cache_schema_version-ownership)).

- **What changed name:** a source module whose path begins `platform` followed
  by a character that is not ASCII alphanumeric. Of the names the language
  admits, those are root modules such as `platform-x` and `platform_x`. Their
  importers' objects hold the old name too.
- **Shared with binary band §7.4** ([int design](../int/s130-src-defects.md#74-follow-up-a-platform-is-recognised-by-the-session-px1)),
  as far as that section still builds, on one condition: it lands in GS-1's
  binary step. The binary does not
  compile between the types step and that step, so no binary can write a
  version-48 record that lacks either change.
- **If §7.4 lands after GS-1's binary step has built, it takes its own step.**
  A binary has by then written version-48 records without §7.4's member.
  `BUILD_ID` does not separate two uncommitted builds of one commit.

### 5.4 Order

Types, primitives, backend, binary. The first three are built. The binary's two
sites still call the removed function, so the workspace does not build until
its step lands.

### 5.5 Module rows

In source: rows 1, 2 and 5 in
`crates/cranelisp-backend/src/compiler/context/module_got_tests.rs`, row 3 in
the JIT tests, and row 4 in the module assembly and cache linker tests. `dev`
reports 675 of 675 crate tests passing on 2026-12-16.

Rows 1 and 4 use tables at `platform.a_b` and `platform.a.b`. No source program
can spell such a module. They are rows over the mint and its readers, which are
total over paths, and they pin the collision the old mint produced.

A *static-backed* table below is one built over a leaked slab with a symbol
that differs from its path's escape, for example path `platform.x` with
`__cranelisp_got_platform_x`.

1. **Two modules stay apart.** A unit calls `platform.a_b/f`, which
   answers 3, and `platform.a.b/g`, which answers 40. Compiled to an object, it
   imports two GOT symbols, each its own table's answer. Compiled through
   `Jit::new` and run, it returns 43.
2. **Every codegen site takes the table's answer.** Table-driven over an
   overload arm, a direct call, a poll effect, a function value and a trace
   swap, each against a static-backed table: the object imports the given
   symbol and does not import the path's escape. The same five against a heap
   table import the escape. That is the negative leg.
3. **The JIT binds name and base from one table.** With one static-backed and
   one heap table in the map, the address of each table's symbol is that
   table's base (`jit_new_registers_platform_effect_and_got_symbols`).
4. **A module defines its own answer, and the loader knows it.** The object of
   `platform.a_b` exports that table's symbol and no other GOT symbol. Loaded
   in a `Linker` with the live base registered, the symbol resolves to the live
   base and the object's atom is not recorded as a definition. A second leg
   compiles a static-backed table's module and expects the given symbol. No
   production object is emitted for one; the leg shows that the definition asks
   the table.
5. **No table, no symbol.** The reader, asked for a module absent from the
   map, returns an error at the span that names the module, and declares no
   data symbol.

**Detection proofs**, each planted, caught and reverted by `dev`. No row could
run red first, because the crate did not compile until the sites moved.

| Fault | Fails |
|---|---|
| The types mint's `platform.` join restored | 1: one import, and the sum is not 43 |
| The reader asks a fresh table built over the path | 2, static-backed legs; the heap legs stay green |
| `Jit::new` asks a fresh table built over the key | 3, static-backed half |
| The object definition asks a fresh table built over the path | 4, second leg |
| The definition's prefix altered | 4: the atom is recorded as a definition |
| The reader answers from the path when the table is missing | 5 |

**Grade.** *Structural:* nothing in the crate or its dependencies maps a path
to a GOT symbol, so a site that skips the table must build a table to do it.
*Measured:* rows 1 to 5. The mint itself, its injectivity and its literals are
pinned at its home,
`crates/cranelisp-types/src/module/got_symbol_tests.rs`. End-to-end evidence is
`qa`'s to allocate; its subject is now a root module such as `platform-x`
beside a platform, since the language refuses the two-module program under `platform`.

A fixture that stores a table under a key other than the table's own path
registers and imports by the path. Production keys each table by its own path
(`cranelisp_types::ensure_module_exists`).

## Cross-references

- `design/arch/bounded-contexts.md` §3 invariant 6 — the boundary statement
- `compile-to-module.md` §5 — where the data symbol is declared and emitted
- `jit-object-convergence.md` §1 — the convergence invariant this shape serves
- `module-caching.md` — slab re-establishment on cache-hit
