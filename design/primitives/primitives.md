# `cranelisp-primitives` — design

**Status.** The current interior design of the primitives surface, in source
as of Sprint 126, except the SList walk of §2.4 and invariant 17, which are
Sprint 128 design not yet in source. The cross-surface contract is [BC §4a](../arch/bounded-contexts.md#4a-primitives--cratescranelisp-primitives).
The Rust surface is the crate-root and item rustdoc plus
`crates/cranelisp-primitives/public-api.txt`. The shared typed-handle contract
is `design/runtime/s119-typed-consume-funnel.md`; this document states how
primitives consumes it.

## Overview

Primitives declares every language-defined operation once, in one macro
inventory. That inventory generates the operation's table entry, its extern
wrapper, its GOT slot and its linker harvest (§2.1–§2.2). Extern bodies are
ordinary Rust over typed handles. Raw words cross only at the wrapper and at a
small, counted trusted base (§2.4).

Every operation is robust ([spec §12.7](../../spec/12-runtime.md#127-error-model)).
A failure is a value of the operation's declared result type, and no body
raises (§2.5). The three operations whose failure the spec names return
`Option`: `div-i64`, `vec-get` and `vec-set` (row RP-1). Division is one
extern body.
The two Vec forms stay inline, and backend lowers them. Heap results that
primitives builds itself use one ADT node constructor over intrinsics'
published `HeapAdt` layout (the ADT layout edge). Its String and
Vec-of-String reads use the anchored intrinsics functions of row B18, and
every String read goes through intrinsics' one reader (the String read edge).

A `String` is Unicode text (S126-Q8). Every String body counts and indexes in
Unicode scalar values and never produces part of one (§2.6). The stored form
stays UTF-8, so a length or an index costs a walk over the text rather than a
load; §2.6 states each body's cost.

Map: purpose §1; data and the trusted base §2; robust results §2.5; String
text and its costs §2.6; ownership facts §3.2; invariants §4; evidence §5;
risks §6; rejected shapes §7.

## 1. Purpose and boundaries

`cranelisp-primitives` owns spec-defined, user-callable operations mounted in
the synthetic `primitives` module. It builds a process-static
`SymbolTable<(), ()>` and its statically backed GOT. Session integration
concretises the table to the compiler's `Code` parameter without changing the
shared GOT.

The crate is the user-facing half of the runtime library:

- primitives owns language-level operation names, schemes, documentation,
  implementation bodies, generated extern wrappers and declared ownership
  facts;
- `cranelisp-intrinsics` owns allocation, heap representation, the typed handle
  vocabulary, RC/drop mechanics and backend-emitted runtime entry points;
- typecheck and the standard library own trait dispatch;
- backend owns lowering, including the inline Vec forms and closure wrappers
  for primitives used as values;
- the binary mounts the static table and orchestrates sessions. It also seeds
  the `primitives` ADTs, `Option` among them (`src/bootstrap.rs::register_option_type`).

The dependency direction is `cranelisp-primitives → {cranelisp-types,
cranelisp-intrinsics}`. Primitives and backend do not depend on one another.
No primitive knows about compiler sessions, `Code`, trait resolution or JIT
ownership. This applies Principles 1 (decoupling over convenience), 2 (narrow
interfaces), 3 (dependency flows toward stability) and 21 (actors and
functions before mechanism).

## 2. Actors and authoritative data

### 2.1 Declaration inventory

`crates/cranelisp-primitives/src/declarations.rs` is the sole primitive
declaration inventory. One private `primitive_declarations!` invocation
records each declaration as one of three closed variants:

- `UserExtern` — a user-callable table entry, a generated C-ABI wrapper, a
  populated GOT slot and a harvested shim;
- `UserInline` — a user-callable table entry with no slot, wrapper or shim;
- `HarvestExtern` — a generated, harvested wrapper with no user-callable table
  entry.

A row supplies the operation's canonical name, scheme, parameter names,
docstring, publication kind and, where user-callable, its finished
`ModeSummary`. Extern rows also carry their `shim:` clause (§2.4). The macro
generates every `#[unsafe(export_name = "...")]` wrapper from that row.
Category modules contain ordinary crate-private implementation functions; they
are not a second export inventory.

The closed variants make extern-without-shim, harvest-only-inline and
shim-without-slot states unrepresentable. Duplicate table or harvest names fail
during construction.

The inventory projects:

1. user-callable `ModuleEntry::Def` rows;
2. GOT allocation and pointer population for extern rows;
3. the linker/DCE shim harvest;
4. schemes, parameter names and docstrings;
5. declared ownership summaries;
6. the private ABI-kind data of extern rows (§2.4).

There is no parallel operator registry, handwritten shim map or
name-classifying ownership table (Principles 7, 18 and 20).

### 2.2 Primitive table and GOT

`PRIMITIVES_TABLE` is built once through `LazyLock`. Its entries have
`CallableOrigin::RustPrimitive` and no compiled-code owner; primitive identity
is read from the origin. `PRIMITIVES_GOT_SLAB` is the writable, process-static
backing for the table's GOT. The table and its inner `Arc<GotTable>` are
shared, not reconstructed per session.

An extern row installs as a concrete callable whose slot is populated with its
wrapper address. An inline row installs in the settled slot-less inline state;
it is a callable target for direct lowering but has no slot. The distinction
is the entry's lifecycle state (`design/arch/symbol-table-lifecycle.md` §4.2
and §4.6), never a null-pointer convention. Slot minting refuses a
non-concrete scheme, so a polymorphic extern row fails table construction.

The Vec query family — `vec-get`, `vec-set`, `vec-push` and `vec-len` — is
inline. Their value-position use is served below the table by the backend's
unit-local closure wrapper (`symbol-table-lifecycle.md` §5.5); it mints no
table entry. The item-free `pub mod cranelisp_primitives::vec` remains on the
public baseline; its removal is governed by `design/arch/total-concreteness.md`
§3.2.

Exported shim survival in linked binaries relies on the export-name linker
symbol, the declaration-derived address harvest and the executable bundle's
force of `PRIMITIVES_TABLE`. There is no `#[used]` function mechanism.

`public-api.txt` mechanically enumerates the Rust surface. Numeric counts of
primitives, exports, modules or baseline lines are not design authority; the
semantic inventory is governed by the language specification and conformance
tests.

### 2.3 Implementation bodies

Category modules own the behaviour of scalar, conversion, String, marshalling
and Sexp operations:

- `ring0.rs` holds the scalar operations whose result is a scalar: integer and
  float arithmetic, comparison and logic.
- `int.rs` holds the `Int` operations whose result is a heap value:
  `int-to-string`, `parse-int` and `div-i64`. The last two share one
  `Option Int` builder (§2.5).
- `string.rs`, `float.rs`, `bool.rs` and `marshal.rs` hold the rest.

Every extern wrapper is a primary entry under the uniform consuming
convention of
[BC §4a invariant 8](../arch/bounded-contexts.md#4a-primitives--cratescranelisp-primitives).
It takes ownership of every heap argument. Its body discharges that argument
once, or moves that same reference into its result, and a heap result is
transferred owned. Private bodies express that convention in their signatures
(§2.4). It does not vary per row or per call site, and declared ownership
facts do not alter it (§3.2).

Backend may substitute an inline lowering for a scalar extern row. It must
preserve the named operation's semantics, and indirect calls stay valid
through the GOT. `div-i64` is never substituted: its extern body is its one
realisation (§2.5). Inline rows have no extern fallback, and their slot-less
state makes that absence explicit.

### 2.4 Typed ABI boundary

Generated wrappers remain raw `extern "C" fn(i64, ...) -> i64`. Each converts
raw words to the private body's parameter types on entry and the body's result
back to a raw word on return. Typing changes no exported symbol, arity, word,
GOT slot or `ModeSummary`.

Changing a row's kinds changes no serialized cache shape. It does move the
caller-side RC contract that backend's cached objects bake in, so it lands with
backend's value-only `CACHE_SCHEMA_VERSION` bump
([module caching §14.2](../backend/module-caching.md#142-cache_schema_version-ownership)).

**Derivation.** Each parameter and result kind follows from the declared
type alone:

| Declared parameter or result | Kind |
|---|---|
| `Int`, `Bool` or `Float` | scalar `i64` |
| heap-carried, `Option Int` included | `Owned` |

- Neither `Mode` nor `ParamFlow` is an input. The declared summary is an
  analysis fact that the row keeps unchanged: the only-read String rows declare
  `Mode::Borrowed`, and `string-identity` declares `Owned`, `IntoResult` and
  `AliasOf(0)`. Their bodies all take `Owned`.
- `string-identity`'s body moves its owner into its result. It neither mints
  nor discharges, as its `AliasOf(0)` declaration states.
- The wrapper admits exactly these two kinds. The private conversion trait is
  implemented for `i64` and `Owned` only, so a `Borrowed` token in a `shim:`
  clause, as parameter or result, does not compile. A compile-fail case proves
  the rejection, and the trusted-base guard pins the implementing set.
- The row's `shim:` clause writes each private parameter and result type once.
  The macro uses those tokens both for the entry/exit conversion and for the
  row's ABI-kind data. The entry conversion produces each parameter at its
  token's type, and the exit conversion accepts the body's result only at the
  result token's type, so rustc ties the tokens to the body in both
  directions. A declaration unit ties them to the declared type. Together they
  catch, for example, an `i64` token on a String parameter that would skip its
  discharge, or an `i64` result token on `div-i64`'s `Option Int`.
  Compile-fail cases in `crates/cranelisp-primitives/src/declarations/ui/`
  prove the rejection in each direction: `typed_shim_body_mismatch.rs` for a
  parameter, and `typed_shim_result_mismatch.rs` and
  `harvest_shim_result_mismatch.rs` for the result of each shim form. Their
  control, `typed_shim_rows_match.rs`, compiles rows of both forms whose
  result tokens match their bodies.
- `UserInline` rows carry no wrapper tokens. Scalar `HarvestExtern` rows derive
  scalar kinds. `sconcat` is the one named exemption, because the binary seeds
  its Cranelisp type; rustc still checks its tokens against its body. Adding a
  second exemption is a design decision, not a local edit.
- ABI-kind data stays private. It does not enter `SymbolTable`,
  `cranelisp-types`, the cache or typecheck.

**Body transfer.**

- Every String read goes through intrinsics' `read_string_as_str`, which
  returns text tied to the borrow that reached it; length and bytes come from
  that text. Primitives keeps no String reader of its own and performs no
  arithmetic on the String's representation offsets (the String read edge).
  Positions inside the returned text, such as the boundary of a scalar
  value (§2.6), are text, not representation. A consuming body
  reads through its owner, constructs its result, then passes the owner once
  to the intrinsics consume funnel.
- `split` collects its fresh children as owners and moves the collection into
  the intrinsics Vec-of-String constructor (B18 types it as owners in, owner
  out). That constructor's unpublished-construction guard owns every child from
  entry. Primitives disarms no child and reserves no raw capacity.
- `join` reads the input Vec through the intrinsics scoped read, which yields
  element borrows tied to its callback (B18). Each element's text is read
  through that borrow.
- Heap nodes that primitives builds — the Sexp and SList nodes of marshalling
  and the `Some` node of `Option Int` — go through one crate-private ADT node
  constructor. It allocates at the size intrinsics' `HeapAdt` gives for the
  field count and writes the tag and each field at `HeapAdt`'s offsets. Each
  field is either a scalar word or an owned reference moved into the node. It
  adopts the completed node once. Fields are ownership-bearing by type, not by
  tag threshold. No ADT offset, stride or payload size is defined in
  primitives.
- `crates/cranelisp-primitives/src/adt.rs` is the only production file that
  allocates a node or addresses memory. The census
  `crates/cranelisp-primitives/src/abi_facts/tests.rs::adt_layout_is_taken_only_from_heap_adt`
  pins this. It confines `alloc_with_rc(` to the ADT node constructor, and
  confines each of 18 memory-addressing operations to `adt.rs`. Those
  operations include pointer arithmetic, `.field(`, raw reads and writes,
  pointer casts and `transmute`. Every local offset, however it is named or
  computed, must pass through one of them to do harm. So the census keys on
  addressing, not on how an offset is spelled. It has one named exception:
  the two `as *const` casts in `declaration_macro.rs` take a shim function's
  address and address no memory. A third site of any operation outside
  `adt.rs` fails it. The census reads production files only: it skips
  `tests.rs` files and the `tests/` and `ui/` directories. It is *measured*.
  It goes red on a planted `.add(16)` and on planted literal arithmetic in
  `marshal.rs`, and it is green once the plant is removed (S126). An
  addressing operation outside its list, such as a raw slice made from a
  pointer, would pass it.
- SList and Sexp reads take child views through intrinsics'
  `Borrowed::field`, tied to the parent borrow (B18). Quoting never consumes
  its source views.
- **An SList walk ends at `SNil`, not at the tag threshold.** Reading an
  SList's items follows `SCons` nodes until the word equals `TAG_SNIL`, the
  list type's one field-less constructor. The walk asks the list's own
  question rather than whether the word is a tag or a block. So primitives'
  production source holds no comparison against `NULLARY_TAG_THRESHOLD` and
  no local copy of it. Every other skip of a field-less tag happens inside
  intrinsics, behind `Borrowed::to_owned` and the consume funnel, on its one
  unsigned predicate
  ([ownership and disposal §2.1](../intrinsics/ownership-and-disposal.md#21-the-tag-or-block-test)).
  At `7f59af95` the walk compares signed against a local copy of the
  threshold, the one primitives site whose form differs from emitted code,
  the platform view and intrinsics.
  - *What changes.* Nothing a program holds: on a well-typed SList both
    guards stop at `SNil`. A corrupt word other than `TAG_SNIL`, negative or
    small, is taken as a node, and the first field read faults. The process
    stops, as the unsigned form does on a negative word, and where the
    unsigned form would silently end the walk on a small one.
  - *No public line.* The guard reads a types constant primitives already
    imports and an intrinsics method it already calls.
- Raw field accessors and pre-initialisation allocator outputs stay raw
  representation seams. Typing adds no general panic-cleanup regime.

**Trusted base.** The wrapper's entry conversion adopts each heap argument as
an owner, and its ABI return transfers a heap result's owner to the caller.
Beyond those, primitives has two private operations that touch raw handles,
each at an exact approved site set:

- a produced-value adapter, whose precondition is a fully initialised fresh
  RC=1 value or a canonical produced nullary value (`None`, `SNil`). No error
  path returns a sentinel through it, because no body has an error path. The
  ADT node constructor is one of its sites. `parse-int` and `div-i64` reach it
  for `None` through their shared `Option Int` builder;
- the owner-to-raw exit into an ADT field, inside the ADT node constructor
  only.

Child views are not primitives' own operation. They are intrinsics'
`Borrowed::field` under B18, and primitives keeps no child-view adapter.

The site sets are enforced by
`crates/cranelisp-primitives/src/abi_facts/tests.rs::typed_consume_trusted_base_matches_exact_production_callers`,
and their counts are recorded in the [shared trusted base](../runtime/s119-typed-consume-funnel.md#3-the-trusted-base-counted).
The guard makes the assertions enumerable; it does not prove raw provenance.
Adding an operation or site changes the shared trusted base: route it to
`arch` and the user before implementation. A helper that wraps an adapter
counts as a new site only if it adopts a raw word its callers pass in. A helper
that builds the value itself and never takes a raw word from its callers is not
a new site (`arch`, S123). The base adds no public item, C ABI, Cargo edge, serialized cache shape, heap
layout or language behaviour.

### 2.5 Robust results

Spec [§12.7.2.1](../../spec/12-runtime.md#12721-panic-sources) fixes the three
robust interfaces. Row RP-1 assigns their declaration rows and ownership
facts to this crate:

| Primitive | Scheme | Realisation |
|---|---|---|
| `div-i64` | `(Fn [Int Int] (Option Int))` | `UserExtern`; body in `int.rs` |
| `vec-get` | `(Fn [(Vec a) Int] (Option a))` | `UserInline`; backend lowers it |
| `vec-set` | `(Fn [(Vec a) Int a] (Option (Vec a)))` | `UserInline`; backend lowers it |

**Division has one realisation.** The extern body is the operation. Backend
calls it through its slot from every call site and emits no inline division
(RP-1 condition 1; Principle 07). The body returns `None` for a zero divisor
and for `Int.MIN / -1`, and otherwise `Some` of the quotient truncated toward
zero, which is Rust's checked signed division
([§12.7.3](../../spec/12-runtime.md#1273-arithmetic-policy)). Its shim takes
two scalars and returns `Owned`. Its summary is copy/fresh: both parameters
are scalars, and the result is a node the body allocates or the canonical
`None`. There is no `checked-quot`: it had the same contract, and one
spelling serves it (S126-Q2; RP-1 condition 3).

**`Option Int` is built in one place.** `int.rs` keeps one builder for
`parse-int` and `div-i64`. `None` is the canonical nullary tag. `Some` is a
one-field node from the ADT node constructor (§2.4). The `Some` tag is the
constructor index the binary seeds for `primitives/Option`: `None` 0, `Some`
1. Primitives holds that index as one local constant. It is a second statement
of a fact the bootstrap authors, graded *measured*: a wrong tag makes every
matched `Some` from `parse-int` or `div-i64` read as the wrong constructor, so
the conformance cells that match a `Some` in each mode detect it (§5). The
structural alternative is a types-owned constant beside the marshal tags, a
public-API addition; §7 records the trigger.

**The Vec forms stay inline**, because a polymorphic operation has no slot
(BC §4a invariant 5). Their bodies are backend's lowering. This crate fixes
what the declaration asserts about them, and the lowering must match it:

- `vec-get` returns `Some` of the element for `0 ≤ idx < len`, and `None`
  otherwise. The `Some` node holds its own counted reference to the element,
  so its lifetime is independent of the vector's.
- `vec-set` returns `Some` of the updated vector, in place when the vector is
  uniquely held and as a copy otherwise. Otherwise it returns `None`. On
  `None` it discharges both owned heap arguments, the vector and the value: a
  failure does not return the original vector (§12.7.2.1).
- Each reads `Option`'s constructors by key from backend's codegen tables
  (RP-1 condition 2; Principle 24), not from this crate's constant.

**Nothing in a body raises.** Primitives names no intrinsics panic item. The
`quote-sexp` arm for an unknown Sexp tag is a defect: every Sexp value has one
of the closed constructor tags. It ends the process at once on Rust's abort
path and does not unwind. It may name the tag on stderr. No message format is
a language obligation ([§12.7.8](../../spec/12-runtime.md#1278-implementation-requirements)).
Allocation failure ends in intrinsics' allocation-error path (row SD-1).
Neither is an operation failure.

### 2.6 String text

Spec [§3.1](../../spec/03-types.md#31-primitive-types) and
[A.3](../../spec/appendix-a-builtins.md#a3-primitive-functions-host-implemented)
make `String` Unicode text whose unit is the Unicode scalar value (S126-Q8).
Grapheme clusters are library material. The representation does not change:
intrinsics stores UTF-8 bytes with their byte length, and
`read_string_as_str` returns that text. Every String body relies on the text
being valid UTF-8, a fact its producers in intrinsics and platform establish.

**Counting and indexing bodies.** Three bodies count or take a position, and
each derives scalar boundaries by decoding the text forward from its start.
One crate-private step in `string.rs` advances a given number of scalars from
a byte boundary and stops at the end of the text; `char-at` and `substring`
share it. A body slices only at boundaries that step returned, so no body can
cut a scalar. The step takes its count as the signed `Int` it is: a count of
zero or less advances nothing, and a positive one bounds a walk that stops at
the end of the text. It never converts a negative value to an unsigned size,
so `Int.MIN` and `Int.MAX` reach the out-of-range results without overflow.

`substring` (S126-Q9) is `(substring s from n)`: the scalars at positions
`[from, from + n)` intersected with `[0, (str-len s))`. An empty intersection
is `""`, including `n ≤ 0` and `from` at or past the end; a reversed range
cannot be written. The body never forms the end position `from + n`. For
`from ≥ 0` it advances `from` scalars, then `n` more. For `from < 0` the
positions before the string use up part of `n`, and it takes `n + from`
scalars from the start: that sum has operands of opposite sign, so it cannot
overflow, and `-from`, which overflows at `Int.MIN`, is never formed.

`str-len` uses the core library's scalar count over the text (`chars().count()`)
rather than a hand-written loop over bytes. The cost class is the same, but
`qa` measured the core library's count about 70 times cheaper in the debug
build (`tests/plan/s126-evidence-delta.md` §7.8).

| Primitive | Behaviour | Cost, for text of `L` bytes |
|---|---|---|
| `str-len` | the number of scalar values | Θ(L): one pass counting scalar starts |
| `char-at s i` | the scalar at index `i` as a one-scalar String; `""` when `i < 0` or `i ≥ (str-len s)` | O(1) for `i < 0`; otherwise the walk to scalar `i`, at most `min(4(i+1), L)` bytes, so Θ(L) when out of range. Result allocation is constant |
| `substring s from n` | the scalars at `[from, from + n)` within the string; `""` when that is empty | O(1) for `n ≤ 0`; otherwise one forward walk that stops at the end of the taken range or of the text, whichever comes first, then a copy of the result's bytes: at most `L` bytes walked, and no more than `4(max(from, 0) + n)` |

These costs are the design's intent; no requirement states a cost. A loop
that calls `char-at` or `str-len` on every index of one String walks
Θ(L²) bytes in total: about 3,300 steps for the exemplar's 81-character
puzzle, about 5×10⁹ for a 100,000-character ASCII string. `qa` measured
that before the bodies landed (risk 2 in `tests/plan/s126-evidence-delta.md`
§7.8) and found no material cost to any consumer; the user accepted the
library's `index-of` and `reverse-str` becoming quadratic. A walk over every
character in one pass belongs in a whole-string operation: `split` on the
empty separator yields every scalar as a String in one Θ(L) pass. A cached
scalar count is the representation's potential extension (§7).

**Matching bodies.** UTF-8 is self-synchronising: a valid needle's encoding
matches only at scalar boundaries of a valid text. `str-eq`, `neq-string`,
`starts-with?`, `ends-with?` and `contains?` therefore compare encodings and
still respect scalars. `str-eq` compares scalar sequences with no
normalisation, so a precomposed `é` and `e` followed by U+0301 are unequal.

**`split` and `replace` (S126-Q10, S126-Q11).**

- `split` on a non-empty separator keeps every piece, including empty pieces
  at either end and between adjacent separators, so joining the pieces with
  the separator gives back the input. `(split "" ",")` is `[""]`. Rust's
  `str::split` already behaves so.
- `split` on `""` yields the scalars only, one String each: `(split "ab" "")`
  is `["a" "b"]` and `(split "" "")` is `[]`. Rust's `str::split("")` adds an
  empty piece at each end, so the body handles the empty separator as its
  own case, by walking the text's scalars.
- `replace` is defined as `(join new (split s old))`. On a non-empty `old`
  that is Rust's `str::replace`. On an empty `old` it inserts `new` between
  scalars only: `(replace "ae" "" "-")` is `"a-e"` and `(replace "" "" "-")`
  is `""`. Rust's `str::replace("", …)` also inserts at both ends, so this
  case is handled explicitly too. The body need not build the intermediate
  vector; it must give the same text.

`str-concat` and `join` copy whole texts. `trim` removes Unicode White_Space;
`to-upper` and `to-lower` apply Unicode's full case mappings, which can change
the length (`ß` upper-cases to `SS`). Their Unicode tables are those of the
Rust core library the compiler is built with; scalar counting depends on no
table.

`substring`'s parameter names are `s`, `from` and `n`. Each row's docstring
follows its A.3 description.

## 3. Data flows

### 3.1 Declaration and dispatch

```text
one declaration row
  ├─→ generated extern wrapper (typed body) ─→ shim harvest
  └─→ ModuleEntry::Def
        ├─→ scheme / params / docstring / ModeSummary
        └─→ Extern: allocate + populate GOT slot
            Inline: no GOT slot

PRIMITIVES_TABLE
  → session concretisation preserving Arc<GotTable>
  → typecheck name/trait resolution
  → backend inline emission or GOT-indirect call
  → runtime implementation body
```

No downstream stage re-identifies a primitive from an independently
maintained list.

### 3.2 Ownership declarations

Every user-callable row carries a finished `ModeSummary`. Scalar parameters are
`Copy`. Only-read heap parameters may be `Borrowed`, even though the extern
entry takes ownership of them. Transforming operations use owned/fresh
results. Identity uses `AliasOf`, and conditional copy-on-write results that
may be a parameter use `MayAliasOf`. Absence is the conservative default only
outside the heap-parameter set; user-callable heap declarations must carry a
summary.

The summary is the operation's language-level ownership, the input to
typecheck's transfer and fixpoint
([ownership inference](../typecheck/ownership-inference.md)). It is not the
extern entry's calling convention, which is uniform (§2.3). Backend reads no
summary at emission ([safety register R1 and R22](../arch/safety-invariants.md)).
Summaries are produced for the release tier and must be true of what the
emission does (Principle 27). A false claim is wrong even while nothing
consumes it.

The robust rows declare:

| Row | Parameter modes | Parameter flows | Result |
|---|---|---|---|
| `div-i64` | `Copy`, `Copy` | — | `Fresh` |
| `vec-get` | `Borrowed`, `Copy` | `Consumed`, `Consumed` | `Fresh` |
| `vec-set` | `Owned`, `Copy`, `Owned` | `IntoResult`, `Consumed`, `IntoResult` | `Fresh` |

- **`Fresh` is exact for all three.** The result is always a node the operation
  allocates, or the canonical `None`. It is never a parameter or a view rooted
  in one. A `Some` node's field is a counted reference that the node owns, the
  same shape `quote-sexp` and `split` already declare `Fresh` for.
- **`vec-get` declares no `ProjectionOf(0)`.** An rc-free view of the
  element cannot cross inside a node that releases its field. A projection
  claim on the `Option` would be false.
- **`vec-set`'s vector flows `IntoResult`.** In the unique arm the vector's
  reference moves into the `Some` node, constructor-style. In the copy arm and
  on `None` it is consumed, and `IntoResult` covers both. `MayAliasOf(0)`
  would describe a result that could be the vector itself, which the `Option`
  result never is (§7).
- `vec-push` keeps `MayAliasOf(0)`: its result is the vector itself in the
  unique arm.

The production flow is:

```text
declaration ModeSummary
  → ModuleEntry
  → session primitive-table seed
  → typecheck ClusterEnv transfer and fixpoint
  → settled callable entry (release-tier input)
```

Inline Vec CLIF is body semantics, not a declaration consumer. Changing
declaration metadata does not rewrite the lowering, and the lowering must
keep each declaration true (§2.5).

When an extern primitive is used as a value, backend's wrapper calls the same
uniformly consuming entry and does not adapt to the declared summary. Backend
derives that convention from the callable's realization; its
[release contract](../backend/non-concrete-release-contract.md) §7.6 owns the
derivation.

### 3.3 String/Vec representation boundary

String semantics remain in primitives; Vec layout and lifetime mechanics
remain in intrinsics. `split` transfers its owned Strings in one call to
the purpose-specific Vec-of-String constructor. Intrinsics initialises element
slots before publishing length and owns exact cleanup of every transferred
String, Vec header and data allocation if construction unwinds.

`join` reads through the scoped Vec-of-String read. Intrinsics validates the
Vec metadata before forming a callback-scoped slice of element borrows. The
borrows cannot escape the callback and perform no RC action. `join` leaves the
callback before allocating its result, then consumes the separator and the
input Vec-of-Strings exactly once.

These two unsafe Rust-path functions are purpose-specific. They are absent
from the intrinsic catalog, carry no exported C symbol and do not create a
general erased-`i64` Vec API. Primitives performs no Vec header or data offset
arithmetic.

## 4. Invariants

1. Every user-callable primitive is represented by exactly one declaration
   row and one table entry.
2. Every primitive extern wrapper and harvested pointer is generated from its
   declaration row; only `HarvestExtern` rows are harvested without a table
   entry.
3. Extern rows have one populated GOT slot; inline rows have none. A null
   phantom slot is not a legal representation. No slotted entry carries a
   polymorphic scheme: slot minting refuses it at table construction.
4. Every user-callable heap-parameter primitive carries an explicit,
   declaration-local ownership summary, true of its realisation (§3.2).
5. `PRIMITIVES_TABLE` and its statically backed GOT have process lifetime and
   are shared through session concretisation.
6. Every primitive entry has `CallableOrigin::RustPrimitive` and no
   compiled-code owner; callable addresses live only in the GOT.
7. Every extern entry takes ownership of every heap argument, by type: each
   heap parameter reaches its body as `Owned`, which the body discharges once
   or moves into its result, and a heap result leaves as `Owned`. No shim
   parameter or result is `Borrowed`; such a token does not compile. A missing
   discharge is a `#[must_use]` warning and a debug drop bomb; a second
   discharge does not compile. There is no per-row exception.
8. Backend substitution is optional and trait-ignorant; the named primitive
   remains the semantic authority. `div-i64` has exactly one realisation, its
   extern body.
9. Intrinsics is the sole Vec representation owner, and its `HeapAdt` is the
   sole ADT layout primitives builds against. Primitive String code uses only
   the purpose-specific construction and scoped-read boundary.
10. The Vec-of-String constructor publishes length last and cleans partial
    ownership exactly once; the read view validates metadata, cannot outlive
    its callback, and neither retains nor consumes elements.
11. **A primitive's facts are written once, in its row.** Adding a primitive,
    or changing one's scheme, parameter names, docstring or summary, changes
    its declaration row, its body where the behaviour moves, and the tests
    that state that behaviour. Primitives keeps no copy of the projected
    inventory: the declaration tests check the projection by construction
    (§5), not against a stored snapshot. Two copies outside the crate remain
    and are owned elsewhere: typecheck's test-only primitive seed, with its
    docstring catalog, and, for a re-kinding, the types crate's rustdoc.
12. No allocator/RC tracing, fault injection, detector mode or diagnostic hook
    is part of this design.
13. **Structural embedding takes exactly one reference.** A primitive that
    embeds an existing heap structure into a new one by pointer takes exactly
    one reference — on the node it stores. Interior nodes are owned by their
    parent and elements by the node that holds them; the embedding does not
    re-count them. The inc count for one embed is 1, independent of the
    embedded structure's size and depth. Copied content takes one reference
    per copied item. Every intrinsics `consume_*` is tree-ownership drop glue
    and cannot discharge a reference no owner holds. In types: the chain read
    returns borrowed elements, each copied item mints once and the embed mints
    once, so a surplus reference is a drop bomb at the frame that minted it.
    The [structural-embedding contract](../runtime/s118-structural-embedding-ownership.md#2-the-invariant-stated-declaratively)
    is the full statement; `crates/cranelisp-primitives/src/marshal.rs::sconcat`
    implements it.
14. Raw handles enter and leave typed code only at the wrapper boundary and the
    exact trusted-base sites of §2.4. `Owned` is never `Copy` or `Clone`;
    `Borrowed` has no discharge operation. Widening that set is an
    `arch`-visible [trusted-base change](../runtime/s119-typed-consume-funnel.md#3-the-trusted-base-counted).
15. **No body raises a language failure.** An operation's failure is a value
    of its declared result type. A body ends the process only on a defect or
    on allocation failure, both outside the language. Row PN-1 removed
    intrinsics' panic entry, so a body cannot call it: naming it does not
    compile. The source census
    `crates/cranelisp-primitives/src/abi_facts/tests.rs::no_body_names_an_intrinsics_panic_item`
    refuses the retired entry's name and the intrinsics `panic` module path in
    production source, should either be published again; it is a token
    census, so another spelling would pass it. A Rust panic inside a body, such as an out-of-boundary string
    slice, is not excluded structurally; slicing only at decoded boundaries
    (invariant 16) removes the known source. The grade is *asserted with a
    named falsifier*: a primitive call on any well-typed input that ends the
    process. `tests/substring_no_abort.rs` is the regression guard for the one
    instance once observed, `substring` across a multi-byte scalar, in Run,
    Link and the REPL.
16. **String bodies count and index in Unicode scalar values and never cut
    one.** A body slices only at a boundary the shared index step decoded
    (§2.6). The grade is *measured*: `qa`'s scalar conditions
    (`tests/unicode_string_scalars.rs`) and the `string.rs` units run
    fixtures of multi-byte scalars, on which a count or index in bytes, or a
    fragment of an encoding, falsifies it. `substring` never forms `from + n`,
    and the empty-separator cases of `split` and `replace` add no empty piece
    or insertion at either end (S126-Q9 to Q11); `qa`'s conditions and the
    units below measure both.
17. **Primitives holds no tag-or-block test.** A walk over a closed type
    ends at that type's field-less constructor tag, taken from
    `cranelisp-types`; any general skip of a field-less tag is intrinsics'
    (§2.4). The absence is *measured*: a token census in
    `crates/cranelisp-primitives/src/abi_facts/tests.rs`, beside
    `no_body_names_an_intrinsics_panic_item`, refuses `NULLARY_TAG_THRESHOLD`
    in production source. Its detection proof is in the change-set: red on a
    planted reference in `marshal.rs`, green once it is removed. It is a
    token census, so a literal threshold or another spelling would pass it.
    The walk's premise, that every SList word is `TAG_SNIL` or an `SCons`
    base, is *asserted with a named falsifier*: a second field-less
    constructor of SList in `cranelisp_types::marshal`.

## 5. Test strategy

Tests mirror the module composition (Principles 5 and 23):

- declaration tests cover every legal variant, compile-fail illegal macro
  shapes (including token/body contradictions in the parameter and result
  directions, with a compiling control, and a `Borrowed` shim token),
  duplicates, missing heap ownership, token-versus-declared-type ABI kinds and
  the inventory projected both ways: every user row has a table entry and
  every extern row a harvested shim, and nothing else does;
- table tests check that each row's scheme and parameter names reach its
  entry, that every entry carries a docstring and a heap-parameter entry a
  summary, and spot-check one docstring per publication kind and the summary
  of each fact class and of every robust row (§3.2). Scheme values are
  checked against appendix A independently only for the Vec family; for the
  other rows, the row is the single statement and the language-level cells
  observe it;
- a source-structure guard keeps primitive function exports inside the
  declaration macro, and the trusted-base guard pins each raw-handle site and
  the conversion trait's implementing set;
- table/GOT tests call through loaded slots and verify static backing,
  primitive origin, the absence of a compiled-code owner, the inline/no-slot
  Vec family, schemes, docs and declared summaries. `div-i64` is called
  through its slot and its `Option Int` result read for `Some`, zero divisor
  and `Int.MIN / -1`;
- category units cover operation behaviour and extern-boundary RC balance,
  including exactly-once child transfer for `split` and `string-identity`
  returning its argument's reference so that one release frees it;
- `int.rs` units cover division's truncation, its two `None` cases and their
  neighbours, and the shared `Option Int` builder's `Some` layout read back
  through `HeapAdt`;
- marshal units assert the structural-embedding rule across sizes: one mint
  per embed, one per copied item. They also assert that every node built
  through the ADT node constructor reads back at `HeapAdt`'s offsets. The
  SList walk is measured by the existing `sconcat` units over an empty and a
  non-empty `xs`, each ending at `SNil`;
- the tag-threshold token census of invariant 17. Test helpers are outside
  it: a helper that asks whether a raw word is a tag compares unsigned, as
  emitted code does, and a helper that walks a chain stops at `SNil`;
- `string.rs` units cover the shared index step and the String bodies on
  one-, two-, three- and four-byte scalars and the empty string:
  - `str-len` counts scalars;
  - `char-at` at `Int.MIN`, −1, 0, the last index, the length and `Int.MAX`;
  - `substring` across multi-byte scalars; with `n` of 0 and negative; with
    `from` negative, at the end and past it; and with `from` or `n` at
    `Int.MIN` and `Int.MAX`, including `from` and `n` both `Int.MAX`, where
    `from + n` would overflow;
  - for every index below the length, `char-at` equals `substring` of
    length 1;
  - `split` on a non-empty separator keeps empty pieces at both ends and
    between adjacent separators, and joining them gives back the input;
    `split` on `""` gives the scalars only, and `[]` for `""`;
  - `replace` with an empty `old` inserts between scalars only, and gives
    `""` for `""`; on every fixture `replace` equals `join` over `split`;
- typecheck transfer units pin the distinct meanings of `ProjectionOf`,
  `AliasOf`, `MayAliasOf` and `Fresh`;
- Vec-runtime units cover construction, cleanup, invalid metadata, callback
  unwinding and final release.

Language-level evidence belongs to `qa`. This design needs three kinds of
cell from it:

- a matched `Some` from `div-i64` and from `parse-int` in Run, Link and REPL,
  which measures the local `Some` tag (§2.5);
- RC balance for `vec-get` on a counted element type, which detects a `Some`
  node holding an uncounted element, the falsifier of its `Fresh`;
- RC balance for `vec-set`'s `None` arm with a counted value, which detects a
  failed update that leaks or returns its arguments.

Mutation experiments are evidence records, not a product feature. They change
one declaration at a time, observe existing artifacts, and restore the
truthful declaration. They add no persistent override or observation seam.

### R-2 evidence boundary — accepted, with a revival trigger

The user accepted R-2 on 2026-09-01. It held that no production artifact
distinguished `vec-get`'s `ProjectionOf(0)` from `Fresh`. With the robust
`vec-get`, no primitive declares `ProjectionOf` (§3.2), so the boundary has
no primitive subject left. Typecheck still infers projections, and its
transfer units keep `ProjectionOf`, `AliasOf` and `Fresh` distinct.

The revival trigger is unchanged and lives in `tests/plan/PLAN.md`. It fires
when projection provenance becomes emission-live, and the release tier is
where that would happen. This design does not claim production mutation
sensitivity for every ownership variant. A test-only override, cross-crate
carrier or diagnostic hook made only to turn a test red remains excluded.

## 6. Risks and controls

| Risk | Control |
|---|---|
| Declaration/export/harvest drift | one macro inventory generates every projection |
| Invalid body/publication combination | closed `PrimitiveDecl` variants |
| Null GOT target or slotted polymorphic row | extern allocation and population are one projection; inline has no slot; slot minting refuses non-concrete schemes |
| Missed or doubled heap discharge in a body | `Owned` at every heap shim position, derived from the declared type; token/body compile-fail cases for parameters and results |
| An extern entry borrowing a heap argument or returning a borrowed result | no borrowed conversion kind; `Borrowed`-token compile-fail case; implementing-set pin in the trusted-base guard |
| Raw-handle misuse | exact trusted-base site guard (§2.4) |
| False or missing heap ownership fact | summary required in each user row; per-class and robust-row summary checks (§5); `Fresh` on the robust rows rests on their result always being an allocated node or `None` (§3.2) |
| Primitive/backend coupling | dependency severance; communication through types and the mounted table |
| Two realisations of one operation disagreeing | `div-i64` has one body and no inline lowering; `checked-quot` removed |
| A primitive's type stated in three places (row, typecheck seed, backend lowering) disagreeing | one cascade per primitive, closed on its end-to-end cells (architecture review risk 2); the seed copies the row's scheme and docstring |
| Host-built ADT layout drifting from the backend's | one ADT node constructor on intrinsics' `HeapAdt`; no local offsets; the addressing census confines memory addressing to `adt.rs` (§2.4) |
| Primitives' tag test differing in form from emitted code and intrinsics | no tag-or-block test in production; the SList walk ends at `TAG_SNIL`; the token census (invariant 17) |
| The local `Some` tag drifting from the bootstrap's seeding | matched-`Some` conformance cells in every mode (§5) |
| Vec or String layout drift in String code | purpose-specific intrinsics boundary and one intrinsics String reader; no primitive-side offsets |
| Partial Vec construction leak or double release | the intrinsics constructor guards owners from entry |
| Scoped Vec read escapes or races mutation | callback lifetime plus caller safety contract |
| A Rust panic in a body ending the process on valid input | invariant 15's named falsifier; slices only at decoded boundaries (§2.6) |
| A String body counting bytes or cutting a scalar | one shared index step; scalar fixtures in units and `qa`'s conditions (invariant 16) |
| A per-index String loop becoming quadratic | stated costs (§2.6); `qa`'s risk-2 measurement, which found no material consumer cost; whole-string walks through `split` |

The surface holds no mutable shared runtime state: the declaration inventory is
immutable after construction, and Vec-of-String construction stays unpublished
until complete.

## 7. Rejected alternatives

- **Independent registries plus parity tests** — tests detect some drift but
  leave multiple production authorities.
- **A general declaration-generator framework** — complexity beyond the three
  legal states (Principle 6).
- **Allocated-but-null slots for inline primitives** — an impossible call target
  should be absent by representation.
- **A slot-less by-name extern `vec-len`** — needs a fourth declaration variant
  for one row, can present a bare type variable to ABI-kind derivation, and
  grows the backend uniform-realization roster.
- **A `Mode`-keyed ABI derivation** — would give the only-read String rows
  borrowed handles and silently delete their Decision-24 discharges.
- **A `ParamFlow`-keyed borrowed shim kind** — makes one row's entry realize an
  analysis fact, so every backend call path must mirror a per-row convention.
  The entry convention is uniform (BC §4a invariant 8).
- **Weakening a declaration to fit a backend wrapper** — the declaration is the
  authority; the emission must match it.
- **Declaration mutations that alter inline Vec bodies** — inline CLIF is body
  semantics, not a declaration consumer.
- **Every ownership variant must emit different RC** — distinct analysis
  provenance can legitimately converge at emission.
- **A generic owned-`i64` Vec builder** — partial cleanup cannot know the erased
  element drop operation without a general descriptor/callback API.
- **Public offsets with primitive-side Vec arithmetic** — shared constants do
  not centralise allocation, initialisation, publication, validation or
  cleanup.
- **New handle operations to make a primitives instrument compile** — a need
  for one is a gap in the shared contract, returned to its owner.
- **Persistent mutation overrides, tracing, fault injection or detector modes**
  — the diagnostic surface is intrinsics-owned (invariant 12).
- **Keeping `checked-quot` beside a robust `div-i64`** — two spellings of one
  contract (S126-Q2).
- **Inline division in backend beside the extern body** — two realisations
  that must agree; the extern body is the one (RP-1).
- **`MayAliasOf(0)` on robust `vec-get` or `vec-set`** — sound but false in
  content: the result is never the vector or a view of it. It would widen the
  callers' parameters to `Owned` for no reason.
- **Keeping `ProjectionOf(0)` on `vec-get`** — an rc-free view cannot sit
  inside a node that releases its field.
- **Building `Some` through intrinsics' host-callback ADT entry** — a new
  consumer edge on an allocation entry that row B18 leaves raw for ACT-0959.
  The approved edge is the `HeapAdt` layout read with the allocator primitives
  already uses.
- **A types-owned `Option` tag constant, now** — a public-API addition for one
  fact two bodies use. Trigger to reconsider: a third primitive producing an
  `Option`, or any change to how the binary seeds `Option`.
- **A cached scalar count or an all-ASCII flag in the String header, now** —
  would make `str-len` constant and ASCII indexing constant, but it is an
  intrinsics layout change every String producer must keep true, for a cost
  no measurement has shown. Trigger to reconsider: `qa`'s risk-2 measurement
  or a later profile shows a material cost that reshaping the library loop
  cannot remove. The change belongs to intrinsics and `arch`.
- **A fixed-width (UTF-32) representation** — constant indexing at four times
  the memory of ASCII text, and a conversion at every byte-oriented IO and
  platform edge.
- **Grapheme clusters in primitives** — the user ruled scalar values; cluster
  boundaries change between Unicode versions, and cluster functions are
  library material.
- **Consuming intrinsics' predicate through a new `Borrowed::is_nullary_tag`**
  — a public line, and a widening of intrinsics' closed handle vocabulary,
  for one walk whose type already answers the question. Trigger to
  reconsider: a primitives body that must classify a word of a type with
  more than one field-less constructor, or of a type it does not know. That
  line returns to `arch`.
- **A local unsigned tag-or-block test** — a fourth statement of one fact
  ([Principle 07](../arch/principles/07-single-source-of-truth.md)), kept in
  agreement only by reading it.
- **Recovering from an unknown Sexp tag** — no well-typed value reaches it;
  making it a typed failure would put a fictitious state into `quote-sexp`'s
  type.

## 8. References

- [Primitives](../arch/bounded-contexts.md#4a-primitives--cratescranelisp-primitives) and [intrinsics](../arch/bounded-contexts.md#4b-intrinsics--cratescranelisp-intrinsics) bounded contexts
- [Approved changes not yet in source](../arch/interfaces.md#approved-changes-not-yet-in-source-s124):
  rows RP-1, B18, PN-1, SD-1, the ADT layout edge and the String read edge
- Spec [§3.1](../../spec/03-types.md#31-primitive-types),
  [§12.3.3](../../spec/12-runtime.md#1233-vec-copy-on-write),
  [§12.7](../../spec/12-runtime.md#127-error-model) and
  [appendix A.3](../../spec/appendix-a-builtins.md#a3-primitive-functions-host-implemented)
- `design/arch/symbol-table-lifecycle.md` §4.2, §4.6 and §5.5
- `design/arch/total-concreteness.md` §3.2 — Vec family and public `vec` module
- `design/runtime/s118-structural-embedding-ownership.md` — invariant 13
- `design/runtime/s119-typed-consume-funnel.md` — handle vocabulary and trusted
  base (invariants 7 and 14)
- `design/intrinsics/ownership-and-disposal.md` §2.1 — the one unsigned
  tag-or-block predicate (invariant 17)
- `design/backend/non-concrete-release-contract.md` §7.6 — value-position
  wrapper discharge
- `crates/cranelisp-primitives/src/lib.rs` crate and item rustdoc
- `crates/cranelisp-primitives/public-api.txt`
- `crates/cranelisp-primitives/AGENTS.md`
