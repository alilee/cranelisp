# IO Trampoline Design

The backend's side of the reified IO model: the node layouts it constructs, the
`bind`, `pure`, poll, launch and select codegen, the stamps it writes on
platform-returned nodes, and the release call it emits. The runtime that forces and tears down the tree is
`cranelisp-intrinsics`; its interior is
[ownership-and-disposal.md](../intrinsics/ownership-and-disposal.md) §6–§7 and
[reactor.md](../intrinsics/reactor.md). The effect thunk's representation is the
platform's (`design/platform/platform.md` §4.2). This document cites those homes
rather than restating them.

## Overview

The IO model is deferred execution. `(print "hello")` performs no side effect:
it returns an `Effect` node. `(bind io cont)` returns a `Bind` node linking an
inner IO value with a continuation closure. The runtime trampoline forces the
tree iteratively with an explicit continuation stack (`spec/10-io.md` §10.8.2).

**IO values are reusable** (`spec/10-io.md` §10.8.1). Forcing a `Pure` or
`Effect` node moves no field out of it: the node keeps every reference it owns
until its count reaches zero, and a force hands its consumer a new reference or
a borrow. A `Launch` force likewise takes a new reference to its sub-tree for
the strand (§15.5). `Bind`, `Par` and `Select` are not mutated by a force. The
architectural rule and its per-node status are
[total-concreteness.md](../arch/total-concreteness.md) §3.4 "Ownership on force".
Nothing the backend emits may assume a `Pure` or `Effect` node is forced at most
once.

The node layouts, their tags and `IO` in the platform schema are §1; `bind`
and `pure` codegen §2; teardown, the effect thunk, the trampoline seam and
liveness §3–§6; platform dispatch and the stamp §7; rejected alternatives and
responsibilities §8–§9. The host-built concurrency nodes follow: the poll node
§12, admission and the two pools §13, the launch node §15, the select node
§16, and the poll seam, where scheduling is the platform's, §17.

Section numbers are cited from source and tests, so a retired section leaves a
gap rather than a renumbering. The `Par` node is
[io-scheduling.md](io-scheduling.md).

## 1. IO Node Layout

IO nodes are heap-allocated ADTs under the standard `HeapHeader`
(`[alloc_size @0 | rc @8]`, `HeapHeader` in `crates/cranelisp-types/src/heap.rs`)
with the tag at offset 16. The
node family is a layout contract governed by `cranelisp_platform::ABI_VERSION`.
Offsets below are absolute.

### 1.1 Pure Node (tag = 0)

A completed value. In compiled code it is built only by the inline lowering of
`primitives/pure` (§2.1); a platform DLL builds one through `CLIO::pure`. `IO`
has no language constructors (spec §10.1). The layout is ruled at [total-concreteness.md](../arch/total-concreteness.md) §3.4 and
`design/arch/interfaces.md` §"IO Tag Constants".

```
[header(16) | tag=0 (8) | payload (8) | payload_glue (8)]
 offset 0     offset 16   offset 24     offset 32
```

- `payload` (offset 24): the value, any Cranelisp type as `i64`. Field-0 reads
  and pattern binds see only this field.
- `payload_glue` (offset 32): a **hidden** ownership witness, never a
  language-visible field (IO mints no accessor). It follows the closure
  `DROP_GLUE_PTR` precedent (Decision 0011), not a header type-word (R15). It
  is written once before publication and never changes: `0` (`Scalar`) or the
  payload's canonical `drop<T>` address (`Owned(glue)`); `1` is reserved and
  emitted by nothing. Each force of an `Owned(glue)` payload mints the
  consumer's reference and the node keeps its own; teardown discharges the
  payload once ([ownership-and-disposal.md](../intrinsics/ownership-and-disposal.md)
  §6.1).

The backend initialises the word with an ordinary store while the node is
unpublished, at exactly two sites: the `Pure` node emitter (§2.1) and the
platform-return adoption stamp (§7.1), which replaces the `0` a platform DLL
writes through `CLIO::pure`. The rules for those sites are
[non-concrete-release-contract.md](non-concrete-release-contract.md) §5.2, §5.3
and §5.5. Allocation otherwise follows the data-constructor convention
(`ring2-rc.md` §3.3).

### 1.2 Effect Node (tag = 1)

A deferred side effect, constructed by a platform DLL through `CLIO::effect*`
with the host allocator. Its payload offsets are the platform's `IO_EFFECT_*`
constants; in absolute terms:

| Offset | Field | Backend role |
|---|---|---|
| 24 | `thunk_ptr` — a platform-owned boxed `Fn` thunk, not a Cranelisp heap value | none; never read or written |
| 32 | `resource_token` (`0` = unrestricted) | none (read by the runtime scheduler) |
| 40 | fn-name handle, initialised null by the DLL | stamped after the platform call returns (§7.1) |
| 48 | resource capacity | none |

The node owns its thunk for its whole life. A force borrows the thunk through
`call_effect_thunk` — any number of times, from any thread — and the node's
teardown discharges it once through `drop_effect_thunk`. The thunk's
representation, the `Fn + Send + Sync` bound and the DLL-side panic
containment are the platform's (`design/platform/platform.md` §4.2); when the
runtime calls and discharges it is
[Effect lifetime contract](../intrinsics/ownership-and-disposal.md#62-the-effect-thunk-borrowed-on-force-discharged-at-teardown). The
approved ABI-11 surface is
[total-concreteness.md](../arch/total-concreteness.md) §3.4 "`Effect` public API".

### 1.3 Bind Node (tag = 2)

A chain linking an inner IO value with a continuation closure, created only by
the `bind` inline primitive (§2).

```
[header(16) | tag=2 (8) | inner_io (8) | cont (8) | input_disposer (8)]
 offset 0     offset 16   offset 24      offset 32  offset 40
```

- `inner_io`: an owned reference to another IO node.
- `cont`: an owned reference to a `(Fn [a] (IO b))` closure.
- `input_disposer`: the canonical `drop<a>` address, or `0` when `a` owns no
  heap value — scalar metadata, never traversed by teardown (§5.1).

User code can neither construct nor match a `Bind`: `IO` has no constructor
entries, so no spelling of one resolves (row IO-T,
[interfaces](../arch/interfaces.md#opaque-io-row-io-t)).

### 1.4 Tag Constants

The `IO_TAG_*` constants are defined in `cranelisp-platform` and shared by
platform DLLs, the backend and the runtime: `Pure` 0, `Effect` 1, `Bind` 2,
`Par` 3, `EffectPoll` 4, `Launch` 5, `Select` 6. They are the only source of a
node's tag; `IO` has no constructor table to order them. Every emitter takes
its tag from these constants
([Principle 07](../arch/principles/07-single-source-of-truth.md)). Today the
`Pure` and `Effect` emitters import them, and the `Par`, `EffectPoll`, `Launch`
and `Select` emitters still write local literals of the same values, a copy
whose recorded reason (a feature gate on the constants) no longer holds; the
copies go.

Only `Pure` and `Effect` cross the platform ABI. The host-built nodes (`Bind`,
`Par`, `EffectPoll`, `Launch`, `Select`) and the disposer words of §5.1 are a
backend↔intrinsics convention: a change to one touches neither
`cranelisp-types` nor a `public-api.txt`. It is governed by `ABI_VERSION`
and the cache schema ([module caching §14.2](module-caching.md#142-cache_schema_version-ownership)),
not by a struct ABI freeze.

### 1.5 `IO` in the platform schema

`IO`'s layout is ABI: the node family is governed by `ABI_VERSION`, and
platform code builds and reads it through `CLIO`. The platform schema walk
therefore treats `IO` as it treats `Vec` (`crates/cranelisp-backend/src/schema.rs::abi_layout_args`): never
a schema entry or a root, with its type argument walked, so an ADT reached
through an `IO`-typed position is in the closure.

## 2. `bind` Codegen

`bind :: (Fn [(IO a) (Fn [a] (IO b))] (IO b))` is an inline primitive
(`compile_bind_inline`); it emits no call.

```
ptr = emit_alloc(32)            // tag, inner, cont, disposer
store 2       at ptr + 16
store l       at ptr + 24       // inner IO
store r       at ptr + 32       // continuation
store drop<a> at ptr + 40       // or 0
return ptr
```

`bind` uses the uniform consuming convention (Decision 24):
`compile_consuming_arg_list` increments a variable argument so its scope keeps
its own reference, and a temporary transfers its existing reference. The node
therefore owns exactly one reference to each of `l` and `r` with no increment
inside the `bind` IR, and its teardown discharges both.

### 2.1 `pure` Codegen

`pure :: (Fn [a] (IO a))` is the fifth inline IO combinator
(`apply::IoCombinator::Pure`), so it emits no call. Direct application
(`compile_builtin_fn_call`) and the first-class wrapper (`lower_host_promised`,
[compile-to-module.md](compile-to-module.md) §12.1) both reach the one emitter,
`io_nodes::emit_pure_node`. It takes the owned payload and the payload's
concrete type, the `a` of `(IO a)`:

```
glue = drop<a> or 0             // the derivation bind's disposer uses
ptr  = emit_alloc(24)           // tag, payload, glue
store 0       at ptr + 16
store payload at ptr + 24
store glue    at ptr + 32
return ptr
```

Because the emitter takes a type rather than a word, no caller can supply a
glue word that disagrees with the payload. It builds the node through
`emit_adt_construct`, so the emission is the data-constructor emission the
former `Pure` constructor produced. The node takes the payload under the same
consuming convention as `bind`; the emitter emits no RC. The classification is
load-bearing: an unclassified host-promised built-in would import a symbol
named `pure`, which nothing defines.

`pure`'s argument is not sparked. The apply-argument pre-pass excludes every
inline IO combinator, and a one-argument call never meets its two-candidate
gate in any case ([lenient-eval.md](lenient-eval.md) §2.4).

## 3. Teardown of IO Nodes

IO nodes are released by the runtime, not by glue derived per constructor. The
drop-glue registry classifies `ADT(primitives/IO, [_])` as runtime-owned, and
`drop<IO T>` decrements and, on the last reference, calls
`runtime/free_io_node`; the body and its properties are
[non-concrete-release-contract.md](non-concrete-release-contract.md) §5.4.

`free_io_node` is the single intrinsics teardown tail. It discharges the fields
selected by the tag and teardown disposition, then deallocates. An
`Owned(glue)` `Pure` payload (through its witness) and an `Effect` thunk
(through `drop_effect_thunk`) are discharged identically under both dispositions,
because a force never transfers them. The
[per-tag ownership table](../intrinsics/ownership-and-disposal.md#6-the-io-family)
owns the other cases, including `Bind`'s transferred fields. An unforced
`Effect` thunk is discharged without running. A `Launch` sub-tree is
discharged as an ordinary IO tree whether or not the node was forced (§15.5).

## 4. Effect Thunk Mechanics

The backend neither calls, reads nor frees an effect thunk. Its only contact
with an `Effect` node is the fn-name stamp (§7.1). Everything else is
platform-owned: how a thunk is boxed, borrowed on each force and discharged
once at teardown, and how a panic is contained DLL-side
(`design/platform/platform.md` §4.2; caller obligations in the rustdoc of
`call_effect_thunk` and `drop_effect_thunk`).

A captured Cranelisp heap value is held through `CLOwned<T>` for the life of the
node, not of one force: it is released when the node is torn down, and each
force runs the closure again. Author semantics are
[total-concreteness.md](../arch/total-concreteness.md) §3.4 "`Effect` public API".

## 5. Trampoline Architecture

The trampoline is `cranelisp-intrinsics`' `cranelisp_run_io` and its async twin
driven by the host reactor ([reactor.md](../intrinsics/reactor.md)). It forces
the tree with an explicit continuation stack, so Rust stack depth stays `O(1)` in
bind depth (`spec/10-io.md` §10.8.2), then releases the caller's tree through
`consume_io_tree`. Its reference transitions — fresh-`Bind` descent, the `Pure`
mint, the `Effect` borrow, and cancellation — are
[ownership-and-disposal.md](../intrinsics/ownership-and-disposal.md) §7.

### 5.1 The result-handoff layout

The runtime must be able to dispose a produced value when cancellation or a
fault prevents its handoff. The backend therefore emits the canonical `drop<a>`
address on the edge that receives the result; `0` denotes a non-owning
representation. These are private backend↔intrinsics layouts, not platform
ABI:

| Node | Payload after the 16-byte header |
|---|---|
| Bind | `tag, inner_io, continuation, input_disposer` |
| Par | `tag, count, (branch_io, branch_disposer) × count` |
| Select | `tag, branch_vec, common_result_disposer` |
| Launch | `tag, launched_subtree, detached_result_disposer` |

Disposer words are scalar function addresses and are never traversed by
teardown. A produced value owns its disposer until the runtime explicitly
transfers the value to a continuation, `Par` buffer, supervisor or top-level
caller; cancellation and fault exits produce no value. The runtime's side is
[ownership-and-disposal.md](../intrinsics/ownership-and-disposal.md) §7
"Result-handoff disposal authority".

### 5.2 Continuation Representation

A continuation is a standard `HeapClosure` (`[header | code_ptr | drop_glue_ptr
| captures…]`). The trampoline calls `code_ptr(closure, value)` and the
returned IO tree becomes the current node. The continuation reference is owned
by its `Bind` node (§2) or, after fresh descent, by the trampoline frame; the
backend emits nothing at the call.

## 6. IO Tree Liveness

The backend's obligation is to hand the runtime an owned tree reference and not
release it concurrently. `cranelisp_run_io` consumes the caller's reference: it
forces the tree while holding it and then releases it through
`consume_io_tree`. A forcing lane only reads a node while it holds a counted
reference to it ([ownership-and-disposal.md](../intrinsics/ownership-and-disposal.md)
§6.1–§6.2). The batch entry and the REPL invoke the same runtime entry
(`design/int/io-integration.md`).

## 7. Platform Dispatch

The trampoline does not know which platform function an `Effect` represents;
the thunk captures the function and its arguments.

### 7.1 How Effects Are Created

For `(print "hello")`:

1. The compiler resolves `print` as a platform function
   (`PrimitiveKind::PlatformEffect`).
2. Codegen emits a GOT-indirect call to its native symbol per the C ABI.
3. The platform function captures any heap arguments through `CLOwned` and
   returns `CLIO::effect(closure)`, which allocates the `Effect` node through
   the host allocator.
4. The backend stamps the returned node, dispatched on the node's **tag**, not
   on the callee's kind
   ([non-concrete-release-contract.md](non-concrete-release-contract.md) §5.5):
   `IO_TAG_EFFECT` ⇒ the fn-name handle at absolute offset 40; `IO_TAG_PURE` ⇒
   the payload-glue adoption stamp at absolute offset 32 (§1.1); any other tag ⇒
   no write. Register row R19, `design/arch/safety-invariants.md` §4.

### 7.2 How Effects Are Executed

The runtime reads `thunk_ptr` and calls `call_effect_thunk`, which borrows the
thunk and returns its `EffectOutcome`; the node keeps the thunk, so the same
node may be forced again. The result then proceeds as a `Pure` value would. The
backend emits nothing on this path.

### 7.3 Platform Function Registration

The integration layer loads the platform DLL, reads its `PlatformManifest`
(Cranelisp name, native symbol, type signature, scheduling class) and registers
each function in the typechecker as `PrimitiveKind::PlatformEffect` and in the
JIT as an extern symbol.

## 8. Rejected Alternatives

### 8.1 Recursive Interpreter

A recursive `run_io` would overflow the Rust stack for deep IO chains, against
`spec/10-io.md` §10.8.2.

### 8.2 Effect Thunk as Cranelisp Closure

Platform DLLs would have to construct Cranelisp closures against the
`HeapClosure` layout, coupling platform authors to it. The platform-owned
boxed thunk keeps platform code in safe Rust behind `CLIO::effect*`.

## 9. Summary of Responsibilities

| Component | Responsibility |
|---|---|
| typecheck | Types `bind` and `pure` from their schemes as host-promised built-ins |
| backend | IO node construction: `bind`, `pure`, the poll node, `Launch` and `Select`; the two `Pure` glue-word writers and the `Effect` fn-name stamp; result-handoff disposers; `drop<IO T>` calling `runtime/free_io_node`; `IO` as an ABI layout in the platform schema |
| platform | `CLIO::effect*`/`CLIO::pure`, the thunk's representation, `call_effect_thunk`, `drop_effect_thunk`, tag and offset constants, `CLOwned<T>` |
| intrinsics | The trampoline, its reference transitions, and `free_io_node` teardown |
| int | Seeds the constructorless `IO` and the inline combinators in `primitives`; emits the `ParBind` and `LaunchContinue` markers; invokes the runtime at batch entry and REPL eval; loads platform DLLs |
| stdlib | Re-exports `primitives/pure`; the `do`/`bind!` macros over `bind` |

## 12. The poll node (tag 4)

A poll-shape effect is not called at its site. The backend builds an
`EffectPoll` node over a state closure, and the trampoline calls the poll
function later, supplying the host context and the waker
([reactor §2.5](../intrinsics/reactor.md)). The node and the closure are
host-built and host-read, so their layout is a backend↔intrinsics convention
(§1.4); the platform side of the env is
[poll-leaf authoring](../platform/poll-leaf-authoring.md).

### 12.1 Which arm builds an effect

The arm is selected by the effect's declared shape, the `poll_shape` field of
`DefKind::PlatformEffect`, which int derives from the platform's descriptor at
load. `poll_shape == false` takes the blocking arm of §7: a GOT-indirect call
whose returned `Effect` node is stamped. `poll_shape == true` takes this arm.
The choice is data on the symbol table, not a build flag
([Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md)).

The runtime's `sleep` is the one poll leaf that is not a platform effect. Its
lowering builds the same node with the address of the catalog's
`runtime/sleep_pollfn` as the poll function
([compile-to-module](compile-to-module.md) §18;
[reactor §2.18](../intrinsics/reactor.md)). The trampoline cannot tell the two
apart.

### 12.2 Node and state-closure layout

```
EffectPoll node                       state closure (HeapClosure)
[header(16) | tag=4 | state | 0 | 1]  [header(16) | code_ptr | drop_glue_ptr | env...]
 offset 0     16      24      32  40   offset 0     16         24              32
```

- `state` (field 0) owns one reference to the state closure. It is the node's
  only heap field.
- Fields 1 and 2 are written `0` and `1` and never changed. They are not
  admission state (§17.2).
- `code_ptr` is the poll function, `drop_glue_ptr` the closure's capture
  release glue or `0` (§12.5).
- The env is the poll function's `state`: the result slot at env 0, then the
  leaf's arguments in declaration order from env 1. The trampoline passes the
  env base (`closure + 32`), so the poll function reads its result slot at
  `state + 0` and its first argument at `state + 8`. The result slot starts at
  `0`, which the poll function reads as "not yet armed", and `EffectPoll`
  reads the result from it on `Ready`.

### 12.3 Construction

`compile_poll_effect` (`compiler/apply.rs`) emits, after the arguments are
compiled under the consuming convention of §2:

1. **Load, do not call.** It loads the poll function from the platform's GOT
   slot through `emit_got_slot_load`, the same load prefix the blocking arm's
   `emit_got_indirect_call_via_data_id` uses before its `call_indirect`, so
   GOT dispatch stays single-sourced. The load happens once, at construction.
2. **Build the closure.** Allocate `HeapClosure::payload_size(1 + k)` for `k`
   arguments, store `code_ptr`, `drop_glue_ptr` and the `0` result slot, then
   store each argument at its env slot.
3. **Build the node.** Allocate `HeapAdt::payload_size(3)` and store the tag,
   the closure and the two constants.

Every store is an ownership transfer with no increment: the arguments arrive
owned, the closure is fresh at count one, and the node owns exactly what it
was handed. A borrowing capture-increment loop, as `compile_lambda` uses for
captured variables, would count each heap argument twice and leak it.

No fn-name stamp is written. The stamp names a blocking effect whose
DLL-built node faulted (§7.1); a poll leaf's failure surfaces through
`EffectPoll`.

### 12.5 RC and drop glue

- **The node.** `runtime/free_io_node`'s `EffectPoll` row releases field 0
  ([ownership and disposal §6](../intrinsics/ownership-and-disposal.md#6-the-io-family));
  fields 1 and 2 are scalars. The backend emits no node-specific glue.
- **The closure.** `build_poll_state_drop_glue` releases each heap-typed
  argument slot by its parameter type, which is concrete for a platform
  effect; a non-concrete parameter is a located refusal. With no heap argument
  the glue pointer is `0` and release only deallocates.
- **The result slot** is a word the poll function writes. The glue never
  releases it, and `EffectPoll` hands it to the trampoline as the produced
  value.
- **Arguments across suspension.** Each force takes its own keep-alive
  reference on the closure and works on a copy of the env, so the arguments
  stay live until that force resolves or is cancelled, even if the tree is torn
  down first ([reactor §2.20](../intrinsics/reactor.md);
  bounded contexts §4b invariant 15). The backend's share is only the
  consuming store and the glue above.
- **`drop_state`.** The platform descriptor's optional `drop_state` hook, for
  leaf-private state a host cannot free, is not called from the closure's glue.
  *Trigger:* a poll leaf that keeps such state in its env scratch; the glue
  would then call the hook when it is non-null.

### 12.7 Evidence

`compiler/control_flow/poll_codegen_tests.rs` holds the backend cells: a
blocking effect builds no poll node; the poll node's shape and constants; the
GOT slot is loaded and not called at the site; the env holds exactly the
leaf's arguments; a heap argument is stored without an increment and released
once by the closure glue. The end-to-end cells (overlap on one reactor, strand
events, `--link`) run through the reactor and are `qa`'s.

## 13. Admission and the two pools

Admission is the trampoline's: a resource token with a capacity bounds how many
effects on one resource run at once ([reactor §2.8](../intrinsics/reactor.md)).
The backend emits no concurrency primitive; it constructs values that carry
what the trampoline reads.

### 13.2 The blocking node's capacity

A blocking `Effect` node carries its token at absolute offset 32 and its
capacity at 48 (§1.2). The platform writes both inside the DLL, through
`CLIO::effect_on_resource_with_capacity(token, capacity, f)`;
`CLIO::effect_on_resource(token, f)` is the capacity-one form, and
`IO_EFFECT_CAPACITY_OFFSET` is the platform's published offset. The backend's
only write into an `Effect` node is the fn-name stamp at 40, which neither
field moves.

### 13.5 Partition by leaf tag

The trampoline's async `Par` arm sends a branch rooted at an `EffectPoll` node
to the reactor and every other branch to the blocking pool, and joins the two
through a wakeable bridge ([reactor §2.6](../intrinsics/reactor.md)). The
partition key is the node tag the two effect arms already emit, so the
backend's contribution is that every effect leaf carries the tag of its arm.
Classifying a branch, including one rooted at a `Bind`, is intrinsics'.

## 15. The launch node (tag 5)

Launch-and-continue ([spec §10.12.7](../../spec/10-io.md)) runs an effect
whose result is discarded as a detached strand, and continues at once. The
backend builds the node; the strand, its supervisor and the global admission
budget are intrinsics' ([reactor §2.11–§2.13](../intrinsics/reactor.md)).

### 15.1 The node and where it sits

```
[header(16) | tag=5 | launched | result_disposer]
 offset 0     16      24         32
```

`launched` owns one reference to the detached IO sub-tree; `result_disposer`
is the canonical `drop<a>` of its result, or `0`. The node carries no
admission state: a leaf inside the sub-tree carries its own.

The node is always the inner IO of a `Bind` whose continuation ignores its
argument, the slot a `Par` node also occupies:

```
Bind( Launch( <launched sub-tree> ), cont = (fn [_] <continuation>) )
```

The trampoline's `Launch` arm detaches the sub-tree and yields `Unit`, so the
continuation runs without waiting.

### 15.3 Eligibility arrives as a marker

The backend does not decide eligibility. Int's bind-chain analysis emits
`Expr::LaunchContinue` where a step's result is discarded and its tokens are
disjoint from the continuation's, the same disjointness that produces
`Expr::ParBind` ([bind-chain analysis](../int/bind-chain-analysis.md)). The
backend lowers `MonoExpr::LaunchContinue` and never re-derives token
disjointness, which it cannot see at lowering.

### 15.4 Construction

`compile_launch_continue` (`compiler/control_flow/launch.rs`) builds three
values, each moved into the next with no increment:

1. the `Launch` node, `HeapAdt::payload_size(2)`, holding the compiled
   sub-tree and its result disposer (`compile_launch`);
2. the continuation closure, which discards its `Unit` argument;
3. the `Bind` node through the shared bind emitter, with a zero input
   disposer because `Unit` owns nothing.

### 15.5 RC: the node keeps its sub-tree

An IO value is reusable ([spec §10.8.1](../../spec/10-io.md); register R20),
so a `Launch` node forced twice launches twice. The node and each strand
therefore hold separate references:

| Path | Node's reference | Each strand's reference |
|---|---|---|
| Never forced | released by node teardown | none |
| Forced `n` times | released by node teardown | one minted per force by `rc_inc`, released by its strand in any order relative to teardown |

The backend stores the one reference it was handed and reads no `Launch` field
after construction. Intrinsics is the only later reader and writes none
([ownership and disposal §6.3](../intrinsics/ownership-and-disposal.md)).
Teardown is `runtime/free_io_node`'s `Launch` row; the backend emits no
`Launch` glue. A read or write of a `Launch` field outside intrinsics after
construction returns to `arch`
([total concreteness §3.4](../arch/total-concreteness.md)).

### 15.7 Built only at launch sites

A `Launch` node is built only from the marker. A site the analysis declines
lowers as an ordinary `Bind`, which is always sound: whether an eligible effect
runs detached is implementation-determined (§10.12.7). A program with no
eligible site emits no `Launch` node.

### 15.9 Evidence

`compiler/control_flow/par_codegen_tests.rs` holds the backend cells: the node's
size and its three stores, the `Bind(Launch, cont)` nesting, no increment at
the sub-tree store, and no `Launch` node without the marker. A forced node's
reuse and balance are intrinsics' cells
([ownership and disposal §8](../intrinsics/ownership-and-disposal.md)).

## 16. The select node (tag 6)

`race` and `select` run their branches, yield the first to finish and cancel
the rest ([spec §10.12.8–§10.12.9](../../spec/10-io.md)). The runtime is
intrinsics' ([reactor §2.15](../intrinsics/reactor.md)).

### 16.1 The node and where it sits

```
[header(16) | tag=6 | branches | result_disposer]
 offset 0     16      24         32
```

`branches` owns one reference to a `Vec (IO a)`; `result_disposer` is the
common canonical `drop<a>`, or `0`. There is one tag for both combinators and
no mode word, because the runtime treats them identically.

The branches ride a `Vec` because `select`'s arity is a runtime value, which
inline slots such as `Par`'s cannot hold. The `Vec` also carries the
per-branch release, so the node has one owning field.

`(select …)` is an ordinary expression of type `(IO a)`. The surrounding `Bind`
comes from the ordinary bind codegen, and the trampoline's `Select` arm yields
the winner's value to its continuation as any inner node does (§5).

### 16.2 Recognised by name, with no marker

`race` and `select` are written by the user, unlike `Par` and `Launch`, which
are inferred. They are inline IO combinators recognised on the `BuiltinFn`
carrier (`IoCombinator`, `compiler/apply.rs`), as `bind`, `pure` and `sleep`
are. No AST variant exists for them, and the match over `IoCombinator` is
exhaustive, so a new combinator cannot reach codegen without a lowering.

### 16.3 One builder

`select` consumes its owned branch `Vec`. `race a b` first builds a
two-element `Vec` of its owned operands. Both then reach the one node builder.
`timeout` is library code over `race` and `sleep`
([reactor §2.18](../intrinsics/reactor.md)) and has no backend lowering.

### 16.4 Construction

`compile_select_node` (`compiler/control_flow/select.rs`) allocates
`HeapAdt::payload_size(2)` and stores the tag, the branch `Vec` and the
disposer. The `Vec` store is an ownership transfer with no increment, under
the consuming convention of §2.

### 16.5 RC: the node keeps its branches

Nothing outlives the node: every branch is won or cancelled while the
trampoline processes it, so a force takes no reference to a branch.
Cancellation drops a loser's future, releasing its permit and reactor
interest; it does not release the loser's heap sub-tree. Every branch, winner
and loser, is released once, when `runtime/free_io_node`'s `Select` row
releases the `Vec` and the `Vec` releases its elements
([ownership and disposal §6](../intrinsics/ownership-and-disposal.md#6-the-io-family)).
The backend does no per-branch counting.

### 16.6 The winner's value

The node stores no result. The winner's value comes from its own leaf, and the
trampoline transfers it to the surrounding `Bind` or the top-level caller. A
cancelled branch that has produced a value is released through the common
disposer exactly once (§5.1). The result type is the winner's `a`, with no
index; an index-carrying surface would need its own result carrier.

### 16.7 Drop glue

None is backend-emitted: the node is released by `runtime/free_io_node`
(§3), which releases field 0 unconditionally. The disposer word is
non-owning metadata.

### 16.9 Evidence

`compiler/control_flow/select_codegen_tests.rs` holds the backend cells: the
node's size and its three stores for both `race` and `select`, the common
disposer, the `Bind(Select, cont)` nesting, no second increment at the `Vec`
store, and no `Select` node in a program without a combinator.

## 17. The poll seam: scheduling is the platform's

A poll leaf drives its own admission. Its poll function computes the token
from the handle it holds and calls the trampoline-owned context, which offers
`acquire`, the `register_*` calls and `retire`; the trampoline releases on
`Ready` or cancellation ([effect concurrency §4.1.1](../arch/effect-concurrency.md);
[reactor §7](../intrinsics/reactor.md)). Nothing scheduling-related crosses
the codegen↔trampoline seam by a baked value.

### 17.2 The node carries no admission state

The backend bakes no token, capacity, role or descriptor onto a poll node or
onto any handle. A resource handle is an ordinary ADT; its fields start at
offset 24 like every other ADT's.

Fields 1 and 2 of the poll node keep the layout the tag-agnostic readers
expect. Intrinsics' `read_resource_token` and `read_capacity` read field 1 and
field 2 of either effect tag, and the blocking pool's grouping reads the token.
The constants `0` and `1` are what those readers take as unrestricted and
serial, so a poll branch that reaches them is not grouped with any resource.
*Falsifier:* a poll node whose field 1 is not `0`, which would group its branch
under a resource token no leaf acquired.

### 17.3 The env holds the leaf's own arguments

The env holds exactly the arguments of the leaf's declared signature. The
backend synthesises none and peels none, so the platform's `PollEnv::arg(0)`
is the leaf's first declared argument.
