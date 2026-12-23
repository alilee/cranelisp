# cranelisp-intrinsics — local conventions

The voice of the code: API gotchas, heap/RC/reactor invariants with provenance,
and debug hooks for the backend-emitted runtime library. Owned by `/dev` when
narrow-deployed to this crate.

This crate is the **runtime library `cranelisp-backend` emits calls into** (BC
§4b) — paired with `cranelisp-backend`, which depends on it and lowers
`Linkage::Import` string-named calls to these targets. Do NOT restate the ABI /
consumer / catalog contract here — it is the crate-root `lib.rs` `//!` (the
facade doc, `/arch`-approved). Design direction lives in `design/intrinsics/`
(`reactor.md`, `intrinsics-table.md`, `ownership-and-disposal.md`). This file is
only what the next code-touching agent would otherwise re-derive from source.

## Submodule seam map (where the `#[cfg(test)]` lives)

Most modules externalize their tests to `foo/tests.rs` via a trailing
`#[cfg(test)] mod tests;` (the `#[path]` is implicit — the sibling dir):
`alloc`, `catalog`, `diagnostics`, `drop`, `handle`, `heap_string`, `io`,
`io_guard`, `io_observer`, `ivar`, `layout`, `panic`, `platform_host`, `rc`,
`reactor`, `runtime_switches`, `trace`, `trace_format`, and `vec_runtime`.
`heap_access` and `strand` keep `mod tests { … }` inline in their `.rs` files.
`test_child` (child-process cells)
and `source_census` (the production-source walk behind the structural census
tests in `handle` and `io_guard`) are `#[cfg(test)]` support modules; the walk
excludes them and every `tests.rs`, so a token in test code never counts. `drop/rc_balance.rs` is a second test file under `drop/` holding
the `assert_balanced` alloc==dealloc RC-leak assertions (the crate-internal
stand-in for the retired `assert_rc_balanced`, FIXME 0129).

## Heap layout — base-pointer convention (Decision 10/11)

`alloc::alloc_with_rc(payload)` returns the **BASE** pointer: `+0` alloc_size
(i64), `+8` rc (i64, init 1), payload at `+16` (`HeapHeader::SIZE`). All field
access is positive-offset from base (departs from the sketch's interior
pointer). `heap_access::{read_i64,write_i64}` (`pub(crate)`, MED-1/FIXME 0370)
is the single owner of the raw `*(base+off)` primitive — do not open-code it;
it does NOT own the header layout (that is `cranelisp_types::HeapHeader`) nor
the consuming dec sequences (those stay per-module by design).

- **Layout consts are locked by `const _: () = assert!(…)`** (Principle 14).
  `HeapString::{LEN_OFFSET=16, DATA_OFFSET=24}` are `pub(crate)` and read only
  in `heap_string`; every other String reader goes through its functions (row
  SL-1). `vec_runtime::{LEN_OFFSET=16, CAP_OFFSET=24, DATA_PTR_OFFSET=32}` are
  public, read by the backend and the binary with no duplicate copy. A Vec is
  TWO allocations — RC'd struct `[hdr|len|cap|data_ptr]` (40B) + a plain
  (non-RC) `cap*8` data buffer. Changing any offset is a version bump, not a
  guard.
- **BASE vs PAYLOAD is the recurring footgun.** `heap_alloc` (`runtime/alloc`)
  returns base; `heap_alloc_payload` returns base+16 and is the ONLY correct
  wiring for `HostCallbacks::alloc` (DLLs write from payload 0). DEF-6 (S86)
  corrupted the RC header one node per host↔DLL crossing by wiring the base
  form; the crate-private `platform_host::host_callbacks()` is the one
  construction site, reached by other crates only through
  `load_platform_manifest`, and its fn-ptr identity is pinned by
  `host_callbacks_alloc_is_payload_returning`.
- `cranelisp_alloc_with_tag` builds `[hdr|tag@16|field_0@24|…]` byte-identical
  to the backend's `HeapAdt` emission so a host-built ADT is indistinguishable
  from a JIT-built one. A field count of 0 builds a field-less constructor's
  block, for a type whose case holds it as a block; the platform asks its
  schema's case which to build.

## RC discipline (BC §4b invariant 3)

- **Blessed entry points**: inc → `rc::rc_inc` (crate-private; other crates
  mint through `Borrowed::to_owned` / `to_owned_as`); shallow dec →
  `rc::consume_shallow`. Open-coded `fetch_add`/`fetch_sub` at extern sites
  must route through these (Principle 7). Inc uses `fetch_add(1, Release)` — the NFR C.4.1 floor
  (`spec/appendix-c-nfr.md` §C.4.1); dec uses `Release` + an `Acquire` fence on
  the free path.
- **`consume_shallow` is NOT safe for Vec (separate data buffer), closures
  (embedded drop glue), or ADTs with heap fields** — those recurse through
  `drop::consume_{slist,sexp,vec_of_heap,io_tree}`, which mirror the backend's
  inline drop glue (`emit_rc_dec_with_inline_drop_glue`). Pick the wrong
  consume fn and you leak or dangle.
- **The type decides tag or block** (`ownership-and-disposal.md` §2.1): the
  crate holds no bound and tests no word itself. `rc_inc`, `consume_shallow`,
  `to_owned` and every consuming entry but `consume_slist` take a block only —
  a tag there faults; it is not skipped. A word of a sum type is read through
  `Borrowed::classify(repr)` and minted through `to_owned_as(repr)`, with the
  type's `SumRepr` (`SLIST_REPR` for `SList`; a trace ADT's case from its
  descriptor). An `SList` block's stored tag decides its fields: `SNil` held as
  a block has none.
- **A final release that owns children goes through the release drain**
  (`ownership-and-disposal.md` §4.1, row DG-1): hand the zero-count block and
  its discharge to `drop::drain_discharge`; never call a discharge from
  another discharge's frame. `consume_io_tree` and `consume_closure` defer
  this way; the `Sexp` walk keeps its private work list. A holder that keeps
  code mapped across a release records its drop as a pair before entering
  the release, as `platform_host::release` does, because the release can
  return with its pairs still pending.
- **An `Effect` node owns its platform thunk** (`ownership-and-disposal.md`
  §6.2): a force borrows it; the IO teardown tail discharges it once through
  `cranelisp_platform::drop_effect_thunk`. Build test `Effect` nodes with
  `io::test_effect_node` (the platform constructor) and free them through
  `consume_io_tree`/`dec_shallow_io`. A hand-boxed thunk compiles and is UB at
  the call; a raw `dealloc` leaks the captures.
- **IVar spark RC stays SeqCst-atomic** (Decision 13) and is deliberately NOT
  covered by the `NONATOMIC_RC` switch — a small fixed per-spark cost, not the
  per-node data RC the volume claim is about (arch R4 scoped `heap.rs`/`rc.rs`/
  `drop.rs` only).

## Known asymmetries (misread as bugs)

- **`intrinsics_table()` deliberately EXCLUDES real intrinsics**: the catalog is
  *string-named, user-code-dispatched, backend-emitted* targets only.
  `cranelisp_alloc_with_tag` (Rust-path host callback), `cranelisp_check_layout_hash`
  (startup-object only), and the `pub(crate)` stat/check hooks (`rc_dec_check`,
  `rc_stat_{inc,dec}`, `reuse_{hit,miss}_stat`, `extern_adapt_str_len_stat`,
  catalog-referenced by fn-ptr) are all absent by design. Absence ≠ omission.
- **`CRANELISP_NONATOMIC_RC` is UNSOUND above one worker** (lost-update race →
  UAF/leak). Measurement-only, at `RAYON_NUM_THREADS=1`; excluded from the
  canonical `nextest` run. Never ship it.
- **Byte-identical-off is a hard discipline**: every `*_STATS` / dec-check hook
  emits ZERO IR when its env gate is off (the codegen-time gate lives in the
  backend). `reuse_hit`/`reuse_miss` print `0` — placeholder honesty; their
  runtime writer lands at increment-II slot-reuse (`ownership-codegen.md` §6.5).
  `rc_nonatomic`/`rc_atomic` in `[RC_STATS]` are **codegen-time**
  counts (backend is the writer) — honestly `0` in a separate `--link` run.
- **Reactor `host` is a raw `*mut Reactor`, NOT derived from `&Reactor`** (B1
  provenance, `build_host_ctx`): poll-fns reborrow `&mut` and mutate through it,
  `turn()` mutates between polls; a shared-ref tag would be UB under Stacked/Tree
  Borrows. Both paths share one raw provenance; sound only because their `&mut`
  lifetimes never overlap (poll-fns inside `Future::poll`; `turn()` only
  between). Do not "clean this up" to a reference.
- **No hand-written `Drop for EffectPoll`** — the `_interest: ReactorInterest`
  field's own drop glue IS the fd/timer active-deregistration path (the
  cancellation leak fix, Principle 18). Adding a manual `Drop` double-frees.
- **Reactor + `mio`/`futures` are UNCONDITIONAL** (the `concurrency-runtime`
  feature was retired S96, `platform-interface.md` §6.8.0a); never reintroduce a
  `#[cfg]` split. Every drive constructs its `mio::Poll` eagerly, including for a
  pure-blocking program. Lazy construction is a workload-triggered refinement
  (`design/arch/effect-concurrency.md` §6). `reactor` and `strand` are `pub(crate)`:
  no cross-crate consumer, and no `/strand` reader exists outside in-crate tests.

## Debug hooks

**Every variable below that the runtime reads is a `runtime_switches::Switch`
member, read only through that module**; `CRANELISP_NO_LENIENT` is the
backend's, read at compile time (`design/intrinsics/process-lifecycle.md` §2). Add a
switch as a member, never as a direct environment read: the
`runtime_switches` census test fails on any `std::env` read elsewhere in
non-test source. In the compiler process the members come from the process
environment; in a `--link` executable they are the values baked at link time,
and setting one on the produced program has no effect. An install after any
read is a configuration fault.

| Env var | Effect | Provenance |
|---|---|---|
| `CRANELISP_RC_TRACE=1` | stderr `[RC] op ptr rc tag@16` per alloc/free/inc/dec (debug builds only) | `rc.rs` |
| `CRANELISP_HEAP_SCAN` | full-heap header-integrity scan at every alloc/free; fires on the first clobbered `alloc_size` (debug only) | FIXME 0494 bug #2 |
| `CRANELISP_RC_DEC_CHECK` | backend emits `rc_dec_check` before each inline dec — catches a dec of an already-freed ptr AT the dec (codegen gate) | FIXME 0494 |
| `CRANELISP_RC_STATS` | `[RC_STATS]` atexit line (rc_inc/dec, allocs/deallocs, per-mechanism family, `alloc_bytes`) | S99/S102-I/S105 |
| `CRANELISP_NONATOMIC_RC` | non-atomic RC RMW (unsound >1 worker; isolates atomic-instruction cost) | S99 W0 |
| `CRANELISP_SPARK_STATS` | `[SPARK_STATS]` atexit — spark spawns + `ivar_force` outcomes + executing/peak utilization signals | S104 W0 / FIXME 0534 |
| `CRANELISP_SPARK_BUDGET=N` / `_CORE_MULT=k` / `_SATURATION_GATE=1` | in-flight-spark cap; default `k=2 × threads` (M-dynamic, default-on; `k=4` = pre-S104 static budget, `k=0`/`BUDGET=0` = fully serial); saturation gate = `1×` | S104 W2 §2.8.3 |
| `CRANELISP_NO_LENIENT` / `_SPARK_MAX_DEPTH` / `_HIER_DECLINE` / `_IVAR_SPIN=1` | disable lenient eval / depth cap / hierarchical decline / restore pure busy-spin wait | `ivar.rs` |
| `CRANELISP_REACTOR_BACKSTOP_MS=N` | opt-in limit on one reactor drive, to catch an armed leaf that never readies: exits 70 with one line. Unset, zero or unparsable = no limit; the runtime has no default | `reactor.md` §8.2 |
| `CRANELISP_DEGREE=N` | program-degree throttle | `reactor.md` §2.13 |
| `CRANELISP_QUARANTINE_FREED` (+ `_MAX_BYTES=N`) | M1 — withhold freed blocks from the system allocator so `is_live` stays false forever (stale-dec/inc asserts fire deterministically); FIFO-release the coldest past `N` bytes (unset = unbounded) | S113 W5a / `design/intrinsics/diagnostic-modes.md` §3 |
| `CRANELISP_SCRUB_FREED` | M2 — poison header+payload with `0xDEAD2FEE_DEAD2FEE` at the free seam (a stale read is wild-negative / non-canonical ptr / underflow-tripping rc) | S113 W5a / diagnostic-modes.md §3 |
| `CRANELISP_ALLOC_PARITY` (+ `_DUMP`) | M3 — atexit hard-check `ALLOC_COUNT==DEALLOC_COUNT` (+ empty live-set in debug); dump then non-zero abort on imbalance. `_DUMP` = print-and-continue ledger, no abort | S113 W5a / diagnostic-modes.md §3 |
| `CRANELISP_RC_DEC_CHECK` | ALSO release-gates the intrinsic-body RC/alloc seam checks (A1 inc `rc>0` / A2 `consume_shallow` / A3 drop-glue `atomic_dec_rc` underflow / A4 dealloc size-sanity) — a located hard-fail, not just the codegen dec-check hook | S113 W5a / diagnostic-modes.md §5 |
| `CRANELISP_TEST_FAULTS=s116-detection-proof-v1` + `CRANELISP_TEST_FAULT=<one spelling>` | arms the crate-private fault-plant protocol (the eight `FaultPlant` spellings). BOTH values are required and exact; unknown/empty/multiple spellings abort with `[CRANELISP TEST-FAULT CONFIG ERROR]`. Test-only in purpose, compiled in so an e2e child proves the real wiring | S118 W2a / diagnostic-modes.md §7 |

The three memory-safety diagnostic modes (M1/M2/M3) + the seam asserts (A1–A4)
live in `src/diagnostics.rs`. **Byte-identical-off**: all-off = today's code (one
cached bool load per gate, no list constructed, no atexit registered). They hook
the two existing funnels (`alloc::alloc_with_rc`, `alloc::dealloc`) + the two
always-on counters — no ABI/catalog/`cranelisp-types` surface, no emitted-IR
change, identical in `--run`/REPL/`--link`. Fixed order in `dealloc`: capture
`FREED_TRACKED` identity → (M2) scrub → (M1) quarantine-or-release → count. The
A1 debug `is_live` assert is the always-on inc-half of the FIXME-0494 dec-half
check; A2–A4's release variants read only the RC field / size (the `is_live` /
double-free / header-integrity halves stay debug-only — they need `LIVE_ALLOCS`;
M2 poison + M3 parity are their release faces).

**The gated seam checks are PREchecks (S118, `diagnostic-modes.md` §7.5) — do not
move them.** `diagnostics::seam_precheck(ptr, site)` is the single owner and runs
at the TOP of `rc_inc` / `consume_shallow` / `atomic_dec_rc` (and `dealloc`'s
header check above the debug tracking block): above the RMW it guards AND above
the always-on `debug_assert!` twin. Both orderings are load-bearing —
validation-before-mutation (Principle 25), and in the debug profile the twin
would otherwise abort first so the release face is never reached. The A1/A2/A3/A4
detection triplets fail on a revert of the ORDER alone, not just of the check
(evidence: `diagnostics/tests.rs` row comments). The post-RMW gates deliberately
stay — the precheck covers the planted single-threaded case, they keep the
concurrent-race window. Its header-plausibility predicate deliberately does NOT
require an 8-aligned `alloc_size`: a `HeapString`'s total is `16 + 8 + byte_len`
raw bytes (27 for `"abc"`), and an alignment clause would hard-fail every string
dec in the armed lane (FIXME 0879).

**The fault-plant protocol (§7.1/§7.2) is closed and crate-private**: three
events (`PostAlloc`/`PreFree`/`PostFree`), three actions
(`CapturePlant`/`SuppressFree`/`ExtraDischarge`), one `pub(crate)`
`fault_observation()`. The hook only observes or applies a ledger action —
**every corruption is a fixture write** through `heap_access::write_i64` against
the identity the hook captured, which is what keeps it from becoming an
arbitrary-pointer-write API. Do not add counter setters, callbacks, or a
replacement allocator here. Plants select deterministically by the exact
`PLANT_MARKER_PAYLOAD` size (rows needing a specific allocation) or fire on the
first matching event (the two ledger rows). Arming is **child-`Command` +
`env_clear` only** — never suite-global, never `set_var` (a `LazyLock` already
forced makes `set_var` a no-op that merely LOOKS armed; `tests/detector_arming_
discipline_guard.rs` is the standing gate). The plant children in
`diagnostics/tests.rs` are ordinary non-ignored tests that no-op unarmed, so
unarmed byte-inertness is executed on every suite run.

**A fault ends the process** (`design/intrinsics/process-lifecycle.md` §1).
`panic::terminate` is the only fault exit for ordinary execution: platform
dispatch faults (`io_guard`), runtime defects (the supervised-strand
`catch_unwind`), the opt-in reactor backstop and configuration faults all enter it.
There is no language-panic kind and no exported raise entry (row PN-1). The terminator claims termination once per process (later
claimants park forever, never return), flushes stdout, writes one stderr report
and exits; nothing is carried back to a host, so there is no error slot, no
ferry and no fault arm in the trampoline (`TrampolineOutcome::Stopped` means
cancellation only). Stack exhaustion is the one exception: the
trap handler reports it in signal context through
`panic::report_stack_exhaustion` (same claim, one `write(2)`, no formatting)
and dies on the signal (`process-lifecycle.md` §1.9). Keep everything the
handler reaches async-signal-safe.
Test any path that ends the process as a child-process cell through
`test_child` (`selected` + `run`), never in-process: the ending exits the test
process.

**Cancellation contexts** (`design/intrinsics/reactor.md` §2.19): each
`select` branch drives its own `Supervisor` (a child of the one it executes
in); dropping the branch's `ContextOwner` cancels it. The winner's context
joins the enclosing one as one member, driven until empty. Do not move a
polled strand into another `FuturesUnordered`: wakers it stored in the reactor
point at the old set's run queue and would never wake it (planted and observed
in `src/io/tests.rs::a_strand_launched_in_a_winning_branch_runs_to_completion`).
