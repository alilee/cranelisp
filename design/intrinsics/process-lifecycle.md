# Process start and termination — runtime switches, faults and exhaustion

Owner: `/design` (intrinsics). How the runtime gets its configuration when a
process starts, how it ends the process on a fault, how it reports stack
exhaustion, and how the program driver returns only once the runtime's work
has settled.

**Status.** §2 is in source (S123). §1 is the S126 design for rows
[PN-1](../arch/interfaces.md#the-panic-entry-removed-row-pn-1) and
[SD-1](../arch/interfaces.md#the-exhaustion-diagnostic-row-sd-1). Row SD-1, the
trap guard, stack exhaustion and allocation failure of §1.8–§1.10, is in the
uncommitted tree (read 2026-12-01). Row PN-1 is not: source still has the
language-panic entry `runtime/panic`. §3, the driver's quiescent return, is
row [DQ-1](../arch/interfaces.md#the-driver-returns-quiescent-row-dq-1) and is
in the uncommitted tree (read 2026-12-02): the `SparkTask` guard and the
`LIVE_SPARK_TASKS` count in `ivar.rs`, and the wait at the end of
`cranelisp_run_program` in `panic.rs`. The row's amendment, a second caller
obligation (§3.3), is not yet in the driver's rustdoc.

The boundary contract is `arch`'s
([bounded contexts §4b](../arch/bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics)
invariants 13, 14 and 18). Rows PN-1 and SD-1 restate invariants 13 and 14 with
the source change. This document is the intrinsics interior that realises them.

Governing requirements:

- `spec/12-runtime.md` §12.7: runtime panics are not a language category;
  every primitive reports failure through its type.
- §12.7.5: on stack exhaustion or failed allocation, a one-line diagnostic
  naming the cause on stderr, where the platform permits and at no cost to
  execution that does not fail; the process may end by signal or by a
  non-zero status (user rulings S126-Q6, 2026-11-30, and the failed-allocation
  ruling of the same day).
- §12.7.6: the dispatch-fault report is implementation behaviour, not a
  language requirement. §12.7.8: a compiler or runtime defect may end the
  process on its signal.
- `repl/spec/00-cli-invocation.md` §0.8: every applicable non-agent
  `CRANELISP_*` switch effective at `--link` is fixed in the executable, agent
  settings are never baked, a linked program reads its environment only
  through a platform, and the linked worker pool uses the core count.

The environment-file supply that precedes every reader in the compiler process
is `design/int/`'s ([environment](../int/environment.md)).

| § | Topic |
|---|---|
| 1.1 | One claim, two endings: the terminator and the signal-context ending |
| 1.2 | Threads |
| 1.3 | What the terminator retired, the language panic included |
| 1.4 | Exit-time diagnostics |
| 1.5 | Diagnostic data |
| 1.6 | Consequences for other surfaces |
| 1.7 | Evidence seams |
| 1.8 | The trap guard: one disposition, armed per thread |
| 1.9 | Stack exhaustion |
| 1.10 | Allocation failure |
| 2 | Runtime switches |
| 3 | The driver returns quiescent |
| 4 | Public surface |

---

## 1. Termination on a fault

### 1.1 One terminator

The crate ends the process because of a fault in exactly two ways, and both
take the same process-wide claim, so one report is ever written.

- **The terminator**, for a fault raised in ordinary execution. It is
  crate-private, takes a closed fault value and never returns.
- **The signal-context ending**, for stack exhaustion, which is detected inside
  the trap handler where the terminator's formatting, locking and exit cannot
  run (§1.9).

| Fault kind | Raised by | Report | Ending |
|---|---|---|---|
| Platform dispatch fault | the IO dispatch guard (`io_guard`) after a platform `Effect` thunk faults (§1.8) | the platform function name and the cause | status 1 |
| Runtime defect | the supervised-strand boundary's `catch_unwind` (`reactor.md` §2.12) | `error: runtime defect: `, then the Rust panic payload | status 1 |
| `OneShot` backstop expiry | the reactor drive (`reactor.md` §8.2) | the backstop diagnostic | status 70 |
| Switch-install misuse | the switch install entry (§2.1) | a located configuration message | status 1 |
| Unknown release key | the platform `release` callback ([platform host](platform-host.md) §6) | the key a platform released a block under, unregistered | status 1 |
| Stack exhaustion | the trap handler ([§1.9](#19-stack-exhaustion-row-sd-1)) | `error: stack exhausted` | the trapping signal |

There is no language-panic kind (row PN-1). Every raiser it served is gone with
its rule: the emitted division and index checks and the primitive division body
with row RP-1, the match safety net with spec §6.5.3, the empty `select` with
`reactor.md` §9, and the nested trace with row TR-2
([trace runtime](trace-runtime.md) §7). `runtime/panic`, its catalog row, the
panic prefix and the published exit status leave together, built last.

The terminator, in order:

1. **Claims termination once per process.** The first caller wins a
   process-wide atomic claim. Every later caller, on any thread, parks forever
   and never returns. Returning would resume the program after a fault, and
   two concurrent `exit` calls would be unsound, because libc `exit` is not
   safe to call concurrently.
2. **Flushes the process's buffered standard output** so that output written
   before the fault precedes the report. The `stdio` platform writes
   unbuffered through `write(2)`, so the flush only matters for host-side Rust
   output, such as the REPL echo and the `Executing IO…` notice.
3. **Writes the report** as one preformatted buffer in one write, so another
   thread's stderr output cannot split the line.
4. **Exits the process** with the fault kind's status through
   `std::process::exit`. Exit-time handlers run (§1.4).

Report composition is a pure function of the fault value. The terminator's
module holds the only copies of every template, the report stream and the exit
statuses, which are crate-private. Stream: stderr, plain text, in every mode.
The terminator reads no mode and no host state.

**How a supervisor tells endings apart.** The compiler test runner classifies
an ended child by its exit status or signal and its last stderr line
([test runner §6.5](../int/test-runner.md#65-the-test-child)); it names no
item of this crate once row PN-1 is built. Status 1 is shared by four kinds,
so no consumer may classify by status alone.

**Every report is one line.** Each piece of text the terminator inserts — a
platform function name, a dispatch cause, a defect payload or the backstop
diagnostic — passes through one wrapper:

- **Escaped:** every control character (`char::is_control`) and the Unicode
  line and paragraph separators, U+2028 and U+2029. Each is written as its
  Rust-style escape, such as `\n`, `\t`, `\u{1b}` or `\u{2028}`.
- **Unchanged:** all other text.

So no inserted text can end the report's line or start a second line that
imitates another report. The line's only terminator is the one the template
appends. The rule applies to framing only. It is not a content filter (§1.5).

Two characters are deliberately not escaped:

- **The backslash.** A text containing a literal backslash and `n` reads the
  same as an escaped line break, so the report cannot always be decoded back
  to the original. That is accepted. No consumer decodes the text: the test
  supervisor quotes the line, and people read it. Escaping the backslash would
  double every backslash in ordinary text, such as Windows paths, to protect a
  decoding that nobody performs.
- **Other Unicode format characters,** such as bidirectional overrides
  (U+202A–U+202E, U+2066–U+2069) and zero-width joiners. They can change how a
  terminal displays the rest of the line. They cannot add a line or change the
  line's leading bytes. The text comes from the program and its platforms,
  which the operator controls (§1.5). **Trigger to revisit:** a report sink
  that renders text from a party the operator does not control.

**The runtime-defect report.** It is `error: runtime defect: <payload>`, on
one line. The payload is the Rust panic payload when that payload is a `&str`
or a `String`; any other payload is reported as one fixed placeholder. The text
is diagnostic, not normative.

**Why the runtime ends the process rather than returning a fault to a host:**
the fault is raised inside JIT frames that have no unwind tables, so control
cannot reach a host boundary without either returning a placeholder value or a
non-local jump that skips Rust destructors. Exiting at the raise needs neither.
Destructors that do not run are leaks, which `spec/12-runtime.md` §12.7.8
permits.

### 1.2 Threads

- **Any thread may terminate.** A fault on a rayon worker running a spark, a
  `Par` blocking branch, the reactor thread or a REPL evaluation thread ends the
  process from that thread. No thread joins another.
- **The reported fault is the first to win the claim.** Under concurrent
  evaluation which one wins is unspecified.
- **Losers never run program code again.** A parked loser holds whatever frame
  raised it. It is reclaimed by the process ending.
- **A Rust panic in intrinsics code is a defect.** Outside the
  supervised-strand boundary it cannot unwind out of an `extern "C"` entry, so
  the process aborts with Rust's message, which §12.7.8 permits.

### 1.3 What the terminator retired

No fault is ever carried back to a host, so everything that existed to carry
one is gone, and none should return:

- **The language-panic entry** `runtime/panic`, its catalog row, the panic
  prefix and the published panic status (row PN-1).
- **The thread-local error slots** and every take, set and peek over them.
- **The fork-join ferry**: the IVar `error` field and its re-raise on every
  reader, the `Par` worker-to-join ferry at both sites (`reactor.md` §2.6), and
  the inline-claim save and restore around a thunk. The IVar layout is
  intrinsics-private: the backend reads only the IVar RC offset.
- **The trampoline's post-arm slot checks** (`reactor.md` §4) and the fault arm
  of its stopped outcome. Stopping remains for cancellation only, so no fault
  path returns through the loop
  ([trampoline ownership transitions](ownership-and-disposal.md#7-trampoline-ownership-transitions)).
- **The supervisor's failure policy** and its `StrandFailed` event. The
  supervisor still owns completion, result disposal, the global permit and
  cancellation (`reactor.md` §2.12).
- **The program driver's outcome struct.** `cranelisp_run_program` returns the
  program's reduced result word and has no error kind.

The dispatch guard stays. It is still the one place that turns a faulting
platform thunk (a Rust panic payload or a caught hardware signal) into a
reported termination instead of a raw signal death (§1.8).

### 1.4 Exit-time diagnostics

`std::process::exit` runs the registered exit handlers on the terminating
thread while other threads may still be running.

- **The counts are approximate only after a fault.** `[RC_STATS]` and
  `[SPARK_STATS]` still print after a terminator exit. They read atomic
  counters while other threads may still be running, so those counts are
  approximate. After a clean return from the driver they are settled: the
  reactor has drained and no spark task is live (§3). A host thread that is
  still running compiled code at exit is the host's to have joined.
- **M3 parity stands down after a fault termination.** A fault leaks
  frame-owned values by permission, so an imbalance after one is expected. The
  hard check reads the termination claim; when it is held, it prints one line
  saying that parity was not checked and does not abort or change the exit
  status ([`diagnostic-modes.md`](diagnostic-modes.md) §3).
- **The signal-context ending runs no exit handler**
  ([§1.9](#19-stack-exhaustion-row-sd-1)). No statistics
  line and no parity line follows an exhaustion report.
- **Host flushes are the host's.** int registers its trace-sink flush as an
  exit handler ([observability §7.1](../int/observability.md#71-process-exit-and-panic-wiring)).
  It needs no runtime API.

### 1.5 Diagnostic data

The reports carry fixed texts, platform function names, platform fault causes
(a platform panic payload or a signal name) and Rust panic payloads from
runtime code. These are program, platform and runtime text that the operator
already controls, written to the process's own stderr. No credible protected
value reaches this sink, so no filtering is designed. The exhaustion report
carries no data at all.

### 1.6 Consequences for other surfaces

Stated for their owners; the governing rows are PN-1 and SD-1.

- **`design`(int).** The binary calls `panic::install_trap_handlers()` first in
  `main`, before the environment supply and before any thread exists (row
  SD-1). The test runner classifies a child's ending by status or signal and
  its last stderr line (user ruling S126-Q7). The linked stub calls
  `cranelisp_run_program`, then exits through its clean path only.
- **`design`(backend).** Nothing emitted calls into the terminator; the raise
  module is deleted with row PN-1. No emitted stack check exists (row SD-1).
- **`design`(primitives).** No primitive body raises. An unknown-tag arm in
  marshalling is a defect and ends as one.
- **Platforms.** `poll-pool` drops its `runtime/panic` import. A platform
  fault still ends the process through the dispatch guard.

### 1.7 Evidence seams

`qa` allocates in the
[S126 evidence delta](../../tests/plan/s126-evidence-delta.md). The seams this
design offers:

- **In process:** report composition is a pure function of the fault value,
  and the claim is a pure state transition, so both are unit-testable without
  exiting. One-line framing: every kind composed with a multiline payload
  yields one line; a single-line payload is reported verbatim (the control).
- **Child process:** status, report, ordering and the two-raiser single report
  use the harness shape in [`diagnostic-modes.md`](diagnostic-modes.md) §7.6.
  The detection proof is a terminator that returns instead of exiting, which
  turns the ordering and one-report cells red.
- **The dispatch-fault cells of `spec/12-runtime.md` §12.7.6 are a safety
  fence on [§1.8](#18-the-trap-guard-one-disposition-armed-per-thread).**
  The report is implementation behaviour, but the guard's per-thread arming is
  a real hazard: one platform call's return must not remove another thread's
  protection. `tests/platform_errors.rs::overlapping_platform_trap_reports_fault_without_signal_death`
  and its non-overlapping control are the measured grade of that property, so
  they stay, reclassified from acceptance to fence. Cells that assert the
  removed panic prefix are retired.
- **Exhaustion and allocation failure:** §1.9 and §1.10.

### 1.8 The trap guard: one disposition, armed per thread

The handler serves two purposes: it recovers a hardware trap in platform code
as a dispatch fault, and it reports stack exhaustion (§1.9). The signal
disposition is process state and the jump context is thread state, so only
thread state changes per call. `io_guard.rs::run_trap_guarded` is the guard;
`force_effect_thunk_protected` runs `call_effect_thunk` inside it and maps a
returned signal to the dispatch fault.

- **Installed once, before the first language frame, never restored.** The
  install sets the handler for `SIGFPE`, `SIGILL`, `SIGBUS` and `SIGSEGV` with
  `sigaction`, `SA_SIGINFO` and `SA_ONSTACK`, under one `Once`. Three callers
  reach that `Once`, and the first wins:
  - in the compiler process, `panic::install_trap_handlers()`, which the
    binary calls first in `main`;
  - in a linked executable, `cranelisp_install_runtime_switches`, which the
    startup stub already calls first (§2.2);
  - the first guarded call, for a process that called neither, such as a unit
    test.

  The install reads no switch, so it does not disturb the rule that switches
  install before their first read.
- **The previous actions are recorded before any handler is installed.** The
  install first reads all four actions with a query-only `sigaction`, then
  installs. So from the moment the handler is live it can find the action it
  replaced, including for a trap delivered during the install itself. In the
  compiler process the recorded `SIGSEGV` and `SIGBUS` actions are Rust's own
  stack-overflow handler.
- **The jump context lives on the calling frame.** Each guarded call places its
  jump buffer in its own frame and publishes a pointer to it in a thread-local
  slot for the extent of the closure. A drop guard puts the slot's previous
  value back on return, so a nested call on one thread leaves its caller armed.
  The slot is a const-initialized cell with no destructor, so the handler reads
  it with a plain thread-local load.
- **The handler's decision, in order.**
  1. If this thread's slot holds a context, the handler clears it and jumps
     there, and the call returns the signal. A trap inside a guarded platform
     call is a dispatch fault whatever its cause, stack exhaustion included.
  2. Otherwise, if the trap is stack exhaustion (§1.9), the handler takes the
     signal-context ending.
  3. Otherwise the trap is not the runtime's. The handler forwards it to the
     recorded action: it calls a previous handler with the arguments that
     action expects, ignores it if it was ignored, or restores the default and
     re-raises, so the process dies on the signal as it would without the
     runtime.

  The default-action restore, on paths that end the process, is the handler's
  only disposition write after the install.
- **Concurrent traps.** Two armed threads that trap together each jump to their
  own context and enter the terminator; the claim admits one report.
- **The closure must not unwind.** A panic leaves through the guard with the
  slot restored, but the closure's frames are not a supported jump target.

**One writer in the workspace.** Intrinsics owns the four dispositions
([BC §4b invariant 14](../arch/bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics)).
The binary calls the install and writes no disposition. Two censuses keep it
so, at two grains:

- the workspace census, `src/expander/trap_dispositions_tests.rs`, admits only
  this crate's guard module as a writer in any workspace member;
- the crate census in `io_guard/tests.rs` pins the writer sites inside the
  guard module by function — the install, the default-action restore and the
  query — so a per-call restore added to the guard module itself fails. Its
  planted writer is the detection proof. The exhaustion ending reuses the
  default-action restore, so the pinned set does not grow.

`panic::install_trap_handlers()` is the public face of the install; the
handler, the slot and the census stay in `io_guard`.

**Grades.**

| Property | Grade |
|---|---|
| A guarded call's return never removes another thread's protection | *Structural* within the workspace: after the one install no code path writes the dispositions, kept so by the two censuses, each with a planted-writer detection proof |
| An armed trap on any thread is reported, overlapping or not | *Measured* by `tests/platform_errors.rs::overlapping_platform_trap_reports_fault_without_signal_death` and its non-overlapping control |
| An unarmed trap that is not exhaustion behaves as it would without the runtime | *Measured* by the forwarding cells below |
| The handler is installed before the first language frame | *Measured* by T-STACK's macro-clause and linked cells (§1.9) |
| Reading the slot in the handler is async-signal-safe | *Asserted, with a named falsifier*: a target where a const-initialized, destructor-free thread-local is lazily allocated on first access |

**Unit evidence**, in `crates/cranelisp-intrinsics/src/io_guard/tests.rs`;
the cells that write dispositions run in re-executed children
([`diagnostic-modes.md`](diagnostic-modes.md) §7.6):

- a trap inside a guarded extent returns its signal, and the install routes all
  four signals to the handler;
- thread A's guarded call returns while thread B is still guarded, and B's trap
  is recovered, with the order fixed by barriers;
- after a guarded call returns, each signal's installed action is still the
  handler;
- an unarmed trap that is not exhaustion, under a default action, kills the
  child by the signal with no exhaustion line;
- an unarmed trap reaches a previous `SA_SIGINFO` handler with its arguments,
  including one delivered during the install;
- a trap in an outer extent after an inner call returns is recovered by the
  outer call;
- `install_trap_handlers` called twice, and then a guarded call, installs once;
- the crate census and its planted writer.

### 1.9 Stack exhaustion (row SD-1)

**What a user sees.** A program that exhausts its stack, on any thread and in
every mode, ends with one stderr line, `error: stack exhausted`, and dies on
the trapping signal. The compiler's own recursion (defect 1067's class) is
reported by the same line; the line names the cause and not whose frames
caused it.

**Detection, at no cost to execution that does not fail.** No emitted check
exists and no per-call work is added. The handler alone decides, and only
after a trap.

- **The classification.** A `SIGSEGV` or `SIGBUS` that no guarded call armed
  is exhaustion when its fault address lies within the window of the
  interrupted stack pointer, read from the signal context: at most 64 KiB
  below it or above it. A stack overflow faults on the first unmapped address
  below the stack, which is within one frame of where the stack pointer has
  reached, whatever the size of the guard gap; a defect's wild access is not
  next to the stack pointer, because the stack around it is mapped.
- **The window is an intrinsics constant**, one private value beside the
  handler. It needs neither a backend frame bound nor stack probes: a frame
  larger than the window makes a missed report, and a missed report is an
  unarmed trap like any other, forwarded to the recorded action.
- **Why not the thread's recorded bounds.** Row SD-1's rule is "the fault
  address against the faulting thread's guard region". The handler cannot read
  a thread's bounds when the trap arrives: the system query is not
  async-signal-safe and, for the main thread, reads a file and allocates. Bounds
  recorded in advance would need a hook on every thread that runs language
  code, and the binary's own threads (the REPL evaluator, the compile workers)
  start without one. The stack-pointer window locates the same guard region
  from the trap itself, on every thread, with no hook. Row SD-1 states this
  rule (`arch`, 2026-12-01); it adds no item.
- **Grade: asserted, with named falsifiers.** A stack exhaustion reported
  without the line, where a frame larger than the window faults outside it; or
  a non-exhaustion trap reported as exhaustion, where a defect faults within
  the window. In the compiler process a missed
  exhaustion is forwarded to Rust's handler, which still names the overflow on
  two lines; in a linked executable it dies on the signal with no line.

**The ending, in signal context.** The handler runs on the alternate stack and
does only async-signal-safe work:

1. it takes the termination claim; if another thread already holds it, this
   thread parks in a signal-safe wait and never returns;
2. it writes the fixed line with one `write(2)` to stderr; the report allocates
   nothing and inserts no text;
3. it restores the signal's default action and returns, so the faulting
   instruction re-executes and the process dies on the signal.

It does not flush buffered stdout and runs no exit handler: neither is safe
from a handler, and a thread that overflowed may hold the locks they take.
Host-side output still in a Rust buffer can be lost, which §12.7.5's
no-recovery bound permits.

**Every thread that runs language code has an alternate signal stack.**

- *Compiler process.* Rust's runtime gives the main thread and every thread it
  spawns an alternate stack, because it installed its own overflow handler at
  start-up. Asserted; T-STACK's `--run`, REPL and macro-clause cells are the
  falsifier.
- *Linked executable.* A staticlib has no Rust runtime start, so no thread has
  one. `cranelisp_install_runtime_switches` gives the main thread one, and the
  global worker pool it builds (§2.3) gives each worker one as the worker
  starts. Those are the only threads a linked program runs language code on:
  the reactor runs on the calling thread and sparks and blocking branches run
  on the pool. *Falsifier:* a thread the runtime spawns outside the pool.

**Evidence seams.**

- *Module, in process:* the classification is a pure function of the fault
  address, the stack pointer and the signal, so its window, its edges and a
  wild address are unit rows with no signal raised.
- *Module, child process:* a deliberate overflow in a re-executed child, after
  the install, prints exactly the line and dies on `SIGSEGV`; the control, a
  null dereference in the same child, prints no exhaustion line. The detection
  proof is a handler with the classification removed.
- *End to end:* T-STACK's five cells, retargeted by `qa` to the line and a
  signal ending, with its shallow control.

### 1.10 Allocation failure

Every runtime allocation ends in Rust's allocation-error path on a null
result, which writes `memory allocation of N bytes failed` and aborts: the
§12.7.5 diagnostic with no mechanism added. The funnels are
`alloc::alloc_with_rc` and the Vec data buffer in `vec_runtime`.

- **The trace swap's tables take the same path:** they are ordinary Rust
  allocations ([trace runtime](trace-runtime.md) §7.3).
- **Grade: asserted, with a named falsifier,** as row SD-1 records: a mode in
  which a failed allocation ends the process with no line. An operating-system
  out-of-memory kill is outside it by §12.7.5. Whether a child's address space
  can be bounded so a cell can make an allocation fail is `qa`'s testability
  question.

---

## 2. Runtime switches

### 2.1 One switch source

Every configuration value the runtime reads comes from one module,
`runtime_switches`. No other code in the crate reads the process environment.

- **A closed set.** The switches are a closed enumeration, one member per
  value the runtime reads. Each reader names its member, never a string, so an
  undeclared switch cannot be read. The census, read at source on 2026-11-15,
  is the arch contract's census for this crate:

  | Module | Switches |
  |---|---|
  | `alloc.rs` | `CRANELISP_HEAP_SCAN` |
  | `rc.rs` | `CRANELISP_RC_TRACE`, `CRANELISP_NONATOMIC_RC`, `CRANELISP_RC_STATS` |
  | `diagnostics.rs` | `CRANELISP_QUARANTINE_FREED`, `CRANELISP_QUARANTINE_MAX_BYTES`, `CRANELISP_SCRUB_FREED`, `CRANELISP_ALLOC_PARITY`, `CRANELISP_ALLOC_PARITY_DUMP`, `CRANELISP_RC_DEC_CHECK`, `CRANELISP_TEST_FAULTS`, `CRANELISP_TEST_FAULT` |
  | `ivar.rs` | `CRANELISP_SPARK_STATS`, `CRANELISP_IVAR_SPIN`, `CRANELISP_SATURATION_GATE`, `CRANELISP_SPARK_CORE_MULT`, `CRANELISP_SPARK_BUDGET`, `CRANELISP_SPARK_MAX_DEPTH`, `CRANELISP_HIER_DECLINE` |
  | `reactor.rs` | `CRANELISP_DRIVE_MODE`, `CRANELISP_REACTOR_BACKSTOP_MS`, `CRANELISP_DEGREE` |

  The other crates linked into an executable — `cranelisp-primitives`,
  `cranelisp-platform` and `cranelisp-exe-bundle` — read no environment. The
  one remaining case is the `rayon` pool (§2.3).
- **Snapshot once.** The first read anywhere takes one snapshot of every
  member. Each gate still memoises its parsed value, so
  [`diagnostic-modes.md`](diagnostic-modes.md) §4's "off means no work" holds:
  one cached load per gate.
- **Two sources, chosen before the snapshot.**
  - *Process environment* is the default. It serves the compiler process
    (`--run`, `--test`, the REPL), where int's file supply has already run, so
    file-supplied values reach the runtime.
  - *Baked* is installed by a linked executable's startup stub. The runtime
    then never reads its launch environment.
- **Installing after the snapshot is refused.** If any switch was read before
  the install, the install calls the terminator with a located configuration
  fault. A stub ordering error therefore fails loudly at startup rather than
  silently reading the launch environment.

### 2.2 Baking at link, installing at startup

- **Capture** (the compiler, at `--link`). The runtime encodes the current
  snapshot (each member that is set, and its value) into an opaque byte block.
  The encoder and decoder are both in this crate, so int never knows a switch
  name or the format (Principle 07). The block carries a format byte. The
  runtime ships with its compiler, so the decoder rejects an unknown format or
  an unknown name as a configuration fault rather than skipping it.
- **Embed** (`design`(int)). The link step places the block in the startup
  object as read-only data.
- **Install** (the stub's first act). The stub calls the runtime's install
  export with the block's address and length before anything else, including
  primitives GOT population and platform initialisation, because those can
  allocate and allocation reads the heap-scan gate. The same call installs the
  trap handler and the main thread's alternate stack (§1.8, §1.9).
- **The baked set is the closed set.** The agent's variables, other
  `CRANELISP_*` settings and foreign keys are not members, so they cannot be
  baked. This satisfies the agent ruling by representation, not by a filter.
  Compile-only switches are already fixed in the emitted code. Switches read
  both at codegen and at runtime, such as `CRANELISP_RC_STATS` and
  `CRANELISP_RC_DEC_CHECK`, agree in a linked program.

### 2.3 The worker count

`rayon`'s global pool reads `RAYON_NUM_THREADS` from the process environment
when the pool is first built. In a linked executable, that would be an
environment read outside a platform. So the install step builds the global
pool explicitly with the machine's available core count, and
`RAYON_NUM_THREADS` is neither baked nor read (§0.8). The same build gives
each worker its alternate signal stack as it starts (§1.9). The compiler
process keeps `rayon`'s default.

### 2.4 Data and residuals

- Baked values are stored verbatim, as plain text in the executable. They are
  diagnostic and scheduling knobs. The set holds no credentials, by
  construction. Verbatim storage also makes a baked value observable in the
  executable's bytes, which the evidence relies on.
- `cranelisp-types`' `ownership_analysis_off` reads the environment, but only
  at analysis time. **Falsifier:** a linked-runtime path that calls it.
- Platforms read the environment on the program's behalf. That is the
  sanctioned path. The stub does not alter the environment, so a platform sees
  the launch environment.

### 2.5 Evidence seams

The design-specific seams:

- the capture/install round trip is a pure encode and decode, testable per
  member without a link;
- install after a read must exit, so that row is a child-process cell;
- the source census is a crate test that fails on a process-environment read
  outside the switch module, with a planted read as its detection proof;
- the explicit pool build is observable only from inside the crate, because
  no program observes the pool size.

---

## 3. The driver returns quiescent

`cranelisp_run_program` returns only when no spark task is live anywhere in
the process. The wait sits at the driver's one exit, so `--run`, the REPL and
the linked stub all get it from the same code, and int adds no wait of its own
([io integration §1](../int/io-integration.md#1-running-a-program);
[Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md)).
A process-wide count of live spark tasks is the signal; the spark task holds
its own count. Provided no other host thread runs compiled code during the
call (§3.3), the wait is bounded because every task still live at that point
has only finite work left, not because of a timer.

### 3.1 What outlives the drive

- **The reactor already drains its own work.** The drive returns only when the
  top future has completed, no detached strand is live and the bridge join
  count is zero ([reactor §2.4](reactor.md#24-the-executor-drive-loop),
  [§2.21](reactor.md#221-the-rayonreactor-bridge-join)). A nested
  synchronous `Par` joins its branches before it returns. Launched work and
  blocking branches need nothing more.
- **A spark task can outlive the call that sparked it.** The barrier forces
  every spark before its scope exits
  ([lenient evaluation §5](../backend/lenient-eval.md#5-ivar-disposal)).
  That guarantees that every cell is resolved, but not that every task has
  ended. In `ivar.rs`, the claimant publishes `RESOLVED`, then releases the
  thunk: it runs the thunk's drop glue, which is code from the JIT batch that
  compiled it, and frees the closure. The task then releases its own
  reference to the cell, and that release may be the cell's last. The task is
  detached; without §3.3's wait the driver would return before it ends.
- **Measured before the repair: the frees were late, not lost** (2026-12-02;
  the probe is recorded here and in
  [evidence delta §19.6](../../tests/plan/s126-evidence-delta.md)). The
  §19.6 control program, run 300 times with `--run`, freed 1 or 2 blocks too
  few in 10 runs, while `rc_dec` stayed exact. Those blocks are the thunk and
  the cell, freed by the two raw frees in the tail. The same program with
  about 50 ms of work after the force was short in 0 of 300 runs. This
  supports reading 1 of §19.6 (counts read early), and it agrees with the
  order in source.
- **Who an unsettled return affects.** The exit-time `[RC_STATS]` line and the
  M3 parity check would read unsettled counts (§1.4), and so would int's `/mem`
  window. There is also a hazard that was never observed: a tail could run
  drop glue through a
  code pointer from a JIT batch that a later REPL turn unmaps.
  [Principle 22](../arch/principles/22-published-pointers-have-retention-owners.md)
  requires the retention owner of a published pointer to be released only at
  its un-publish point. The turn's code owner is held across the driver call,
  and the driver's return is the un-publish point, so every tail must end
  before that return.

### 3.2 The signal: a count of live spark tasks

- **One guard value is the spark task's life.** `ivar_spark` constructs a
  `SparkTask` (`ivar.rs`) before it calls `rayon::spawn` and moves it into the
  spawned closure. The closure binds it first, so it drops last: after the
  cell release, and on an unwind too. Construction increments the
  process-wide count `LIVE_SPARK_TASKS`. The drop releases the task's
  `IN_FLIGHT_SPARKS` budget permit and then decrements the live count. A
  spawned task cannot exist uncounted. The count falls only when the closure
  ends or is dropped without running.
- **Not the reservation counter, `IN_FLIGHT_SPARKS`.** Int suggested it as a
  lead, and on a correct run it reads zero exactly when the live count does.
  It is the wrong carrier for three reasons:
  - It counts reservations, which the create-gate takes before any
    allocation. Whether they balance depends on the backend's emission
    ([lenient evaluation §3.6.1](../backend/lenient-eval.md#361-the-reservation-counter-and-try-reserve),
    *Release accounting*). Today an imbalance there only drifts the program
    toward serial evaluation. A driver that waited on this counter would turn
    the same imbalance into a hang at every exit.
  - It is signed so that a stray over-decrement keeps granting, so a zero
    reading does not mean that no task is live.
  - It is a scheduling budget, and module tests set it directly to exercise
    the cap. Liveness is a different fact with a different owner.

  The separate count costs one atomic increment and one decrement per spark,
  which is small beside a `rayon::spawn`. The depth allowance bounds sparks
  per recursion to about `2^D`
  ([lenient evaluation §2.8.4](../backend/lenient-eval.md#284-hierarchical-decline-by-logical-depth-and-force-backoff)).
- **Ordering.** The count uses `SeqCst`, following the module's discipline
  (Decision 13). The decrement comes after every free the task makes. A driver
  that reads zero therefore sees every free and every counter increment that
  the tails made.

### 3.3 The wait

- **Placement: the driver's single exit.** First `main` returns. On the IO
  arm, the drive and the release of the IO tree follow. Then the driver waits,
  and only then returns the result word. Both arms pass through the one wait.
  The result word is not involved: the consumer already holds it as an
  ordinary owned value, and no tail touches it.
- **Form.** Load the count and return if it is zero. A program that never
  sparked pays only that one load. Otherwise, back off with the IVar wait's
  schedule: a short spin, then yields, then a capped short sleep
  ([lenient evaluation §2.8.4](../backend/lenient-eval.md#284-hierarchical-decline-by-logical-depth-and-force-backoff)).
  The design uses no condition variable. The count passes through zero often
  during a run, and notifying on every transition to zero would add a lock
  to the spark path for a wait that usually lasts microseconds.
- **Only in the driver.** `drive_io` and `cranelisp_run_io` do not wait. Run-io
  is the catalog import `runtime/run_io`, so compiled code can reach it,
  including from inside a spark thunk whose own task is counted. A wait there
  would wait on itself. The driver is not in the catalog, so compiled code
  cannot call it.
- **Two caller obligations, both in the rustdoc** (row
  [DQ-1](../arch/interfaces.md#the-driver-returns-quiescent-row-dq-1), as
  amended). First, the driver is entered from a host thread, never from a
  spark task or a `rayon` worker; otherwise the wait waits on the caller's own
  task or on the worker it occupies. Second, while the call runs, no other
  host thread runs compiled code. The driver can neither see nor prevent
  another thread's compiled code, so the second obligation is the caller's;
  int keeps it (§3.4). The postcondition holds when both obligations hold.

### 3.4 Scope and bound

- **The scope is the whole process.** That is a superset of the tasks the
  call started, and one zero reading is enough: each task is counted from
  its creation to its end, so a zero read after `main` returns means that
  every task the call created has ended. The same reading also drains tails
  left by compiled code that the host ran outside the driver before the call,
  such as a sparking macro clause. The exit-time readers need those settled
  too.
- **The bound follows from the second caller obligation (§3.3), not from a
  timer.** With no other host thread running compiled code, every task still
  live when the wait starts has a resolved cell, by the barrier. A task with a
  resolved cell has finite work left: a fast-path read or the thunk release,
  then the cell release. The `rayon` workers are free to run that work. The
  reactor has joined its blocking branches, and the driver's thread is not a
  worker. The design has no backstop timer, because returning on a timeout
  would quietly bring back the unsettled return this section removes.
- **When the second obligation is broken.** Compiled code on another host
  thread can keep sparking, so the wait lasts until that code stops; it still
  ends, because a compile is finite. A task that code sparks after the zero
  reading can be live at the return, so the postcondition fails for that
  call. Every task the call itself created has still ended, so the turn's own
  code retention holds; what is lost is the settled reading.
- **Grades** ([safety register R24](../arch/safety-invariants.md)). Every spark
  task is counted: `unconstructable`. The wait at the single exit: `gated` by
  §3.6's subject. The host-thread caller: asserted, with the falsifier of a
  driver call reached from a spark task or `rayon` worker, seen as a hang at
  the exit. The second obligation: `--run`, REPL startup and the linked stub
  meet it; the REPL does not. `design`(int) refuted it there by reading
  source: a turn can execute while a priority worker runs a child load's
  macro clauses. Its grade is `unasserted` for the REPL until row
  [DQ-2](../arch/interfaces.md#the-driver-returns-quiescent-row-dq-1) lands,
  when the readiness value required at the execution point makes it
  structural. That ordering is `design`(int)'s.
- **Fault exits do not wait.** The terminator ends the process with tasks
  still running, as §1.2 permits. §1.4 records the effect on the counts.

### 3.5 Potential extension

- **A settle for compiled code the host runs outside the driver.** Macro
  clauses are called directly (`src/expander.rs`). A tail from such a call is
  drained at the next driver return, but not when the expansion itself ends.
  Macro clauses are the only such site this extension covers: the test
  runner, which called each compiled test directly, moves onto the driver
  (row [DQ-1](../arch/interfaces.md#the-driver-returns-quiescent-row-dq-1),
  the test-runner ruling), so each test's tails end before the next test
  runs.
  *Trigger:* a JIT batch that a macro clause ran from is unmapped while a
  spark task started by that clause may still be live. That would be a
  [Principle 22](../arch/principles/22-published-pointers-have-retention-owners.md)
  instance on the frontend's or int's side. The cure would be a crate-public
  settle entry. That is a new inter-crate item, and so it goes to `arch`'s
  public-API gate first.

### 3.6 Evidence seams

`qa` allocates the evidence. Its closure for §19.6 is the 300-run stress with
no short count. The module row below failed before the repair, and that failure
is its detection proof.

- **Subject, `driver_returns_only_after_a_live_spark_task_ends` in
  `ivar/tests.rs`, run as a child-process cell** (`test_child`), so
  that the global allocation counts belong to this cell alone. The cell's
  `main` is a Rust `extern "C"` function, driven through
  `cranelisp_run_program`. It:
  1. builds a cell over a thunk whose code sets a *claimed* flag and whose
     drop glue sleeps for about 200 ms and then sets a *released* flag;
  2. sparks the cell;
  3. waits for the claimed flag, so that the worker, not an inline claim,
     owns the tail;
  4. forces the cell and releases its own reference to it;
  5. returns.

  After the driver returns, the cell asserts that the released flag is set
  and that the deallocation count has advanced by the thunk's and the cell's
  blocks, which is the §19.6 face. Without the wait, the driver returns
  inside the sleep, so both assertions fail. The 200 ms margin makes the
  failure reliable.
- **Control, `driver_observations_hold_when_main_awaits_the_tail`.** The same
  cell, but `main` waits for both frees before it returns. It passes with and
  without the wait. That proves the observations read true when the tail has
  ended, so the subject fails only because of the order of events.
- **Unit seam (`dev`'s module evidence).**
  `a_live_spark_task_holds_the_quiescence_wait_open`: a `SparkTask` held on
  one thread holds the wait open on another, and dropping it releases the
  wait. `quiescence_wait_returns_at_once_with_no_live_task`: a zero count
  returns at once. `a_spark_is_live_until_its_cell_release`: a spark is
  counted from before its spawn until its closure has released the cell. The
  existing `run_program_returns_a_non_io_main_result` stays green unchanged.
- **Grade.** Counting is structural: `ivar_spark` is the one place a spark task is spawned, and
  it cannot spawn without moving a `SparkTask`. The settle is measured by the
  subject above.

---

## 4. Public surface

The exact items are the source rustdoc and `crates/cranelisp-intrinsics/public-api.txt`;
the open rows are `arch`'s in
[boundary types](../arch/interfaces.md#approved-changes-not-yet-in-source-s124).
This document's items:

| Item | State |
|---|---|
| `panic::cranelisp_run_program(main_ptr, main_returns_io) -> i64` | in source. Signature and symbol are unchanged. Row [DQ-1](../arch/interfaces.md#the-driver-returns-quiescent-row-dq-1) (§3), in source: a postcondition that no spark task is live at return, and a precondition that the caller is a host thread, both in the rustdoc. The amendment's second obligation (§3.3) is not yet in the rustdoc. `public-api.txt` does not change |
| `runtime_switches::capture_runtime_switches()`, export `cranelisp_install_runtime_switches` | in source; the install also installs the trap handler and the alternate stacks (row SD-1) |
| `panic::runtime_panic` (export `runtime/panic`), its catalog row, `panic::PANIC_REPORT_PREFIX`, `panic::PANIC_EXIT_STATUS` | removed by row PN-1, built last |
| `panic::install_trap_handlers()` | added by row SD-1; idempotent; the binary's one consumer call |

No crate edge is added. The cache effect of row PN-1 is the backend's schema
bump.
