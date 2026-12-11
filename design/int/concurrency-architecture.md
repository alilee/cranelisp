# Concurrency architecture — the compiler-internal scheduling axis

**Owner**: `design` (int). **Status**: current — the single inventory of where
the binary/integration layer is concurrent, why, and which document carries each
invariant.

**Scope.** This is the *compiler-internal* scheduling axis only: the scheduler,
the worker pool, the session data plane, and the diagnostic/host edges. The
**language-level** effect-concurrency runtime (atomic RC, IVars, sparks, the IO
reactor) is a runtime-library concern owned by `design/intrinsics/reactor.md`
and `design/arch/effect-concurrency.md`; `/int` is a host-client of it
(`design/int/AGENTS.md` §Ownership), not its designer. Do not record runtime
concurrency here.

**Diagram companion**: `design/int/concurrency/` carries the as-built structural,
protocol and lifecycle views of the same inventory.

## 1. Where concurrency is justified

Concurrency is admitted in four places, each because it buys something the
serial shape cannot:

1. **Inter-module compiler throughput** — independent modules typecheck and
   codegen in parallel.
2. **Latency hiding for macro expansion** — a macro dependency needs callable
   code while other work continues.
3. **Background object production** — `.o` output and cache writes are lower
   urgency than the in-memory code an execution needs now.
4. **Asynchronous host edges** — OS file-change notifications and per-thread
   diagnostic capture must not block the REPL loop.

Everything else in `src/` is serial by intent. A new concurrent surface needs
one of these four justifications or it does not belong here.

## 2. Inventory of current structures

### 2.1 `CompileScheduler` — the coordination kernel

`src/scheduler.rs`. Owns module lifecycle and work coordination only — never
ASTs, symbol tables or compiled code. All scheduler state sits behind one
`Mutex<SchedulerState>`.

Interface groups: registration (`register_module`, `register_module_cached`,
`re_register_module`), worker claim (`take_priority_work_blocking`,
`take_object_codegen`), waiting (`block_for_typecheck`,
`wait_module_inmem_complete_blocking`, `wait_inmem_complete`), completion
(`notify_typecheck_done`, `notify_inmem_codegen_complete`,
`notify_object_codegen_complete`), plus failure/reset/shutdown.

Blast radius is systemic, so the scheduler is the one place where a change must
be argued against the whole protocol rather than a local call site.

### 2.2 Worker pool — priority and nice workers

`src/worker_pool.rs` owns spawn, parking and join for both worker classes;
`src/worker.rs::priority_worker_loop_shared` and
`src/session_v4/nice_worker.rs::nice_worker_loop` are the two loops. Workers are
session-persistent: spawned at session init, parked on a condvar, joined in
`Drop`. The delivered lifecycle contract — spawn, park/wake, enqueue-not-spawn,
per-batch JIT, shutdown ordering and its acceptance criteria — is
`design/int/persistent-workers.md`, which live source and tests cite by section.

Priority workers carry the typecheck/JIT path and the dependency service;
nice workers consume `TypecheckDone` modules, compile object output and write
cache artifacts.

### 2.3 `SharedState` — the concurrent session data plane

`src/session_v4.rs::SharedState`. Field-level protection is explicit (`Mutex`,
`DashMap`, atomics); the design constraint is *who may reach a field*, not
whether the field is safe.

| Group | Fields |
|---|---|
| Authoritative compiler state | `symbol_tables`, `typecheck_products`, `next_type_id`, `module_aliases`, `prelude_fallback`, `declared_exports`, `introspection` |
| Session, config and cache support | `project_root`, `lib_dirs`, `platform_dirs`, `cache`, `file_to_module`, `run_mode`, `promote_nice_workers` |
| Lifetime and retention roots | `kept_dlls`, `retained_code`, the scheduler reference |
| Test-run support | `test_runner_state` |

Two field groups that earlier revisions of this document recorded are **gone**,
and their absence is load-bearing:

- the cross-thread publication/resumption maps (`module_sexps`,
  `suspend_states`) were deleted by the S78 in-call-stack cluster restructure —
  a caller's cluster state lives on its own stack frame and no worker reads it
  (`design/int/int.md` §6.2);
- REPL-only state (`current_module`, `repl_check_state`) and the duplicate
  `cached_modules` store were removed (S67 Cluster B); the scheduler's
  per-module set is the single cached-module authority.

### 2.4 Dependency publication and readiness

`src/process_form/dependency.rs` is the one dependency service:
`handle_import` discovers, `register_dep` registers, and the caller blocks on
the scheduler. `Session::register_dep_for_eval` (`src/eval.rs`) is a **scoped
wait only** — it does not re-register, re-publish or republish caller sexps,
because the cross-thread map those steps fed no longer exists.

The phase-ordering invariant that makes readiness observation safe is the
signature/body pre-pass barrier: `design/int/signature-body-prepass.md`.

### 2.5 Symbol publication and typecheck visibility

`SharedState.symbol_tables`, typecheck's `ensure_module_exists` and form
finalization, `notify_typecheck_done`, and the readers that observe readiness
then read tables.

Its invariants are carried by construction, not by prose, in two companion
documents: `design/int/index-worker-isolation.md` (the background index feed)
and `design/int/int.md` §6.7 (the foreground export-closure gate, including
candidate-batch validation before table or GOT publication).

### 2.6 Code publication, GOT and retention

`src/code.rs`, `crates/cranelisp-types/src/got.rs`, backend JIT/linker results,
and `ModuleEntry::Def.code`. Compiled code lives on symbol-table entries; the
GOT slot swap is the dynamic publication mechanism; `Arc<Jit>` / `Arc<Linker>`
carry the lifetime root for the raw code pointers baked into compiled callers
and heap closures.

Retention of a *displaced* owner is the session retention pool
(`SharedState.retained_code`), specified in
`design/int/session-transaction.md` §6–§7 under Principle 22. This is the
surface where raw pointers, `unsafe impl`s and temporal lifetime invariants
meet; keep the concurrency narrow and the invariants named.

### 2.7 Cache-hit loading

`try_cache_hit_load` (`src/process_form/cache_restore.rs`),
`load_cached_module_via_linker` (`src/worker.rs`) and
`register_module_cached`. Metadata restores cheaply, in-memory code loads when
needed, and a cached module joins the same scheduler-driven pipeline as a fresh
one after registration. Design: [`int.md` §7](int.md#7-cache--linker-orchestration-decisions-34-37).

Cache-hit publication has explicitly narrower retention guarantees than staged
or compiled publication — see `session-transaction.md` §6.1.

### 2.8 Platform DLL retention

`src/platform.rs::LoadedPlatform` and `SharedState.kept_dlls`. Load once, retain
the `dlopen` handle for the session lifetime, and reach the platform functions
through GOT-indirect dispatch over a slab whose validity rests on that retained
handle; call sites never manage DLL lifetime. The loader ABI gate and
`/platform-schema` are in `design/int/io-integration.md`.

### 2.9 File watcher

`src/watch.rs`. OS notifications arrive on a callback thread and are handed to a
channel; the REPL polls at prompt boundaries (`poll_changes`) and content
hashing (`update_content_hash`) suppresses self-writes and metadata noise. The
watcher owns its callback, channel and hash state; compiler logic sees only the
polling interface.

### 2.10 Observability

`src/observability.rs` (scheduler trace), `src/io_trace.rs`, `src/got_trace.rs`.
Per-thread ring buffers, `publish_thread_buffer` on thread shutdown,
merge-sorted `flush_to_stderr`, parse-once env gating, panic-hook installers.
Diagnostic-only and narrow. Design: `design/int/observability.md`.

### 2.11 The stack a compile walk runs on (S127, defect 1067; not in source)

[Bounded contexts §6](../arch/bounded-contexts.md#6-binary--int--src--cratescranelisp-exe-bundle)
decides that every thread running a compile walk gets one explicit stack size,
a binary constant. This section fixes the value and lists the threads.

**The constant: 64 MiB, kept at `arch`'s starting value.** It is reserved
address space. A page is committed only when the walk touches it, so a thread
that never nests deeply costs what it does today.

**What 64 MiB buys.** Measured 2026-12-05 on the 12:42 debug binary. The
method was `--run --no-cache` on generated programs, bisecting
`RUST_MIN_STACK`, which sizes today's worker threads.

| Shape | Stack needed by nesting depth | Per level | At 64 MiB |
|---|---|---|---|
| Nested application `(add-i64 1 …)` | 16: 0.8 MiB; 64: 2.4 MiB; 256: 8.7 MiB; 512: 18.2 MiB | about 36 KiB | depth 1,800 compiles and runs |
| Quoted nested list `'(a (a …))` | 8: 1.0 MiB; 32: 3.5 MiB; 64: 6.7 MiB | about 104 KiB | depth 600 compiles; 700 overflows |

- **The corpus need.** The deepest bracket nesting in `stdlib/`, `examples/`
  and `exemplar/` source is 24, in `examples/40-concurrency-combinators.cl`.
  This was re-measured on 2026-12-10 over every bracket kind, outside
  strings and comments, after `training` renumbered the examples. The
  earlier figure was 49, in what is now `examples/29-hello-io.cl`.
  Expansion can deepen a form beyond that.
  - Today's 2 MiB worker stack overflows the debug build at depth 57 for
    applications and 14 for a quoted form
    ([S126 evidence §3](../../tests/plan/s126-evidence-delta.md#3-attribution-of-1067-cranelisp-typecheck)).
  - 64 MiB gives about 12 times the corpus's depth on the worst shape
    measured.
- **Why a quoted level costs three applications.** No separate walker is
  involved, and none of the cost is in `src/`.
  - The frontend's AST build lowers quoted data before any walk sees it
    (`crates/cranelisp-frontend/src/ast_builder.rs` calls
    `quasiquote::expand_quasiquotes`, which lowers each quote through
    `lower_quote`).
  - Each quoted list becomes a `macros/SexpList` around a cons chain, so a
    nested list sits three constructor applications below its parent:
    `SexpList`, then two `cons`. `/expand` shows the form before lowering.
  - Every later walk sees three nesting levels per source level: the AST
    build, inference and codegen. Three times about 36 KiB is the measured
    104 KiB.
  - The binary's expander holds quoted data verbatim, at source depth.
  - The representation is `cranelisp-frontend`'s, so it is
    `design`(frontend)'s to change if a flatter lowering is wanted.
- **A deep file nobody references ends a REPL session.** Measured
  2026-12-05: in a project directory holding `deep.cl`, which defines a
  function returning a 64-level quoted list, the first REPL turn
  `(primitives/add-i64 1 2)` is ended by `stack exhausted`. With
  `RUST_MIN_STACK` at 64 MiB the turn evaluates.
  - The background index task parses and checks project files on a nice
    worker (§2.2), so the file overflows a 2 MiB worker.
  - This is a lead for `qa`: the same class as 1067, with a new face. The
    constant moves the depth at which it happens; it does not remove it.
- **The release build is not measured.** The only release binary on disk is
  stale (18 November) and cannot run the probes. A current release build is
  needed to measure it. Release frames are smaller, so the debug figures are
  the bound.
- **Falsifier:** a program within the measured depths that overflows a thread
  spawned with the constant. Defect 1067's two cells measure it.

**The threads.**

| Thread | Spawned at | Compile walks it runs |
|---|---|---|
| `priority-worker-N` | `src/session_v4/lifecycle.rs::spawn_worker_threads` | Pass 0 to 2: expansion, the AST build, typecheck, JIT codegen |
| `nice-worker-N` | `src/session_v4/lifecycle.rs::spawn_worker_threads`, and its `spawn_nice_workers` twin | Object codegen, and the background index tasks |
| A REPL turn's compile thread, which is the main thread today | A scoped spawn per turn, by the design below | A REPL turn's expansion, including its macro clauses, its typecheck and its codegen; `/type` |

- **A REPL turn's compile walk runs on the main thread.** Its stack is the
  process's `RLIMIT_STACK`, which `std::thread::Builder` cannot size.
  - **Measured in an empty project directory:** a REPL turn at depth 256
    overflows by default and with only `RUST_MIN_STACK` at 512 MiB. It
    evaluates with only `ulimit -s` at 1 GiB.
  - Under `--run`, by contrast, the walks run on workers: the bisection
    above was governed by `RUST_MIN_STACK` alone.
- **The compile walk moves; the program does not.** One program driver,
  `cranelisp_run_program`, calls `main` and drives its IO on the calling
  thread (`crates/cranelisp-intrinsics/src/panic.rs`). Read in source on
  2026-12-05:

  | Mode | Thread that calls the driver | Its stack |
  |---|---|---|
  | `--run` | the main thread: `src/main.rs` calls `CompilerSession::trampoline` | `RLIMIT_STACK` |
  | REPL | the main thread: `src/eval.rs::codegen_and_execute` calls `pipeline::execute_compiled_expr` | `RLIMIT_STACK` |
  | `--test` child | the child's main thread: `src/session_v4/test_runner/run.rs::run_one` | `RLIMIT_STACK` |
  | `--link` | the executable's main thread, from the exe-bundle stub | `RLIMIT_STACK` |

  - Today every mode runs the program on a main thread with the host
    stack, so the modes agree.
  - Moving the whole session to a 64 MiB thread would run `--run`, REPL and
    `--test` programs on a larger stack than `--link`. A program that
    overflows when linked would then run unlinked: a `--run`/`--link`
    divergence. So the move is narrower.
  - **The design.** The main thread keeps the session and every driver call.
    The compile work of a REPL turn, up to the point where the turn is ready
    to execute, runs on a scoped compile thread of the constant, and the
    main thread waits for it.
    - In `codegen_and_execute` that point is after codegen and
      `wait_execution_ready`, and before `execute_compiled_expr`. `/type`
      and a definition-only turn end before it.
    - A macro clause that runs during the turn's expansion runs on the
      compile thread. That is compile-time code, so no `--link` program
      contains it. It already runs on a 2 MiB worker under `--run` and on
      the main thread at the REPL. One constant for both makes those two
      agree.
  - **Parity after the design:** unchanged. The program's thread and stack
    stay as in the table in every mode. If the main thread's stack ever
    grew, that would return to `arch`.
  - **Falsifiers:**
    - a driver call reached from the compile thread;
    - behaviour that depends on the main thread's identity, such as terminal
      or signal handling, changing because the turn's compile moved.
    `review` checks for both.
- **Not listed:**
  - the runtime's threads (reactor, rayon and strands), which run language
    code and belong to intrinsics (invariant 19);
  - `sched-dump-watchdog`;
  - test-only threads.
- **The `--test` child** is the same binary in a child process. It compiles
  as `--run` does, on workers, and runs its tests on its main thread, which
  keeps the host stack.
- **One constant, one spawn helper.** All three spawn sites read the
  constant. An explicit size replaces `RUST_MIN_STACK` for these threads.
  The guard size stays the host's, and the stack is still the host's
  ([bounded contexts §6](../arch/bounded-contexts.md#6-binary--int--src--cratescranelisp-exe-bundle)).

**Who runs the reader, the expand loop and the AST build.** Row NL-1
([the compilation nesting limit](../arch/interfaces.md#the-compilation-nesting-limit-row-nl-1))
sets 512 against the stack of the threads that run these walks. Read in
source on 2026-12-07: `cranelisp_frontend::parse`, the Pass-1 expand loop
with its macro-result conversion, and `worker::build_program_compat`, the
binary's one route to the AST build.

| Thread | Reader | Expand loop | AST build |
|---|---|---|---|
| `priority-worker-N` | a dependency's file in `register_dep`; the static closure gate's `parse_module_file`; an inline `mod`'s splice | Pass 1 of every module compile, including the macro clauses it compiles and runs | the module compile; a macro clause's compile |
| `nice-worker-N` | an index task's file (`index_worker.rs`) | none: an index task drops `defmacro` forms and expands nothing | an index task's isolated check |
| The main thread | REPL input; the entry's source at startup; a reload's re-read source; `/sexp` and other slash-command argument parses; display and regeneration re-parses; the agent's buffer and pulls | a REPL turn's Pass 1; `/expand`; `/type` | a REPL turn; `/type`; regeneration's entry keys (`save::entry_keys`); the agent's form validation (`agent/pull.rs`) |

- **Measured on the main thread**, 2026-12-07, on the debug binary of
  2026-12-05 12:42, in an empty project directory under the default 8 MiB
  stack:
  - the reader alone (`/sexp`) reads a list nested 4,096 deep;
  - the expand loop (`/expand`) passes nested applications 512 deep and
    exhausts the stack at 1,024;
  - `/type`, which also runs typecheck, exhausts it at 512.
- **The decision.** The reader stays where it runs: 512 is an eighth of
  what the main thread is measured to carry. Every main-thread entry into
  the expand loop or the AST build runs on the scoped compile thread
  above, through the one spawn helper. That is the turn and `/type`, as
  above, and also `/expand`, regeneration's entry keys and the agent's
  validation, which build and check a form outside a turn. Without the move,
  the expand loop's headroom at 512 on the main thread is under two, and the
  AST build's alone is not measured.
- **Not a walk of the limit:** the exe-bundle stub, which compiles nothing;
  the `--test` supervisor, which runs no compile walk; the watcher's own
  thread, which only forwards events to the main thread.
- **Falsifier:** a form within the limit that exhausts the stack of a
  thread in this table, or a reader, expand-loop or AST-build call reached on
  a thread the table does not list. `review` greps the three entry points.

## 3. How this surface is kept under control

The race lineage this surface went through (S61 H4→H6, then S78 and S93) settled
four standing rules. They are the transferable part of that history; the record
itself is `design/int/heisenbug-race-closure.md`.

- **Prefer removing concurrency to proving more of it.** When a surface is hard
  to model or structure-test because too many components race at once, the first
  move is to simplify the design. The shared re-read surface was removed (S78)
  and the phase ordering made structural (S93); neither was a better test.
- **A per-interleaving cure predicts its own successor.** When a second cure in
  the same family is needed, the question stops being "which window is open" and
  becomes "why is this state shared at all".
- **Stress runs are weak regression guards, never closure proof.** An N-run
  clean gate bounds the observed failure rate near `1/N` with weak confidence; it
  does not show absence. Keep stress runs for regression comparability, and take
  closure from a structural change or an instrument proven to detect.
- **A new shared-state site states its invariant before it lands.** Its author
  supplies the classification (`atomic-by-construction`, `under-lock-L`,
  `published-then-read`, `invariant-unclear`), the invariant in one sentence, the
  reader classes affected, and the intended proof mode. An author who cannot
  state the invariant crisply has found a design question, not a documentation
  gap.

Where an invariant can be made unconstructable it is, and the owning document
says so: isolation by construction (§2.5), the pre-pass barrier (§2.4), the
single cached-module authority and stack-local cluster state (§2.3).

## Cross-references

- `design/int/int.md` — the Binary/int master; §6.2 is the in-call-stack cluster
  model this axis runs on.
- `design/arch/bounded-contexts.md` §6 — the canonical int bounded context
  (cadences, handoffs, constraints).
- `design/arch/sequences/` — the architectural-altitude cadence diagrams.
- `design/arch/effect-concurrency.md`, `design/intrinsics/reactor.md` — the
  language-level concurrency axis, deliberately out of scope here.
