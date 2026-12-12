# Host IO entry and platform-DLL load orchestration

Int's host-side use of the IO runtime and its orchestration of platform-DLL
loading. The runtime seam is `design/intrinsics/reactor.md` §0. Result
ownership and exit codes are [result-owner.md](result-owner.md). The platform
contract is `design/arch/platform-interface.md`.

§2.3, §2.4 and §2.6–§2.11 carry rows VA-1 and HR-1, designed and built in
S128 (2026-12-11). The loaders read a platform's stamp before anything is
exchanged (§2.3). A load checks its platform's table aside and publishes it
only together with the retained library, so a refusal leaves nothing in the
session (§2.4). Releases are owed when a platform loads and are registered
before compiled code that can call the platform runs (§2.7). The linked start
does both before `main` (§2.8). The lines are `arch`'s
([S128 architecture review §11.1](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/s128-architecture-review.md#111-the-lines));
the backend's release entry, row HR-1c, was approved by the user at the S128
Phase 3 → 4 checkpoint.

## 1. Running a program

- **One driver.** `--run`, the REPL, the test runner and the linked stub all
  call the runtime's `cranelisp_run_program(code, is_io)`. It calls the
  compiled code, drives an IO result to completion, releases the IO tree,
  waits out spark tails and returns the result word. Int never reaches into
  the reactor.
  - `--run` enters through `CompilerSession::trampoline`.
  - The REPL enters through `pipeline::execute_compiled_expr`.
  - The test runner enters through `run_one`, with `is_io` false
    ([test runner §6.2](test-runner.md#62-execute)).
  - `cranelisp_run_io` is the catalog's `runtime/run_io` import, not a host
    entry.
- **The driver returns quiescent.** `cranelisp_run_program` returns only when
  no spark task is live anywhere in the process
  ([interfaces, row DQ-1](../arch/interfaces.md#the-driver-returns-quiescent-row-dq-1);
  realised in [process lifecycle §3](../intrinsics/process-lifecycle.md#3-the-driver-returns-quiescent)).
  The barrier forces every spark before its scope exits
  ([lenient evaluation §5](../backend/lenient-eval.md#5-ivar-disposal)), so
  what the wait covers is each task's tail: the claimant's release of the
  thunk, which runs the thunk's JIT drop glue, and the task's release of the
  cell. Three int readers depend on the tail having run:
  - the exit-time `[RC_STATS]` line and M3 parity check on `--run` and in a
    linked executable read settled counters
    ([Principle 26](../arch/principles/26-record-from-settled-state.md));
  - the `/mem` window ([result owner §4.2.1](result-owner.md#421-a-command-that-measures-its-own-turn-drives-the-release-itself))
    contains the whole turn, and no free from it lands in the next turn;
  - no worker runs drop glue from a JIT batch after the turn that published it
    ends. Replacing the `__expr` entry or redefining a function can then unmap
    that batch ([Principle 22](../arch/principles/22-published-pointers-have-retention-owners.md)).

  Int adds no wait of its own. A wait at Run's exit would leave the REPL and
  the linked stub uncovered, and so would break
  [Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md).

  The driver's precondition is int's to keep: every call is made from a host
  thread, never from a priority or nice worker, a spark task or a `rayon`
  worker. Every caller meets it. `--run` and the REPL call from the main
  thread (`CompilerSession::trampoline`, `pipeline::execute_compiled_expr`
  via `eval.rs`), the test runner from the test child's main thread, and the
  linked stub from the process's main thread.
  A driver call reached from a worker would hang at the driver's exit.

  The driver's second precondition is also int's to keep: while a call runs,
  no other host thread runs compiled code
  ([interfaces, row DQ-1](../arch/interfaces.md#the-driver-returns-quiescent-row-dq-1),
  amended 2026-12-02). The postcondition holds only when both hold: code
  another thread runs during the call can spark after the driver's zero
  reading. The driver can neither see nor prevent such code, so int meets
  the obligation by ordering, thread by thread (§1.3).
- **`main`.** Before running, `exe::validate_main` requires `main` to be
  an ordinary function of type `(Fn [] (IO _))` (`spec/10-io.md` §10.6). It also refuses an unresolved
  return-type-polymorphic dispatch in `main`'s body. `--run` and `--link`
  share this gate. A missing entry source file must not reach it: batch entry
  registration refuses that first ([int §6.1.1](int.md#611-a-missing-entry-source-file)).
  - **What "the entry defines `main`" means.** The entry module's table binds
    `main`. Every refusal about that binding is located (below); an entry
    whose table binds no `main` takes the unlocated refusal (S124-Q8).
  - **Location (S124, ACT-1036; built at `e294852f`).** Every
    refusal the gate raises about an existing `main` is located at the
    written top-level form that declared it (REPL §5.5, §5.1): the wrong
    shape, and a `main` that is not a function. The refusal stays at this
    gate: the REPL is exempt from the requirement (`spec/10-io.md` §10.6.2),
    so typecheck cannot own it. Its message and category are unchanged.
    - *Why not the declaration's own span.* Read from source and probed on
      2026-11-17: a declaration carries a span of the written form only when
      the user wrote the definition directly. A `main` produced by a macro,
      including the prelude's `def` and `const`, which expand to a
      `defmacro`, carries the expansion's synthetic span on its
      `DefnVariant` and on its macro form (`(mk main)` with
      `(defmacro mk [n] `(defn ~n [x] …))` renders at `1:1`, `0..0`). REPL
      §5.5 requires the triggering user form there. A multi-arity `main` has
      no single definition span either. A types-owned declaration span would
      be a public-API row; the root already holds the fact, so none is
      needed.
    - *The written origin.* The form processor attributes every
      definition, direct or produced by expansion, to the written top-level
      form it came from: each built definition and each macro checkpoint
      carries that form (`process_form`'s `authored_origin`). The span of
      that form, for every definition read from a module's file, is the
      definition's written origin, and the gate reads `main`'s from the
      entry table. The REPL's introspection record keeps its REPL-only
      fields; the span is the one fact both readers share, taken from one
      attribution ([Principle 7](../arch/principles/07-single-source-of-truth.md)).
      Its carrier is each module's `SymbolTable` (row WO-1); its producers
      and readers are §1.4.
    - *Across a dependency retry* (built at `98ea54a0`). An attempt that
      stops at a dependency gap resumes from a continuation. The
      continuation carries, for each form already expanded, the written
      top-level form it came from, so a definition expanded before the gap
      keeps its origin span, introspection source and macro origin. Cells:
      `tests/spec_10_io.rs::s124_main_macro_before_dependency_retry_location_run`
      and `_link`.
    - *No synthetic fallback.* A bound `main` with no recorded span is an
      invariant violation, not a refusal. The entry is read from its file in
      batch mode, and it is never cache-restored
      ([result owner §3.2.1](result-owner.md#321-reach-in-production)), so
      the record exists for it. A restored table carries its origins
      (§1.4), so the invariant would also survive a change that restores
      the entry; the located-refusal cells are its falsifier.
  - **A `main` that is not a function.** The entry binds `main` to a
    declaration that is not a single callable: a macro (`defmacro`, or
    `def`/`const`) or a multi-arity definition. It takes the located
    refusal above. Nothing else is needed for it.
    - *Multi-arity `main`.* `(defn main ([] …) ([x] …))` is refused although
      one arm takes no argument (`spec/10-io.md` §10.6). The gate refuses it
      for its shape, never by selecting the zero-argument arm, and locates it
      at the written `defn` form's line. It renders today's category for this
      refusal, `codegen error`, which the spec does not fix.
  - **A `main` whose result type is not fixed** (S124 W8; built at
    `098f0980`). The gate refuses a `main` whose type keeps a type variable,
    such as `(defn main [] (Pure None))` of type `∀a. (Fn [] (IO (Option a)))`.
    The refusal is the ambiguity type error of `spec/03-types.md` §3.11,
    located at `main`'s definition origin like the gate's other refusals.
    - *Why the spec decides it.* In `spec/03-types.md`:
      - the definition itself is sound and code-less until a use pins it
        (§3.11.3; §3.11.4, disposition 1);
      - the batch runner's call of `main` produces a runtime value with
        nothing to pin `a`, so it is disposition 2;
      - no type variable is ever defaulted (§3.11), and §3.11.1 exempts
        neither a determinate representation nor a phantom variable;
      - §3.3.4 already rejects `(defn main [] (Pure (g)))`, whose runtime
        result keeps an unresolved variable.

      In `spec/10-io.md`, the exit code depends on the inner type
      (§10.6.1), which this `main` does not fix. The `IO _` of §10.6 leaves
      the inner type unconstrained; it does not admit a type variable.
    - *Where.* In `exe::validate_main`, after the return-dispatch check and
      the shape check. It reads `main`'s scheme type and refuses when the
      type contains a variable (`Type::contains_var`, already public). It is
      a `type error`, as `unresolved_dispatch_error` is. The message names
      `main` and its type, and asks for a `:Type` annotation. The words are
      `dev`'s. `--run` and `--link` share the gate. The REPL has no `main`
      requirement (`spec/10-io.md` §10.6.2) and does not change.
    - *What it repairs.* Today the gate accepts the shape. The entry's
      `main` is then a template with no compiled code, and
      `read_main_entry` hits its invariant, which exits 101. With the
      refusal, an accepted `main` has a type with no variable, so typecheck
      has published concrete code for it. The invariant remains an
      invariant. *Falsifier:* an accepted `main` that reaches it.
    - *Evidence.* `qa` observed the located `type error` under `--run` and
      `--link` at `2d3a5b3e`.
      `tests/spec_10_io.rs::s124_result_polymorphic_main_does_not_panic_run`
      asserts only that the compiler does not panic; its assertion of the
      refusal and its `--link` leg are with `test`. Control:
      `s124_concrete_option_main_control_run`. The unit row is
      `src/exe.rs::validate_main_refuses_a_result_polymorphic_main`.
  - **A trait method named `main` is not `main`** (`spec/10-io.md` §10.6). The
    gate reads only the entry table's `main` binding. A trait method's
    binding lives under its canonical name, and the bare `main` holds only a
    name candidate that lets typecheck resolve a bare `main` to the method.
    An entry whose only `main` is a trait method is therefore an entry with
    no `main` and takes the unlocated refusal below (row D12). It needs no
    trait-method attribution and no separate check; `qa`'s T-Q9-a is the
    falsifier, and T-Q9-b the multi-arity one.
  - **An entry with no `main` (S124-Q8, ruled B; row D12).** REPL §5.5's
    missing-`main` exception applies: the refusal names the entry file and
    the missing `main`, and carries no form span. That means no line and
    column and no `at 0..0`. It keeps its error category (REPL §5.1 item 1;
    the exception lifts the location only).
    - *One producer* (built at `e294852f`). The gate, now crate-private, is
      the only producer. It runs in `--run` and `--link` whether or not the
      entry table exists, and an absent table counts as an entry with no
      `main`. After the gate, a missing `main` at `read_main_entry`,
      `link_by_name`'s absent-table arm and `entry_main_got_slot` is an
      invariant violation, not a user refusal.
    - *The file.* The gate receives the entry module's source path, which
      registration already holds. A missing entry file never reaches the
      gate ([int §6.1.1](int.md#611-a-missing-entry-source-file)).
    - *The value.* The gate returns the root's
      `session_v4::BatchError::MissingMain { entry_file }`, and
      `trampoline` and `link_by_name` return `BatchError`
      ([bounded contexts §6](../arch/bounded-contexts.md#6-binary-int-src-cratescranelisp-exe-bundle),
      known architectural constraints). Every other refusal, including the
      located ones above, is `BatchError::Compiler`. `CranelispError` and
      `ErrorLocation` do not change.
    - *Rendering.* `src/main.rs` matches the outcome once. `Compiler` goes
      through the existing formatter unchanged. `MissingMain` renders as
      `<file>: error: module error: <message>`: the formatter's own shape
      with the `:line:col` and the `at <span>` removed. The file is
      displayed by the formatter's rule, the file name alone when it is in
      the working directory, so the two renderings name a file the same way
      and share that helper. The message names `main` and the form batch
      mode requires; its words are `dev`'s.
    - *The category is `module error`.* Before `e294852f` the refusal showed
      `codegen error` or `module error` by site. Of the two, `module error` names
      the subject the refusal is about, the entry module's contents. `codegen
      error` names a stage that has not failed, which REPL §5.5 keeps out of
      the user's vocabulary. The category is the renderer's constant for
      this one case, not a field of the sum. It restates the label
      `CranelispError`'s `Display` prints for the same category; the label
      is presentation text, and a drift would show in the T-Q8 cell, so a
      shared constant across the crate boundary is not worth a row.
    - *Evidence, for `qa`.* In `--run` and `--link`, an existing entry file
      with no `main` exits non-zero. Its one stderr line names the file,
      `module error` and `main`, and contains no `:line:col`, `0..0` or
      `codegen error`. Controls: a `main` with the wrong shape keeps its
      location at its definition form, and a macro-produced `main` is
      located at the written macro call, not at `1:1`. `(defmacro main []
      …)` is a non-function `main` written in core forms only; probed
      2026-11-17, it is refused today at `1:1` and `0..0`. Under ACT-1019's
      rule, an unreadable entry is still refused before the gate.
- **Exit code.** An `Int` inner result is the exit code, and any other inner
  result exits 0. The rule has one predicate
  (`result_owner::result_is_exit_code`), which the linked stub bakes in as
  well.
- **REPL expressions.** An IO-typed expression is forced by the same driver.
  Its result displays the returned payload under the payload's own
  fully qualified type, as
  [REPL display §1.2.1](../../repl/spec/01-display-format.md#121-io-expression-results)
  requires. The driver unwraps `IO a` once and
  [result-owner.md](result-owner.md) owns the payload. A definition turn
  executes nothing. A fault ends the process (§1.2).

### 1.2 A fault ends the process: the host side

The language has no runtime panic (`spec/12-runtime.md` §12.7.2): an
operation's failure is a value. What can still end a running program is a
fault, and the runtime, not the host, ends the process for it
([process lifecycle §1](../intrinsics/process-lifecycle.md#1-termination-on-a-fault);
arch: [bounded contexts §4b](../arch/bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics),
invariants 13 and 14). The faults are:

- a platform dispatch fault, a Rust panic inside runtime code, a
  configuration fault and the batch backstop, each reported in one stderr
  line by the runtime's one terminator, which also chooses the exit status;
- stack exhaustion, reported as `error: stack exhausted` by the trap handler,
  after which the process dies on its signal;
- a failed allocation, which ends in Rust's allocation-error abort
  ([process lifecycle §1.10](../intrinsics/process-lifecycle.md#110-allocation-failure));
- a trap with no report, such as the block a defective match reaches when no
  arm matches
  ([backend §7.4](../backend/backend.md#74-the-match-fallthrough-is-a-trap)),
  which ends the process on its signal.

The host never sees a fault, chooses no fault status and formats no fault
text. The language panic entry, its report prefix and its exit status were
removed in S126 (row PN-1).

- **Every driver returns only after a clean run.** The driver has no
  runtime-error outcome, so no int path reads an error slot or formats a
  runtime error: the REPL, `CompilerSession::trampoline`, the expander and
  the test runner ([test runner §6.2](test-runner.md#62-execute)) all take
  the returned word as the result. This is what retired ACT-1041's
  `codegen error at 0..0`.
- **Dispatch faults end the process** through the terminator (user ruling,
  2026-11-15). `cranelisp_run_program` returns the program's result word. The
  linked stub's sequence is `install → init → run → exit`, where the install
  is [environment §3.1](environment.md#31-mechanism).
- **What the process owes before it ends.** The terminator exits through the
  process's normal exit path, which runs registered exit hooks. A signal
  ending runs none.
  - *Program and REPL output.* Platform output is unbuffered `write(2)`. The
    REPL's own text and the `Executing IO…` notice are written and flushed
    before the driver runs (§1.1). The terminator flushes buffered output
    before its report.
  - *Traces.* `main` registers one process-exit hook at startup that drains
    the observability sinks ([observability §7.1](observability.md#71-process-exit-and-panic-wiring)).
    It neither exits nor changes the status.
  - *REPL history (TTY).* Each accepted input line is appended to the
    per-project history before its turn is dispatched, so the line that
    ended the process can be recalled after a restart. The cost is one small
    append per line.
  - *Definitions* are already on disk: a turn that regenerates the backing
    file executes nothing, and loading a backing file runs no top-level
    expression (probed 2026-11-15 on the debug binary at `f747990f`: a
    `user.cl` holding `(vec-get [1] 5)` starts the REPL without running it).
    The final cache persist and pending object writes are lost. The next
    session misses the cache for those modules, just as after `SIGKILL`.
    Cache writes replace files atomically by temp-and-rename (arch §1.7).
- **Macro expansion ends the process on a fault** (user ruling, 2026-11-15).
  The expander reads no error slot and recovers no signal: a clause that
  faults or traps does not return
  ([macro-turn ownership Rule 8](macro-turn-ownership.md#rule-8--a-failing-clause-ends-the-process-int-recovers-nothing)).
  Accepted consequences: such a macro in a backing file ends REPL startup
  each time until the file is edited, and a model proposal that expands one
  ends the REPL during silent validation ([agent §16.1](agent.md#161-the-dry-run)).
- **A call to a broken symbol never runs.** The user ruled that such a call is
  refused at compile time. Int meets it before any call exists: the
  redefinition that would break a caller is the refusal
  ([session transaction §5.2](session-transaction.md#52-no-symbol-is-left-broken)),
  so no call to a broken symbol is compiled. The backend's trap stub is
  removed in the S123 W4 tree (packet row P13).
- **No mode branch.** The REPL, `--run`, `--test` and the linked stub delete
  the same arms. The REPL keeps no fault arm
  ([Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md)).

### 1.1 REPL IO execution notice

- **One determinant.** `pipeline::execute_compiled_expr` reads IO-ness once
  from the expression's settled type. The same value selects driver forcing
  and, when true, writes the notice line to process stdout and flushes it
  immediately before the driver call. Notice and forcing cannot disagree, and
  the notice precedes every effect and any code the driver runs
  ([Principle 07](../arch/principles/07-single-source-of-truth.md),
  [Principle 24](../arch/principles/24-resolve-once.md)). The driver is
  runtime-owned, so the notice is not placed inside it
  ([Principle 02](../arch/principles/02-narrow-interfaces.md)).
- **A flushed write, not returned data.** The notice is ordered against
  output that platforms write to fd 1 during the driver call. Data returned
  after the call cannot precede that output, so the notice is exempt from the
  binary's rule that warnings are returned data (`src/AGENTS.md`).
- **Text and style.** The REPL display module owns the notice text, rendered
  through the `styled::render` seam. The pipeline decides only when it is
  written.
- **REPL-only by construction.** `--run` and `--link` do not reach
  `execute_compiled_expr`, so batch output never contains the notice. There is
  no mode flag ([Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md)).
- **Every executing REPL caller shows it.** This covers user turns, the EOF
  flush, `/time`, `/mem` and agent submissions, with no per-caller code. The
  agent's tool result and the recent-turn ring carry the formatted result
  only, so they contain neither the notice nor effect output. Turns that do not
  execute show no notice: definitions, introspection, compile errors and
  typecheck-only agent probes.
- **Accepted residual.** Degraded startup recovery re-drives a backing file
  through the eval path. A hand-edited file holding a top-level IO expression
  prints the notice alongside the effect output it already prints. A
  suppression flag would cost more than this risk.

### 1.3 No other host thread runs compiled code during a call

Status: built in S126 Phase 5 to `arch`'s amendment of row DQ-1 and its
row DQ-2; `qa` accepted the evidence
([S126 evidence delta §23](../../tests/plan/s126-evidence-delta.md#23-row-dq-2-adequacy-and-r24-property-4-2026-12-02)).
The REPL and the test child meet the obligation at the execution point, and
safety register R24 property 4 is `unconstructable` there
([safety invariants](../arch/safety-invariants.md), R24).

Every host thread that can run compiled code, and how each is ordered
against a driver call:

| Thread | Compiled code it runs | Ordering against a driver call |
|---|---|---|
| The main thread (the REPL's eval thread, `--run`'s and the test child's main thread) | The driver call itself; macro clauses while it expands a turn or a module it drives (`expander::invoke_clause`); result-release glue after the call (`result_owner`) | It is the caller, so its other code runs before or after the call, never during it |
| The embedded agent | Nothing of its own. `agent_turn`, its submissions and its dry-run validation run on the eval thread and spawn no thread ([agent §1](agent.md#1-bounded-context-fit)); its provider's `tokio` runtime is current-thread and runs on the eval thread | As the main thread |
| Priority workers (`priority-worker-N`) | Macro clauses, while a worker typechecks a module and expands its forms | The only threads that can overlap a call. The REPL and the test child wait for no load in flight before the call ([int §7.1](int.md#71-cache-hit-flow-inside-register_module), *No load in flight*, row DQ-2); `--run` and REPL startup wait for every module in memory; the linked stub has no workers |
| Nice workers (`nice-worker-N`) | None. Object codegen compiles and runs nothing; the `/search` feed drops every `defmacro` and expands nothing ([index-feed isolation §3.1](index-worker-isolation.md#31-private-tables-and-aliases)) | Unordered; nothing to order |
| The file watcher, the `sched-dump-watchdog` and any helper thread of the agent's HTTP stack | None | Unordered; nothing to order |

- **The runtime's own threads are not other host threads.** Spark tasks,
  `rayon` workers, the reactor's blocking branches and threads a platform
  starts serve the call that started them, and intrinsics accounts for them
  ([process lifecycle §3](../intrinsics/process-lifecycle.md#3-the-driver-returns-quiescent)).
- **Why a wait before the call is enough.** After the readiness wait
  returns, no module is in flight and no cached load is outstanding. Only the
  eval thread can register a new load: a turn, a reload at a poll point, or
  `/mod`. A worker registers a load only while it processes a module in
  flight, and watcher events wait for a poll point. Between the wait and the driver's
  return the eval thread registers nothing, so no worker can start a macro
  clause during the call. *Falsifier:* a module entering a typecheck pool, or
  a cached load becoming outstanding, with no registration by the eval thread.
- **Grade.** At the execution point the obligation is structural. Running
  code needs the readiness value, and only the widened wait returns it:
  `ExecutionReadiness` has a private field and one constructor, the ready
  arm of `CompileScheduler::wait_execution_ready`; `execute_compiled_expr`
  takes it by value and the test runner's `prepare` borrows it
  ([Principle 18](../arch/principles/18-enforce-invariants-structurally.md)).
  That the wait suffices stays asserted, with the falsifier of the bullet
  above.
  The table is asserted, with a named falsifier: a host thread `src/`
  spawns, or a worker role, that calls compiled code (a driver call, a
  clause call or a cast to an `extern "C"` function) and is missing from the
  table.
- **The test child** meets the obligation by the same readiness value. Its
  main thread calls each test through the driver
  ([test runner §6.2](test-runner.md#62-execute)), after `run_tests` has
  waited, and it starts no load between tests.

### 1.4 Each definition's written origin (row WO-1)

Status: built in S126 Wave 5 to row WO-1
([interfaces](../arch/interfaces.md#each-definitions-written-origin-row-wo-1),
approved by `arch` on 2026-12-02, not escalated), and reviewed with no
implementation defect found. `design` (int) checked it against source on
2026-12-02.

The two batch gates locate a refusal at the written top-level form that
defined its subject: the `main` gate (§1, Location) and the refusal of
`discover-tests` ([test runner §7.3](test-runner.md#73-batch-refusal-of-discover-tests)).
For a definition a macro produced, that form is the macro call. Each
module's `SymbolTable` carries this written origin for every definition
read from the module's file, and the cache persists it with the table. The
contract (`record_written_origin`, `written_origin`, staged publication)
is row WO-1's.

- **Which forms record.** Only a form read from the module's file.
  `written_origin` (`src/process_form.rs`) returns the authored form's span
  unless `ctx.eval_driven` is set. That is the field `position_of` reads to
  choose an in-file position over an entered one, so origin and position
  cannot disagree about a form. Every path that reads a module's file
  records: batch loading, a dependency load in the REPL, a watcher reload
  and `--test`. A form the REPL eval thread enters records nothing, because
  its span is not a position in the file and no gate runs in the REPL.
  *Falsifier:* a definition read from a file that has no origin, or an
  entered definition that has one (module tests 2 and 4).
- **Producers.** Both go through the discriminator above and publish
  through staging, so one funnel carries every origin.
  - *A cluster's definitions.* `BuiltProgram::extend` stages
    `(identity, written origin)` for each built definition.
    `finalize_cluster` keys the staged pairs through
    `ImplIdentities::key_of` and passes them to `record_written_origins`
    (`src/process_form.rs`). With a prepared turn, that function records
    into the turn's staging table through
    `PreparedCommit::record_written_origins` (`src/worker.rs`), beside
    `record_lookup_dependencies`. Staged publication carries the origins
    into the live table with the declarations, and a gap or a failure
    discards them with the staging. A dependency retry stages afresh from
    the continuation, which already carries each form's written origin.
    Where the check committed directly (`check_program_compat`, with no
    shared state and no prepared turn), it records into the live table
    under the table's write guard.
  - *A macro.* `publish_defmacro` passes the written origin through
    `compile_macro_if_needed` to `compile_macro_checkpoint`
    (`src/process_form/macro_clause.rs`), which records it into the
    checkpoint's staging table after `install_macro` and before
    `plan_staging_commit`. The origin publishes with the macro, under the
    target table's write guard, and a gap or a refused checkpoint records
    nothing.
  - *The key's module.* A key is a declaration's name or a written
    implementation's `trait_impl_key`, and every key's module is the
    cluster's module. `record_written_origins` compares the module and
    returns an internal error when they differ, then records the bare
    symbol. That error is the condition on which row WO-1 returns to
    `arch`.
  - *A whole-file rebuild* checks into a new table, so a reload records the
    file's origins afresh. A call no longer in the file leaves no origin,
    just as the reload replaces the module's authored-form records
    ([S125 binary clean §4.4](s125-binary-clean.md#44-a-macro-generated-definition-is-not-redefined-s125-q5)).
- **Readers** (`src/exe.rs`).
  - `refuse_dev_session_externs` reads `written_origin(caller)` from the
    table it is scanning, for each referencing callable. A callable with no
    origin falls back to its declaration's span.
  - `validate_main` reads `written_origin("main")` from the entry table it
    receives, so the origin cannot come from another table. A bound `main`
    with no origin is an invariant violation.
- **One carrier.** The session map that preceded the table, with
  `ProcessedCluster`'s copy of it and the separate macro-origin writer, is
  gone; `install_published_records` installs only the introspection
  records. No reader of a second carrier remains, so the two cannot drift.
  That grade is structural.
- **Restore: no step.** `install_cached_table`
  (`src/process_form/cache_restore.rs`) installs the decoded table and its
  origins with it. The spans are valid only because the restore matched a
  key that only a read of that file can produce.
  - That holds once
    [int §7.6.5](int.md#765-a-regenerated-modules-key-r-meta-span) is built.
    Until then, a `.meta` that a REPL definition turn wrote is keyed by the
    regenerated file's hash, while its spans describe the text the session
    read or entered (R-META-SPAN, which predates row WO-1).
  - *Falsifier:* a located batch refusal, restored from such a `.meta`,
    that does not point at the written form in the file.
- **Module tests** (`dev`(`src/`)). Each failed on source that had the
  types and backend steps but not this section.
  1. `src/session_v4/persistence_tests.rs::definition_origin_survives_a_dependency_retry`
     reads `written_origin` from the `user` table: a definition expanded
     before a dependency gap, and one after it, carry their macro call's
     span.
  2. `a_cold_batch_table_carries_each_written_origin`, same file: a cold
     batch session's table carries the origin of a directly written `defn`,
     a `defn` a macro call produced (the call's span), a written
     `defmacro`, and a written `impl` under its `trait_impl_key`.
  3. `a_cache_restored_table_carries_the_macro_call_origin`, same file, the
     unit twin of T-1036: a second session restores T-1036's `m.cl`, with
     the restore as a precondition assertion, and its table's
     `written_origin("bad")` is the `(make)` span.
  4. `an_entered_form_records_no_written_origin`, same file, the negative
     leg: in one REPL session, an entered `defn`, `defmacro` and macro call
     record no origin in the session module's table. Its positive control,
     that the file-loaded `mk` (in `user`) and `f` (in `lib`) carry their written forms'
     spans, failed before the change because nothing wrote to the table;
     only the negative assertions passed. Detection proof, run by `dev`:
     removing the `eval_driven` check from the cluster producer, and
     separately from the macro producer, each turned the test red.
  5. `src/exe.rs::refusal_is_located_at_the_referencing_function_origin_in_its_module_file`
     and `refusal_names_a_function_independent_of_table_order` record their
     origins into the referencing modules' tables, at spans that differ
     from the declarations'; the first failed until the gate read the
     table. `refusal_without_an_origin_is_located_at_the_declaration_span`
     changed only its call.
  6. `src/exe.rs::validate_main_refusals_are_located_at_the_definition_origin`
     records `main`'s origin into the entry table; it failed until the gate
     read the table.

  Row WO-1's build order holds the types unit test (staged publication
  carries an origin and a gap discards it) and the backend round-trip.
- **Cells.** T-1036
  (`tests/spec_09_macros.rs::s125_1036_cached_written_location`) is the
  cell this section turns green; before it, a macro-produced function
  restored from the cache was located at its expansion's synthetic offset.
  These stay green:
  - its cold twin `s125_1036_cold_written_location`;
  - `tests/test_runner.rs::s124_discover_batch_location_run` and `_link`,
    and `run_neg_refuses_discover_tests_reference_restored_from_cache`;
  - the `main` location cells in `tests/spec_10_io.rs`:
    `batch_main_non_io_return_refusal_is_located_at_main`,
    `s124_main_location_{arity,macro,macro_produced,overload}_{run,link}`,
    `s124_result_polymorphic_main_is_located_ambiguity_link`,
    `s124_main_macro_before_dependency_retry_location_run` and `_link`,
    and their controls `s124_main_macro_without_dependency_retry_location_control_run`
    and `_link`.

## 2. Platform-DLL loading

### 2.1 Form routing

The frontend extracts `(platform …)` forms, and `process_form` routes each one
to `handle_platform` (`src/process_form/platform.rs`).

**Entry only (S124, ACT-0973; built at `68f042d5`).** A `platform`
form in any module other than the session's entry module is a compile-time
error located at the form (`spec/10-io.md` §10.9.1). The handler decides it by
comparing the compiling module with the session's entry module, never by the
shape of the module's name
([BC](../arch/bounded-contexts.md) §6; Principle 19).

- **The fact.** The entry module is fixed at session construction and never
  changes. It moves onto the shared session state beside the other
  session-wide facts, so the dependency handler reaches it through the
  compiling context's shared-state handle, as it reaches every other session
  fact. `/mod` changes the REPL's current module, not the entry. Built at
  `109f008b`.
- **The check** is `platform_declaration_scope`
  (`src/process_form/platform.rs`). The form handler and the restore's
  parity test both call it, so the two cannot disagree.
- **Order.** The refusal precedes the DLL load and the platform's recording
  on the table, so a refused form loads nothing and is not persisted.
- **Replaces** the source's skip of any module whose path contains `.`. That
  skip ignored a nested non-entry form without a diagnostic and loaded a
  root-level non-entry one. Both now refuse.
- **Restore parity (§2.6).** A table restored for a module that is not the
  entry and that records a platform declaration is a cache miss, so the fresh
  build reports the error. Such a table is reachable: a module cached while it
  was the entry of an earlier session is a dependency in this one. Restoring
  it would load a platform that a fresh build refuses (Principle 11).
- **Evidence (for `qa`).** A child declaring the platform, nested and
  root-level, refuses in `--run`, `--link` and the REPL; the entry placement
  control loads. A cached former entry imported as a dependency refuses
  rather than restoring. A non-entry module that imports `platform.<name>`
  after the entry declared it still works.

### 2.2 Search order

`src/platform.rs::resolve_platform_path` implements `spec/08-modules.md` §8.11.3:

1. A name containing `/` or ending in a DLL extension is an explicit path.
2. `{project_root}/platforms/`.
3. `{lib_dir}/platforms/` for each library directory.
4. Each platform directory ([cranelisp-toml.md §2](cranelisp-toml.md#2-directory-assembly)).

Each directory accepts `{name}.{ext}` and the Cargo name
`libcranelisp_{name}.{ext}`.

The `--link` archive is resolved separately, by `src/exe.rs::find_platform_rlibs`,
through the same tiers. Each directory accepts `libcranelisp_{name}.rlib` and
`{name}.rlib`. The compiler loads the dynamic library and the linker takes the
archive, so the two can come from different builds. The linked start's stamp
check (§2.8) exists for that skew.

### 2.3 Load: the stamp before the entry

`load_platform_dll` (`src/platform.rs`) establishes compatibility before it
calls anything, as
[platform design §4.3](../platform/platform.md#43-version-discipline) requires
(row VA-1, built in S128):

1. Open the library.
2. Resolve the stamp, `platform_abi_version_symbol(name)`, and read its four
   bytes. If the symbol is absent, refuse with `PlatformError::LoadFailed`. The
   cause names the platform and the missing symbol and says to rebuild the
   platform against the current `cranelisp-platform`. Every platform built at
   ABI 12 or earlier is refused here.
3. Resolve the entry, `platform_manifest_symbol(name)`, as a
   `PlatformManifestEntry`. If it is absent, refuse with
   `PlatformError::ManifestNotFound`.
4. Call intrinsics' `load_platform_manifest(stamp, entry)`
   ([platform host §2](../intrinsics/platform-host.md#2-entering-a-platform-load_platform_manifest)).
   `None` means the entry was not called; refuse with
   `PlatformError::AbiVersionMismatch`, carrying `ABI_VERSION` as expected
   and the stamp as found.
5. Lift the manifest's descriptors, then resolve the GOT slab and the layout
   hash. The hash is read as the NUL-terminated bytes at its
   symbol's address ([platform design §4.7](../platform/platform.md#47-the-data-exports-the-stamp-and-the-layout-hash)).

- **The comparison is intrinsics'.** Int holds no version comparison and no
  entry alias of its own, and builds no host callbacks. The manifest carries
  no version.
- **Every refusal names the platform.** `AbiVersionMismatch` and `LoadFailed`
  carry the library's path, which names the platform in both search forms
  (§2.2). An explicit-path declaration shows the path the user wrote. No
  `PlatformError` variant changes.
- **One function, every mode.** `--run`, `--link`, the REPL and a cache restore
  all reach `load_platform_dll` through `load_platform_checked`
  ([Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md)).
  A REPL turn reports the refusal as the turn's error. Unlike the layout-hash
  gate (§2.5), no mode warns and loads.
- **What it does not cover.** Opening a library runs its initialisers before
  any symbol is read ([platform design §4.3](../platform/platform.md#43-version-discipline)).
- **Name check.** `load_platform_checked` also checks that the declared name
  matches the manifest's.

### 2.4 Registration: checked aside, published with the library

A platform's functions live in the `platform.<name>` table. Its GOT is the
library's exported slab, wrapped in place without copying, and each function
is installed through `SymbolTable::install_platform` with the manifest index as
its GOT slot, so calls are GOT-indirect.

- A signature that does not return `IO` is refused.
- A checked type with a free type variable is refused as a load error naming
  the platform and function (`int.md` §16.0).

**Why the table is checked aside (cell 22's defect, corrected in S128).**
Before S128 the load installed into the session's `platform.<name>` table
first and ran the layout-hash gate (§2.5) afterwards. A refusal by the gate,
or by a signature check partway through the install, returned before the
handle was retained, so the library closed while the session's table still
wrapped its slab. A priority worker linking a cached module reads the slots
of every table in the session, so a `--run` that loaded a cached module after
the refusal ended in signal 11 and never reported it
([S128 evidence delta §13.2](../../tests/plan/s128-evidence-delta.md#132-the-defect-a-refused-platform-leaves-its-table-behind)).
The gate cannot simply move first: its roots are read from the platform's
installed functions.

A load therefore puts nothing in the session until every check has passed:

1. **Check aside.** Lift each descriptor into a platform table that is not
   in the session's tables. Each signature is parsed and checked against the
   session's tables, refused as above, and installed in the staged table. A
   platform signature names only fully qualified types of other modules
   ([platform interface §5.3](../arch/platform-interface.md#53-the-symbol-table-the-host-builds)),
   so the check needs nothing from the platform's own table.
2. **Gate the staged table.** The layout-hash gate takes its roots from the
   staged table through `platform_effect_roots`, so the roots keep one source
   ([Principle 07](../arch/principles/07-single-source-of-truth.md)).
3. **Retain and publish in one step.** Only an accepted load reaches §2.6's
   retain step. It pushes the handle onto `kept_dlls`, wraps the slab as the
   staged table's GOT, inserts that table into the session's tables in place
   of any earlier one, and marks the releases owed (§2.7). A table never
   enters the session without the library its GOT points into
   ([Principle 22](../arch/principles/22-published-pointers-have-retention-owners.md)).

- **A refusal leaves the session as it was.** Any refusal after the entry is
  called drops the staged table and then the library. A first load leaves no
  `platform.<name>` table, not even an empty one. A refused reload leaves the
  earlier table and its retained library. §2.1's rule, that a refused form
  loads nothing, then holds for every refusal and not only those before the
  load.
- **Both load paths take the step.** `handle_platform`, through
  `admit_platform` (`src/process_form/platform.rs`), and the restore's
  `load_and_stage_platform` (§2.5) stage, check and publish alike through
  `StagedPlatform::retain`. A restore that refuses is then a miss that leaves
  no platform table, as
  [int §16.0](int.md#160-open-binaryint-obligations-verified-against-source-2026-09-21)'s
  *Restore after platform failure* requires.
- **Not a withdrawal on refusal.** Removing the table after a refusal is a
  compensating branch that every later refusal point must remember, and a
  worker can read the table between its registration and its withdrawal.
- *Grade:* structural for the session's tables. The only insertion of a
  platform table is the retain step, and that step takes the handle.
  *Falsifier for `qa`'s mechanism:* cell 22 still ending in a signal with
  this order built. That returns the attribution to `qa`.

### 2.5 Layout-hash gate

If the DLL's embedded layout hash differs from the host's regenerated hash,
the two modes act differently (`layout_hash_gate`):

- the REPL warns, names `/platform-schema`, and loads;
- `--run` and `--link` refuse with `PlatformError::LayoutHashMismatch`.

An empty host hash is accepted.

**The gate is the one judge of a stale artifact.** Under row SR-3c, an
embedded schema that does not parse installs nothing, and the entry returns.
A load therefore always reaches the hash read, which follows the entry
(§2.3). An unparseable text has a stale hash, so the REPL warns and loads, and
`--run` and `--link` refuse it. The binary has no source change for this
([sum-type words §6](sum-type-words.md#6-platform-load-with-an-unparseable-schema)).

**The gate runs on cold and warm runs alike.** It runs in `handle_platform`,
on the staged table (§2.4). The entry module is registered from source at
session start, so its `platform` form reaches `handle_platform`, and the gate,
on every run. The restore's platform leg, `reresolve_cached_platforms`, runs
no gate, but it is reached only by a dependency's restore, and a dependency
whose table records a platform is a miss (§2.1). `qa` probed warm `--run`,
`--link` and REPL starts and found that the gate ran on each
([S128 evidence delta §13.1](../../tests/plan/s128-evidence-delta.md#131-the-lead)).
That the restore leg is never entered with a platform is a source reading and
those probes, not a measurement. *Falsifier:* a run that enters
`reresolve_cached_platforms` with a non-empty list. Such a run means the leg
needs the gate; a measurement that it is never entered with a platform means
the leg can be removed.

A platform library rebuilt without a source edit does not invalidate the
cache ([int §7.6](int.md#76-dependency-record-and-validity), *Known gaps* 5;
[ACT-1139](../../sprints/actions/ACT-1139-platform-rebuild-does-not-invalidate-the-cache.md)).
The gate on the entry's fresh form bounds that gap for layout.

### 2.6 Retention and cache

The session keeps each loaded DLL handle in `kept_dlls`, so the wrapped GOT
stays mapped for the life of the session. A restore re-runs the same load
from the persisted declarations, and a failure is a cache miss; the leg is
reached only by a dependency's restore (§2.5)
([int.md §7.1](int.md#71-cache-hit-flow-inside-register_module)).

Both paths retain a loaded platform through one step, which pushes the handle onto `kept_dlls`, publishes the
platform's table (§2.4) and marks its releases owed (§2.7). A load that fails
or blocks for a dependency retains, publishes and owes nothing.

### 2.7 Releases: owed at load, registered before execution

Row HR-1, built in S128 (`src/platform/releases.rs`). A platform that takes an ADT
block's count to zero hands it to the host's `release` with its schema key
([platform design §4.6](../platform/platform.md#46-release-through-the-host)).
Intrinsics serves the key from a process-wide map
([platform host §3](../intrinsics/platform-host.md#3-the-release-map-and-its-registration)).
Backend compiles the map's entries, the canonical release of each owning
schema entry, into one release unit per platform
([platform releases §3](../backend/platform-releases.md#3-the-release-unit)).
Int decides when the unit is compiled, who retains it and when it is
replaced.

**The contract is order.** A platform's releases are registered before any
compiled code that can call the platform runs
([S128 architecture review §11.4.1](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/s128-architecture-review.md#1141-ints-timing-one-settle-before-execution-approved)).
The session meets it with one settle before execution; the linked start meets
it before `main` (§2.8).

**The owed set.** `SharedState` holds the platforms whose releases are owed.
Each entry is the platform's name and the span of the `platform` form whose
load completed last. The retain step of §2.6 inserts the entry. A load that
runs again (a cluster retry, the entry's whole-file rebuild, a cache restore)
replaces the entry, so the set never holds a platform twice.

**The settle.** The session settles the owed set after every load in flight
has settled and before it next runs compiled code through the driver (§1).
For each owed platform, in turn:

1. Build a fresh session JIT and call backend's
   `compile_platform_releases` with the platform's module path
   `platform.<name>`, the session's tables and the JIT. The entry reads the
   roots itself, as `platform_effect_roots` of that module's table, so the
   layout-hash gate's roots and the release set have one source
   ([Principle 07](../arch/principles/07-single-source-of-truth.md)). Int
   passes no roots and holds no table guard across the call.
2. Wrap the finalised JIT as the backend's `Code`, its `Send` and `Sync`
   retention handle, in an `Arc`. Register each returned key, with its
   artefact's release address and a clone of that `Arc` as owner, through
   intrinsics' `platform_host::register_platform_release`
   ([platform host §3.2](../intrinsics/platform-host.md#32-registration)).
   `Arc<Jit>` alone is not `Sync`; `Code` already carries the post-finalise
   read-only assertion, so no int type is added.
3. Remove the platform from the owed set.

The registration call is `unsafe`: the address must be the canonical release
for the key, and the key the generator's text unaltered. Int meets both by
passing each pair exactly as one returned map entry holds it, and the owner
is the module the address was finalised in.

An empty result registers nothing, and the JIT drops at once. A refusal from
the release entry, the existing `CompilationError::ModuleFailed` naming the
key ([platform releases §5](../backend/platform-releases.md#5-failure-behaviour)),
becomes an error located at the stored span. It refuses that run: the REPL
turn, the `--run` process or the test process. The platform stays owed, so
every later run refuses until a load replaces the entry. Platforms already
settled stay settled. A schema entry whose key holds the `_` placeholder is
such a refusal: the platform loads, and every run then refuses at its form.
[Platform interface §5.5.2](../arch/platform-interface.md#552-the-schema-shape)'s key grammar does not admit the placeholder, so
only a defective generator reaches it.

**Why one settle, and not registration at load.** The release unit reads the
type definitions every schema entry names, and the two load paths do not have
them at the same moment.

- *The restore leg could not compile at load.* It re-resolves its platforms
  before it installs the restored table and before the modules that table
  reaches are restored. The fresh path's pre-resolve of the type modules a
  signature names (`handle_platform`) has no counterpart there, so a unit
  compiled at that point would miss every schema type defined in a module
  not yet loaded. The leg is believed unreached with a platform (§2.5), so
  this reason is weaker than it was stated; the two below decide the settle
  without it.
- *After the readiness wait every table is settled.* Both load paths
  therefore reach one settle, which compiles from finalised state
  ([Principle 26](../arch/principles/26-record-from-settled-state.md)).
  Registering at load on the fresh path and at the settle on the restore
  would be two timings for one fact
  ([Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md)).
- *A platform re-processed by cluster retries compiles once.* Its retries
  replace one owed entry, and the settle runs after the last.

This is the owed-work shape of the trace recompile drain
([S125 binary clean §6.2](s125-binary-clean.md#62-1087-the-owed-trace-recompile)),
with the same refusal semantics.

**One readiness step for every run path.** The REPL turn
(`pipeline::execute_compiled_expr`), the test runner (`prepare`) and `--run`
(`trampoline`) each run compiled code through the driver. One int step,
`SharedState::ready_to_execute` (`src/readiness.rs`), produces the
`ExecutionReady` all three require: it calls `wait_execution_ready` and then
settles. The scheduler's wait stays the wait, but its token is not the one a
run path takes, so a path cannot run without the settle
([Principle 18](../arch/principles/18-enforce-invariants-structurally.md)).
The step runs on the thread that then calls the driver. In the REPL that is
after the trace drain, which stays on the compile thread. *Grade:* structural
for the three driver paths, since a driver run without the settle does not
compile. Before S128 `--run` took no readiness at all.

**Retention and replacement.** The registered entries hold the release unit's
JIT; int keeps no copy
([Principle 22](../arch/principles/22-published-pointers-have-retention-owners.md)).

- *The map is the retention structure.* A later settle for the same platform
  registers its keys again. The map's move drops the earlier unit's handle
  from every replaced key, and the earlier JIT unmaps when no key still maps
  into it. A key that the new roots no longer reach keeps the earlier unit
  alive. That is harmless, and its release stays correct for the session.
- *A release in flight holds its own handle*
  ([platform host §3.2](../intrinsics/platform-host.md#32-registration)). A
  settle that runs while a detached strand from an earlier turn is releasing
  a platform block therefore cannot unmap the code that release is
  executing.
- *The map outlives the session.* An entry stays registered after the session
  drops, and its unit stays mapped until the key is replaced or the process
  ends. The unit calls only its own glue and intrinsics, never session state.

**Can a session replace a type a loaded platform names? No.** A live type is
re-established only with an identical structure, and a changed structure takes
effect at restart
([session transaction §2.6](session-transaction.md#26-type-re-establishment-repl-185-148)).
An identical re-establishment changes nothing a registered release reads,
because the unit holds its own glue. The only code that holds a release is
the unit, and it is replaced only when the platform's load runs again in the
session. That happens on the entry's whole-file rebuild
([session transaction §7.3.1](session-transaction.md#731-the-whole-file-rebuild)),
which re-processes its `platform` form, on a cluster retry, and on a cache
restore. A rebuilt platform library can bring new signatures, and so new
keys. The next settle registers them, and an unchanged key is replaced by an
equivalent release.

**The unit path.** Each settle compiles `platform.<name>` into a new JIT
module. No body is ever compiled under a platform's module path, so within a
JIT module the path is unique. Successive units for one platform use the same
path, but each in its own JIT module, and glue symbols in distinct JIT modules
do not collide
([platform releases §3.1](../backend/platform-releases.md#31-one-path-across-jit-modules)).

**Residual: a macro clause.** A macro clause runs compiled code outside the
driver, during compilation, while loads are in flight. A clause that calls a
platform function with an ADT argument and drops the resulting `IO` unforced
would release a block before the platform has settled. The process then ends
at that release, and the report names the key. Nothing is freed wrongly; at
ABI 12 the same program leaked silently. No in-tree program does this.
*Grade:* asserted. *Falsifier:* an unknown-key report for a key the
platform's schema contains. `arch` puts it to the user as an untested
residual and to `qa` for a cell that pins the ending
([S128 architecture review §11.4.1](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/s128-architecture-review.md#1141-ints-timing-one-settle-before-execution-approved)).
*Trigger:* a program that needs that expansion. The remedy is a settle at
clause invocation after the clause's reach has loaded. It returns here.

**The REPL's warn-and-load residual is backend's**
([platform releases §5](../backend/platform-releases.md#5-failure-behaviour)).
A platform loaded across a layout-hash mismatch has keys from its stale
artifact. The settle registers the host's keys, and a stale key ends the
process at its first release.

### 2.8 The linked start

Rows VA-1 and HR-1, built in S128. A linked executable
has no loader and no session. Its startup stub
(`src/exe.rs::generate_startup_object`) does for each platform what §2.3 and
§2.7 do, before `main`. It calls two `extern "C"` doors: the bundle's
`cranelisp_init_platform`, and intrinsics' `cranelisp_register_platform_release`,
which the bundle only force-links
([S128 architecture review §11.2](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/s128-architecture-review.md#112-row-hr-1b-intrinsics-registration-approved)).

**What `link_by_name` prepares.** `linked_platform_inputs`
(`src/session_v4/lifecycle.rs`) derives the per-platform link inputs from the
deduplicated names on `kept_dlls`, one record per linked platform. The record holds the platform's
name, its layout check if it exported a hash, and its releases: each owning
key with the symbol of its release. The stub reads one record per platform,
so a platform's stamp, initialisation, check and registrations cannot be
misaligned across parallel lists. For each platform, `link_by_name`:

1. calls backend's `compile_platform_releases` with the platform's module
   path `platform.<name>`, the session's tables and an object module built
   for the stub's ISA. The entry reads the same roots the settle's call does
   (§2.7, step 1), and the path is unique in the link;
2. takes each returned key with its artefact's symbol for the record. An
   object module yields no `jit_address`, and the stub needs none: it imports
   each release by symbol;
3. writes the object beside `__startup.o` in the cache directory and adds it
   to the link inputs. It is never a cached module artefact. An empty result
   writes no object.

A refusal from the release entry is a link error located at the platform's
form, which the session's retained load records.

**The stub's order.** Before the driver, the stub:

1. installs the runtime switches, then populates the primitives GOT;
2. for each platform, imports the stamp `platform_abi_version_symbol(name)` as
   data and loads its `u32` value. It passes that value, the entry's address
   and the platform's baked name to
   `cranelisp_init_platform(manifest_fn, abi_version, name)`;
3. for each platform with a layout hash, calls `cranelisp_check_layout_hash`
   with the imported NUL-terminated hash, the baked expected hash and the
   baked name;
4. for each platform, and each owning key, passes the key's baked bytes, their
   length and the imported release's address to
   `cranelisp_register_platform_release(key, key_len, release)`, imported as
   the stub imports `cranelisp_check_layout_hash`;
5. runs `main` through the driver, as
   [result owner §3.3](result-owner.md#33-linked-startup) states.

Step 2 precedes step 3 because a platform built at ABI 12 exports its hash as
a fat reference, which the NUL reader must never meet
([platform host §5](../intrinsics/platform-host.md#5-the-layout-hash-reader)).
Step 4 follows step 3, so a refused layout registers nothing. One baked name
per platform serves steps 2 and 3. Step 2 is per platform: when a later
platform is refused, an earlier one's entry has already run. That is
harmless, because the process ends before `main`.

**The stub passes the archive's stamp, not the compiler's.** The value is
loaded from the linked archive's data symbol at start. Nothing the compiler
read from the dynamic library is baked. The two artifacts can come from
different builds (§2.2), and the check exists for exactly that case.

**The doors** (`crates/cranelisp-exe-bundle`, and intrinsics'
`platform_host`):

- `cranelisp_init_platform(manifest_fn, abi_version, name)` populates the
  primitives GOT, then calls `load_platform_manifest(abi_version,
  manifest_fn)`. On `None` it writes one line to standard error and aborts,
  as the layout-hash refusal does. The line names the platform, the stamp
  found and the version the executable expects, and says to rebuild the
  platform and relink. On a manifest it discards the manifest: a linked
  program needs no descriptors, and the entry has populated the GOT.
- `cranelisp_register_platform_release(key, key_len, release)` is
  intrinsics' C door to the one release map
  ([platform host §3.2](../intrinsics/platform-host.md#32-registration)). It
  takes no owner: the release is in the executable's text, which is never
  unmapped. The owner-less case exists only behind this symbol, so no Rust
  caller can register a JIT address without one
  ([Principle 22](../arch/principles/22-published-pointers-have-retention-owners.md)).
  The bundle's `pub use cranelisp_intrinsics::platform_host;` keeps
  the symbol in the archive and adds no logic. *Falsifier for the
  force-link:* an undefined `cranelisp_register_platform_release` at `ld`
  time in `qa`'s linked parent cells.
- The bundle defines no releaser and interprets no key. The release objects
  call only glue and the runtime symbols the bundle already force-links for
  result glue ([result owner §3.3](result-owner.md#33-linked-startup)). A
  release unit adds no new class of callee. *Falsifier:* an undefined runtime
  symbol from a release object at `ld` time.

### 2.9 Failure behaviour

| Failure | Mode | Where | Outcome |
|---|---|---|---|
| Stamp absent | `--run`, REPL, `--link` | compiler loader, step 2 | `LoadFailed` located at the form, with rebuild guidance. Nothing is linked |
| Stamp differs | `--run`, REPL, `--link` | compiler loader, step 4 | `AbiVersionMismatch` located at the form. The entry is not called |
| A signature or the layout hash refused | `--run`, `--link`; a signature also in the REPL | `handle_platform`, on the staged table (§2.4) | the located refusal. No `platform.<name>` table is published and no handle retained; a reload leaves the earlier table and library |
| Archive's stamp differs from the library's | linked start | `cranelisp_init_platform` | a guidance line naming the platform and both versions, then `abort`, before `main`. The entry is not called |
| Archive has no stamp, library has one | `--link` | system linker | the link fails on the undefined `__cranelisp_abi_version_<name>`. The linker's message carries the symbol, and no executable is written |
| Release entry refuses a key | `--run`, REPL, test runner | the settle | an error located at the form refuses that run. The platform stays owed |
| Release entry refuses a key | `--link` | `link_by_name` | a link error located at the form. No executable is written |
| A key the map lacks | any | intrinsics' `release` | the terminator, naming the key ([platform host §6](../intrinsics/platform-host.md#6-failure-behaviour)) |

**A stamp-less archive under a stamped library is a link error, not a located
refusal.** Weak import would let the stub test for absence, but Cranelift's
module linkage has no weak import, and the bundle door takes a value, not an
address. A pre-link scan of the archive's symbol table could locate the
refusal, but it would be a second stamp reader for a case that only mixed
builds reach, and the link already fails safe. Nothing runs, and the
linker's message names the platform through the symbol. *Trigger for the
scan:* users meeting this error in practice.

### 2.10 Evidence

The cells this design needs, for `qa` to allocate. Each names what
discriminates.

**Module cells, in `src/`:**

1. **The settle registers what is owed, once.** A platform marked owed is
   registered by the settle and leaves the set. A second settle with nothing
   owed compiles nothing.
2. **Replacement drops the earlier unit.** Two loads of one platform, each
   followed by a settle. A weak reference to the first unit's JIT is live
   after the first settle and dead after the second. *Control:* with no
   second settle it stays live.
3. **A refusal is located and stays owed.** A release entry that refuses
   (backend §7 cell 4's placeholder root) yields an error at the stored span,
   and the platform is still owed afterwards.
4. **The stub's order.** For a record with a layout hash and two keys, the
   emitted function calls, in order: the init door with a loaded stamp, the
   layout check, `cranelisp_register_platform_release` twice, then
   `cranelisp_run_program`.
   The stamp is imported as data, never baked. *Control:* a record with no
   hash and no keys emits only the init.
5. **The bundle's init door.** In a child process, a stamp other than
   `ABI_VERSION` ends the process. Its standard error names the platform and
   both versions, and an entry that records its calls was not called.
   *Control:* the matching stamp calls the entry once and returns.
6. **A refused load publishes nothing** (§2.4; cell 22's defect). Beside
   `handle_platform`: load the `shapes` fixture library, out of REPL mode,
   against session tables whose `shapes/Rectangle` has a field the library's
   schema lacks. The load returns `LayoutHashMismatch`; the session's tables
   hold no `platform.shapes`; `kept_dlls` is unchanged. A second leg runs the
   same refusal after an accepted load: the earlier table's GOT is the same
   `Arc` and the earlier handle is still retained. *Control:* the matching
   `Rectangle` publishes the table, its GOT backed by the library's slab,
   and retains one handle. The pre-S128 order failed the first leg on the
   table being present.

**End to end.** Beside `qa`'s cells 3 to 13
([S128 evidence delta §6.2](../../tests/plan/s128-evidence-delta.md#62-cells)):

- *The REPL runs the parent cells through its own call site.* The readiness
  step (§2.7) converges the sites, but each still calls it, so one parent cell
  in the REPL observes that site.
- *Replacement.* In a REPL session that loaded the platform, run a parent
  release, then rebuild the entry from its saved file unchanged, then run it
  again. The second run returns its result with the ledger balanced. It
  discriminates an implementation in which int releases the earlier unit
  itself rather than through the map's replacement: the second release would
  then enter unmapped code.
- *A warm run.* The parent cells pass on a second `--run` that restores the
  type's module from the cache, and the cache hit is recorded (`qa`'s
  cell 15). The entry's `platform` form runs fresh on that run (§2.5), so the
  cell discriminates a settle that misses restored type definitions, not
  registration on the restore leg.
- *A refusal with a cached module loaded* (`qa`'s cell 22). A module imported
  before the `platform` form is restored from the cache, and the layout hash
  has drifted. The run ends with a located refusal and a non-zero status, not
  a signal. It discriminates a session table left wrapping a closed
  library's GOT (§2.4).
- *The macro-clause residual (§2.7), for `qa` to allocate.* A macro clause
  calls a platform function with a heap ADT argument and drops the `IO`
  unforced. The process ends during compilation, its standard error names
  the key, and the ledger shows no wrong free. It pins the ending the
  residual accepts. If the settle at clause invocation is built, the cell's
  expected outcome changes with it.

**Fixtures for the linked start (`qa`'s held items).** The compiler opens the
dynamic library, and the link takes the archive found by the same name in the
same tiers (§2.2). A test therefore produces skew by placing two different
builds under one platform name `P`, the name the refusal fixture's exports
use, in a temporary project's `platforms/`:

- `P.<dylib extension>`, a compatible platform declared as `P` with the
  current `declare_platform!`. It has no schema and no functions, or one
  scalar function, so the stub has no layout check and the program references
  no GOT;
- `P.rlib`, from the refusal fixture. Its crate must build an `rlib` beside
  its `cdylib`.

Both plain names resolve in the first tier, ahead of any Cargo-named
artifact.

The program declares `(platform P)` and calls nothing from it. `main` returns
`(pure 0)`.

| Held item | Archive | Observation | Control |
|---|---|---|---|
| Linked-start refusal | the newer-stamp fixture (999) | the link succeeds; the executable exits non-zero and not 97, with no sentinel; standard error names `P`, 999 and the host's version | the compatible archive in its place: the executable exits 0. Before S128 the stub imported no stamp and called the entry, so the cell was red on the sentinel |
| Unstamped archive, consistent build | `--link` with both artifacts from the unstamped fixture | a located refusal at compile time, as cell 11 under `--link`: non-zero exit, no sentinel, standard error names the platform and says to rebuild, and no executable is written | — |
| Unstamped archive under a stamped library | the unstamped fixture's archive, the compatible library | `--link` exits non-zero, standard error contains `__cranelisp_abi_version_P`, and no executable is written | the compatible archive: the link succeeds |

### 2.11 Lines this interior needs

`arch` states the exact lines. The binary crate has no baseline. This interior
consumes:

| Crate | Line | Row |
|---|---|---|
| platform | `platform_abi_version_symbol`, `PlatformManifestEntry`, `PlatformManifest` without `abi_version` | VA-1, stated |
| intrinsics | `load_platform_manifest`; `host_callbacks` leaving the surface | VA-1, stated |
| intrinsics | `pub mod platform_host` | HR-1b, approved |
| intrinsics | `platform_host::register_platform_release(key: &str, release: extern "C" fn(i64), owner: Arc<dyn Send + Sync>)`, `unsafe`; the settle's owner is an `Arc` of the backend's `Code` | HR-1b, approved |
| intrinsics | `platform_host::cranelisp_register_platform_release(key: *const u8, key_len: usize, release: extern "C" fn(i64))`, imported by the stub | HR-1b, approved |
| intrinsics | `cranelisp_check_layout_hash`, line unchanged, `linked` read as NUL-terminated | VA-1, change of meaning |
| backend | `compile_platform_releases(platform: &ModuleFullPath, tables, module) -> Result<BTreeMap<String, DropGlueArtifact>, CompilationError>`, for a JIT module and an object module | HR-1c, approved by the user |
| backend | `Code`, `DropGlueArtifact`, `drop_glue_symbol_name`, `platform_effect_roots` (the layout-hash gate), `PlatformLayoutCheck`, `build_isa` | unchanged |
| bundle | `cranelisp_init_platform(manifest_fn: i64, abi_version: u32, name: *const u8)` | VA-1, stated; one changed line |
| bundle | `pub use cranelisp_intrinsics::platform_host;`, the force-link of the registration door | HR-1d, approved; +1 |

The owed set, the settle, the readiness step, the staged platform table and
its publication, the per-platform link record and the release objects are
int-private and add no line.

## 3. Open gaps

- **The restore's platform leg runs no layout-hash gate (§2.5).** It is
  believed unreached with a platform: the entry's form runs the gate on a
  warm run, and a dependency recording a platform is a miss. The falsifier and
  the remedy are in §2.5. A platform rebuilt without a source edit leaving the
  cache valid is int §7.6 *Known gaps* 5, carried by ACT-1139.

The S126 gap that refuted the REPL leg of §1.3 is closed by row DQ-2
([int §7.1](int.md#71-cache-hit-flow-inside-register_module), *No load in
flight*). An expression turn that named an unloaded module `p` waited on `p`
only to declaration readiness (`register_dep_for_eval`;
[int §6.11](int.md#611-module-cycles-at-publication), *Declaration readiness*).
`p`'s generation published before it drove its declared children, so the
turn executed through the driver while priority workers compiled those
children and ran their macro clauses (`expander::invoke_clause`), which may
spark ([macro-turn ownership §5](macro-turn-ownership.md#5-rejected-alternatives)).
The execution wait then covered only cached loads. A load an earlier turn
left compiling overlapped the same way. The driver's wait still ended, but a
task sparked after its zero reading could be live at the return, so the
`/mem` window and the exit-time counters lost their settled reading. The
widened wait now covers every load in flight; `qa`'s cell
`s126_declared_child_macro_mem_is_settled_before_code_turn_returns`
(`tests/repl_load_quiescence.rs`) was red 10 of 10 before the row and is
green on it.
