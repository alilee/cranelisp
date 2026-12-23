# Concurrency — independent work, races and deadlines

Cranelisp can overlap independent work automatically. Use explicit `sleep`,
`race`, `select` and `timeout` calls when the outcome depends on completion
timing, such as a deadline or choosing the first result.

Read [platforms and IO](../getting-started.md#platforms-and-io) first: these
combinators build IO actions, and the runtime executes them when sequenced.
[Spec §10.12](../../spec/10-io.md) gives the precise concurrency rules.
For writing a platform in Rust, see [writing platforms](writing-platforms.md).

---

## Independent IO

Two independent effects with no shared data may run at the same time. The classic
case is a server: a loop that accepts a connection, handles it, and loops to accept
the next. Because each connection is independent of the next, the handlers overlap
**with no `spawn` in the source**.

### The server with no `spawn`

This is the shape the showcase web server uses (from
[`exemplar/main.cl`](../../exemplar/main.cl), validated by `tests/exemplar_web.rs`):

<!-- sample: {"kind":"illustrative","reason":"Server skeleton requires application-specific accept/read/send and request handlers"} -->
```clojure
;; accept one connection, launch its handler, immediately accept the next
(defn serve-loop [listener]
  (bind (accept listener)
    (fn [conn]
      (do
        ;; the per-connection handler: read → (optional delay) → send.
        ;; Its result is DISCARDED (the `do`), and its work touches only
        ;; this freshly-accepted `conn` — so the runtime LAUNCHES it and does
        ;; not wait for it to finish.
        (bind (read-conn conn)
          (fn [req]
            (bind (sleep (slow-ms req))
              (fn [_] (send-conn conn (safe-handle req))))))
        ;; the continuation: accept the next connection right away
        (serve-loop listener)))))
```

There is no `spawn`, `go`, or `async` anywhere. The compiler infers the fan-out
because the handler's result is unused and its effects act only on the
freshly-accepted connection — so launching it and moving on changes nothing about
what the program computes. `K` concurrent requests that spend their time waiting
overlap, finishing in roughly the time of *one*.

**Waits overlap; computation does not.** A strand's computation between effects
runs on the single reactor thread. Until it reaches its next effect, every other
strand and the continuation wait. A handler doing a long calculation therefore
delays other requests, even when their connections are independent. See
[spec §10.12.7](../../spec/10-io.md#10127-launch-and-continue-detached-effects).

### The discipline that makes it fire

The inference is **conservative**: it only launches a handler when it can prove,
locally, that doing so is safe. In practice this means every effect inside the
handler must be a **direct leaf** over connection-local values:

- A platform effect on the freshly-bound connection (here `read-conn` / `send-conn`),
  or the resource-free `sleep` timer — these are direct, inspectable leaves.
- A **user function that returns IO**, placed in an effect position, is an *opaque
  footprint* the analysis cannot see into, so it **refuses to launch** and the
  server silently falls back to serial. Use helpers whose result types contain no
  `IO`: in the example above, `slow-ms : Request -> Int` and
  `safe-handle : Request -> Response` compute
  the *arguments* to the direct `sleep` / `send-conn` leaves — they are never
  themselves placed in an effect position.

You do not annotate any of this; you write the handler inline over the connection
and the launch falls out. The eligibility rule is specified in
[`design/arch/effect-concurrency.md §4.1`](../../design/arch/effect-concurrency.md)
and [`spec/10-io.md §10.12.7`](../../spec/10-io.md).

Computations whose result types contain no `IO` can also run in parallel. See
[automatic parallelism](../getting-started.md#automatic-parallelism) and
[parallel collections](parallel-collections.md). Both extract concurrency from
independence; they run on different substrates (the reactor for I/O, rayon for CPU).

### Connections are ordinary values you can read

`accept` hands your program a **connection handle** — an ordinary value. It is
*your* connection: you can `match` it open to read its fields exactly like any
other data type. A minimal web `Connection` carries the socket descriptor:

<!-- sample: {"kind":"definition"} -->
```clojure
(deftype Connection [:primitives/Int fd])

(defn conn-fd [c]
  (match c [(Connection fd) fd]))     ;; reads the real fd — typechecks and works
```

A handle is ordinary data you can inspect with `match`. The platform decides
resource limits; your code does not need to carry scheduling metadata. See
[writing platforms](writing-platforms.md) if you implement those limits.

### Honest scope: shared resources are bounded

Independent IO effects overlap — **but effects that share one resource are bounded
by that resource.** The canonical case is a database connection pool: many `query`
effects can be in flight at once, but the number in flight is capped by the pool,
and one more **parks** (waits) until a slot frees, which you observe as latency.
Effects on *distinct* resources are independent and overlap freely; effects on a
strictly-serial resource run one at a time in source order.

You never choose the limit and never write pool code — the platform decides it and
the runtime enforces it. From your side this is invisible except as
throughput/latency. The observable contract is
[`spec/10-io.md §10.12`](../../spec/10-io.md).

---

## The explicit-control half — timing combinators

When the outcome depends on *timing* — racing two operations, bounding work by a
deadline, cancelling a loser — you reach for explicit combinators. They are
**ordinary typed functions**, not special forms: each takes IO value(s) and builds a
new IO value describing the concurrent composition. Building the IO runs nothing;
the composed effect runs only when it is sequenced into the program.

| Combinator | Type | Behaviour |
|---|---|---|
| `sleep` | `(Fn [Int] (IO Int))` | Park for *d* milliseconds, then resume with `0`. |
| `race` | `(Fn [(IO a) (IO a)] (IO a))` | Run both; the first to complete wins, the **loser is cancelled**. |
| `select` | `(Fn [(Vec (IO a))] (IO a))` | N-ary race over a `Vec`; first to finish wins, all losers cancelled. An **empty** `Vec` never completes, but can be cancelled (see below). |
| `timeout` | `(Fn [Int (IO a)] (IO (Option a)))` | Stdlib: `(Some v)` if the work wins, `None` if the *d*-ms timer fires first (cancelling the work). |

`sleep` and `select` are `primitives` builtins. `race` is a standard-library
function in `core.io`, implemented as `(select [a b])`. Import `race` explicitly;
it is not in the default prelude. None needs a platform DLL. Import them by name:

<!-- sample: {"kind":"definition"} -->
```clojure
(import [primitives [pure bind sleep select]])
(import [core.io [race]])
```

### `race` — the faster branch wins

Define each branch as a named helper so it reads as a self-contained unit of work:

<!-- sample: {"kind":"definition"} -->
```clojure
(import [primitives [pure bind sleep]])
(import [core.io [race]])

(defn fast [] (bind (sleep 50)  (fn [_] (pure 111))))   ;; ready after ~50ms
(defn slow [] (bind (sleep 300) (fn [_] (pure 222))))   ;; ready after ~300ms

(defn main []
  (bind (race (fast) (slow))
    (fn [r] (pure r))))                                 ;; -> 111
```

<!-- sample: {"kind":"illustrative","reason":"Shell invocation and process status"} -->
```
cranelisp --run race.cl   # exit code 111 — fast won; slow was cancelled
```

The whole race completes in ~50ms, not ~300ms: cancellation means the loser is not
left running with its result discarded — its future is dropped and its remaining
effects never happen.

### `select` — n-ary race over a Vec

`select` generalises `race` to a `Vec` of branches. It takes a Vec literal `[..]`,
never a List:

<!-- sample: {"kind":"definition"} -->
```clojure
(import [primitives [pure bind sleep select]])

(defn fast [] (bind (sleep 50)  (fn [_] (pure 7))))
(defn slow [] (bind (sleep 300) (fn [_] (pure 9))))

(defn main []
  (bind (select [(slow) (fast) (slow)])
    (fn [r] (pure r))))                                 ;; -> 7 (the fast branch)
```

<!-- sample: {"kind":"illustrative","reason":"Shell invocation and process status"} -->
```
cranelisp --run select.cl   # exit code 7
```

**Empty `select` waits without completing.** `(select [])` has no branch
that can win. Its enclosing context can cancel it, for example when another
branch of a `race` wins. Give it a non-empty Vec when you expect a result.
The current runtime does not diagnose a stalled empty selection; a standalone
one can wait indefinitely (ACT-1118).

Detached handlers represent operation failures through values too. Exhaustion
or a compiler/runtime defect can still end the whole process. Cancellation
of a losing branch instead discards its work. See
[spec §10.12.8](../../spec/10-io.md#10128-structured-control-combinators--race--select--timeout)
and the [error model](../../spec/12-runtime.md#127-error-model).

### `timeout` — bound work by a deadline

`timeout` is a **standard-library** function, derived as `timeout d io = race io
(sleep d)` with each arm mapped into `Option`. It returns `(IO (Option a))`: `(Some
v)` if the work completes in time, `None` if the deadline fires (cancelling the
work). Because it lives in `core.io`, it is available to programs that use the
standard library (run with `CRANELISP_LIB=stdlib`):

<!-- sample: {"kind":"definition"} -->
```clojure
(import [core.io [timeout]])
(import [primitives [pure bind sleep Some None]])

(defn main []
  (bind (timeout 10 (sleep 1000))     ;; 10ms deadline vs 1000ms of work
    (fn [r]
      (match r
        [(Some v) (pure 1)            ;; work won
         None     (pure 0)]))))       ;; deadline fired -> None
```

<!-- sample: {"kind":"illustrative","reason":"Shell library-path setup"} -->
```
CRANELISP_LIB=stdlib cranelisp --run timeout.cl
```

#### Free-standing code writes the pattern inline

`timeout` requires the standard library. **Free-standing code** (anything not using
stdlib — including the `examples/` and `tests/`) defines `race` over `select`
and writes the timeout *pattern* inline. Race the work against a `sleep` deadline
branch, using a sentinel value to mark which won.

<!-- sample: {"kind":"definition"} -->
```clojure
(import [primitives [pure bind sleep]])
(import [primitives [select]])
(defn race [a b] (select [a b]))

(defn work     [] (bind (sleep 300) (fn [_] (pure 7))))    ;; the real work
(defn deadline [] (bind (sleep 50)  (fn [_] (pure 99))))   ;; 99 = "timed out"

(defn main []
  (bind (race (work) (deadline))
    (fn [r] (pure r))))                                    ;; -> 99 (deadline won)
```

<!-- sample: {"kind":"illustrative","reason":"Shell invocation and process status"} -->
```
cranelisp --run timeout-inline.cl   # exit code 99 — work overran, was cancelled
```

The worked teaching example is
[`examples/40-concurrency-combinators.cl`](../../examples/40-concurrency-combinators.cl).

---

## Structured cancellation — a consequence, not a primitive

There is **no `cancel` primitive**. Cancellation happens *structurally*, as the
consequence of the combinators above abandoning work:

- **losing a `race` / `select`** — the slower branches are cancelled when the winner
  completes;
- **a `timeout` firing** — the bounded work is cancelled when the deadline wins.

Each `race` / `select` branch, and the work a `timeout` wraps, runs in its own
**cancellation context**, nested inside the context where the combinator runs.
Cancelling a context cancels everything running inside it, including any contexts
nested within it. Nothing else creates or cancels a context. Returning from a function,
finishing a `do` / `bind!` step, or the runtime choosing to run work concurrently
cancels nothing. A branch that *wins* also cancels nothing: the winner simply
finishes.

A cancelled computation's effects **do not complete**: its future is dropped, its
remaining side effects never run, and its resources are released. This is
observable. The following stdio program races a slow `print "LATE"` against a 10ms
deadline branch; only `EARLY` is printed — `LATE` never happens because the slow
branch is cancelled:

<!-- sample: {"kind":"definition"} -->
```clojure
(platform stdio)
(import [primitives [pure bind sleep]])
(import [core.io [race]])
(import [platform.stdio [print]])

(defn slow-print []
  (bind (sleep 1000) (fn [_] (bind (print "LATE") (fn [_] (pure 0))))))
(defn deadline []
  (bind (sleep 10) (fn [_] (pure 0))))

(defn main []
  (bind (print "EARLY")
    (fn [_] (bind (race (slow-print) (deadline)) (fn [_] (pure 0))))))
```

<!-- sample: {"kind":"illustrative","reason":"Shell cancellation walkthrough; definition loading does not execute main"} -->
```
CRANELISP_PLATFORM_PATH=target/debug cranelisp --run cancel.cl
EARLY
```

(This spelling is free-standing, so it uses only `primitives` rather than the
standard-library `timeout` helper.)

`LATE` is absent — the cancelled loser's side effect genuinely did not run. The
normative cancellation semantics are
[`spec/10-io.md §10.12.9`](../../spec/10-io.md).

### Launched work and cancellation

A handler the runtime launches without waiting for it (see
[The server with no `spawn`](#the-server-with-no-spawn)) belongs to the
cancellation context it was launched in:

- If that context is cancelled — for example because the `race` branch containing
  the launch lost — the launched handlers are cancelled with it.
- If the launching function returns, or the branch containing the launch wins or
  finishes, the launched handlers keep running.
- When the program's top-level effect finishes normally, the program waits for every
  launched handler to finish before it exits.

The rules are [`spec/10-io.md §10.12.7`](../../spec/10-io.md#10127-launch-and-continue-detached-effects-s124--partial-rollup-was-s96-evidence-delta-1414-row-64) items 5 and 6.

### Reference patterns

The spec names three reference patterns for an uncooperative I/O boundary: work that
overruns, callers that vanish, and a server told to stop. Only the first can be
written today.

- **Per-request timeout** (available) — `(timeout d work)` bounds each request's
  handler in time and cancels it cleanly when it overruns.
- **Cancel-on-disconnect** (not yet available) — the design is to `race` the handler
  against an effect that completes when the client disconnects. `race` already
  cancels the losing branch, but no platform provides that disconnect effect yet.
- **Graceful shutdown** (not yet available) — the design is to `race` the server's
  work against an effect that completes when the process is told to stop. When the
  signal wins, the server's work is cancelled, together with the handlers launched
  inside it; they are not abandoned mid-effect or left to run to completion. No
  platform provides that shutdown-signal effect yet. See
  [Honest scope](#honest-scope--current-limitations).

The observable contract of all three is specified in
[`spec/10-io.md §10.12.10`](../../spec/10-io.md).

---

## Tracing concurrent code

A trace evaluates CPU work sequentially throughout its body and called
functions. Its timings do not represent ordinary parallel execution. See
[tracing](tracing.md) for coverage and result inspection.

## Waiting and deadlines

A program waiting on pending input or output keeps waiting: the runtime has
no default time limit under `--run`, in a linked executable or at the REPL.
An idle listener needs no special mode. If your program needs a deadline,
write one with [`timeout`](#timeout--bound-work-by-a-deadline) or a `race`
against `sleep`, or use a platform operation that provides a deadline.

For debugging a program that never completes, you can opt into
`CRANELISP_REACTOR_BACKSTOP_MS=N`. This limits a reactor drive's waiting time;
progress does not restart the window, and time spent in blocking I/O is
uncapped. Exceeding the limit exits `70` with a message naming the switch.
It ends the process rather than returning a timeout value to your program.
See the [runtime switch reference](../cli-reference.md#scheduling-switches)
and [reactor §8](../../design/intrinsics/reactor.md#8-liveness--no-progress-detection-not-a-wall-clock-cap).

`CRANELISP_DRIVE_MODE` is retired; a leftover setting is ignored. A previously
linked executable retains its old limit until you relink it. The debugging
limit is also fixed at link time; changing it when launching a linked
executable has no effect.

## Honest scope — current limitations

Cranelisp's concurrency works as described above, but there are real edges. The docs
state them plainly rather than imply production-unattended readiness.

- **No disconnect or shutdown-signal effect yet.** No platform yet provides an effect
  that completes when a client disconnects or when the process receives a shutdown
  signal. Until one does, a program cannot race a handler against a disconnect, and
  it cannot react to a shutdown request. An external kill (for example `SIGTERM` from
  a process manager) ends the process without running any cancellation.

## See also

- [`writing-platforms.md`](writing-platforms.md) — the companion guide for authoring
  a platform DLL: poll-shape leaves, the poll-in / wake-out reactor boundary, the
  connection/handle model. Everything the runtime does *behind* this page.
- [`examples/40-concurrency-combinators.cl`](../../examples/40-concurrency-combinators.cl)
  — the free-standing teaching example for `sleep` / `race` / `select` + the inline
  timeout pattern.
- [`exemplar/main.cl`](../../exemplar/main.cl) — the showcase web server with no
  `spawn` (the inferred fan-out).
- [Automatic parallelism](../getting-started.md#automatic-parallelism) and
  [parallel collections](parallel-collections.md) — parallel computations whose
  result types contain no `IO`.
- [`spec/10-io.md §10.12`](../../spec/10-io.md) — the normative IO concurrency model:
  combinators (§10.12.8), structured cancellation (§10.12.9), reference patterns
  (§10.12.10).
- [`design/arch/effect-concurrency.md`](../../design/arch/effect-concurrency.md) — the
  ratified architecture: the two-peers thesis, the inferred-launch eligibility
  predicate (§4.1), the trampoline.
