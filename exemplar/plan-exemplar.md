# Sudoku exemplar design

Owner: `dev`, narrow-deployed to `exemplar/`. This document states the current
design of the built Sudoku Solver exemplar and its open obligations. Entry
guidance, run commands and evidence navigation are in the
[exemplar memory](AGENTS.md). Language behaviour is specified in `spec/`, and
this document does not restate it.

## Purpose

The exemplar shows that Cranelisp handles a real multi-module program:

- constraint propagation and backtracking search over domain ADTs
- module decomposition around one core whose result types contain no `IO`
- server-side HTML and form parsing without JavaScript
- an application-authored platform DLL (`platforms/web/`)
- parallel search and concurrent serving that the compiler infers, with no
  `spark`, `par` or `spawn` in the source

## Architecture

One core serves three IO entries: `user.cl` and `smoke.cl` on stdio, `main.cl`
on the web. No result type in the core contains `IO`. `tests.cl` is a fourth
entry that runs the core's tests and performs no IO.

| Module | Responsibility |
|---|---|
| `grid.cl` | Data model, candidate-bitmask adapters, index geometry, peers, `make-grid`, `is-solved` |
| `solver.cl` | `eliminate`, `propagate`, MRV (`find-min-candidates`), `solve`, board formatting |
| `html.cl` | Form, solution, error and not-found pages; HTML escaping |
| `form.cl` | URL-encoded form body → 81-character puzzle string |
| `user.cl` | Stdio entry (the headline showcase) |
| `smoke.cl` | Stdio entry that solves and prints a fixed puzzle |
| `main.cl`, `serve.cl`, `web.cl` | Web entry: router, serve loop, and the `web` platform's language-side types |
| `tests.cl` | Test runner: calls every `test-*` except `solver/test-hard-puzzle` and exits with the pass count |

`user.cl` drives the same pipeline the web route uses:

```text
form body  --parse-form-body-->  puzzle string
puzzle     --make-grid-------->  Grid
Grid       --solve------------>  SolveResult
solution   --format-board----->  ASCII board
solution   --solution-page---->  HTML page
```

### Data model

- `Cell` is `Given`, `Solved` or `Candidates`. Candidates is a 9-bit mask
  where digit *d* is bit *d*−1 and `full-mask` is 511.
- `(Grid cells-type)` holds the 81 cells as a flat Vec. `make-grid` builds
  exactly 81 and `set-cell` keeps the count, but `Grid` is a public
  constructor, so neither accessor assumes an index is in range: `cell-at`
  returns `(Option Cell)` and `set-cell` returns `(Option Grid)`, each `None`
  outside the grid. A walk over the cells steps with `walk-step`, which
  separates the end after the 81st cell from a grid of another size; `solve`
  reports a grid of another size as `Unsolvable`.
  `(SolveResult grid-type)` is `Success` or `Unsolvable`.
- `Grid` and `SolveResult` are deliberately explicit generics (spec §5.2.4).
  Spelling the field as `(Vec Cell)` is legal, but it would force the
  element type and sidestep the inference the exemplar demonstrates.
- `peers`, `make-grid` and `is-solved` are multi-signature `defn`s: the short
  clause seeds the accumulator of the long one. The `peers` and `make-grid`
  results reach separately monomorphised consumers through bound parameters.
  Spec §5.1.2 requires a multi-signature `defn` to infer exactly as its
  two-function equivalent, so do not annotate the seed or the ADT field to help
  inference.

### Solving

- `eliminate` and `propagate` return `(Option Grid)`, where `None` means the
  grid has no consistent elimination: a contradiction, or an index outside the
  grid, which `eliminate` passes on from either accessor rather than treating
  as an elimination that changed nothing. `solve` maps `None` to
  `Unsolvable`. Propagation repeats until the grid stops changing. Each step
  depends on the previous grid, so propagation is sequential.
- When propagation stalls, `solve` picks the unfixed cell with the fewest
  candidates (MRV). It then maps each candidate digit to a recursive solve
  with `collections.parallel/par-map-reduce` and reduces the results with the
  associative `first-success` (identity `Unsolvable`).
- `par-map-reduce` splits the digits into independent `let` bindings. Lenient
  evaluation sparks those bindings, and the spark budget falls back to serial
  evaluation ([lenient evaluation](../design/backend/lenient-eval.md) §2.1,
  §3.6). The search is speculative: losing branches are discarded.
- Correctness is the contract. The parallel and serial
  (`CRANELISP_NO_LENIENT=1`) searches must produce the same result, because a
  valid puzzle has one solution. Parallel search is not yet faster than serial
  (see
  [copy-per-guess performance](#copy-per-guess-performance)).

### Web server

- Routes: `GET /` form, `POST /solve` solution or error page, `GET /slow`
  a page served after a fixed delay for the fan-out demonstration. Any other
  path gets 404, and any other method gets 405.
- `handle` (`Request → Response`) has no `IO` in its result type and answers
  every request with a response value. Operation failures are typed values
  ([error model](../spec/12-runtime.md#127-error-model)), and the core matches
  each one: `parse-form-body` matches the `Option` of every `get` and always
  yields 81 characters of `.` and `1`–`9`; `make-grid` turns anything else
  into `None`, which renders an error page; the solver reports a failed
  elimination, including an index outside the grid, as `Unsolvable`.
  `form/test-malformed-body` pins the parser on input a browser would not
  send.
- Two outcomes are not operation failures and end the server process with no
  recovery: resource exhaustion, such as stack overflow or failed allocation
  ([§12.7.5](../spec/12-runtime.md#1275-error-message-format)), and a compiler
  or runtime defect
  ([§12.7.8](../spec/12-runtime.md#1278-implementation-requirements)). A
  defect is filed, not routed around ([design decisions](#design-decisions)).
- The platform passes the request target through raw, and the 404 page echoes
  it, so `not-found-page` escapes `&`, `<`, `>` and `"` (`escape-html`).
  Any page that echoes request input must escape it the same way.
- No route answers 500. No request outcome is a fault that a response value
  could represent, so none is modelled.
- **Concurrency is inferred, not written.** `serve-loop` binds the next
  connection and discards a per-connection sub-tree
  (`read-conn` → `sleep` → `send-conn`). That sub-tree's footprint is disjoint
  from the continuation's `listener`, so bind-chain analysis infers a detached
  launch: one supervised strand per connection
  ([effect concurrency](../design/arch/effect-concurrency.md) §4.1).
- **Keep every effect position a direct leaf.** A user function that returns
  IO in the handler sub-tree has an opaque footprint. Eligibility analysis must
  refuse it, so the server silently serialises. Helpers whose result types
  contain no `IO`, such as `slow-ms` and `handle`, may compute leaf arguments
  only.
- The `web` platform uses the mixed `declare_platform!` shape.
  `bind-listener` is `Sequential`. `accept-conn`, `read-conn` and `send-conn`
  are poll leaves. `web/Connection` is an opaque handle carrying only the
  socket `fd`; scheduling state never rides on the value
  ([effect concurrency](../design/arch/effect-concurrency.md) §4.1.1).
  `CRANELISP_PORT` overrides the default port 8080.

## Design decisions

- **Bitmask candidates.** Candidate tracking needs no heap allocation, and each
  mask operation is O(1).
- **Digit-domain adapters over `num.bits`.** `grid.cl` imports the
  bit-position verbs by name. It defines its own digit-domain
  `pow2`/`bit-set?`/`bit-clear`/`bit-set`/`bit-count`/`bit-lowest`, because
  importing the position-domain `bit-clear`/`bit-set` would collide with them.
  The native operations are 64-bit two's-complement; the masks never use the
  sign bit.
- **Grid indices without division.** `row-of` counts whole rows, `col-of`
  subtracts them, and `box-of` maps each to its third with `band-of`. Each is
  total, so no unreachable `None` arm appears. `num.int/quot` would allocate
  its `Some` on every call in the peer scan; on 2026-12-02 that multiplied the
  warm `smoke.cl` solve's allocations by about nine.
- **`Option` accessors cost one node per `Some`.** `get`, `cell-at` and
  `set-cell` return `Option`, and every `Some` is one heap node; `None`
  allocates nothing. Matching those results instead of reading defaults took
  the warm `smoke.cl` solve from 14,867 to 39,781 allocations. That is the
  declared design, and the exemplar accepts it. A change of representation
  belongs to `arch`
  ([ACT-1121](../sprints/actions/ACT-1121-release-tier-option-cost.md)).
- **HTML is built with `str-concat`, not the `str` macro.** This keeps
  `show`-dispatch overhead out of production output. For the same reason, the
  `Display Cell` implementation serves the REPL, debug output and test
  messages; the formatting path does not use it.
- **Form parsing** splits on `&` and `=` with the `split` primitive, then
  places each digit with `text.string/replace-at`.
- **Index loops.** Rendering, board layout and test-grid builders iterate
  `collections.vec/range` with `vec-reduce`/`vec-map`. The search and
  propagation path keeps its hand-threaded `*-helper` recursion, and `peers`,
  `make-grid` and `is-solved` stay multi-signature `defn`s
  ([data model](#data-model)).
- **Source is idiomatic, not defect-shaped.** Do not rewrite exemplar source
  around a compiler defect, for example by annotating to force inference or by
  removing the contradiction arm of `eliminate`. The exemplar is valuable
  because it measures what an ordinary application author writes. File the
  defect instead.

## Open obligations

### Copy-per-guess performance

`set-cell`/`assoc` copy the 81-cell Vec on every guess. That makes hard-puzzle
search quadratic, and under parallel evaluation it causes allocator and
atomic-RC contention, so parallel search is slower than serial.
`solver/test-hard-puzzle` passes but stays out of `tests.cl` until a hard
puzzle solves in fast-test time. The analysis, proposed fix and re-entry
trigger are in the [performance backlog](../design/arch/backlog/performance.md)
under 0408.

Measured 2026-12-03 on a debug build: warm (a cold run first fills the
cache), serial (`CRANELISP_NO_LENIENT=1`), single-shot, in a scratch copy of
the exemplar. Wall times come from runs with statistics off; allocations come
from a separate `CRANELISP_RC_STATS=1` run. Each test row runs a one-line
entry that calls the test.

| Entry | Warm wall time | Allocations |
|---|---|---|
| Zero-work entry (startup) | 1.08 s | 1 |
| `smoke.cl` | 1.17 s | 39,781 |
| `solver/test-easy-puzzle` | 1.12 s | 38,747 |
| `solver/test-hard-puzzle` | 23.3 s | 20,561,418 |

- The easy solve takes under 0.1 s after startup.
- The hard puzzle takes about 22 s after startup and about 530 times the easy
  puzzle's allocations.

### Stdlib adoption

- The nested `(if a true b)` disjunctions wait for the planned `control`
  `and`/`or` (`stdlib/plan-stdlib.md`).
- `smoke.cl` chains `bind` with a discarded result; it moves to the prelude's
  `do` when defect 1018 (S127), carried on that entry, is fixed.
