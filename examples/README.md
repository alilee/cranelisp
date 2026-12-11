# Learn Cranelisp by reading and running programs

Read in numerical order. Each lesson introduces a capability and uses earlier
ones. Read the comments and predict a result before running the file. Change
one input, predict again, and rerun. Refusal exercises stay commented so the
worked program remains runnable.

From the repository root, build the compiler and platform prerequisites:

```bash
cargo build --bin cranelisp
bash tests/scripts/build-link-prereqs.sh
```

Then enter `examples/` and run a lesson with the built compiler:

```bash
cd examples
CRANELISP_NO_ENV=1 CRANELISP_LIB= CRANELISP_PLATFORM_PATH=../target/debug \
  ../target/debug/cranelisp --run 01-integers.cl
```

Keep `CRANELISP_LIB` empty: these programs use the examples-local library,
independently of the standard library. Running from this directory selects
its project configuration. Directory lessons use `25-modules/main.cl` and
`26-method-import/main.cl`.

A successful lesson deliberately returns the exit shown below. Lesson 01
returns an arithmetic checksum before comparisons have been taught; later
lessons count correct worked results. A nonzero exit is expected. These
small drivers help detect mistakes while learning; they do not replace
independent language tests.

Scripted input for 31 is `Ada`, `Love`, `lace`, `hello`, each on its own line,
then EOF. For 32 it is `4`, `not-a-number`, `0`. Both also describe closed-input
behavior. Use `--test 19-program-tests.cl` to see four named passing tests
and exit 0; `--run` executes its `main` and exits 4.

The full [IO lesson](29-hello-io.cl) explains the `pure` entry-point recipe
used from lesson 01. [Contributor guidance](AGENTS.md) describes isolated
replays; the [sequence design](plan-examples.md) records teaching decisions
and remaining coverage gaps.

## Expressions and values

| Lesson | What you learn | Exit |
|---|---|---|
| [01 — integers](01-integers.cl) | Integer expressions, grouping and wrapping arithmetic | 68 |
| [02 — booleans](02-booleans.cl) | Boolean decisions and comparisons | 9 |
| [03 — let bindings](03-let-bindings.cl) | Sequential local bindings and shadowing | 6 |
| [04 — functions](04-functions.cl) | Named functions and expression-valued if | 8 |
| [05 — recursion](05-recursion.cl) | Recursion, accumulators and tail position | 6 |
| [06 — floats](06-floats.cl) | Float arithmetic, infinity and NaN | 13 |
| [07 — bitwise](07-bitwise.cl) | Bit masks and fixed-width shifts | 19 |
| [08 — strings](08-strings.cl) | Unicode scalar strings and safe slicing | 14 |

## Data, functions and local verification

| Lesson | What you learn | Exit |
|---|---|---|
| [09 — enums](09-enums.cl) | Nullary constructors and exhaustive match | 6 |
| [10 — adts](10-adts.cl) | Products, sums and generated product accessors | 8 |
| [11 — destructuring](11-destructuring.cl) | Field binding and optional integer division | 8 |
| [12 — pattern boundaries](12-pattern-boundaries.cl) | Pattern limits and decisions inside arms | 4 |
| [13 — ctor disambiguation](13-ctor-disambiguation.cl) | Constructor names selected by type context or qualification | 5 |
| [14 — polymorphism](14-polymorphism.cl) | One polymorphic function at several types | 7 |
| [15 — closures](15-closures.cl) | Anonymous functions, capture and returned closures | 11 |
| [16 — reader](16-reader.cl) | Commas, escapes and quoted syntax data | 5 |
| [17 — higher order](17-higher-order.cl) | Functions as arguments, results and composition | 9 |
| [18 — vecs](18-vecs.cl) | Vectors, optional lookup and persistent update | 13 |
| [19 — program tests](19-program-tests.cl) | Program tests, failure reasons and --test | 4 |

## Traits, types and modules

| Lesson | What you learn | Exit |
|---|---|---|
| [20 — traits](20-traits.cl) | Trait dispatch, constraints and default methods | 30 |
| [21 — display](21-display.cl) | Custom traits and the Display pattern | 12 |
| [22 — adt traits](22-adt-traits.cl) | Traits for ADTs and nested constrained implementations | 23 |
| [23 — definition ordering](23-definition-ordering.cl) | Dependency order and independent instantiation of helpers | 7 |
| [24 — annotations](24-annotations.cl) | Annotations that constrain or disambiguate | 6 |
| [25 — modules](25-modules/main.cl) | Modules, private definitions, explicit re-export and mod- | 9 |
| [26 — method import](26-method-import/main.cl) | Method-only imports and default-body home scope | 6 |

## Code as data

| Lesson | What you learn | Exit |
|---|---|---|
| [27 — macros](27-macros.cl) | Syntax transformation, hygiene and macro boundaries | 19 |
| [28 — threading](28-threading.cl) | Thread-first and thread-last pipelines | 12 |

## Effects and reusable abstractions

| Lesson | What you learn | Exit |
|---|---|---|
| [29 — hello io](29-hello-io.cl) | Opaque deferred IO, sequencing, reuse and recursive construction | 17 |
| [30 — io hello](30-io-hello.cl) | Captured platform effects with yielded results | 3 |
| [31 — io echo](31-io-echo.cl) | Scripted input, transformation and exhaustion | 4 |
| [32 — typed failure](32-typed-failure.cl) | Parse/division failure propagated to an IO response | 3 |
| [33 — curry](33-curry.cl) | Partial application of functions, closures, operators and bind | 8 |
| [34 — multi arity](34-multi-arity.cl) | Multi-signature functions and concrete dispatch | 8 |
| [35 — functor](35-functor.cl) | Higher-kinded Functor over Option and IO | 8 |

## Evaluation and concurrency

| Lesson | What you learn | Exit |
|---|---|---|
| [36 — lazy seq](36-lazy-seq.cl) | Lazy sequences built from thunked tails | 7 |
| [37 — parallel](37-parallel.cl) | Independent computations and lenient evaluation | 5 |
| [38 — trace](38-trace.cl) | Trace data and REPL body inspection | 5 |
| [39 — parallel map reduce](39-parallel-map-reduce.cl) | Parallel divide-and-conquer and Functor mapping | 2 |
| [40 — concurrency combinators](40-concurrency-combinators.cl) | Structured races, noncompletion and cancellation | 7 |
| [41 — async io leaf](41-async-io-leaf.cl) | A platform leaf that suspends and resumes | 4 |
