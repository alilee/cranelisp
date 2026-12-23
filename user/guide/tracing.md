# Tracing — inspect a call tree

Use `(trace expr)` to evaluate an expression once and inspect its calls.
It returns a `Trace` data structure for library functions to format and present;
the form itself does not print a report or return the body's original typed value. Read [functions](functions.md) and
[constructors](constructors.md) first if function definitions and data values
are new to you.

## Inspect the result

The `trace` form needs no import. Its data type and accessors live in
`primitives`; import the accessors you use:

<!-- sample: {"kind":"repl"} -->
```
user> (import [primitives [result]])
user> (result (trace 42))
:primitives/String "42"
```

The root's `result` contains the body's formatted value. This is text, so use
the original computation separately if you need a typed value for further work.
`TraceCall` stores these fields:

| Accessor | What you can inspect |
|---|---|
| `name` | A recorded function's qualified name. Generic calls use the template name, such as `user/identity`, without type arguments. | <!-- doc-check: literal reason="Example symbol or generated runtime path, not a source citation" -->
| `params` | Formatted arguments, as an `SList` of strings. |
| `result` | The formatted returned value. |
| `children` | Child calls, as an `SList` of `Trace` values. |
| `nanos` | Elapsed wall-clock nanoseconds. |

`SList` uses `macros/SCons` and `macros/SNil`, rather than the ordinary
standard-library `List`. Import those constructors to traverse children with
`match`. The exact data definition is
[spec §4.12.4](../../spec/04-expressions.md#4124-the-trace-adt).

Read the root's children to reach the recorded calls. This example extracts
one child's name and result without depending on its duration:

<!-- sample: {"kind":"repl"} -->
```
user> (import [primitives [name result children]])
user> (import [macros [SCons SNil]])
user> (defn identity [x] x)
:(Fn [a] a) user/identity ; defn
user> (let [t (trace (identity 7))] (match (children t) [(SCons call _) [(name call) (result call)] SNil []]))
:(primitives/Vec primitives/String) ["user/identity" "7"]
```

Continue through `(children call)` for descendants and the tail of `SCons`
for siblings. `SNil` ends each list.

For a readable report, the optional `core.tracing` module supplies `trace-show`
for one node and `trace-show-tree` for a tree. Both return strings:

<!-- sample: {"kind":"definition"} -->
```clojure
(import [core.tracing [trace-show-tree]])
(defn identity [x] x)
(trace-show-tree (trace (identity 7)))
```

The report includes a call named `user/identity`, argument `7`, result `7` <!-- doc-check: literal reason="Example symbol or generated runtime path, not a source citation" -->
and a variable elapsed time. It is a string value at the REPL; pass it to a
platform's `print` if you want plain output.

For a repeatable formatting example, construct a one-call tree with zero
elapsed nanoseconds. This is sample trace data; a live trace's durations vary:

<!-- sample: {"kind":"repl"} -->
```
user> (import [primitives [TraceCall]])
user> (import [macros [SCons SNil]])
user> (import [core.tracing [trace-show-tree]])
user> (trace-show-tree (TraceCall "::trace::" SNil "7" (SCons (TraceCall "user/identity" (SCons "7" SNil) "7" SNil 0) SNil) 0))
:primitives/String "(user/identity 7) => 7 [0ms]
"
```

The compiler adds a synthetic root named `::trace::`, with no parameters and
all recorded calls beneath it. `trace-show-tree` hides this root in its report.
The root's `result` holds the body's formatted value. See
[spec §4.12.2](../../spec/04-expressions.md#4122-semantics).

Function values in traced arguments and results display as `#closure`, rather
than a function name or address. This is a display marker, not source syntax:

<!-- sample: {"kind":"repl"} -->
```
user> (import [primitives [result]])
user> (result (trace (fn [:Int x] x)))
:primitives/String "#closure"
```

The compiler supplies this formatting independently of a library's `Display`
trait. See [canonical value display](../../spec/12-runtime.md#129-value-display-format).

## Choose where the trace form lives

A form in the entry file or entered at the REPL covers the program. A form in
a library covers that module, its transitive imports and built-in primitives.
Calls through a caller-supplied function are recorded when they fall within
that coverage; the helper does not inherit its caller's coverage. To investigate
your own program, create the trace at your call site and pass its data structure
to a library formatter. A library-held trace form serves the library's own tests. See [spec §4.12.3](../../spec/04-expressions.md#4123-what-is-traced).

Named functions and callable extern primitives can appear as frames. Inline
arithmetic and comparisons do not add frames. Anonymous `fn` calls have no
separate named frame; calls they make to covered named functions can appear.
Some runtime-provided entries, including `discover-tests` itself, are excluded.
An absent frame therefore does not by itself show a function never ran.

Two coverage questions also remain open: what a saved REPL definition containing
a trace records after a later module loads, and what a library-held form covers
when it reaches a module only through qualification. Their current behavior is
not a settled guarantee; see [the open coverage questions](../../design/arch/tracing.md#51-which-modules-a-form-covers).

## Read timings as traced execution

Evaluation is strict and sequential throughout a trace, including inside called
functions. Independent CPU work does not run in parallel there, and the
standard library's `par-map`, `par-reduce` and `par-map-reduce` run sequentially
inside the trace too. Instrumentation and value formatting also cost time.
Use traces to investigate calls and values; measure ordinary execution outside
`trace` when assessing parallel speedup. See
[spec §4.12.2](../../spec/04-expressions.md#4122-semantics),
[parallel collections](parallel-collections.md) and [concurrency](concurrency.md).

The first trace to activate records until it completes. Another trace entered
while it is active still evaluates its body once, but returns an unrecorded
trace named `::untraced::`, with no parameters or children and the body's
formatted result. This applies both to nested calls and to another thread.
A trace entered inside an unrecorded form on the same thread also remains
unrecorded. See [nested tracing](../../spec/04-expressions.md#4125-nested-trace).

Operation failures such as `None` are ordinary values a trace can record.
Exhaustion or a compiler/runtime defect can end the process before a trace
returns; it offers no recovery mechanism. For a failing test that returns a
value, see [investigating tests](testing.md#investigate-a-failing-test). The
runner isolates abnormal child-process endings; a direct trace runs in the
current process.
