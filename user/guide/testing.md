# Testing — writing tests and running them

A test is an ordinary function. The REPL's test commands and `cranelisp --test`
find your tests, run them, and report each result. All three share one runner, so
they report the same way.

> **About the transcripts.** They were checked against the real binary with the
> standard prelude loaded. The prompt's timing prefix is elided to `user>`, and
> run times vary.

## Write a test

A test is a zero-argument function whose name starts with `test-` and whose type
is exactly `(Fn [] (Option String))`. It returns `None` when it passes and
`(Some reason)` when it fails:

<!-- sample: {"kind":"definition","group":"tests"} -->
```clojure
(defn test-add [] :(Option String)
  (if (= (+ 2 2) 4) None (Some "2 + 2 should be 4")))

(defn test-div [] :(Option String)
  (match (primitives/div-i64 10 0)
    [(Some _) None
     None     (Some "expected a quotient")]))
```

`test-div` deliberately expects a quotient from a zero divisor, so it returns a
failure message. Division itself returns `None` normally; it does not end the
process. A test for the correct zero-divisor behavior would return `None` in
that branch. See [typed operation failures](../getting-started.md#handle-operation-failures-as-values).

For the other-module transcripts below, also create `mathx.cl` in the same
project directory with this default-prelude setup:

<!-- sample: {"kind":"definition"} -->
```clojure
;; mathx.cl
(defn square [:Int n] (primitives/mul-i64 n n))
(defn test-square [] :(Option String)
  (if (= (square 3) 9) None (Some "square should be 9")))
```

Add `(import [mathx [square]])` to `user.cl` alongside the first two test
definitions. This makes `mathx` part of the project graph for `--test`, and loads
it for the REPL commands below. Keep `test-returned` in the later investigation
group separate when reproducing the runner counts.

Tests can live in any module; no naming scheme for modules is required. The
convention is
[`repl/spec/16-test-discovery.md` §16.1](../../repl/spec/16-test-discovery.md#161-test-function-convention).

A `test-` function with any other type is not run. The runner warns, naming it,
so a mistyped test cannot pass silently:

<!-- sample: {"kind":"illustrative","reason":"Output-only runner warning; focused evidence: tests/test_runner.rs, s126_abnormal_child_warning_once"} -->
```
; warning: `user/test-wrong` is not run as a test: its type is `(Fn [] Int)`, and a test must have type `(Fn [] (Option String))`
```

## Run tests at the REPL

`/run-tests` runs the tests of the current module. Each line names a test by its
fully-qualified name; a summary follows:

<!-- sample: {"kind":"illustrative","reason":"Runner elapsed time varies; focused evidence: tests/test_runner.rs, test_mode_runs_every_test_reports_fq_lines_and_matches_run_tests"} -->
```
user> /run-tests
  user/test-add ........................... ok
  user/test-div ........................... FAILED: expected a quotient

1 passed, 1 failed in 2576.90ms
```

- A test that returns `(Some reason)` reports `FAILED: reason`.
- A returned failure does not stop the run; every selected test runs.
- If a child process ends abnormally, the runner records `FAILED:` with its
  exit status or signal, counts the interrupted test as failed, and runs the
  remaining tests in a fresh child. Completed tests are not rerun. The REPL
  parent survives, and child stderr is relayed as it arrives. This isolates
  exhaustion or defects; the runner does not recover inside the failed process.
- When the selected modules hold no test, the report is `No tests found`.

Give a module name to run another module's tests, or use `/run-all-tests` for
every loaded project module. Library modules, found through the lib search path,
are left out:

<!-- sample: {"kind":"illustrative","reason":"Runner elapsed time varies; focused evidence: tests/test_runner.rs, test_mode_runs_every_test_reports_fq_lines_and_matches_run_tests"} -->
```
user> /run-tests mathx
  mathx/test-square ....................... ok

1 passed in 1063.89ms
user> /run-all-tests
  mathx/test-square ....................... ok
  user/test-add ........................... ok
  user/test-div ........................... FAILED: expected a quotient

2 passed, 1 failed in 2149.11ms
```

The runner is specified in
[`repl/spec/16-test-discovery.md` §16.2](../../repl/spec/16-test-discovery.md#162-running-tests).

## Run tests from the command line

`cranelisp --test` compiles your program and runs the tests of the entry module
and the project modules it reaches through its imports and declared submodules.
It does not call `main`. The report goes to stdout and warnings to stderr, and
the exit status is `0` when every test passed (or none was found) and `1`
otherwise:

<!-- sample: {"kind":"illustrative","reason":"Shell test invocation, process status and variable elapsed time"} -->
```
$ cranelisp --test .
  mathx/test-square ....................... ok
  user/test-add ........................... ok
  user/test-div ........................... FAILED: expected a quotient

2 passed, 1 failed in 2540.82ms
$ echo $?
1
```

Which modules are searched, and the rest of the mode's behaviour, are in the
[CLI reference](../cli-reference.md#test---test).

## Investigate a failing test

The runner does not trace failures. To see what a failing test called, trace it
yourself at the REPL. Use a test that returns a failure value, for example,
in the same default-prelude session:

<!-- sample: {"kind":"definition"} -->
```clojure
(defn test-returned [] :(Option String) (Some "inspect this failure"))
(trace (test-returned))
```

The trace holds the call tree and the formatted returned failure. See the
[tracing reference](tracing.md) for accessors, coverage limits and timing. Calling or tracing
`test-div` directly returns `(Some "expected a quotient")`, which a trace can
record normally. Exhaustion or a defect can end the tracing process before it
returns a tree.
See
[`repl/spec/16-test-discovery.md` §16.4](../../repl/spec/16-test-discovery.md#164-tracing-failures).

## Discovering tests from your own code

At the REPL, import `primitives/discover-tests` to obtain test names and
zero-argument callables for a module. Invoke a callable normally and inspect its
returned `None` or `(Some reason)`. Calling it directly provides no process
isolation. There is no `catch-runtime-error` builtin. Use the compiler's
`/run-tests`, `/run-all-tests` or `--test` runner to keep running other tests
after exhaustion or a defect ends a test child. The programmatic discovery interface is described in
[§16.5](../../repl/spec/16-test-discovery.md#165-programmatic-use).
`discover-tests` is available only in the REPL: `--run`, `--test` and `--link`
refuse a program that references it
([CLI reference](../cli-reference.md#test-discovery-is-repl-only)).

## Use the in-language runner from an isolated module

Use `test-runner` when you want outcomes as values at the REPL. Keep it outside
your entry module's import closure: importing any name from it compiles its
REPL-only discovery functions, so an entry reaching it is refused by `--run`,
`--link` and `--test`, even if `main` never calls discovery.

In a fresh directory, create these **two separate files**, including the empty
backing file for the scratch module before attempting `/mod`:

- `entry.cl` contains `(defn main [] (primitives/pure 37))`.
- `scratch.cl` is initially empty.

Start `cranelisp entry` with the standard library available. Then:

<!-- sample: {"kind":"illustrative","reason":"Session and restart procedure; focused evidence: tests/stdlib_conformance.rs::runner_from_an_isolated_root_module_leaves_the_entry_runnable"} -->
```
entry> /mod scratch
scratch> (import [test-runner [run-all report]])
scratch> (defn test-scratch [] :(Option String) None)
scratch> (report (run-all))
:primitives/String "scratch/test-scratch ... ok
"
scratch> /mod
entry> /quit
```

`run-all` discovers the **current module's** tests; switching to `scratch`
means it discovers `scratch/test-scratch`, not the entry's tests. `report` returns
a string rather than printing it. These functions run in the calling process;
use the compiler's supervised runner when you need process isolation.

The REPL saves the import and test to `scratch.cl`. Restart with
`cranelisp entry`, switch with `/mod scratch`, and call `(report (run-all))`
again. The saved scratch module reloads its runner import. Back at the shell,
`cranelisp --run entry` still produces no output and exits `37`, with the
runner import and test saved in `scratch.cl`:

<!-- sample: {"kind":"argv","args":["--run","entry"],"exit":37,"files":{"entry.cl":"(defn main [] (primitives/pure 37))\n","scratch.cl":"(import [test-runner [run-all report]])\n(defn test-scratch [] :(Option String) None)\n"}} -->
```
```

`cranelisp --link entry` can build the entry too, because it never imports
`scratch` or `test-runner`. The session, persistence and link checks are covered by
[`runner_from_an_isolated_root_module_leaves_the_entry_runnable`](../../tests/stdlib_conformance.rs).

Keep ordinary assertions in `testing.assertions`, which batch programs may
import. See [REPL-only discovery](../../repl/spec/16-test-discovery.md#166-availability-by-invocation-mode)
and the [runner source](../../stdlib/test-runner.cl).

## See also

- [`cli-reference.md`](../cli-reference.md#test---test) — the `--test` mode.
- [`repl/spec/16-test-discovery.md`](../../repl/spec/16-test-discovery.md) — the
  normative test convention, runner and primitives.
