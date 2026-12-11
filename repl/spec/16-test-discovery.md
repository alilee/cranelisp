> [REPL specification index](index.md)

## 16. Test Discovery and Execution
<!-- coverage: [R4] -->

The REPL provides commands for discovering and running test functions, and `--test` discovers and runs them from the command line (§0.2.2). The slash commands and `--test` use one runner that belongs to the compiler (§16.2); they do not rely on the primitives below or on library code.

Programs discover and run tests with the ordinary `primitives`-module entry `discover-tests` plus the existing macro system. It parses as a plain application, types by ordinary scheme resolution, and requires import or FQ reference like any other `primitives` name (zero frontend and zero typecheck special-casing). Everything a program builds above it — selection, filtering, iteration, result interpretation, reporting, timing — is ordinary in-language code. `discover-tests` is available only in the REPL (§16.6).

See `design/arch/test-discovery.md` (SETTLED, fourth convergence) for the full subsystem design.

### 16.1 Test Function Convention

A **test function** is any zero-argument function whose name begins with `test-` and whose return type is exactly `(Fn [] (Option String))`:

- `None` — the test passed
- `Some(reason)` — the test failed, with a human-readable reason string

There is no module naming requirement. Test functions may be defined in any module. A `test-`prefixed function whose scheme is not exactly `(Fn [] (Option String))` is **excluded from discovery**. **User ruling, 2026-11-15:** only the compiler runners (`/run-tests`, `/run-all-tests` and `--test`) warn about it; in-language `discover-tests` excludes it silently. [Tested+Neg tests/test_runner.rs::test_mode_runs_every_test_reports_fq_lines_and_matches_run_tests, tests/test_runner.rs::test_mode_selects_exactly_the_import_chain_fresh_and_cached, tests/spec_12_runtime::discover_tests_excludes_mistyped_test_neg — `None` passes and `(Some reason)` fails with its reason; tests in several modules run; the pinned bare-`None` test runs and a mistyped `(Fn [] (Option Int))` test is excluded, and the shared runner warns by FQ name under `--test` and `/run-tests`; the excluded-signature matrix is unit-pinned at src/session_v4/test_runner/discovery/tests.rs::each_mistyped_test_is_excluded_with_one_warning_naming_it. In-language `discover-tests` excludes without a warning, so the warning clause is unrealized there (design/int/test-runner.md §12; ACT-0986)]

### 16.2 Running Tests
<!-- coverage: [Tested+Neg — except the Tracing bullet and the non-zero-status reason end to end; see the paragraphs] -->

`/run-tests`, `/run-all-tests` and `--test` (§0.2.2) are one test runner. They
differ only in the modules they select, and in what the host does with the
outcome: `--test` writes the report to stdout and sets the process exit status
(§0.2.2), and the REPL continues after the run. Everything else in this section is the same
for all three. [Tested+Neg tests/test_runner.rs::s126_abnormal_child_one_cli, tests/test_runner.rs::s126_abnormal_child_two_cli, tests/test_runner.rs::s126_abnormal_child_one_local, tests/test_runner.rs::s126_abnormal_child_two_local, tests/test_runner.rs::s126_abnormal_child_one_all, tests/test_runner.rs::s126_abnormal_child_two_all, tests/test_runner.rs::test_mode_runs_every_test_reports_fq_lines_and_matches_run_tests, tests/test_runner.rs::all_pass_run_keeps_existing_report, tests/test_runner.rs::test_mode_empty_run_reports_no_tests_found_and_exits_zero, tests/spec_12_runtime::run_tests_empty_module_reports_no_tests, src/session_v4/test_runner/run/tests.rs::report_text_and_exit_code_come_from_the_same_outcomes, src/session_v4/test_runner/child/tests.rs::classification_maps_each_row_of_the_ending_table, src/session_v4/test_runner/child/tests.rs::a_status_fail_names_the_final_stderr_line]

- **Eligibility.** The runner runs the test functions (§16.1) of the selected
  modules. A mis-typed `test-` function is excluded and warned (§16.1).
- **Execution.** A test returning `(Some reason)` does not stop the run.
  The runner uses one child process until it ends without a result, then
  continues in a fresh child under the rule below.
- **Report.** One result line per test names its fully-qualified name (§16.3)
  and ends in `ok` for `None` or `FAILED: <reason>` for `(Some reason)`;
  then a blank line and one summary line count tests passed and failed.
  Reporting a child ending without a result is addressed below.
- **Empty run.** When the selected modules contain no test, the report is the
  single line `No tests found`.
- **Tracing.** The runner does not trace failing tests (§16.4).

The runner has no language-panic outcome or `PANIC: <message>` report category and does not attempt in-process recovery from exceptions. If a child ends abnormally without a result, the runner MUST count the interrupted test as failed and run the remaining tests in a fresh child, without rerunning completed tests. The REPL parent MUST remain alive. Child stderr MUST be relayed as it arrives. These rules and the reasons below apply to `/run-tests`, `/run-all-tests` and `--test`.

**Child ending without a result.** The runner MUST report the following test-child endings without a result, as `FAILED: <reason>` with these exact reasons: [Tested — signal termination end to end by the six `s126_abnormal_child_*` cells above, whose interrupted test exhausts the stack; the non-zero-status reason at module tier only: src/session_v4/test_runner/child/tests.rs::classification_maps_each_row_of_the_ending_table, src/session_v4/test_runner/child/tests.rs::a_status_fail_names_the_final_stderr_line]

- A non-zero exit status: `test process exited with status N without a result`, with `: <the child's final stderr line>` appended when there is one. Here `N` is the exit status.
- Signal termination: `test process was killed by signal N`. Here `N` is the signal number.

**Project and library modules.** The runner's selections (§0.2.2, §16.2.2)
distinguish two kinds of module:

- A **project module** is one whose source file is resolved from the project
  root (`spec/08-modules.md` §8.11.1, §8.11.2 tier 2), or a submodule of a
  project module.
- A **library module** is one resolved from a lib directory
  (`spec/08-modules.md` §8.11.2 tier 3, §8.11.4), or a submodule of a library
  module. This holds even when the lib directory lies inside the project
  directory, such as the default `{project_root}/stdlib/`.

#### 16.2.1 `/run-tests [module]`
<!-- coverage: [R4] -->

Run the tests of one module. With no argument, it selects the current module;
with a module path argument, it selects that module. [Tested tests/test_runner.rs::test_mode_runs_every_test_reports_fq_lines_and_matches_run_tests, tests/cache.rs::cache_restored_parent_enrols_private_test_child — no argument, and a module-path argument naming a module other than the current one]

```
user> /run-tests
  user/test-add ........................... ok
  user/test-div-zero ...................... FAILED: expected error

1 passed, 1 failed in 2.34ms
```

```
user> /run-tests user.math.test
  user.math.test/test-factorial ........... ok

1 passed in 0.45ms
```

#### 16.2.2 `/run-all-tests`
<!-- coverage: [R4] -->

Run the tests of every loaded project module (§16.2). Library modules are excluded. [Tested+Neg tests/test_runner.rs::run_all_tests_neg_excludes_library_modules_under_the_project_root — a project module loaded only through a library module is included; a library module in a lib directory inside the project, and its child, are excluded]

```
user> /run-all-tests
  user/test-add ........................... ok
  user.math/test-factorial ................ ok
  user.io/test-read ....................... FAILED: file not found

2 passed, 1 failed in 5.67ms
```

### 16.3 The Primitives

`discover-tests` is an ordinary import-required `primitives`-module symbol, not a special form or an always-in-scope root name.

**`discover-tests`** — discovery primitive:

```
discover-tests :: (Fn [(Vec String)] (Vec (Pair String (Fn [] (Option String)))))

(discover-tests [])              ; the session's current module
(discover-tests ["user.math"])   ; a named module
(discover-tests ["a" "b"])       ; union over the named modules
```

The primitive takes exactly one argument, an ordinary `(Vec String)` value of module-path strings — not a bare module path.

The result MUST be the vector itself, not an `IO` action: discovery has a non-`IO` result type, and its result is treated notionally as a constant. Introspection is deliberately not modelled as an effect, so that test discovery does not require an introspective platform. The freshness requirement below still applies.

Returns one `(Pair name callable)` per eligible `test-*` function:

- **`name`** — the fully-qualified test name `"module/test-name"` as a `String`, for selection, sorting, and reporting.
- **`callable`** — a language fn value of type `(Fn [] (Option String))` that, when invoked, performs a **GOT-slot-indirect call** to the test. The wrapper closes over the test's GOT slot, not a baked code pointer, so a *redefined* test runs its current body.

**Freshness.** The callables are late-bound GOT-slot wrappers. Calling `discover-tests` again re-scans live state: a `test-*` defined after a previous call is included on the next call, and a redefined test runs its new body. Selection and reporting compose over these values and stay fresh by construction — freshness lives in the returned values, not in expansion timing. (This is why discovery returns callables, not a `(Vec String)` of names threaded through a macro runner, which would freeze the test set at the macro's expansion time. The macro-runner approach is retired.)

**Module scope.** Discovery searches only the modules its `(Vec String)` argument names. An empty vector means the session's current module, not the module lexically containing the discovery call: a helper defined in one module that calls `(discover-tests [])` discovers the tests of whichever module is current when it runs. Discovery does not extend its scope through imports; a module imported by a searched module is searched only if it is itself named.

**Library convenience (non-normative).** The reference standard library's `test-runner` module provides optional sugar over the vector form, the `discover-here` macro: `(discover-here)` expands to `(primitives/discover-tests [])`, and `(discover-here "user.math")` or `(discover-here "a" "b")` collects the individual module arguments into the vector. `discover-here` is library code, not a shape of the primitive; a program that does not use it calls `discover-tests` with a vector. See §16.6 for an isolated-root example.

`Pair`, `Result` and `Option` are compiler-seeded `primitives` ADTs (language §3.2), used independently of any library. The bare names in this section require explicit imports; `discover-tests` and its result types have qualified access without a prelude. `catch-runtime-error` is removed (user ruling, 2026-11-15; language §12.7).

`TestResult`, `TestPass`, `TestFail`, and `run-test` are **retired**: a test's outcome is its own `(Option String)` (`None` = pass, `Some reason` = fail); the FQ name lives in the discovered `Pair`; timing comes from `trace`'s nanos.

### 16.4 Tracing Failures

The test runner (§16.2) does NOT automatically trace failing tests. To trace a failing test, use `(trace (test-fn))` at the REPL:

```
user> /run-tests
  user/test-factorial ..................... FAILED: expected 120, got 0

0 passed, 1 failed in 1.23ms
user> (trace (test-factorial))
;; => Trace ADT with full call tree
```

Trace and test are independent, composable features — the user decides when tracing overhead is worthwhile.

### 16.5 Programmatic Use

A REPL program can select `(Pair name callable)` values from `discover-tests` and invoke each callable. `None` reports success and `(Some reason)` reports an assertion failure. Operation failure follows the typed-value model of language §12.7; exhaustion and compiler/runtime defects follow its separate provisions. [Tested tests/robust_primitive_results::s126_discover_tests_failure_value_continues — a direct run over `discover-tests` invokes every later callable after one reports `(Some reason)` from a failed division]

Process launching and continuation after a child ends without a result belong to the compiler runner (§16.2), not to `discover-tests`.

Standard library convenience functions (e.g., `format-test-run`, `failures-only`, `test-passed?`) MAY be provided in a `core.testing` module but are not required by this specification.

### 16.6 Availability by Invocation Mode
<!-- coverage: [S122] -->

`discover-tests` is a test-harness capability, available only in the REPL. It
is not available under `--run`, `--link` or `--test`. Under `--test` the
compiler discovers and runs the tests itself (§0.2.2). [Tested+Neg tests/spec_12_runtime::discover_tests_excludes_mistyped_test_neg, tests/test_runner.rs::batch_modes_neg_refuse_uncalled_discover_tests_reference_with_one_diagnostic, tests/test_runner.rs::test_mode_runs_every_test_reports_fq_lines_and_matches_run_tests — the REPL calls it; `--run`, `--link` and `--test` refuse it; `--test` runs the tests without it]

**User ruling, 2026-11-15.** `discover-tests` is also refused inside a test child (§16.2), including a child launched by a REPL runner. The compile-time refusal below applies there too. [Tested+Neg tests/test_runner.rs::repl_test_child_refuses_discover_tests_before_any_test_runs]

Under `--run`, `--link` and `--test`, a program in which any function compiled
for the program references `discover-tests` MUST be rejected before any code
executes or any artifact is written, whether or not that function is ever
called. The
diagnostic MUST name `discover-tests` and a function that references it. Its
remedy MUST name the REPL as where `discover-tests` is available, and MUST
name `--test` (§0.2.2) only as the way to have the compiler discover and run
the program's tests, not as a mode in which `discover-tests` can be called.
The process exits with a non-zero status. An `import` of the name alone is not
a reference and is not rejected. [Tested+Neg tests/test_runner.rs::batch_modes_neg_refuse_uncalled_discover_tests_reference_with_one_diagnostic, tests/test_runner.rs::run_neg_refuses_discover_tests_reference_restored_from_cache, tests/test_runner.rs::batch_modes_accept_import_only_of_discover_tests, tests/link.rs::link_module_referencing_discover_tests_extern_fails_with_friendly_message — an uncalled reference, including one in an imported module and one in a cache-restored body, is refused with exit 1 before `main` runs, an executable is written or a report is printed; one diagnostic, identical in the three modes, names `discover-tests`, the referencing function, the REPL and `--test`; an import alone is accepted. The remedy's phrasing is matched by substring against its single source in `src/exe.rs`, not asserted as a phrase. A reference in a macro clause executed during expansion is unevidenced (design/int/test-runner.md §12)]

**Isolated-root example (non-normative).** With the reference standard library
available, start `cranelisp entry.cl` beside an existing, empty `scratch.cl` in
the project root. For example, `entry.cl` contains:

```clojure
(import [primitives [pure Option String None]])
(defn test-entry [] :(Option String) None)
(defn main [] (pure 37))
```

Enter these REPL commands (responses omitted):

```text
entry> /mod scratch
scratch> (import [test-runner [run-all report discover-here]])
scratch> (defn test-scratch [] :(primitives/Option primitives/String) primitives/None)
scratch> (report (run-all))
scratch> (discover-here "entry")
```

`/mod` switches to the existing root module (§3.9). The import and definition
are saved in `scratch.cl` (§15.4), so they are available again when that module
is loaded after a restart. `run-all` calls `(discover-tests [])`: with
`scratch` current, its report contains `scratch/test-scratch`, not
`entry/test-entry`. The separate named discovery selects `entry`'s tests.

Isolation depends on `entry` never reaching `scratch` or `test-runner`, directly
or transitively, through imports or qualified references. In this example,
`entry.cl` remains usable under `--run`, `--link` and `--test`; importing the
saved scratch module into the entry would reach the runner's compiled
references to `discover-tests` and trigger the refusal above, even without
calling discovery.
