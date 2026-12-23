> [REPL specification index](index.md)

## 0. CLI Invocation Modes

The `cranelisp` binary supports the following invocation modes:

The general invocation form is:

```
cranelisp [--run | --test | --link] [-o <path> | --output <path>] [--no-color] [--no-cache] [--priority-workers N] [--nice-workers N] [--agent | --no-agent] [target]
```

The optional positional `[target]` specifies the project root and entry module (see §0.5). Invocations in this section show options before the target; §0.5 governs where the target may appear. The mode flags (`--run`, `--test`, `--link`) and the modifier flags (`--no-color`, `--no-cache`, `--agent`, `--no-agent`) are boolean modifiers and take no parameter; `--priority-workers` and `--nice-workers` each take a numeric argument `N`. `-o <path>` and its long form `--output <path>` take a path argument (§0.2.1.1). Flags modify the behaviour applied to the resolved entry module.

The modifier and worker flags (`--no-color`, `--no-cache`, `--priority-workers`, `--nice-workers`, `--agent`, `--no-agent`) are detailed in §0.6. The agent flags (`--agent`/`--no-agent`) are REPL-only and behaviorally gated on the embedded-agent feature; see §0.6.1 and §17.

| Mode | Invocation | Description | Status |
|---|---|---|---|
| REPL | `cranelisp [target]` | Interactive REPL (default when no mode flag) | [Tested] |
| Run | `cranelisp --run [target]` | Compile and execute `main`, then exit | [Tested] |
| Test | `cranelisp --test [target]` | Compile, then automatically discover, run and report tests (§0.2.2) | [Tested+Neg] |
| Link | `cranelisp --link [target]` | Compile and produce a standalone executable (§0.2.1) | [Tested] |
| Version | `cranelisp --version` | Print version string and exit | Future — not implemented (errors `unknown flag` today); see §0.4 |
| Help | `cranelisp --help` | Print usage summary and exit | Future — not implemented (errors `unknown flag` today); see §0.4 |

> The synopsis above is the specified invocation form. There is **no** `--release` flag (it errors `unknown flag`), and `--version`/`--help` are not yet implemented (§0.4). The keep-this-consistent companion is `user/cli-reference.md` — the two MUST agree.

### 0.1 REPL Mode
<!-- coverage: [Tested] -->

When invoked with no arguments, the binary MUST start the interactive REPL with cwd as the project root and `user` as the entry module: display the startup banner (see Section 6.2), load the prelude, and present the primary prompt. The REPL runs until the user enters `/quit` or sends EOF (Ctrl-D). On `/quit` or EOF the process MUST exit with status 0, including while the session is locked (§14.5), and MUST NOT reprint outstanding errors. [Tested+Neg tests/repl_persist::quit_while_locked_exits_zero_without_reprinting_errors, tests/repl_persist::eof_while_entry_locked_exits_zero_without_reprinting_errors, tests/repl_persist::persist_function_replacement_persists_through_restart — `/quit` while a dependency's type failure locks the session, and EOF while the entry's own failure locks it, exit 0 with no reprint of the failure and no text after the last prompt; an unlocked `/quit` exits 0]

When invoked with a positional target (e.g. `cranelisp mymod`, `cranelisp dir/mymod`), the REPL MUST resolve the project root and entry module per §0.5 and start the REPL in that context. [R4 S52]

### 0.2 Run Mode (`--run`)
<!-- coverage: [Tested+Neg tests/spec_10_io.rs::main_returning_io_string_exits_zero_run_and_linked, tests/spec_10_io.rs::run_mode_main_returns_pure_exit_code, tests/spec_10_io.rs::batch_main_pure_int_return_is_rejected, tests/repl_persist_race::repl_dep_load_no_race_with_persistent_workers — result handling (an `Int` inner value is the exit code, a non-`Int` inner value exits 0, a non-`IO` `main` fails compilation with a non-zero status naming `main` and `IO`) and REPL/`--run` parity of compile-and-call; the missing-`main`, missing-source-file and warnings-to-stderr clauses have no committed evidence] -->

`cranelisp --run [target]` MUST compile the module graph rooted at the resolved entry module, then call `main` in the entry module. The binary MUST NOT print any output itself — all output is produced by IO effects within the program. [R4 S52]

**Entry point resolution:**

1. The entry module MUST define a zero-argument function named `main`.
2. If `main` is not defined in the entry module, the binary MUST print an error to stderr and exit with status code 1. The error message MUST mention that `main` is required.

**Result handling.** `main` MUST have type `(Fn [] (IO _))` (`spec/10-io.md` §10.6). A `main` of any other type, including a bare `Int`, is a compilation failure (see below). `main` executes through the IO trampoline, so its side effects happen. If the inner result type is `Int`, that value is the process exit code; for any other inner type the exit code is 0.

**Warnings** MUST be printed to stderr. On compilation failure, the error MUST be printed to stderr and the process MUST exit with a non-zero status code.

If the resolved entry module source file does not exist, the binary MUST print an error to stderr and exit with status code 1.

### 0.2.1 Link Mode (`--link`)
<!-- coverage: [R4 S52] -->

`cranelisp --link [target]` MUST compile the module graph rooted at the resolved entry module and produce a linked, standalone **executable**. It MUST NOT execute any code and MUST NOT produce output to stdout (beyond the `; Linking: …` progress line). [R4 S52]

**Parity with `--run`.** `--run` loads and executes the program; `--link`
produces a freestanding executable of the same program. Executing that
executable MUST produce exactly the same output as `--run` produces for the
program. The two modes provide the same language capabilities, including the
rejection of `discover-tests` references (§16.6); their execution and
optimisation strategies may differ. Parity concerns the output of executing the
program, not messages from compiling or linking it, such as warnings or the
`; Linking: …` line. [S122]

`--run` and `--link` MUST NOT be used together. If both are present, the binary MUST print an error to stderr and exit with status code 1.

#### 0.2.1.1 Output-Artifact Name and Location
<!-- coverage: [S106] -->

**Name and location — the uniform rule [S106].** The output executable MUST
be named after the **entry (root) module's source-file stem** and MUST be written **into the same
directory as that module's source file** — not the project-directory name, not the current working
directory. One rule covers both the file-target and directory-project cases:

- **File target** (`dir/hello.cl`, or bare `mymod` resolving to `mymod.cl`): the entry module's
  source is `dir/hello.cl` / `mymod.cl`, so the artifact is `dir/hello` / `mymod` — the
  stem, beside the source. [S106]
- **Directory-project target** (§0.5.1 rule 3 — `cranelisp --link myproject`, where `myproject/`
  exists and no `myproject.cl` beside it, entry module `user`): the entry module's source is
  `myproject/user.cl`, so the artifact is `myproject/user` — the stem, beside the source. **Not** <!-- doc-check: literal reason="Illustrative project path" -->
  `myproject/myproject`, **not** `./user`. [S106]

On platforms with an executable suffix (Windows), the platform suffix applies:
`myproject/user.exe`, `dir/hello.exe`. [S106]

**`-o <path>` override (SETTLED [S106]):** an optional `-o <path>` flag sets the output path
explicitly, overriding the derivation above. This is the standard CLI escape hatch (`cc -o`,
`rustc -o`) for a user who wants the artifact somewhere specific. When `-o` is given, the resolved
path is used verbatim (relative paths resolved against cwd). [S106]

**`--output <path>` long form:** `--output <path>` is the long form of `-o <path>`. The two
spellings are equivalent: every requirement on `-o <path>` applies identically to
`--output <path>`. [Tested+Neg tests/link.rs::link_output_long_form_writes_named_path_not_default — the long form writes the artifact at the given path, verbatim against cwd, and the default `<stem>` is not written; short-form equivalence is unit-pinned at src/main.rs::tests::output_long_form_equals_short_form_in_any_position]

**Link-only output path (MUST):** `-o <path>` is accepted only together with `--link`,
the only mode that produces an artifact. In REPL, `--run` or `--test` mode, the binary MUST print
an error and the usage hint to stderr and exit with status code 1 (§0.3). [Tested tests/link.rs::run_with_output_path_is_rejected_with_usage_and_no_artifact, tests/test_runner.rs::test_mode_neg_combined_with_run_link_or_output_is_usage_error — the `--run` and `--test` legs: exit 1, the usage hint and no artifact; the REPL leg has no committed evidence]

**Collision-diagnostic floor (MUST) [S106]:** if the resolved
output path is an **existing directory**, the binary MUST emit a clear cranelisp diagnostic
naming the path (e.g. `error: output path 'user' is a directory — use -o <path> to choose a
different output`) and exit with status code 1, **rather than** surfacing a raw `ld`/`cc` linker
error. This floor holds independently of the name/location rule above — a directory collision must
never reach the user as an opaque toolchain error. [S106]

### 0.2.2 Test Mode (`--test`)
<!-- coverage: [S122] -->

`cranelisp --test [target]` MUST compile the module graph rooted at the
resolved entry module (§0.5), then run the tests of every test module with the
test runner shared with `/run-tests` (§16.2). The program supplies no runner,
and a program that references `discover-tests` is refused (§16.6). [Tested+Neg tests/test_runner.rs::test_mode_runs_every_test_reports_fq_lines_and_matches_run_tests, tests/test_runner.rs::batch_modes_neg_refuse_uncalled_discover_tests_reference_with_one_diagnostic — result lines and summary identical to `/run-tests`; a `discover-tests` reference is refused]

**`main`.** `--test` MUST NOT call `main`, and the entry module need not
define it. A `main` that is present compiles as an ordinary definition; the
entry-point resolution and result handling of §0.2 do not apply. [Tested+Neg tests/test_runner.rs::test_mode_runs_every_test_reports_fq_lines_and_matches_run_tests, tests/test_runner.rs::test_mode_selects_exactly_the_import_chain_fresh_and_cached — a project with no `main` runs; a bare-`Int` `main` that panics if called is neither validated nor called]

**Test modules.** The test modules are the project modules in the entry
module's import chain: the entry module resolved from `[target]` (§0.5) and
every project module transitively reachable from it through that chain. [Tested+Neg tests/test_runner.rs::test_mode_selects_exactly_the_import_chain_fresh_and_cached, tests/test_runner.rs::test_mode_neg_chain_stops_at_library_modules_and_library_prelude — exact name sets on a fresh and a cache-restored run. Admitted: the entry, an `import` target, an `export`ed module, declared children with and without an import, and a project prelude. Excluded although compiled and on disk: alias-only, null-import and FQ-auto-loaded modules; a library module in a project lib directory, its child, a project module reachable only through it, and a lib-directory prelude. The default `{project_root}/stdlib/` classification is unit-pinned only, at src/session_v4/test_runner/selection/tests.rs::classifier_uses_the_resolution_tier_not_a_path_prefix]

- The chain runs from a module to:
  - each module named by an `import` or `export` entry whose names list is not
    empty (`spec/08-modules.md` §8.3, §8.4.0);
  - each submodule it declares with `(mod …)` or `(mod- …)` (§8.2.1, §8.2.3),
    whether or not it also imports that submodule; and
  - the prelude, through the implicit prelude import (§8.8.1).
- The chain does not run through a null import (§8.3.7), an alias-only import
  (§8.3.6), or a fully-qualified reference that auto-loads a module (§8.5.4).
  A module reached only in those ways is not a test module.
- The chain stops at library modules. A library module is not a test module,
  and the chain does not continue through its imports, exports or declared
  submodules, so a project module reachable only through a library module is
  not a test module. A prelude resolved from a lib directory is a library
  module and brings no tests into the run.
- Project modules and library modules are defined in
  [§16.2](16-test-discovery.md).
- Being compiled for the program does not make a module a test module. Test
  modules MUST NOT be found by searching the file system.

**Test-child outcomes.** [§16.2](16-test-discovery.md#162-running-tests) governs child execution, failure reporting and continuation when a child ends without a result (S126-Q7).

**Internal child arguments (user ruling, 2026-11-15).** The arguments used to start and resume the test child are internal to the compiler runner and MUST remain undocumented in the user-facing CLI. Their spellings are not part of the public CLI contract. This records the accepted reading of [test-runner design §6.5](../../design/int/test-runner.md#65-the-test-child).

**Report.** The runner's report (§16.2) MUST be written to stdout. [Tested tests/test_runner.rs::test_mode_runs_every_test_reports_fq_lines_and_matches_run_tests]

**Exit status.** The process MUST exit with status 0 when no test failed,
including when no test is found, and with status 1 when any test failed under
§16.2, including a child ending without a result. [Tested+Neg tests/test_runner.rs::test_mode_runs_every_test_reports_fq_lines_and_matches_run_tests, tests/test_runner.rs::test_mode_selects_exactly_the_import_chain_fresh_and_cached, tests/test_runner.rs::test_mode_empty_run_reports_no_tests_found_and_exits_zero — 1 with a failure and a panic, 0 when every test passes and when none is found; a panic-only run is unit-pinned at src/session_v4/test_runner/run/tests.rs::report_text_and_exit_code_come_from_the_same_outcomes]

**Warnings** MUST be printed to stderr, including §16.1's warning for a
mis-typed test. [Tested tests/test_runner.rs::test_mode_runs_every_test_reports_fq_lines_and_matches_run_tests]

**Compilation failure.** On compilation failure, the error MUST be printed to
stderr, no test runs, and the process MUST exit with a non-zero status. [Tested+Neg tests/test_runner.rs::test_mode_neg_compile_error_runs_no_test]

**Mode combination.** `--test` MUST NOT be used together with `--run` or
`--link`. If either is present with `--test`, the binary MUST print an error
and the usage hint to stderr and exit with status code 1 (§0.3). [Tested+Neg tests/test_runner.rs::test_mode_neg_combined_with_run_link_or_output_is_usage_error]

Target resolution (§0.5), including the missing-source error of §0.5.5, and the
modifier and worker flags (§0.6) apply to `--test`; `-o`/`--output` is rejected
(§0.2.1.1). [Tested+Neg tests/cli_missing_entry.rs::test_mode_missing_entry_file_is_named_on_stderr, tests/test_runner.rs::test_mode_neg_missing_entry_file_errors_without_report, tests/test_runner.rs::test_mode_neg_combined_with_run_link_or_output_is_usage_error — the missing-source error (the file named in the message body, and no report) and the `-o` rejection; parsing of the target, modifier and worker flags as for `--run` is unit-pinned only, at src/main.rs::tests::test_flag_parses_target_and_modifiers_as_run_does]

### 0.3 Error Handling
<!-- coverage: [Tested tests/link.rs::run_with_output_path_is_rejected_with_usage_and_no_artifact — usage hint to stderr and exit 1 for one invalid-argument class (an output path without `--link`); unknown flags, `--run` with `--link`, and the hint's positional-target content have no committed evidence] -->

Invalid arguments (e.g., unknown flags, `--run` and `--link` together) MUST print a usage hint to stderr and exit with status code 1. The usage hint MUST show the supported invocation form including the positional target syntax.

### 0.4 Future: `--version` and `--help`
<!-- coverage: [R4] -->

**Not yet implemented.** As built, `cranelisp --version` and `cranelisp --help` both error `unknown flag: --version` / `unknown flag: --help` (the usage hint to stderr) and exit with status code 1 — they are parsed like any other unrecognised flag (§0.3).

When implemented:

`cranelisp --version` SHOULD print the version string (format: `cranelisp <semver>`) to stdout and exit with status code 0.

`cranelisp --help` SHOULD print a usage summary listing all supported flags and their descriptions to stdout and exit with status code 0.

When added, they MUST follow standard CLI conventions (GNU-style long flags, stdout for informational output, exit code 0 on success).

### 0.5 Positional Target Resolution
<!-- coverage: [R4 S52] -->

All invocation modes accept an optional positional `[target]` argument that specifies the **project root** and **entry module**. The target may appear before, after or between options. An option that takes a value keeps that value immediately after it. [Tested src/main.rs::tests::target_between_options_keeps_option_values_adjacent — parser unit only; no process-level cell spawns the target-first or between-options order]

#### 0.5.1 Resolution Rules

The target argument is resolved to a `(project_root, entry_module)` pair according to the following rules, applied in order:

1. **No target**: project root is cwd, entry module is `user`.
2. **Target has a directory component** (contains `/`): the directory portion is the project root, the final component is the entry module name. E.g. `dir/mymod` resolves to project root `dir/`, entry module `mymod`.
3. **Target is an existing directory with no same-named `.cl` file beside it** (no `/`, the name matches a directory in cwd, and `{target}.cl` does NOT exist in cwd): project root is that directory, entry module is `user`. E.g. if `myproject/` exists and `myproject.cl` does not, `cranelisp myproject` resolves to project root `myproject/`, entry module `user`.
4. **Target is a bare name** (no `/`; either no matching directory exists, or a same-named `{target}.cl` file exists beside the directory): project root is cwd, entry module is the target name. E.g. `cranelisp mymod` resolves to project root `.`, entry module `mymod`. **The file wins on ambiguity:** when both `mymod.cl` and `mymod/` exist in cwd, the entry resolves to the file `mymod.cl` (project root cwd), and `mymod/` holds its submodules. To force directory-as-project-root interpretation, name the directory explicitly (it cannot collide with a `.cl` file in that case).

The `.cl` extension MUST be optional in the target. `cranelisp user` and `cranelisp user.cl` MUST be equivalent. If the target ends in `.cl`, the extension MUST be stripped before deriving the entry module name.

The project root MUST be resolved to an absolute path. If a relative path is given, it MUST be resolved against cwd.

#### 0.5.2 Directory Component Detection

A target "has a directory component" when it contains at least one `/` separator. This includes:

```text
target           project root   entry module
dir/mymod        dir/           mymod
path/to/mymod    path/to/       mymod
./mymod          . (cwd)        mymod
../other/mymod   ../other/      mymod
```

A bare name like `mymod` does NOT have a directory component, even if a directory named `mymod` exists. The directory-existence check (rule 3) is a separate, lower-priority rule, and rule 3 only fires when there is no same-named `.cl` file beside the directory (the file wins on ambiguity — see §0.5.1 rule 4 and §0.5.5).

#### 0.5.3 Interaction with `--run` and `--link`
<!-- coverage: [Tested tests/spec_10_io.rs::run_mode_main_returns_pure_exit_code — the options-first order `--run <target>` as a process; the target-first equivalence is unit-pinned at src/main.rs::tests::target_before_or_after_mode_flag_parses_identically for `--run` and `--link`, with no process-level target-first cell] -->

The `--run` and `--link` flags are boolean modifiers — they do not take parameters. The positional target is always resolved via §0.5.1 regardless of which mode flag is present. The target may appear before or after the flags: `cranelisp dir/mymod --run` and `cranelisp --run dir/mymod` MUST be equivalent.

#### 0.5.4 Examples
<!-- coverage: [R4 S52] -->

| Invocation | Project root | Entry module | Notes |
|---|---|---|---|
| `cranelisp` | cwd | `user` | Default: REPL in current directory |
| `cranelisp user` | cwd | `user` | Explicit default module |
| `cranelisp user.cl` | cwd | `user` | `.cl` stripped |
| `cranelisp mymod` | cwd | `mymod` | Bare name, not a directory |
| `cranelisp myproject` | `myproject/` | `user` | `myproject/` is an existing directory, no `myproject.cl` beside it |
| `cranelisp app` (both `app.cl` and `app/` exist) | cwd | `app` | **File wins** — entry is `app.cl`; `app/` holds submodules |
| `cranelisp dir/mymod` | `dir/` | `mymod` | Directory component present |
| `cranelisp ./mymod` | cwd | `mymod` | Explicit cwd via `./` |
| `cranelisp ../other/app` | `../other/` | `app` | Relative parent path | <!-- doc-check: literal reason="Hypothetical CLI paths" -->
| `cranelisp --run` | cwd | `user` | Run mode, default target |
| `cranelisp --run mymod` | cwd | `mymod` | Run mode with target |
| `cranelisp --run dir/mymod` | `dir/` | `mymod` | Run mode with path |
| `cranelisp --link dir/mymod` | `dir/` | `mymod` | Link mode with path |

#### 0.5.5 Error Handling
<!-- coverage: [S131 — partial: no cell reads the placeholder position `1:1` and span `0..0`; otherwise Tested+Neg tests/cli_missing_entry::run_missing_entry_file_is_named_on_stderr, tests/cli_missing_entry::link_missing_entry_file_is_named_on_stderr, tests/cli_missing_entry::test_mode_missing_entry_file_is_named_on_stderr, tests/cli_missing_entry::run_unreadable_entry_file_is_a_located_error_naming_it, tests/cli_missing_entry::repl_unreadable_entry_file_locks_session_and_keeps_its_bytes — exit 1 with the file named in each batch mode, and rule 4] -->

1. If the target contains a directory component and the directory does not exist, the binary MUST print an error to stderr naming the missing directory and exit with status code 1.
2. If the resolved entry module source file (using the module-to-file mapping of language §8.1 beneath `{project_root}`) does not exist:
   - In REPL mode: the binary MUST start with an empty entry module and proceed (§15.2); the backing file is first written when a definition regenerates it (§15.1). This supports the common workflow of starting a new project from an empty directory. [Tested tests/cli_missing_entry.rs::repl_missing_entry_starts_an_empty_module — the empty entry module accepts a definition and evaluates, and the backing file exists after it; the start without a file is unit-pinned at src/session_v4/lifecycle.rs::entry_registration_tests::repl_mode_registers_a_missing_entry_as_empty. No cell observes that a session with no definition leaves no file]
   - In `--run` mode: the binary MUST print an error to stderr naming the missing file and exit with status code 1. [Tested tests/cli_missing_entry.rs::run_missing_entry_file_is_named_on_stderr — exit 1 and the file named in the message body; the refusal before registration is unit-pinned at src/session_v4/lifecycle.rs::entry_registration_tests::run_mode_refuses_a_missing_entry_before_registration]
   - In `--link` mode: the binary MUST print an error to stderr naming the missing file and exit with status code 1. [Tested tests/cli_missing_entry.rs::link_missing_entry_file_is_named_on_stderr — exit 1 and the file named in the message body; the refusal before registration is unit-pinned at src/session_v4/lifecycle.rs::entry_registration_tests::link_mode_refuses_a_missing_entry_before_registration]
   - In `--test` mode: the binary MUST print an error to stderr naming the missing file and exit with status code 1. [Tested+Neg tests/cli_missing_entry.rs::test_mode_missing_entry_file_is_named_on_stderr, tests/test_runner.rs::test_mode_neg_missing_entry_file_errors_without_report — the first cell requires the file named in the message body; the second is credited only for the absent report, because its filename substring is satisfied by the location prefix alone]

   The missing-entry diagnostics in these three batch modes use the placeholder
   positions defined in [§5.5](05-error-presentation.md#55-compiler-stage-diagnostics-name-user-facing-subjects),
   including both diagnostic lines under `--test`. [Uncovered S131 — no cell reads the placeholder position `1:1` and span `0..0`, nor the second line under `--test`]

3. If the target is ambiguous (e.g. both a file `mymod.cl` and a directory `mymod/` exist in cwd), **the file wins**: the target resolves to the entry module `mymod` (file `mymod.cl`) with project root cwd, and `mymod/` is treated as the directory holding `mymod`'s submodules (per `spec/08-modules.md §8.11`). This is the normal shape of a project whose entry file declares submodules with `(mod child)`. Rule 3 in §0.5.1 (directory-as-project-root) only fires when there is *no* same-named `.cl` file beside the directory.
4. If the resolved entry module source file exists but cannot be read, for example because it is not valid UTF-8 or permission is denied, the binary MUST report a located error naming the file, in every mode. In `--run`, `--link` and `--test` mode it then exits with status code 1. In REPL mode the entry module stands failed and the session locks (§14.5), so the file is never overwritten. [Tested tests/cli_missing_entry.rs::run_unreadable_entry_file_is_a_located_error_naming_it, tests/cli_missing_entry.rs::link_unreadable_entry_file_is_a_located_error_naming_it, tests/cli_missing_entry.rs::test_mode_unreadable_entry_file_is_a_located_error_naming_it, tests/cli_missing_entry.rs::repl_unreadable_entry_file_locks_session_and_keeps_its_bytes, tests/cli_missing_entry.rs::repl_unreadable_entry_first_readable_save_releases_lock — an entry that is not valid UTF-8: `--run`, `--link` and `--test` exit 1 with a located error naming the file; the REPL locks, keeps the bytes, and is released by the first readable compiling save. The read failure is unit-pinned at src/session_v4/lifecycle.rs::an_unreadable_entry_is_a_located_error_with_no_registration. Permission denied has no cell: it takes the same read-error arm, and a suite run as root can read a mode-000 file]

#### 0.5.6 Dotted Module Paths
<!-- coverage: [Tested] -->

**User ruling, 2026-11-15.** A dotted entry-module target uses the same module-to-file mapping as imports (language §8.1), in every invocation mode. `cranelisp core.str` selects entry module `core.str` in the resolved project root and loads `core/str.cl`. File-system paths such as `cranelisp core/str` remain supported. [Tested tests/cli_missing_entry.rs::w4_dotted_entry_run, tests/cli_missing_entry.rs::w4_dotted_entry_test, tests/cli_missing_entry.rs::w4_dotted_entry_link, tests/cli_missing_entry.rs::w4_dotted_entry_repl, tests/cli_missing_entry.rs::dotted_empty_entry_persists_at_mapped_path — `cranelisp core.str` loads `core/str.cl`, not a literal `core.str.cl` decoy, under `--run`, `--test`, `--link` and the REPL, and an absent dotted REPL entry is written to `core/str.cl`; the path target `core/str` is each leg's control. The `--link` leg does not run the executable] [Tested src/main.rs::dotted_entry_file_follows_the_module_mapping_in_the_rule_3_probe, src/main.rs::an_unfiled_error_is_located_in_the_mapped_entry_file, src/session_v4/persistence_tests.rs::an_absent_dotted_entry_is_backed_by_its_module_path — unit]

#### 0.5.7 Project-Root `Cranelisp.toml` Scaffold
<!-- coverage: [S91] -->

When the REPL is invoked with a **project-root-directory target** — the §0.5.1 rule 3 case (`cranelisp myproject` where `myproject/` exists in cwd and `myproject.cl` does **not** exist beside it, resolving to project root `myproject/`, entry module `user`) — and that directory does **not** already contain a `Cranelisp.toml`, the REPL SHOULD scaffold a default `Cranelisp.toml` in the resolved project root. This is the `cargo new` / `git init` ergonomic: pointing the tool at a fresh project directory leaves behind a discoverable, editable configuration template. [S91]

This scaffold is **always safe by construction** because the lib-directory model is additive (`spec/08-modules.md §8.11.4`, settled S91): the resolved lib-dir set is the UNION of all sources, and a `Cranelisp.toml` `lib-dirs` value only ever **adds** paths — it can never suppress `CRANELISP_LIB`, the programmatic/CLI additions, or the `{project_root}/stdlib/` default. A scaffold that ships an empty or all-commented-out `lib-dirs` therefore changes resolution by exactly nothing; it cannot turn off a tier that an absent file would have used. (This is what dissolves the original §8.11.4 footgun — there is no replacing tier to trip over — and is the precondition that makes auto-scaffolding correct rather than a behaviour-changing side effect.) [S91]

##### Trigger condition
<!-- coverage: [S91] -->

The scaffold MUST be created **only** in the §0.5.1 rule 3 case (explicit project-root directory, entry module `user`, no `{target}.cl` beside the directory). It MUST NOT be created in any other resolution case:

| Resolution case | Scaffold? | Why |
|---|---|---|
| Rule 1 — no target (cwd default) | **MUST NOT** | Writing `Cranelisp.toml` into an arbitrary cwd on every bare `cranelisp` launch would litter unrelated directories. The user did not point at a project. |
| Rule 2 — directory component (`dir/mymod`) | MUST NOT | The target names an entry *module* in a root, not a "treat this directory as a new project" gesture; no scaffold. |
| Rule 3 — project-root directory (`myproject`, `myproject/` exists, no `myproject.cl`) | **SHOULD** | The explicit project-root gesture — the intended trigger. |
| Rule 4 — bare entry-module name (file wins) | MUST NOT | Root is cwd; same litter concern as rule 1. |

##### Mode
<!-- coverage: [S91] -->

The scaffold is a **REPL-mode-only** behaviour. In `--run` and `--link` mode the REPL MUST NOT scaffold a `Cranelisp.toml` (or write any file as a configuration side effect): a batch compile/link MUST NOT mutate the project tree as a side effect of compiling. The trigger gates on REPL mode **and** rule 3 together; both conditions MUST hold. [S91]

##### Notice
<!-- coverage: [S91] -->

On a successful create, the REPL MUST emit a one-line notice in the existing bracketed-notification format (§14.3):

```
[created Cranelisp.toml]
```

The notice mirrors the `[updated: <file>]` / `[errors: <file>]` family and satisfies the self-documenting-REPL principle: the user is told the project root was recognised and a config template now exists to edit. The notice MUST appear at startup, before the first primary prompt (alongside the banner/startup notices), not deferred until the first evaluation. The `<file>` is the bare name `Cranelisp.toml` (the file always lives at the project root, so no path prefix is needed; consistent with §14.3's project-root-relative rendering). Silent-create is the rejected alternative — it leaves a file in the user's tree with no signal, which violates the self-documenting principle. [S91]

##### Safety and idempotence
<!-- coverage: [S91] -->

The scaffold MUST observe the following invariants:

1. **Never overwrite.** If `{project_root}/Cranelisp.toml` already exists (as a file, symlink, or directory), the REPL MUST NOT write to it and MUST NOT emit the `[created …]` notice. An existing config is left byte-for-byte untouched. This makes the behaviour **idempotent**: a second launch on the same project root is a silent no-op. [S91]
2. **Never write outside the project root.** The file MUST be created at exactly `{resolved_project_root}/Cranelisp.toml` (the absolute path from §0.5.1). No parent-directory walk, no cwd write, no symlink-target escape. [S91]
3. **Graceful on a read-only / unwritable directory.** If the project root is not writable (permissions, read-only filesystem, etc.), the REPL MUST NOT fail the session launch. It SHOULD emit a single non-fatal warning to stderr naming the directory and the reason (e.g. `[warning: could not create Cranelisp.toml in <dir>: <reason>]`), then proceed to a normal REPL exactly as if no scaffold were attempted. A scaffold failure is never fatal — the config file is a convenience, not a requirement (the optional-prelude / empty-config principle). [S91]
4. **Benign on resolution.** Because the model is additive (above), a freshly-scaffolded default file MUST resolve identically to its absence — launching, scaffolding, and immediately re-resolving the lib path MUST yield the same lib-directory set as launching with no file at all. The scaffold is a pure documentation/template artefact, not a resolution change. [S91]

##### Scaffold content (cross-skill)
<!-- coverage: [S91] -->

The literal byte content of the generated file and the file-writing mechanics are **not** part of this experience contract — they are owned by `/int` (the writer lives in `src/session_setup.rs`, beside `load_project_config_lib_dirs`; see `design/int/cranelisp-toml.md`). This section pins only the experience constraints the content MUST satisfy:

- The generated file MUST be valid TOML that parses without error (a self-inflicted malformed config would defeat the purpose).
- It SHOULD be a **teaching template**: a commented header naming the file's purpose, plus a **commented-out** `lib-dirs` example (and `platform-dirs`, §8.11.5) showing the schema — so the user sees the keys to uncomment, not an active `lib-dirs` that silently injects paths. Any *active* (uncommented) `lib-dirs` it ships MUST be limited to the directories the current resolution already contributes (e.g. echoing the live `CRANELISP_LIB` paths as commented examples), so invariant 4 (benign on resolution) holds. The recommended form ships **no active `lib-dirs` key** — all examples commented — which is trivially benign.

The §0.5.7 contract is the trigger + mode + notice + safety; `/int` owns what is written. [S91]

### 0.6 Modifier and Worker Flags

These flags modify behaviour but do not select a mode. They may appear in any mode (subject to the noted incompatibility) and in any position relative to the target.

| Flag | Argument | Effect | Default |
|---|---|---|---|
| `--no-color` | none | Disable ANSI colour in REPL and diagnostic output. | colour on |
| `--no-cache` | none | Bypass the on-disk module cache (recompile from source). **MUST error if combined with `--link`** (link mode relies on the object cache) — usage hint to stderr, exit code 1. | cache on |
| `--priority-workers` | `N` (numeric) | Number of priority compilation workers. A non-numeric `N` is an error (usage hint to stderr, exit code 1). | `1` |
| `--nice-workers` | `N` (numeric) | Number of background ("nice") compilation workers. A non-numeric `N` is an error. | `1` |
| `--agent` | none | Enable the embedded LLM agent for this session (REPL only; enabled by default). Activation requires an explicit `CRANELISP_AGENT_PROVIDER` and its provider configuration (§17.4). **MUST error on a binary built without the agent feature** (usage hint to stderr, exit code 1 — same style as `--no-cache` + `--link`) — the flag names a capability the binary does not have. | agent enabled (user ruling, 2026-11-15) |
| `--no-agent` | none | Force the embedded agent off for this session even when built-in and a provider is configured. **Always accepted** (a no-op on a non-agent build — asking for the agent off is trivially satisfied). | — |
| `--yes` (`-y`) | none | Autonomous-submit: auto-accept the agent's write-consent gates (Build form-submit, §17.14; Document preamble/docstring edit, §17.15) so the agent acts without the per-action `[y/N]` prompt. REPL only; meaningful only with an active agent. **MUST error on a binary built without the agent feature** (usage hint to stderr, exit code 1); a no-op when no agent is active on an agent-**capable** build. Auto-accepts **consent only**; the pre-flight validator (§17.14.3) still gates correctness. | off |

This table is kept consistent with `user/cli-reference.md`; the two MUST agree.

#### 0.6.1 `--agent` / `--no-agent` — Embedded Agent Toggle
<!-- coverage: [S88] -->

**User ruling, 2026-11-15.** The default build includes the agent and a REPL session enables it unless `--no-agent` is given (§17.4). The embedded agent is a **dev-session capability only** — it is never part of `--run`, `--test` or `--link`, and never ships in a release artifact. Accordingly:

- `--agent` / `--no-agent` are meaningful **only in REPL mode**. In `--run`, `--test` or `--link` mode they MUST be accepted (not an error) and have **no effect** — the agent does not participate in batch compilation, test runs or linking. (This mode clause applies only on an agent-**capable** build; on a non-agent build `--agent` errors regardless of mode per the next bullet.) [S122]
- **`--agent` on a binary built WITHOUT the agent feature MUST be a hard error** (user ruling, 2026-07-09, S106). It MUST print a usage hint to stderr and exit with status code 1 — the **same error style** as `--no-cache` combined with `--link` (§0.6 table; §0.3): a short message naming the flag and the reason it is unsupported, e.g.
  ```
  error: --agent requires a binary built with the agent feature
  ```
  followed by the standard usage hint. This **reverses** the earlier accepted-no-op posture: the script-portability rationale (a script written for an agent-enabled build not breaking on a default build) does **not** apply — `--agent` names a capability the binary does not have, and silently ignoring it hides the mismatch. The binary MUST NOT print `unknown flag` (this is a *recognised* flag rejected for a *specific* reason, not an unknown token). [S106]
- **`--no-agent` on a binary built WITHOUT the agent feature stays an accepted no-op** — asking for the agent to be *off* is trivially true when the feature is compiled out, so it MUST NOT error and MUST NOT print `unknown flag`. With the feature compiled out, the agent is unconditionally absent; `--no-agent` is redundant-but-harmless. [S106]
- On an agent-capable build, the agent is enabled by default; `--agent` explicitly requests the same state. `--no-agent` disables it and wins if both flags are present.
- Enabling is distinct from activation: an explicit `CRANELISP_AGENT_PROVIDER` and the selected provider's configuration are required (§17.10). An ambient `ANTHROPIC_API_KEY` alone leaves the agent dormant.
- REPL startup prints one line stating **active**, **dormant** or **off**; an active banner includes provider and model. On an agent-free build the banner states that the agent is not built in (user ruling, 2026-11-15). The banner does not name configuration sources or list files loaded.

#### 0.6.2 `--yes` / `-y` — Autonomous-Submit Toggle
<!-- coverage: [S89] -->

`--yes` (short form `-y`) is a **policy knob** that auto-answers the agent's write-consent gates. Per the `/arch` ruling (`design/arch/repl-embedded-agent.md §7.4`), it auto-*accepts* the consent question; it does **not** relocate, widen, or remove the gate, and it does **not** touch the pre-flight validator (§17.14.3) — it changes who answers the `[y/N]`, not whether code is validated. It is **off by default**: the human answers each write gate unless `--yes` is given. The flag is **blanket** — one `--yes` covers **both** agent write classes (Build form-submit, §17.14, *and* Document preamble/docstring edits, §17.15), following the universal `-y` convention. Accordingly:

- `--yes` / `-y` are meaningful **only in REPL mode** with an **active agent** (compiled in, enabled per §0.6.1, and backed by a reachable provider — §17.4). **On a binary built WITHOUT the agent feature, `--yes`/`-y` MUST be a hard error** (user ruling, 2026-07-09, S106) — usage hint to stderr, exit code 1, the same `--no-cache` + `--link` error style as `--agent` (§0.6.1) — because there is no write-consent gate for it to auto-answer and the flag names an agent-only policy the binary cannot honour. It MUST NOT print `unknown flag`. **On an agent-capable build**, however, `--yes` remains an **accepted no-op** whenever no agent is *active* — in `--run`/`--test`/`--link` mode, or when the agent is dormant (no provider key) or disabled (`--no-agent`): the feature is present, so the flag is valid; there is simply no active gate to auto-answer. The reversal is scoped to the **feature-not-compiled-in** case only. [S106]
- **Interaction with activation (user ruling, 2026-11-15).** `--yes` does not select a provider or override `--no-agent`. It is inert when the agent is dormant or off; on an agent-free build it remains a hard error as specified above.

- `--yes` auto-answers **consent, never validation.** The pre-flight validator (§17.14.3) runs on every submission regardless of `--yes`; only code that at least parses and type-checks ever reaches the session. `--yes` removes the question, not the correctness floor (§17.14.6).

When `--yes` is active and the agent first wants to write, the REPL MUST present a one-time first-use notice (§17.16) — the autonomy-escalation disclosure, sibling to the §17.8.1 transmit disclosure.

### 0.7 Execution Environment Variables
<!-- coverage: [S93] -->

The `cranelisp` binary reads a small set of **environment variables** that tune execution outside the flag set. This subsection is the **normative home** for the *execution* knobs — the ones that affect how a program is scheduled and run in every invocation mode. They are part of the CLI contract on equal footing with the flags of §0.6, and `user/cli-reference.md` cross-links this table rather than originating the contract.

The execution knobs govern the runtime layer (the backend), so — unlike the REPL-only flags of §0.6 — they apply in **REPL, `--run`, `--link` and `--test`** modes, subject to the linked-executable binding rule in §0.8 (user ruling, 2026-11-15). Each is read **once per process** (no per-evaluation re-read; an in-session `setenv` has no effect on an already-running binary). Both are **semantically invisible**: per `spec/12-runtime.md §12.4.3` (lenient evaluation / observational equivalence), neither changes what a program *computes* — only how the computation is scheduled. [S93]

| Variable | Effect | Default | Scope |
|---|---|---|---|
| `CRANELISP_SPARK_BUDGET=N` | Caps the number of concurrently in-flight lenient-evaluation **sparks** (parallel sub-computations) at `N`. `N=0` makes every spark create-gate take the direct arm ⇒ execution is **fully serial at the runtime layer**. A non-parsing / out-of-range value falls back to the default (it is never an error). | `4 × <worker-pool width>` (a small multiple of `rayon::current_num_threads()`) | Process-global; all modes [S93] |
| `CRANELISP_NO_LENIENT=1` | When set to **exactly** `1`, disables lenient evaluation entirely: nothing is marked sparkable, so evaluation is strictly **serial left-to-right** (the serial baseline — useful for measurement and debugging). Any other value (or unset) leaves lenient evaluation enabled. | unset (lenient evaluation **on**) | Process-global; all modes [S93] |

Both knobs ultimately produce the same user-visible effect — serial execution — but at different layers: `CRANELISP_NO_LENIENT=1` suppresses spark *emission* (no spark is ever created), while `CRANELISP_SPARK_BUDGET=0` suppresses spark *admission* at the runtime gate (sparks are emitted but every gate takes the direct arm). `CRANELISP_NO_LENIENT=1` therefore subsumes `CRANELISP_SPARK_BUDGET=0` for the serial-baseline use; the budget knob additionally allows a *bounded* (non-zero) degree of parallelism. [S93]

**Other `cranelisp` environment variables** have their normative homes elsewhere in this spec or in the language spec; this subsection is the execution-knob home and an index to the rest:

| Variable(s) | Purpose | Normative home |
|---|---|---|
| `NO_COLOR` | Suppress ANSI styling. | §10.1 |
| `CRANELISP_AGENT_PROVIDER`, `CRANELISP_AGENT_MODEL`, `CRANELISP_AGENT_KEY` / `ANTHROPIC_API_KEY`, `CRANELISP_AGENT_STUB_SCRIPT` | Embedded-agent provider/model/key configuration (dev-session, feature-gated). | §17.10.2 |
| `CRANELISP_AGENT_LOG` | Agent activity-log file sink (opt-in, feature-gated). | §17.20.2 |
| `CRANELISP_AGENT_TRACE` | Persistent full-content agent trace file sink (opt-in, feature-gated). | §17.21 |
| `CRANELISP_LIB`, `CRANELISP_PLATFORM_PATH` | Library / platform-DLL search paths. | `spec/08-modules.md §8.11` (+ `user/cli-reference.md` consolidated user-facing home) |

Trace/diagnostic-dump variables (e.g. `CRANELISP_CODEGEN_TRACE`, `CRANELISP_IO_TRACE`, `CRANELISP_SCHEDULER_TRACE`, `CRANELISP_RC_TRACE`, `CRANELISP_GOT_TRACE`, `CRANELISP_MODULE_TRACE`) are **internal developer instrumentation**, not part of the user-facing CLI contract, and are intentionally out of scope here. [S93]

### 0.8 Environment Files and Linked Parameters
<!-- coverage: [Tested] -->

**User rulings, 2026-11-15.** Every environment setting the compiler reads at runtime, including agent settings and diagnostic/runtime switches, can also be supplied by a project `.env` and a user configuration file under `~/.config/cranelisp/`. The precedence is **process environment > project `.env` > user file**. This supply applies consistently across compiler invocation modes and before a setting is used. [Tested+Neg tests/environment_supply::project_file_supplies_repl_switch, tests/environment_supply::process_provider_precedes_both_files, tests/environment_supply::project_provider_precedes_user_file, tests/environment_supply::user_provider_supplies_fallback, tests/environment_supply::empty_process_provider_precedes_files — a project-file switch takes effect in `--run`, `--test` and the REPL, each against a no-file control (the `--run` and `--test` cells are macro-generated in `tests/environment_supply.rs`: `project_file_supplies_run_switch`, `project_file_supplies_test_switch`); a process value beats both files, the project file beats the user file, the user file is the fallback, and an empty process value still wins. The ordering is unit-pinned at src/env_files/tests.rs::process_beats_project_beats_user and src/env_files/tests.rs::an_empty_process_value_still_wins. `--link` supply is under the linked-parameter paragraph below]

Files admit keys starting with `CRANELISP_` plus `NO_COLOR`, `ANTHROPIC_API_KEY` and `OLLAMA_API_BASE_URL`; other keys are ignored. The rule includes internal instrumentation even though §0.7 does not document its individual switches. It does not make compile-time build variables runtime settings. **User ruling, 2026-11-15.** The project file is `.env` in the resolved project root. The user file is `~/.config/cranelisp/env`, relocated to `$XDG_CONFIG_HOME/cranelisp/env` when `XDG_CONFIG_HOME` is set. Both use dotenv syntax. A missing optional file is silent; a malformed or unreadable file is a startup error naming its location. [Tested+Neg tests/environment_supply::admitted_probe_reaches_shell_but_foreign_key_does_not, tests/environment_supply::xdg_file_precedes_home_file, tests/environment_supply::home_file_supplies_without_xdg — an admitted `CRANELISP_` key from `.env` reaches a `/sh` child and a foreign key from the same file does not; `XDG_CONFIG_HOME` relocates the user file and `HOME`'s is ignored, and `HOME`'s is read without it; a malformed or a directory `.env` exits 1 naming the file (and line 2 when malformed) in `--run` and the REPL (macro-generated in `tests/environment_supply.rs`: `malformed_foreign_key_refuses_run`, `malformed_foreign_key_refuses_repl`, `directory_env_refuses_run`, `directory_env_refuses_repl`), and a credential sentinel on another line appears in neither stream. The three named keys and the missing-file silence are unit-pinned at src/env_files/tests.rs::prefix_keys_and_the_three_named_keys_are_admitted, src/env_files/tests.rs::foreign_keys_and_loader_controls_are_not_admitted and src/env_files/tests.rs::a_missing_file_is_silent. No cell observes that a compile-time build variable in a file is not a runtime setting]

Loader controls are read only from the process environment: `CRANELISP_ENV_FILE=<path>` overrides the project file, `CRANELISP_USER_ENV_FILE=<path>` overrides the user file, and `CRANELISP_NO_ENV` disables both files only when set to **exactly** `1`. Any other value (or unset) leaves file loading enabled. A file cannot select its own loader controls. [Tested+Neg tests/environment_supply::project_override_redirects_only_project_file, tests/environment_supply::user_override_redirects_only_user_file, tests/environment_supply::disable_control_reads_neither_file, tests/environment_supply::file_supplied_loader_controls_are_ignored — each override redirects only its own file while the other still supplies; `CRANELISP_NO_ENV=1` reads neither file; `.env` lines setting all three controls neither disable nor redirect, and do not reach a child. That only exactly `1` disables is unit-pinned at src/env_files/tests.rs::no_env_disables_both_files and src/env_files/tests.rs::no_env_values_other_than_exactly_one_leave_loading_enabled; `true`, the empty string, `0`, `01` and a padded ` 1` or `1 ` each leave loading enabled]

**Dotenv dialect (user ruling, 2026-11-15).** Both environment files MUST use the following syntax, accepted from [environment design §2.5](../../design/int/environment.md#25-syntax-unreadable-and-malformed-files):

- Blank lines and lines whose first non-blank character is `#` are ignored.
- An assignment is `KEY=VALUE`, optionally prefixed by `export `. Keys contain only ASCII letters, digits and `_`, and MUST NOT start with a digit. Whitespace around the key and `=` is ignored.
- An unquoted value extends to the end of the line, with trailing whitespace removed; ` #` begins a comment.
- Single-quoted values are literal.
- Double-quoted values may span lines and recognize the escapes `\n`, `\"` and `\\`.
- After a closing quote, only whitespace and an optional `#` comment may follow on that line; no whitespace is required before the `#`.
- Values MUST NOT undergo interpolation: `${NAME}` remains literal text.

[Tested src/env_files/tests.rs::comments_blank_lines_export_and_whitespace, src/env_files/tests.rs::inline_comments_end_unquoted_values, src/env_files/tests.rs::single_quoted_values_are_literal, src/env_files/tests.rs::double_quoted_values_span_lines_with_escapes, src/env_files/tests.rs::interpolation_syntax_stays_literal, src/env_files/tests.rs::crlf_line_endings_are_accepted, src/env_files/tests.rs::a_comment_may_follow_a_closing_quote_without_whitespace — unit; one row per bullet. After a closing quote, a `#` comment is accepted for both quote kinds, with or without whitespace before it]

A non-blank, non-comment line that is not an assignment, an invalid key, an unterminated quote, or text after a closing quote other than the permitted whitespace and comment makes the file malformed. This applies to every line, including assignments to keys that the loader ignores. [Tested+Neg src/env_files/tests.rs::unterminated_quotes_are_located_errors, src/env_files/tests.rs::invalid_keys_are_located_errors, src/env_files/tests.rs::non_assignment_lines_are_located_errors, src/env_files/tests.rs::text_after_a_closing_quote_is_a_located_error — each malformed class is a located error whose message carries no value, on a foreign key and on `ANTHROPIC_API_KEY`; text after a closing quote is malformed for both quote kinds, including after a multi-line double-quoted value; end to end, an unterminated quote on a foreign-key line refuses startup (`malformed_foreign_key_refuses_run`, `malformed_foreign_key_refuses_repl`, above)]

A file value chosen for supply after key admission and precedence MUST cause startup to stop if it contains a NUL byte. The error MUST name the file, line and key, and MUST NOT print the value. A NUL byte in a value that is not chosen for supply does not cause this error. [Tested+Neg tests/environment_supply::credential_with_nul_neg_refuses_without_disclosure_or_panic, tests/environment_supply::credential_without_nul_starts_normally, src/env_files/tests.rs::a_chosen_nul_value_refuses_the_whole_plan_without_its_value, src/env_files/tests.rs::a_nul_value_that_is_never_set_is_not_refused, src/env_files/tests.rs::the_nul_refusal_message_names_the_key_without_its_value — a NUL in a `.env` credential stops startup with a non-zero exit that is not a panic, naming the file and line, with the value absent from both streams; the same credential without the NUL starts. Not refused: a NUL on a foreign key, on a line a later line supersedes, and in a file value a process value outranks. The rendered message names the file, line and key, and carries no part of the value]

Link-time parameters are baked into the executable. Agent settings, including API keys, are REPL-only and MUST NOT be baked into linked programs. A linked program reads its environment only through a platform. **User ruling, 2026-11-15.** Every applicable non-agent `CRANELISP_*` switch effective at `--link` is fixed in the executable; runtime switches are not reread from its launch environment. Compile-only switches need no runtime payload. The linked executable’s worker pool uses the machine’s available core count, rather than `RAYON_NUM_THREADS` from the environment. [Tested+Neg tests/environment_supply::project_file_switch_bakes_for_relocated_run, tests/environment_supply::linked_bytes_exclude_agent_secrets_and_include_runtime_value, tests/environment_supply::linked_spark_counter_fixture_reports_stats_when_armed — a switch set at `--link` takes effect in a run with a cleared environment, and one set only at launch does not, for two modules' switches (macro-generated in `tests/environment_supply.rs`: `link_time_rc_stats_survives_empty_launch`, `link_time_spark_stats_survives_empty_launch`, `launch_only_rc_stats_is_inert`, `launch_only_spark_stats_is_inert`); a `.env` value at link bakes for a relocated run; neither agent key's sentinel is in the executable's bytes while a runtime switch's sentinel is. Capture, install, refusal after a read and the core-count pool are unit-pinned at crates/cranelisp-intrinsics/src/runtime_switches/tests.rs::an_installed_capture_replaces_the_launch_environment, crates/cranelisp-intrinsics/src/runtime_switches/tests.rs::an_install_after_a_read_is_refused and crates/cranelisp-intrinsics/src/runtime_switches/tests.rs::the_installed_pool_uses_the_core_count, and the census at crates/cranelisp-intrinsics/src/runtime_switches/tests.rs::no_environment_read_outside_the_switch_module. That a linked program reads its environment only through a platform is a structural residual: no platform in the suite reads it]
