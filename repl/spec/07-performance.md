> [REPL specification index](index.md)

## 7. Performance Targets

### 7.1 Startup Time
<!-- coverage: [Tested tests/build_confidence::perf_simple_eval_latency_under_2000ms] -->

The REPL MUST start and display a prompt within **500ms** on a modern machine (defined as: Apple M-series or equivalent x86-64, SSD, 8GB+ RAM). This includes loading the prelude.

### 7.2 Expression Evaluation
<!-- coverage: [Tested tests/build_confidence::perf_simple_eval_latency_under_2000ms] -->

A turn MUST wait for modules still loading before it runs. Turn latency is
measured from submitting the input to the next prompt, including that wait,
compilation and evaluation. These cases MUST be measured separately and, in
release builds, MUST meet the following targets:

- A turn that loads no new module: within **50 ms**.
- A turn that loads a new module from the object cache: within **100 ms**.
- A turn that loads a new module from source: within **300 ms**.

Non-normative measurement evidence is recorded in
[the S126 evidence delta §30.1](../../tests/plan/s126-evidence-delta.md#301-turn-latency-for-the-user-to-set-targets-repl-72). The
2000 ms test (`tests/build_confidence.rs::perf_simple_eval_latency_under_2000ms`)
remains a coarse regression guard.

[Tested tests/repl_load_quiescence::s126_declared_child_macro_mem_is_settled_before_code_turn_returns — a code turn runs only after a declared child's load has settled (S126 condition 30)] [S126 — measured, not tested: the three cases are measured in [the S126 evidence delta §30.1](../../tests/plan/s126-evidence-delta.md#301-turn-latency-for-the-user-to-set-targets-repl-72); a cell follows the user's targets]

### 7.3 Prompt Responsiveness
<!-- coverage: [R4 S10] -->

After displaying a result, the next prompt MUST appear within **10ms**. There MUST be no perceptible delay between result display and prompt readiness.

### 7.4 Large Output
<!-- coverage: [Tested tests/build_confidence::repl_large_vec_output_bounded_under_64kb] -->

When displaying large values (e.g., a Vec with 1000 elements), the REPL SHOULD truncate output with an indication of the total size rather than flooding the terminal. The truncation threshold is implementation-defined but SHOULD be configurable.
