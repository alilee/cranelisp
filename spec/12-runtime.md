# 12. Runtime Model

This section defines the abstract runtime semantics of Cranelisp. It specifies observable behavior without prescribing a particular implementation strategy. A conforming implementation MAY use JIT compilation, ahead-of-time compilation, interpretation, or any hybrid approach.

## 12.1 Value Representation
<!-- coverage: [Tested tests/spec_12_runtime::adt_sum_some_alloc_and_match] -->

**The runtime representation of each concrete type is a backend-internal detail; no language-level or ABI-level uniformity across types is required or guaranteed.** Because every value's concrete type is known statically at every code-generation site — a consequence of rank-1 Hindley-Milner (see [§3.10](03-types.md#310-rank-1-hindley-milner)) together with full monomorphisation-from-roots (see [§3.6.3](03-types.md#363-monomorphisation)), made total by the concreteness rule that rejects any residual free type variable in a codegen-reaching position (see [§3.11](03-types.md#311-ambiguous-types)) — the implementation MAY choose each concrete type's runtime representation independently. It MAY use a narrower-than-word encoding (e.g. a packed scalar, a `u16` for a small character type, an `f32`), an unboxed small ADT, or any other layout, provided the **observable semantics** of [§12.3](#123-memory-management) (memory management) and [§12.4](#124-evaluation-order) (evaluation) are preserved. There is no requirement that distinct types share a representation, and there is no guarantee that any particular type is machine-word-sized. Representation is not part of the language definition or any stable ABI — it is chosen per concrete type by the backend.

### 12.1.1 — 12.1.5: Current reference representation (descriptive, not prescriptive)
<!-- coverage: [Tested crates/cranelisp-primitives/src/bool.rs::test_bool_to_string_nonzero_is_true] -->

The layout tables and diagrams in §12.1.1–§12.1.5 below document the **current reference representation** chosen by the present backend: a machine-word (64-bit) encoding for materialised values in which the interpretation of each word depends on its statically-known type. They are **descriptive of the current backend choice, not a normative uniform-word mandate.** A conforming implementation is free to deviate from any of them for any concrete type, subject only to preserving the observable semantics of §12.3 and §12.4. Where other sections of this specification reference these layouts (e.g. the i64 element/field/capture descriptions), read them as describing the current reference representation, not as imposing a uniform-word requirement.

### 12.1.1 Scalar Types
<!-- coverage: [Tested crates/cranelisp-primitives/src/bool.rs::test_bool_to_string_nonzero_is_true] -->

| Type | Representation |
|---|---|
| `Int` | Signed 64-bit two's complement integer |
| `Bool` | `0` for `false`, `1` for `true` (in a 64-bit word) |
| `Float` | IEEE 754 double-precision (64-bit) float, stored as its bit pattern in a 64-bit integer word |

Scalar values are NOT heap-allocated. They require no memory management.

The heap diagrams include the 16-byte `HeapHeader`: `alloc_size` at offset 0 and `rc` at offset 8. Offsets are measured from the allocation base returned as the value pointer. These diagrams describe materialised objects.

### 12.1.2 String
<!-- coverage: [Tested crates/cranelisp-intrinsics/src/heap_string/tests.rs::test_alloc_string_empty] -->

Materialised heap strings are immutable UTF-8 byte sequences:

```
ptr -> [alloc_size: i64 | rc: i64 | length: i64 | bytes: u8...]
       offset 0          offset 8  offset 16     offset 24
```

`length` counts bytes, not characters. The bytes are not null-terminated.

### 12.1.3 Function Values (Closures)
<!-- coverage: [Tested tests/spec_12_runtime::closure_multiple_captures] -->

Materialised function values pair a code pointer with zero or more captures:

```
ptr -> [alloc_size: i64 | rc: i64 | code_ptr: i64 | drop_glue_ptr: i64 | captures...]
       offset 0          offset 8  offset 16       offset 24            offset 32
```

Captures occupy successive 64-bit slots starting at offset 32. The drop-glue pointer describes capture disposal. Non-capturing function values have the same prefix and no captures.

### 12.1.4 Algebraic Data Types
<!-- coverage: [Tested tests/spec_12_runtime::adt_sum_some_alloc_and_match, tests/generic_ctor_tag_threshold::unfit_type_fieldless_values_balance_run, tests/generic_ctor_tag_threshold::fieldless_at_1023_of_fitting_type_does_not_allocate — a constructor with a field is a block, matched and freed; every value of a type whose nullary tags do not fit is a block and balances; a nullary constructor at tag 1,023 of a type that fits allocates nothing] -->

**Nullary constructors** (constructors with no fields) are represented as bare integer tags when all constructors of their sum type are nullary, or when the type also has constructors with fields and every nullary tag fits the inline range ([§C.6.2](appendix-c-nfr.md#c62-allocation-pressure)). The bare-tag cases do not allocate:

```
None  -> 0
Red   -> 0
Green -> 1
Blue  -> 2
```

Tags are assigned sequentially starting from 0 in definition order.

**Data constructors** (constructors with fields) are heap-allocated:

```
ptr -> [alloc_size: i64 | rc: i64 | tag: i64 | field_0: i64 | field_1: i64 | ...]
       offset 0          offset 8  offset 16  offset 24       offset 32
```

- `tag` (offset 16): Integer tag identifying the constructor variant
- `field_0..field_n`: Field values, each stored as an i64

For sum types mixing nullary and data constructors, tags are assigned to ALL constructors (nullary and data) in definition order. If any nullary tag falls outside the inline range, every value of that type is a heap block. A nullary constructor then has the same header and stored tag as a data constructor, with no field slots:

```
ptr -> [alloc_size: i64 | rc: i64 | tag: i64]
       offset 0          offset 8  offset 16
```

This choice does not renumber tags. All-nullary sum types remain bare tags regardless of the inline range.

Example: `(deftype (Option a) None (Some [:a val]))` assigns tag 0 to `None` and tag 1 to `Some`. At runtime, `None` is the bare integer `0`, and `(Some 42)` is a heap pointer to `[alloc_size, rc, 1, 42]`.

### 12.1.5 Vec
<!-- coverage: [Tested tests/spec_12_runtime::vec_of_strings_alloc_drop] -->

Vec is a built-in resizable array type. Its layout is:

```
ptr -> [alloc_size: i64 | rc: i64 | length: i64 | capacity: i64 | data_ptr: i64]
       offset 0          offset 8  offset 16     offset 24        offset 32
```

- `length`: Number of elements currently in the Vec
- `capacity`: Number of elements the data buffer can hold
- `data_ptr`: Pointer to a separate heap-allocated buffer of `capacity * 8` bytes

Elements in the data buffer are stored as contiguous i64 values.

## 12.2 Calling Convention
<!-- coverage: [Tested] -->

### 12.2.1 Direct Calls
<!-- coverage: [Tested tests/spec_04_expressions::application_chained] -->

When calling a known function by name (the common case), the implementation SHOULD use a direct call with the function's declared parameter types. All parameters and return values are i64.

### 12.2.2 Indirect Calls (Closures)
<!-- coverage: [Tested tests/spec_04_expressions::lambda_closure_captures] -->

When calling a function value (closure), the calling convention is:

```
result = call_indirect(code_ptr, [closure_ptr, arg_0, arg_1, ...])
```

The closure pointer is passed as the first argument, allowing the callee to load captured values from it. The remaining arguments follow. The return value is a single i64.

### 12.2.3 Top-Level Functions as Values
<!-- coverage: [Tested tests/spec_04_expressions::named_defn_passed_as_value_to_higher_order_fn] -->

When a top-level function is used as a value (passed as an argument, stored in a data structure), the implementation MUST wrap it in a closure-compatible representation. This typically involves generating a wrapper function with signature `(env_ptr, params...) -> i64` that ignores the environment pointer and calls the real function.

## 12.3 Memory Management
<!-- coverage: [Tested] -->

### 12.3.1 Requirements
<!-- coverage: [S128 — partial: a value the caller owns, passed to a platform function, is freed through the host and counted: tests/spec_10_io::s124_print_balance_literal_run, tests/spec_10_io::s124_print_balance_literal_link, tests/spec_10_io::s124_print_balance_concat_run, tests/spec_10_io::s124_print_balance_concat_link (green from S127 wave 5; defect 1018; S127 evidence delta §19.36, §19.37). The application-scale cell tests/exemplar_ownership_residue_s116::sudoku_warm_serial_solve_retains_nothing reads 0 retained (green from S127 wave 6, once the standard library's test runner left `testing`; S127 evidence delta §19.37, §19.63). A value whose last reference a platform function releases also releases the heap values it holds: tests/s127_platform_adt_boundary::last_owned_parent_with_string_child_released, tests/s127_platform_adt_boundary::last_owned_parent_with_adt_child_released, with the controls tests/s127_platform_adt_boundary::parent_with_heap_child_dropped_in_program and tests/s127_platform_adt_boundary::data_argument_released_by_capture (green from S128 Phase 5; S128 evidence delta, condition 57 and §17). Release at depth: tests/spec_12_runtime::long_list_release_does_not_exhaust_the_stack_run, tests/spec_12_runtime::long_list_release_does_not_exhaust_the_stack_link, tests/spec_12_runtime::left_deep_tree_release_does_not_exhaust_the_stack_run, tests/spec_12_runtime::mutually_recursive_value_release_does_not_exhaust_the_stack_run, tests/spec_12_runtime::closure_chain_release_does_not_exhaust_the_stack_run, tests/spec_12_runtime::closure_chain_release_does_not_exhaust_the_stack_link, tests/spec_12_runtime::vec_nested_value_release_does_not_exhaust_the_stack_run, tests/spec_12_runtime::long_string_list_release_is_balanced_run, tests/spec_12_runtime::unforced_bind_chain_release_does_not_exhaust_the_stack_run, tests/spec_12_runtime::unforced_bind_chain_release_does_not_exhaust_the_stack_link, tests/spec_12_runtime::forced_bind_chain_does_not_exhaust_the_stack_run and tests/spec_12_runtime::unforced_continuation_deep_bind_chain_release_does_not_exhaust_the_stack_run release every shape of S130 evidence delta §6.2 to 10^6 levels, the string list balanced (green from S130 wave 1, row DG-1). Tested tests/spec_12_runtime::string_literal_alloc_drop_balanced, tests/shadowed_param_reach_stale_rc_dec::binder_rename_must_not_change_rc_counters, tests/same_form_rebinding::tail_transfer_releases_the_displaced_same_name_binder_run_and_link, tests/par_cont_capture_consuming_use::par_continuation_heap_capture_survives_consuming_uses] -->

A conforming implementation MUST satisfy the following:

1. Heap-allocated values (strings, closures, data constructors, Vecs) MUST be freed when they are no longer reachable from any live binding or data structure. [Tested tests/spec_12_runtime::string_literal_alloc_drop_balanced, tests/nullary_arm_beside_boxed_arm_0917::nullary_arm_beside_boxed_arm_frees_its_loop_under_run, tests/spec_10_io::platform_pure_let_bound_bind_operand_balances, tests/spec_10_io::platform_pure_unused_heap_binding_beside_bind_balances, tests/spec_10_io::platform_pure_string_reused_node_yields_payload_to_each_force_and_balances, tests/spec_10_io::platform_effect_unforced_discard_balances, tests/spec_10_io::functor_io_instance_calls_balance_against_inline_bind, tests/spec_10_io::unrun_bind_over_heap_payload_pure_discard_balances] [Tested tests/exemplar_ownership_residue_s116.rs::sudoku_warm_serial_solve_retains_nothing, tests/exemplar_ownership_residue_s116.rs::warm_cache_hit_control_carries_no_ambient_residual — a warm serial solve retains nothing, against a control (green from S127 wave 6; defect 1018; S127 evidence delta §19.63)]
2. Freed memory MUST NOT be accessed after deallocation. [Tested tests/spec_12_runtime::string_literal_alloc_drop_balanced, tests/shadowed_param_reach_stale_rc_dec::shadowed_param_binder_safety_matrix_run_and_link_agree, tests/shadowed_param_reach_stale_rc_dec::shadowed_fresh_rhs_binder_rc_balance_matches_ownership_off, tests/shadowed_param_reach_stale_rc_dec::renamed_fresh_rhs_binder_control_safety_matrix_green, tests/string_primitive_value_discharge::str_len_as_function_value_releases_its_argument_once]
3. The user MUST NOT need to manage memory manually — allocation and deallocation are entirely the implementation's responsibility. [Tested tests/spec_12_runtime::string_literal_alloc_drop_balanced]

The exact-balance escape, superseded-value and transitive-capture evidence is
mapped in [PLAN.md, S122 W3c reconciliation](../tests/plan/PLAN.md#s122--w3c-traceability-reconciliation-0766--0771).
[Tested tests/rc_escape_release_0763::curried_local_closure_escaping_its_frame_balances,
tests/adt_wrapped_supersede_leak_0720::adt_wrapped_supersede_residue_does_not_scale_with_n,
tests/capture_drop_glue_strands_nested_heap_0760::nested_adt_chain_past_glue_depth_limit_does_not_leak]

### 12.3.2 Implementation Freedom
<!-- coverage: [Tested crates/cranelisp-intrinsics/src/alloc/tests.rs::test_live_allocs_tracking] -->

The implementation MAY use any memory management strategy:

- **Reference counting**: Insert increment/decrement operations at binding and scope-exit points. Note: since all values in Cranelisp are immutable, reference cycles cannot form, so reference counting is sufficient for correctness.
- **Tracing garbage collection**: Periodically trace live references from roots.
- **Region-based allocation**: Group allocations by lifetime.
- **Hybrid approaches**: Any combination of the above.

### 12.3.3 Vec Copy-on-Write
<!-- coverage: [Tested+Neg tests/robust_primitive_results::s126_vset_some_pure_run, tests/robust_primitive_results::s126_vset_some_pure_link, tests/robust_primitive_results::s126_vset_some_pure_repl, tests/robust_primitive_results::s126_vset_some_unique_value, tests/robust_primitive_results::s126_vset_none_shared_run, tests/robust_primitive_results::s126_vset_shared_none_balance, tests/robust_primitive_results::s126_vset_linear_reuse_and_copy_control, tests/spec_12_runtime::vec_set_cow_preserves_original — a successful update leaves another holder's vector unchanged and a unique one correct; `None` for −1, the length and past it; in-place reuse is invisible and its copying twin is detected] -->

A successful `primitives/vec-set` returns `Some` of the updated Vec; an index below zero or at least the vector length returns `None`. Its type is `(Fn [(Vec a) Int a] (Option (Vec a)))`. The implementation MAY optimize by mutating the backing storage in place when the Vec has a single owner. This is semantically invisible — the caller observes pure functional behavior regardless.

## 12.4 Evaluation Order
<!-- coverage: [S124 — rollup / partial; was Tested (evidence delta §14.14, row 78)] -->

### 12.4.1 Strict Evaluation
<!-- coverage: [Tested tests/spec_04_expressions::application_chained] -->

Cranelisp uses **strict (eager) evaluation**. All sub-expressions are fully evaluated before their results are used. Specifically:

- Function arguments are evaluated left-to-right before the function body executes.
- `let` bindings are evaluated left-to-right.
- Both branches of `if` exist but only the selected branch is evaluated.
- `match` arms are tested top-to-bottom; only the first matching arm's body is evaluated.

The left-to-right ordering of `let` bindings and function arguments is the **observable** evaluation order: it is the order that constrains effect sequencing, and a conforming implementation MUST *behave as if* it holds. Because cranelisp arguments and binding values are pure — effects are sequenced through `IO`/`primitives/bind` (see [§10.12](10-io.md#1012-automatic-io-scheduling)), never through raw argument or binding evaluation — the order in which *independent* pure sub-expressions are actually evaluated is unobservable. An implementation MAY therefore evaluate them concurrently or out of order under the lenient permission of [§12.4.3](#1243-lenient-evaluation) without weakening this left-to-right guarantee. [S124 — partial; was S92 (evidence delta §14.14, row 80)]

### 12.4.2 Lazy Sequences
<!-- coverage: [Tested tests/spec_12_runtime::lazy_stream_take_from_infinite_terminates_with_demanded_element, tests/spec_12_runtime::lazy_stream_construction_does_not_force_tail — S124 re-judgment: retains core lazy-ADT behavior (evidence delta §14.14, row 81)] -->

User or library ADTs can provide lazy sequences through thunks (zero-argument closures), as the illustrative `Seq` in §4.11 does. The language does not require a `Seq` type. Laziness is explicit and user-controlled — it is NOT a property of the evaluation model itself.

### 12.4.3 Lenient Evaluation
<!-- coverage: [Tested tests/spec_12_runtime::lenient_no_lenient_env_var_preserves_correctness, tests/spec_12_runtime::apply_arg_single_expensive_preserves_result_parity, tests/trace::trace_records_every_call_of_spark_admitted_callee, tests/trace::s124_1038_untraced_sparks_control, tests/spec_12_runtime::apply_arg_non_panicking_twins_spawn, tests/concurrency_spark::dependent_spark_non_panicking_twin_spawns — parity with serial evaluation and the spark arm reached; no cell remains for the retired panic policy, and the failure-value sentence states no observable of its own] -->

Except within the strict dynamic extent of a trace ([§4.12.2](04-expressions.md#4122-semantics)), an implementation MUST evaluate independent `let` bindings in parallel where a cost heuristic determines it is beneficial, and MAY likewise evaluate independent arguments of a function application in parallel under the same heuristic. This is called **lenient evaluation**. Because all binding expressions in a `let` and all argument expressions in an application are pure (effects are sequenced through `IO`/`primitives/bind`, never through raw binding or argument evaluation — see [§10.12](10-io.md#1012-automatic-io-scheduling)), evaluating independent sub-expressions concurrently produces the same result as sequential left-to-right evaluation — the non-determinism in evaluation order is not observable. The permission is granted precisely *because* it is unobservable: a conforming implementation that evaluates everything sequentially left-to-right also conforms. [S124 — partial / changed permission; was S92 (evidence delta §14.14, row 83)]

A `let` binding is independent if its free variables do not include any name bound earlier in the same `let` block. An apply-argument is independent when its evaluation cannot observe the result of evaluating any sibling argument; because arguments are pure, sibling arguments of an application are always mutually independent in this sense. In both cases the implementation MUST apply a cost heuristic to avoid parallelizing trivially cheap sub-expressions (e.g., arithmetic operations, variable references); only sub-expressions whose estimated cost exceeds the heuristic threshold, and only when at least two such candidates are present, are eligible for parallel evaluation. [S124 — partial; was S92 (evidence delta §14.14, row 84)]

Lenient evaluation is semantically transparent — programs MUST NOT depend on whether any particular binding or argument is parallelized. An implementation MAY provide an opt-out mechanism (e.g., an environment variable) for debugging purposes.

Failure values are ordinary results under the error model of §12.7; parallel scheduling does not introduce a runtime-panic category.

Detached execution and cancellation retain their timing and value semantics (§10.12.7–§10.12.9).

### 12.4.4 Structured Control Combinators and Cancellation
<!-- coverage: [Uncovered S122] -->

The language provides `primitives/select`, `primitives/sleep` and **structured cancellation** ([§10.12.9](10-io.md#10129-structured-cancellation)). The library derivations `race` and `timeout` illustrate their composition ([§10.12.8](10-io.md#10128-structured-control-combinators--race--select--timeout)). This subsection pins the core operations' **typing** and **runtime semantics**; §10.12.8–§10.12.10 state the user-observable contract.

**They are ordinary typed functions, not special forms and not platform effects.** Each combinator is a normal value with a normal type; it takes `IO` value(s) and returns a new `IO` value. Because an `IO a` is already a lazy *description* of an effect (§10.1–§10.3), no special evaluation rule is needed: the combinators compose opaque IO values that the runtime executes. They are **not** GOT-dispatched platform effects — the core control operations are runtime-provided, and a platform DLL never sees that composition (§12.8); this keeps the platform boundary thin even for the explicit surface. `race` is library composition over `select`, as described in §10.12.8. Their indicative types:

```
sleep   : Int -> IO Int
race    : forall a.   IO a -> IO a -> IO a
select  : forall a.   Vec (IO a) -> IO a
timeout : forall a.   Int -> IO a -> IO (Option a)
```

`race`/`select` are homogeneous: the competing branches share one result type `a`, and the combinator returns that `a` (the winner's value). A program that must distinguish *which* branch won encodes the discriminant in `a` (§10.12.8 item 3). `timeout` wraps the result in `Option` to carry the timer-fired outcome (`None`).

**Collection and duration units.** `select` takes a `Vec (IO a)` — the `[..]` literal of §10.12.8 is a `Vec`, not the `Nil`/`Cons` `List` ADT. Durations are plain `Int` **milliseconds**: `sleep : Int -> IO Int` parks for the given number of milliseconds and resumes with `0`, and `timeout`'s deadline is likewise an `Int` count of milliseconds (§10.12.8 "Duration unit"). The language has no dedicated `Duration` type. The signature remains `Vec (IO a) -> IO a`. Empty input never completes and remains cancellable by its enclosing context (§10.12.8).

**Construction is pure; the composed effect runs at the trampoline.** Applying a combinator builds an IO value and runs nothing — consistent with the laziness of `IO` everywhere (§10.3). The concurrent composition executes only when the resulting `IO` is sequenced into the program's effect (via `primitives/bind`) and reaches the trampoline, which executes the composition by running the branches concurrently on the same execution substrate as automatic parallel composition (§10.12.5, §10.12.6) and resolving to the winner. The mechanism is implementation-internal and not prescribed (§10.12.5): a conforming implementation maps `race`/`select` onto its substrate's first-completion primitive and the library `timeout` derives its behavior by selecting between a tagged effect and a tagged timer (§10.12.8).

**Cancellation follows the program's effect structure — it is not a user primitive.** There is no `cancel` function and no user-installable cancellation handler. An in-flight effect is cancelled exactly when the cancellation context it executes in is cancelled ([§10.12.9](10-io.md#10129-structured-cancellation)): because its `primitives/select` branch loses or because an enclosing context is cancelled. Library `race` and `timeout` inherit these rules from their `select` composition. This includes every detached strand launched within that context ([§10.12.7](10-io.md#10127-launch-and-continue-detached-effects) item 5), independent of whether the runtime ran a given eligible effect detached, inline or on a worker. Function return and normal completion cancel nothing. The runtime realises cancellation by **dropping the in-flight effect's future**; that drop is what discharges the §10.12.9 obligations:

1. **Resource release on drop.** Dropping a cancelled effect's future MUST release every resource it held: an acquired resource-capacity **permit** (§10.12.4.1) returns to its token pool, and any registered reactor interest (an fd-readiness wait, a timer) is deregistered. This is the runtime obligation underneath §10.12.9 item 1 — a permit freed by cancellation MUST become claimable by an effect parked on that token, and a cancelled effect parked *awaiting* a permit MUST be removed from the pool's wait queue so it cannot strand a later release. Cancellation under volume (a long-running server cancelling per-request work) MUST NOT leak permits or reactor registrations.
2. **No completion side-effect; no fault.** A dropped effect does not run to its completion side-effect (§10.12.9 item 2); cancellation is silent at the value level (§10.12.9 item 3). Side-effects already performed before the drop point are **not** rolled back.
3. **Drop glue runs.** The cancelled computation's live heap values are released through ordinary drop glue (§12.7) as its future is dropped; reference counts are decremented exactly as on normal completion (§10.12.9 item 4).

**Interaction with the sequential-equivalence guarantee.** Cancellation is the **explicit-control** half of the concurrency model, the peer of the detached strand (§10.12.7). It is deliberately **outside** the §12.4.3 structured-join guarantee: a cancelled branch produces no value to join and no completion side-effect, so the set of effects a `race`/`timeout` performs is not the same as running every branch to completion sequentially. This is the program's explicit choice (the whole point of the combinator) and does not weaken the inferred half — the auto-IO scheduling of §10.12.1–§10.12.5 remains observationally identical to sequential execution.

## 12.5 Tail Call Optimization
<!-- coverage: [Tested+Neg tests/spec_12_runtime.rs::tco_deep_countdown, tests/spec_12_runtime.rs::tco_match_tail_position, tests/spec_12_runtime.rs::tco_accumulator, tests/spec_12_runtime.rs::tco_let_body_tail_position, tests/spec_12_runtime.rs::tco_non_tail_recursion_unchanged — S124 re-judgment: retains selected tails / partial total (evidence delta §14.14, row 85)] -->

Implementations MUST optimize self-recursive tail calls into loops (no stack frame is consumed per recursive call). This is a structural guarantee, not a heuristic: every self-recursive call in tail position is compiled to a jump back to the function's entry, so unbounded self-recursion in tail position runs in constant stack space and MUST NOT stack-overflow. A tail call is a function call in tail position — the last operation before the function returns.

Tail position is defined recursively:
- The body of a function is in tail position
- In `(if c t e)`: both `t` and `e` are in tail position if the `if` is
- In `(let [bindings] body)`: `body` is in tail position if the `let` is
- Library macro calls have the tail positions of their expanded core forms; `do` has no independent tail-position rule.
- In `(match scrut [p1 b1 p2 b2 ...])`: each `b_i` is in tail position if the `match` is
- Arguments to function calls are NOT in tail position
- Conditions in `if` are NOT in tail position
- Binding values in `let` are NOT in tail position

Implementation-defined: Whether mutual recursion, lambda self-recursion, or constrained polymorphic self-recursion are optimized.

**Interaction with launch-and-continue.** A tail-recursive loop that **launches** an effect and then recurses — the canonical accept loop `(primitives/bind (handle-conn conn) (fn [_] (serve listener)))`, where `handle-conn` is launched-and-not-joined ([§10.12.7](10-io.md#10127-launch-and-continue-detached-effects)) — MUST run in constant stack space under the iterative IO execution rule (§10.8.2). Detaching an effect does **not** push a frame: the loop runs in constant stack space regardless of how many handlers it launches. Consequently an unbounded accept loop launching unbounded handlers does not grow the stack; the bound on outstanding work is the in-flight admission **degree** ([§10.12.4.2](10-io.md#101242-admission-degree--program-chosen-throttle)), not the stack depth. [S124 — no dedicated depth discriminator; was S96 (evidence delta §14.14, row 86)]

## 12.6 Entry Point
<!-- coverage: [Tested+Neg tests/spec_10_io.rs::batch_main_pure_int_return_is_rejected, tests/spec_10_io.rs::main_returning_io_string_exits_zero_run_and_linked] -->

In batch mode, a program MUST define a function named `main` with no parameters that returns `IO _` (IO of any type). Execution begins by calling `main` and the program's exit code is the integer value inside the resulting `IO Int` (or 0 for non-integer IO results).

```clojure
(defn main []
  (print "hello"))   ; print returns IO Int
```

This rule does not apply under `--test`, which neither requires nor calls `main`; a `main` that is present compiles as an ordinary definition ([REPL §0.2.2](../repl/spec/00-cli-invocation.md#022-test-mode---test-s122)). [S122]

## 12.7 Error Model
<!-- coverage: [S126 — partial rollup: float division by zero (§12.7.3) has no cell; §12.7.6 and §12.7.8 are statements with no cell; see the subsections] -->

Operation failures are represented by values and types. Every primitive offered by the language MUST be robust: an operation's failure MUST NOT crash the process and MUST be reported through its type. Runtime panics are not a language category. Compile-time errors remain distinct (§12.7.1); resource exhaustion and compiler/runtime defects are governed by §12.7.5 and §12.7.8.

Authority: [S125-Q12](appendix-d-open-questions.md#s125-q12-what-happens-when-a-macro-clause-raises-an-otherwise-unspecified-hardware-trap), user ruling of 2026-11-28; wrapping arithmetic is further settled by the 2026-11-29 ruling recorded in §12.7.3.

### 12.7.1 Compile-Time Errors
<!-- coverage: [Tested] -->

The following are compile-time errors:

- Parse errors (malformed syntax) [Tested tests/repl_negative::parse_error_stray_close]
- Type errors (unification failure, arity mismatch) [Tested tests/repl_negative::type_error_arg_mismatch]
- Unbound variable references [Tested tests/repl_negative::unbound_bare_symbol_error]
- Ambiguous name resolution [Tested tests/spec_06_pattern_matching::contested_bare_pattern_indeterminate_scrutinee_poisoned_neg]
- Macro expansion errors (non-Sexp return type, expansion limit exceeded) [Tested tests/spec_09_macros::macro_body_non_sexp_int_rejected_neg, tests/spec_09_macros::neg_macro_expansion_depth_limit_exceeded]

**User ruling, 2026-11-15.** A call to a symbol left broken by a redefinition MUST be refused at compile time, before the call executes. This does not authorize creating broken symbols where the guarded-publication rules of REPL §18 prohibit them.

### 12.7.2 Runtime Panics
<!-- coverage: [Tested tests/spec_12_runtime::removed_catch_runtime_error_is_unbound_in_every_mode — `catch-runtime-error` is unbound in every mode. The absence of a panic mechanism is held by §12.7.2.1's robust results and §12.7.7] -->

The language has no runtime-panic reporting, termination or recovery mechanism. Robust operations return their success or failure as values under §12.7. The former process-ending panic contract does not apply in the REPL, batch execution, linked executables, test children or macro expansion.

`catch-runtime-error` is not offered.

#### 12.7.2.1 Panic Sources
<!-- coverage: [Tested+Neg tests/robust_primitive_results::s126_div_direct_run, tests/robust_primitive_results::s126_div_value_link, tests/robust_primitive_results::s126_div_partial_repl, tests/robust_primitive_results::s126_vget_int_direct_run, tests/robust_primitive_results::s126_vget_string_direct_link, tests/robust_primitive_results::s126_vget_nullary_value_repl, tests/robust_primitive_results::s126_vget_string_some_balance, tests/robust_primitive_results::s126_vget_string_none_balance, tests/robust_primitive_results::s126_vset_none_unique_run, tests/robust_primitive_results::s126_vset_none_shared_link, tests/robust_primitive_results::s126_vset_shared_none_balance, tests/spec_12_runtime::vec_set_in_range_index_writes_without_panic_neg — each interface's `Some` and `None` arms by direct call, value and partial application in every mode, with marginal balance; empty `select`: §10.12.8; stack exhaustion: §12.7.5] -->

The robust primitive interfaces are:

| Primitive | Type | Result |
|---|---|---|
| `primitives/div-i64` | `(Fn [Int Int] (Option Int))` | `None` for a zero divisor or `Int.MIN / -1`; otherwise `Some` of the quotient truncated toward zero (§12.7.3). |
| `primitives/vec-get` | `(Fn [(Vec a) Int] (Option a))` | `Some` of the indexed element; `None` for an index below zero or at least the vector length. |
| `primitives/vec-set` | `(Fn [(Vec a) Int a] (Option (Vec a)))` | `Some` of the updated vector; `None` for an index below zero or at least the vector length. Failure does not return the original vector. The update is pure (§12.3.3). |

Empty `select` never completes and remains cancellable (§10.12.8). A generated match safety net is not required (§6.5.3). Stack exhaustion is governed by §12.7.5.

#### 12.7.2.2 Conditions That Are NOT Panics
<!-- coverage: [Tested tests/spec_12_runtime::integer_overflow_wraps_silently, tests/spec_appendix_a_builtins::primitive_parse_int_valid] -->

Defined arithmetic results and typed failure values follow §12.7.3. Invalid input to `parse-int` returns `None`. Platform-operation results are the platform designer's responsibility (§12.7.6).

### 12.7.3 Arithmetic Policy
<!-- coverage: [S126 — partial. Tested+Neg tests/robust_primitive_results::s126_div_direct_run, tests/robust_primitive_results::s126_div_direct_link, tests/robust_primitive_results::s126_div_direct_repl, tests/robust_primitive_results::s126_checked_quot_is_unbound_run, tests/robust_primitive_results::s126_checked_quot_is_unbound_link, tests/robust_primitive_results::s126_checked_quot_is_unbound_repl, tests/spec_12_runtime::integer_overflow_wraps_silently, tests/spec_12_runtime::integer_underflow_wraps_silently — truncation toward zero, `None` for a zero divisor and `Int.MIN / -1`, no `checked-quot`, wrapping addition and subtraction. tests/spec_12_runtime::s126_float_division_zero_ieee_all_modes — float division by zero gives `Inf`, `-Inf` with a negative-zero divisor, and `NaN`, from literals and from parameters, in every mode] -->

Primitive operations follow the behavior of the corresponding Cranelift operation (equivalently x86-64), unless it would fault; faulting cases MUST be reported through the result type. This behavior does not vary by target. Additional checks are the caller’s responsibility when required.

- **Integer addition, subtraction and multiplication** (`add-i64`, `sub-i64`, `mul-i64`) retain type `(Fn [Int Int] Int)` and use two's complement wrapping. Wrapping is defined behavior, not failure (user ruling, 2026-11-29). `Int` is signed 64-bit two's complement (§12.1.1).
- **Integer division.** `primitives/div-i64 : (Fn [Int Int] (Option Int))` follows §12.7.2.1. Both a zero divisor and `Int.MIN / -1` return `None`; every successful quotient truncates toward zero. There is no `primitives/checked-quot` entry.
- **Float arithmetic** follows IEEE 754 semantics throughout. Division by zero produces `Inf`, `-Inf` or `NaN` according to the operands.

### 12.7.4 REPL vs Batch Error Behavior
<!-- coverage: [Uncovered S126 — a statement with no observable of its own: the typed-failure model applies in every mode, held by §12.7.2.1's cells in Run, Link and the REPL] -->

The typed-failure model of §12.7 applies in every execution mode. There is no separate panic outcome for any mode.

#### 12.7.4.1 REPL Mode
<!-- coverage: [Uncovered S126 — a statement with no observable of its own: a typed failure displays as any value (REPL §1); §12.7.2.1's REPL cells hold it] -->

A primitive's typed failure is an ordinary result. The REPL displays values under [REPL §1](../repl/spec/01-display-format.md); compiler and command errors follow [REPL §5](../repl/spec/05-error-presentation.md). Exhaustion and defects follow §12.7.5 and §12.7.8.

#### 12.7.4.2 Batch Mode
<!-- coverage: [Tested tests/spec_12_runtime::clean_program_produces_no_error_in_run_mode — batch and linked execution share the robust contracts, held by §12.7.2.1's Run and Link cells] -->

Batch and linked execution use the same robust primitive contracts as the REPL. Exhaustion and defects follow §12.7.5 and §12.7.8.

### 12.7.5 Error Message Format
<!-- coverage: [S126 — partial. Stack exhaustion and failed allocation: Tested+Neg tests/spec_12_runtime::s125_stack_exhaustion_run_reports_stack_exhausted, tests/spec_12_runtime::s125_stack_exhaustion_repl_reports_stack_exhausted, tests/spec_12_runtime::s125_stack_exhaustion_macro_clause_reports_stack_exhausted, tests/spec_12_runtime::s125_stack_exhaustion_link_reports_stack_exhausted, tests/spec_12_runtime::s125_stack_exhaustion_after_platform_print_reports_stack_exhausted, tests/process_resource_failures::s126_allocation_failure_run_names_cause, tests/process_resource_failures::s126_allocation_failure_link_names_cause — one cause line, a signal or non-zero ending, and no report from tests/spec_12_runtime::s125_stack_exhaustion_shallow_control_completes_in_every_mode; aarch64 Linux only (S126 evidence delta §16.4). The deadlock paragraph is not built: ACT-1118] -->

On stack exhaustion or failed allocation, the implementation SHOULD emit a one-line diagnostic naming the cause, where the platform permits, at no cost to execution that does not fail. An operating-system out-of-memory kill, such as Linux overcommit followed by `SIGKILL`, is a limit where no diagnostic can be emitted. This is not a runtime panic and does not create a general graceful-crash guarantee.

The diagnostic names the cause on stderr; no exact wording is required. The process may end by signal or non-zero exit status, with no recovery guarantee. The SHOULD applies in whichever execution modes a mechanism meeting the zero-runtime-cost bound reaches; it does not require adding runtime work to cover further modes. For processor exceptions, only mechanisms with zero runtime cost on execution that does not fail are required. Failed allocation may end by signal; a null allocation does not require recovery.

When nothing can make progress — no runnable strand, no pending IO and no armed timer — the runtime SHOULD, where the platform permits and at no cost to non-stalled execution, exit with a one-line deadlock diagnostic. Its text names the cause on stderr, and its ending follows the same signal-or-non-zero-status rule.

### 12.7.6 Interaction with IO Model
<!-- coverage: [Uncovered S126 — a statement with no observable. The dispatch-fault cells of tests/platform_errors are a safety fence on process lifecycle §1.8, not evidence for this subsection] -->

Graceful failure in platform code is the platform designer's responsibility. The pure language assumes it and does not guard against platform failure. A platform's result type carries its own failure policy.

The reference implementation's dispatch-fault report is implementation behavior, not a language reporting, exit or recovery requirement.

### 12.7.7 No User-Exposed Panic Mechanism
<!-- coverage: [Tested+Neg tests/robust_primitive_results::s126_no_raise_names_run, tests/robust_primitive_results::s126_no_raise_names_link, tests/robust_primitive_results::s126_no_raise_names_repl — `panic`, `error`, `throw` and `raise` are unbound without a prelude in every mode] -->

There is no `panic`, `error`, `throw` or `raise` special form or function available to user code. Programs signal operation failures through values and types, for example `Option` or `Result` (§3.2), under §12.7.

### 12.7.8 Implementation Requirements
<!-- coverage: [Uncovered S126 — a permission and a future requirement, with no observable] -->

A compiler or runtime defect MAY end the process on its signal, without a language reporting or recovery guarantee. This includes otherwise unspecified hardware traps in compiled macro clauses.

No unchecked primitives are offered now. Primitives named `unchecked-…`, permitting undefined behavior including a crash to the operating system, are a future requirement for use cases demanding the last few cycles. Selecting them places responsibility on the programmer. A warning on every function from which one is reachable through its calls is a future requirement together with those primitives. Recursion alone does not trigger that future warning.

### 12.7.9 Supervised Detached Strands
<!-- coverage: [Uncovered S126 — a statement of the error model with no observable of its own; draining and cancellation: §10.12.7–§10.12.9] -->

Detached strands use the same error model as other execution (§12.7). A handler represents expected operation failure through values. Cancellation and normal-completion draining retain their contracts in §10.12.7–§10.12.9; there is no detached-strand runtime-panic outcome.

## 12.8 Platform ABI
<!-- coverage: [Tested tests/platform_errors::platform_manifest_not_found_carries_dll_path, tests/platform_errors::platform_dll_resolves_on_current_platform — loading and discovery, the refusal and the positive path. The ownership sentence takes the witnesses of spec/10-io.md §10.10.3 and the `IO` return those of §10.10.2] -->

Platform functions (loaded via `(platform name)`) follow the ownership requirements in [§10.10.3](10-io.md#10103-ownership). The calling convention, value encodings and host callbacks are implementation-defined under [§10.10.4](10-io.md#10104-implementation-defined-details); this implementation defines them in [the platform contract](../design/arch/platform-interface.md).

Platform DLLs are discovered via the platform DLL search order defined in §8.11.3. Every platform function MUST return `IO _` — unconditionally, because the compiler cannot verify the purity of foreign native code and must trust the declared signature (see §[8.9.3](08-modules.md#893-platform-modules) for the soundness rationale).

## 12.9 Value Display Format
<!-- coverage: [S124 — insufficient former witness; was Tested tests/repl_introspection::display_int_result (evidence delta §14.14, row 89)] -->

This section defines the **canonical value display format** — the standard string representation of Cranelisp values. This format is used by the REPL for displaying expression results and by the `trace` special form for formatting traced arguments and return values. It is compiler-provided and independent of library `Display` traits and `show` methods; a library chooses its own string-conversion behavior.

### 12.9.1 Format by Type
<!-- coverage: [Tested tests/repl_introspection::display_int_result, tests/spec_10_io.rs::repl_pure_int_result_prints_io_notice_then_payload, tests/repl_introspection::s124_markers_closure_display, tests/repl_introspection::s124_markers_nested_io_display, tests/opaque_io::s125_io5_box_display, crates/cranelisp-intrinsics/src/trace_format/tests.rs::descriptor_fn, crates/cranelisp-intrinsics/src/trace_format/tests.rs::descriptor_io, crates/cranelisp-backend/src/compiler/trace_codegen/tests.rs::an_io_value_bakes_the_io_marker — the markers at the REPL; in trace output the marker rows are module evidence, and the composed cell is C-TRACE-MARK (S126 evidence delta, condition 26)] -->

Each type has a defined display representation:

| Type | Format | Examples |
|---|---|---|
| `Int` | Decimal integer, with leading `-` for negative | `42`, `-7`, `0` |
| `Bool` | `true` or `false` | `true`, `false` |
| `Float` | Decimal float, with leading `-` for negative. Trailing `.0` MUST be included for whole numbers to distinguish from Int. | `3.14`, `-0.5`, `1.0` |
| `String` | The string contents surrounded by double quotes, with escape sequences for special characters (`\"`, `\\`, `\n`, `\t`) | `"hello"`, `"line1\nline2"` |
| Nullary ADT constructor | `Type.Constructor` using dot notation | `Color.Red`, `Option.None` |
| Data ADT constructor | `(Type.Constructor field1 field2 ...)` — constructor in dot notation, fields formatted recursively, space-separated, wrapped in parentheses | `(Option.Some 42)`, `(Cons 1 (Cons 2 Nil))` |
| `Vec` | `[elem1, elem2, ...]` — elements formatted recursively, comma-separated | `[1, 2, 3]`, `["a", "b"]` |
| Closure / function value | `#closure` | `#closure` |
| `IO` | An IO value nested inside a displayed value shows as `#io`. A top-level REPL IO expression is executed and its payload displayed under the payload's type ([REPL §1.2.1](../repl/spec/01-display-format.md#121-io-expression-results)). | `(Box #io)` for an IO value inside `Box` |
| `Trace` | Displayed as the ADT value | `(Trace.TraceCall ...)` |

`#io` and `#closure` are display-only markers, rejected by the reader under [§1.6](01-lexical.md#16-reader-macros).

### 12.9.2 Qualified Names in Display
<!-- coverage: [Tested tests/repl_introspection::display_int_result] -->

Constructor names in display output MUST use the `Type.Constructor` dot notation without module qualification of the type name. Field values are formatted recursively using this same format.

When the display format is used in a context that includes a type prefix (e.g., REPL output), the type prefix carries the module qualification. The value portion uses bare `Type.Constructor` names:

```
:(user/Option primitives/Int) (Option.Some 42)
```

Here the type prefix is `(user/Option primitives/Int)` and the value display is `(Option.Some 42)`.

### 12.9.3 Elision
<!-- coverage: [S124 — mismatch; was Tested tests/repl_introspection::display_int_result (evidence delta §14.14, row 90)] -->

Implementations SHOULD truncate displayed values that exceed a reasonable size to keep output manageable and trace overhead bounded. Specifically:

- **Vec**: When a Vec contains more than an implementation-defined threshold of elements (SHOULD default to approximately 10), the display SHOULD truncate with an ellipsis indicator: `[1, 2, 3, ... (997 more)]`.
- **Nesting depth** (including user/library ADTs such as `List`): When ADT values are nested beyond an implementation-defined depth threshold (SHOULD default to approximately 4 levels), inner values SHOULD be replaced with `...`.
- **String length**: When a string value exceeds an implementation-defined character threshold, the display SHOULD truncate: `"very long str..."`.

Elision is purely a display concern — it does not affect the actual value. The elision thresholds are implementation-defined; the examples above are illustrative, not normative.

Elision applies uniformly: the same rules apply to REPL output, trace parameter/result formatting, and any other use of the canonical value display format.

### 12.9.4 Relationship to REPL Output
<!-- coverage: [Tested tests/repl_introspection::display_int_result] -->

The REPL displays expression results using the format `:QualifiedType value` where `value` follows this canonical display format. See the REPL experience specification for the full REPL output format including type prefixes, definition feedback, and related symbol display.

### 12.9.5 Relationship to Trace
<!-- coverage: [Tested tests/spec_04_expressions::trace_returns_trace_type] -->

The `trace` special form (see [Section 4.12](04-expressions.md#412-trace-expression)) captures function arguments and return values as strings using this canonical display format. The `params` and `result` fields of the `TraceCall` constructor contain formatted value strings conforming to this section.
