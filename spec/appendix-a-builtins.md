# Appendix A: Builtin Reference (Non-Normative)

> **This appendix is non-normative.** It documents the reference implementation's compiler-seeded types and primitive functions. Sections A.1–A.2 describe types that are language-level requirements (normatively specified in [Section 3](03-types.md) and [Section 8.9](08-modules.md#89-synthetic-modules)). Sections A.3–A.4 list primitive functions and special forms provided by the reference implementation.

## A.1 Primitive Types
<!-- coverage: [Tested] -->

Registered in the `primitives` module. Available in all programs via `(import [primitives [*]])` or qualified reference.

| Type | Description | Value Domain |
|---|---|---|
| `Int` | Signed 64-bit integer | -2^63 to 2^63 - 1 | [Tested tests/spec_appendix_a_builtins::primitive_add_i64]
| `Bool` | Boolean | `true`, `false` | [Tested tests/spec_appendix_a_builtins::primitive_not_true]
| `String` | Immutable UTF-8 string | Sequence of Unicode scalar values (§3.1) | [Tested tests/spec_appendix_a_builtins::primitive_str_concat, tests/unicode_string_scalars::s126_str_len_2_run]
| `Float` | IEEE 754 double-precision | 64-bit floating point | [Tested tests/spec_appendix_a_builtins::primitive_add_f64]

## A.2 Built-in Compound Types
<!-- coverage: [S124 — partial reference inventory; was Tested tests/spec_04_expressions::vec_literal_int, tests/spec_10_io::pure_int_unwraps_inline, tests/spec_09_macros::defmacro_identity_expands (evidence delta §14.14, row 91)] -->

Registered in the `primitives` and `macros` synthetic modules.

| Type | Module | Kind | Description |
|---|---|---|---|
| `(Vec a)` | `primitives` | Built-in | Resizable array, element access via extern primitives | [Tested tests/spec_04_expressions::vec_literal_int]
| `(IO a)` | `primitives` | Opaque built-in | Deferred computation; no language constructors; public operations in §10.1 | [S124 — rED opaque IO; was S9 (evidence delta §14.14, row 92)]
| `Trace` | `primitives` | Compiler-seeded ADT | Execution trace tree; single constructor `TraceCall` with fields `name` (String), `params` (SList String), `result` (String), `children` (SList Trace), `nanos` (Int). Not auto-imported; requires explicit import. | [Tested tests/spec_04_expressions::trace_returns_trace_type]
| `(Pair a b)` | `primitives` | Compiler-seeded ADT | Two-field product; single data constructor `Pair` with fields `first` (a), `second` (b). Not auto-imported; requires explicit import or qualified reference. | [S77 — tested-by /qa]
| `(Option a)` | `primitives` | Compiler-seeded ADT | Optional value; constructors `None` and `Some`; import or qualified reference (§3.2.2). |
| `(Result a b)` | `primitives` | Compiler-seeded ADT | Success/failure sum; constructors `Ok` (one field, a) and `Err` (one field, b). Not auto-imported; requires explicit import or qualified reference. | [S131 — not in the build: tests/spec_08_modules::empty_prelude_has_no_result_type (ACT-1117)]
| `Sexp` | `macros` | Compiler-seeded ADT | S-expression value for macro system | [Tested tests/spec_09_macros::defmacro_identity_expands]
| `(SList a)` | `macros` | Compiler-seeded ADT | Cons-list for S-expression manipulation | [Tested tests/spec_09_macros::defmacro_identity_expands]

## A.3 Primitive Functions (Host-Implemented)
<!-- coverage: [Tested tests/spec_04_expressions::literal_integer_positive, tests/spec_appendix_a_builtins::primitive_str_concat, tests/spec_appendix_a_builtins::primitive_int_to_string] -->

Primitive functions are implemented in the host language and registered in the `primitives` module. They are the low-level substrate; standard library functions and trait implementations are built on top of them. Bare names below abbreviate qualified `primitives/` references, or names explicitly imported from that module. Library wrappers (including the Clojure-named bit helpers and optional testing helpers) are reference-library descriptions, not additional primitive requirements.

### Inline Primitives

Inline primitives compile to inline Cranelift IR instructions — no function call overhead.


**Integer arithmetic** — `add-i64`, `sub-i64` and `mul-i64` have type `(Fn [Int Int] Int)` and wrap as defined behavior (§12.7.3):

| Function | Description |
|---|---|
| `add-i64` | Add | [Tested tests/spec_appendix_a_builtins::primitive_add_i64]
| `sub-i64` | Subtract | [Tested tests/spec_appendix_a_builtins::primitive_sub_i64]
| `mul-i64` | Multiply | [Tested tests/spec_appendix_a_builtins::primitive_mul_i64]
**Integer comparison** — all `(Fn [Int Int] Bool)`:

| Function | Description |
|---|---|
| `eq-i64` | Equality | [Tested tests/spec_appendix_a_builtins::primitive_lt_i64]
| `lt-i64` | Less than | [Tested tests/spec_appendix_a_builtins::primitive_lt_i64]
| `gt-i64` | Greater than | [Tested tests/spec_appendix_a_builtins::primitive_lt_i64]
| `le-i64` | Less than or equal | [Tested tests/spec_appendix_a_builtins::primitive_le_i64]
| `ge-i64` | Greater than or equal | [Tested tests/spec_appendix_a_builtins::primitive_ge_i64]

**Float arithmetic** — all `(Fn [Float Float] Float)`:

| Function | Description |
|---|---|
| `add-f64` | Add | [Tested tests/spec_appendix_a_builtins::primitive_add_f64]
| `sub-f64` | Subtract | [Tested tests/spec_appendix_a_builtins::primitive_add_f64]
| `mul-f64` | Multiply | [Tested tests/spec_appendix_a_builtins::primitive_add_f64]
| `div-f64` | Division | [Tested tests/spec_appendix_a_builtins::primitive_add_f64]

**Float comparison** — all `(Fn [Float Float] Bool)`:

| Function | Description |
|---|---|
| `eq-f64` | Equality | [Tested tests/spec_appendix_a_builtins::primitive_lt_f64]
| `lt-f64` | Less than | [Tested tests/spec_appendix_a_builtins::primitive_lt_f64]
| `gt-f64` | Greater than | [Tested tests/spec_appendix_a_builtins::primitive_lt_f64]
| `le-f64` | Less than or equal | [Tested tests/spec_appendix_a_builtins::primitive_lt_f64]
| `ge-f64` | Greater than or equal | [Tested tests/spec_appendix_a_builtins::primitive_lt_f64]

**Bitwise integer operations** (FIXME 0416, added S91) — operate on the full 64-bit two's-complement representation of `Int` (§A.1: signed 64-bit). [Tested tests/spec_appendix_a_bitwise::bitwise_run_through_all_modes]

| Function | Type | Description |
|---|---|---|
| `bit-and` | `(Fn [Int Int] Int)` | Bitwise AND (CLIF `band`) | [Tested tests/spec_appendix_a_bitwise::bit_and_basic_and_edge]
| `bit-or` | `(Fn [Int Int] Int)` | Bitwise OR (CLIF `bor`) | [Tested tests/spec_appendix_a_bitwise::bit_or_basic_and_edge]
| `bit-xor` | `(Fn [Int Int] Int)` | Bitwise XOR (CLIF `bxor`) | [Tested tests/spec_appendix_a_bitwise::bit_xor_basic_and_edge]
| `bit-not` | `(Fn [Int] Int)` | Bitwise complement over the full 64-bit two's-complement representation; `(bit-not x)` = `(- (- x) 1)` (CLIF `bnot`) | [Tested tests/spec_appendix_a_bitwise::bit_not_full_width_twos_complement]
| `shl` | `(Fn [Int Int] Int)` | Left shift; vacated low bits are zero-filled (CLIF `ishl`) | [Tested tests/spec_appendix_a_bitwise::shl_zero_fill_and_sign_bit]
| `shr` | `(Fn [Int Int] Int)` | Right shift; semantics determined by the operand type — for the current signed `Int`, **arithmetic** (the sign bit is replicated into vacated high bits; CLIF `sshr`). Clojure `bit-shift-right`. | [Tested tests/spec_appendix_a_bitwise::shr_arithmetic_signed_int]
| `popcount` | `(Fn [Int] Int)` | Population count — number of set bits in the 64-bit representation (CLIF `popcnt`) | [Tested tests/spec_appendix_a_bitwise::popcount_basic_and_full_width]

**Normative semantics (FIXME 0416):**
- **Int width.** All bitwise operations act on `Int` as a 64-bit two's-complement value (the language `Int` is signed 64-bit, §A.1). `bit-not` complements all 64 bits; `popcount` counts set bits across all 64.
- **Shift count.** The shift amount is taken modulo 64 (Cranelift's `ishl`/`sshr` mask the count to the operand width). Shift counts are not otherwise range-checked. [Tested tests/spec_appendix_a_bitwise::shift_count_mod_64]
- **`shr` right-shift semantics.** A single `shr` is provided; its behaviour is **defined by the operand type**, not baked into the operator name. On the current signed `Int`, `shr` is **arithmetic** (sign-extending; lowers to `sshr`). Per-type right-shift semantics are defined when other integer types are introduced. `shl` left-shift fills zeros regardless of sign.
  - **No logical (zero-filling) right shift is provided as a primitive.** Because `Int` is the only integer type today and it is signed, its right shift is arithmetic (matching Clojure's `bit-shift-right`). A bit-pattern / logical right shift (CLIF `ushr`, matching Clojure's `unsigned-bit-shift-right`) is **deliberately not** part of the Ring-0 primitive surface. It is a future extension that arrives either with an unsigned integer type (whose type-directed `shr` would be logical) or as an explicit dedicated primitive when a bit-pattern domain demands it — not before there is a use requiring it (optional-minimal-surface principle). This single-`shr`-is-arithmetic choice is the recorded normative decision (scribed + shipped S91, reaffirmed S106 `/spec` review).
- These are **inline primitives** — each lowers 1:1 to its named CLIF op with no call overhead. They register exactly as `add-i64` does (a `primitives`-module `DefKind::Primitive` entry); the Clojure-aligned convenience names (`bit-shift-left`, `bit-shift-right`, `bit-test`, `bit-set`, `bit-clear`, …) are NON-normative standard-library wrappers (see [Section 11](11-stdlib.md)), not part of the primitive surface.

**Boolean** — `(Fn [Bool] Bool)`:

| Function | Description |
|---|---|
| `not` | Boolean negation | [Tested tests/spec_appendix_a_builtins::primitive_not_true]

### Extern Primitives


Extern primitives are called via the foreign function interface.

**Integer division**:

| Function | Type | Description |
|---|---|---|
| `div-i64` | `(Fn [Int Int] (Option Int))` | Results follow §12.7.2.1 and §12.7.3 | [Tested+Neg tests/spec_appendix_a_builtins::primitive_div_i64, tests/robust_primitive_results::s126_div_direct_run, tests/robust_primitive_results::s126_div_direct_link, tests/robust_primitive_results::s126_div_direct_repl]

`div-i64` is the sole integer-division primitive; its failure and truncation rules are normative in [§12.7.3](12-runtime.md#1273-arithmetic-policy).

**Type conversion**:

| Function | Type | Description |
|---|---|---|
| `int-to-string` | `(Fn [Int] String)` | Convert integer to decimal string | [Tested tests/spec_appendix_a_builtins::primitive_int_to_string]
| `float-to-string` | `(Fn [Float] String)` | Convert float to string | [Tested tests/spec_appendix_a_builtins::primitive_int_to_string]
| `bool-to-string` | `(Fn [Bool] String)` | `"true"` or `"false"` | [Tested tests/spec_appendix_a_builtins::primitive_bool_to_string]
| `string-identity` | `(Fn [String] String)` | Identity for `String` (used by Display impl) | [Tested tests/spec_appendix_a_builtins::primitive_string_identity_returns_same]

**String operations**:

All string primitives use Unicode scalar values as their counting and indexing unit and preserve whole scalar values, as required by [§3.1](03-types.md#31-primitive-types).

| Function | Type | Description |
|---|---|---|
| `str-concat` | `(Fn [String String] String)` | Concatenate two strings | [Tested tests/spec_appendix_a_builtins::primitive_str_concat]
| `str-eq` | `(Fn [String String] Bool)` | String equality | [Tested tests/spec_appendix_a_builtins::primitive_str_eq_true]
| `str-len` | `(Fn [String] Int)` | Number of Unicode scalar values | [Tested tests/unicode_string_scalars::s126_str_len_0_run, tests/unicode_string_scalars::s126_str_len_2_run, tests/unicode_string_scalars::s126_str_len_2_link, tests/unicode_string_scalars::s126_str_len_2_repl, tests/unicode_string_scalars::s126_str_len_concat, tests/spec_appendix_a_builtins::primitive_str_len]
| `parse-int` | `(Fn [String] (Option Int))` | Parse decimal integer; `None` on failure | [Tested tests/spec_appendix_a_builtins::primitive_parse_int_valid]
| `substring` | `(Fn [String Int Int] String)` | `(substring x from n)` returns the Unicode scalar values at positions `[from, from + n)` intersected with the string; an empty intersection, including `n <= 0` or `from` at or past the end, returns `""` | [Tested+Neg tests/unicode_string_scalars::s126_substring_m_row0_run, tests/unicode_string_scalars::s126_substring_m_row0_link, tests/unicode_string_scalars::s126_substring_m_row0_repl, tests/unicode_string_scalars::s126_substring_k, tests/unicode_string_scalars::s126_substring_z, tests/unicode_string_scalars::s126_substring_e0, tests/unicode_string_scalars::s126_substring_ae, tests/substring_no_abort::s126_substring_unicode_run_does_not_abort, tests/spec_appendix_a_builtins::primitive_substring_basic, tests/spec_appendix_a_builtins::primitive_substring_clamps_end — the scalar window and its empty intersections, including `n <= 0` and a start at or past the end]
| `char-at` | `(Fn [String Int] String)` | Unicode scalar value at the scalar-value index, returned as a one-scalar string; empty string if out of bounds | [Tested+Neg tests/unicode_string_scalars::s126_char_at_m_1_run, tests/unicode_string_scalars::s126_char_at_m_1_link, tests/unicode_string_scalars::s126_char_at_m_1_repl, tests/unicode_string_scalars::s126_char_at_m_neg1_run, tests/unicode_string_scalars::s126_char_at_m_4_run, tests/unicode_string_scalars::s126_char_at_whole_scalar, tests/spec_appendix_a_builtins::primitive_char_at_valid, tests/spec_appendix_a_builtins::primitive_char_at_out_of_bounds_empty]
| `split` | `(Fn [String String] (Vec String))` | `(split x sep)` splits `x` by `sep`. A non-empty separator keeps every piece, including empty pieces at the ends and between adjacent separators, so `(join sep (split x sep)) = x`. An empty separator returns only the Unicode scalar values, each as a one-scalar string; `(split "" "")` returns `[]` | [Tested+Neg tests/unicode_string_scalars::s126_split_nonempty_property, tests/unicode_string_scalars::s126_split_nonempty_literal, tests/unicode_string_scalars::s126_split_empty_2_run, tests/unicode_string_scalars::s126_split_empty_2_link, tests/unicode_string_scalars::s126_split_empty_2_repl, tests/unicode_string_scalars::s126_split_empty_0_run, tests/unicode_string_scalars::s126_split_empty_nonempty_separator, tests/spec_appendix_a_builtins::primitive_split_produces_parts — the join identity with empty pieces kept, the empty separator by scalar, `(split "" "")`, and the empty string with a non-empty separator as one empty piece]
| `join` | `(Fn [String (Vec String)] String)` | Join strings with separator | [Tested tests/spec_appendix_a_builtins::primitive_join_reassembles]
| `replace` | `(Fn [String String String] String)` | `(replace x old new) = (join new (split x old))`. An empty `old` inserts `new` between Unicode scalar values only, with no insertion at either end; `(replace "" "" "-")` returns `""` | [Tested+Neg tests/unicode_string_scalars::s126_replace_property, tests/unicode_string_scalars::s126_replace_literal0_run, tests/spec_appendix_a_builtins::primitive_replace_multiple, tests/spec_appendix_a_builtins::primitive_replace_missing_needle — the identity with `join` and `split`, and the empty-`old` literals]
| `trim` | `(Fn [String] String)` | Trim leading and trailing whitespace | [Tested+Neg tests/spec_appendix_a_builtins::primitive_trim_whitespace, tests/spec_appendix_a_builtins::primitive_trim_interior_preserved]
| `starts-with?` | `(Fn [String String] Bool)` | Test if string starts with prefix | [Tested+Neg tests/spec_appendix_a_builtins::primitive_starts_with_true, tests/spec_appendix_a_builtins::primitive_starts_with_false]
| `ends-with?` | `(Fn [String String] Bool)` | Test if string ends with suffix | [Tested+Neg tests/spec_appendix_a_builtins::primitive_ends_with_true, tests/spec_appendix_a_builtins::primitive_ends_with_false]
| `contains?` | `(Fn [String String] Bool)` | Test if string contains substring | [Tested+Neg tests/spec_appendix_a_builtins::primitive_contains_true, tests/spec_appendix_a_builtins::primitive_contains_false]
| `to-upper` | `(Fn [String] String)` | Convert to uppercase | [Tested tests/spec_appendix_a_builtins::primitive_to_upper_ascii]
| `to-lower` | `(Fn [String] String)` | Convert to lowercase | [Tested tests/spec_appendix_a_builtins::primitive_to_lower_ascii]

**Macro support**:

| Function | Type | Description |
|---|---|---|
| `quote-sexp` | `(Fn [Sexp] Sexp)` | Convert a runtime `Sexp` value to constructor source code | [Tested tests/spec_09_macros::quasiquote_with_unquote]

**Vec operations**:

| Function | Type | Description |
|---|---|---|
| `vec-get` | `(Fn [(Vec a) Int] (Option a))` | Results follow §12.7.2.1 | [Tested+Neg tests/spec_appendix_a_builtins::primitive_vec_get_first, tests/robust_primitive_results::s126_vget_int_direct_run, tests/robust_primitive_results::s126_vget_int_direct_link, tests/robust_primitive_results::s126_vget_int_direct_repl]
| `vec-set` | `(Fn [(Vec a) Int a] (Option (Vec a)))` | Results follow §12.7.2.1; pure update (§12.3.3) | [Tested+Neg tests/spec_appendix_a_builtins::primitive_vec_set_preserves_len, tests/robust_primitive_results::s126_vset_none_unique_run, tests/robust_primitive_results::s126_vset_some_pure_run]
| `vec-push` | `(Fn [(Vec a) a] (Vec a))` | Return new Vec with element appended | [Tested tests/spec_appendix_a_builtins::primitive_vec_push_increases_len]
| `vec-len` | `(Fn [(Vec a)] Int)` | Number of elements | [Tested tests/spec_04_expressions::vec_literal_int]

`vec-set` and `vec-push` are semantically pure; `vec-set` wraps a successful updated vector in `Some`. The implementation MAY use copy-on-write when the reference count is 1.

Higher-order Vec operations such as `vec-map` and `vec-reduce` are NOT primitives — they are provided by the standard library (`stdlib/collections/vec.cl` in the reference implementation), built on top of the primitives above. See [Section 11](11-stdlib.md) for the contract a standard library must satisfy.

### Test discovery and error capture

These are ordinary `primitives`-module entries — **not** special forms. They are import-required (or fully qualified): `(import [primitives [discover-tests]])` or `(primitives/discover-tests …)`. They are not reserved words and shadow like any imported name. A test is any zero-argument function whose name begins `test-` and whose type is exactly `(Fn [] (Option String))` (`None` = pass, `Some reason` = fail); see [repl/spec/16-test-discovery.md §16](../repl/spec/16-test-discovery.md#16-test-discovery-and-execution).

| Function | Type | Description |
|---|---|---|
| `discover-tests` | `(Fn [(Vec String)] (Vec (Pair String (Fn [] (Option String)))))` | Discover the eligible tests of the named modules. The argument is a `(Vec String)` of module paths; only the named modules are searched, an empty vector means the session's current module (not the module lexically containing the call), and scope does not extend through imports ([REPL §16.3](../repl/spec/16-test-discovery.md)). The result is the vector itself, not an `IO` action (non-`IO` result, notionally constant introspection; [REPL §16.3](../repl/spec/16-test-discovery.md)), containing one `(Pair name callable)` per eligible test — `name` the fully-qualified `"module/test-name"` as a `String`, `callable` a late-bound fn value of type `(Fn [] (Option String))` that performs a GOT-slot-indirect call to the test (so a redefined test runs its current body). Eligibility requires BOTH the `test-` name prefix AND the exact signature `(Fn [] (Option String))`; a mis-typed `test-*` is excluded silently by this primitive; only the compiler runners warn ([REPL §16.1](../repl/spec/16-test-discovery.md#161-test-function-convention); user ruling, 2026-11-15). **Host-promised extern** (`primitives`-module entry, body supplied by the live session). It is available only in the REPL, not under `--run`, `--link`, `--test` or inside a test child (user ruling, 2026-11-15); its availability by invocation mode, including the rejection of a `--run`, `--link` or `--test` program that references it, is specified by [REPL §16.6](../repl/spec/16-test-discovery.md#166-availability-by-invocation-mode-s122). Calls pass the vector: `(discover-tests [])` for the session's current module, `(discover-tests ["user.math"])` for a named module. The primitive has no no-argument or single-`String` form; the reference standard library's optional `discover-here` macro (`testing.runner`) converts omitted or individual module arguments into the vector ([REPL §16.3](../repl/spec/16-test-discovery.md)). | [Tested+Neg tests/spec_12_runtime::discover_tests_excludes_mistyped_test_neg, tests/spec_12_runtime::discover_tests_scope_is_current_module_named_modules_only_not_through_imports, tests/spec_12_runtime::discover_tests_neg_no_argument_and_string_forms_are_type_errors, tests/test_runner::batch_modes_neg_refuse_uncalled_discover_tests_reference_with_one_diagnostic, tests/test_runner::batch_modes_accept_import_only_of_discover_tests, tests/test_runner::run_neg_refuses_discover_tests_reference_restored_from_cache, tests/link::link_module_referencing_discover_tests_extern_fails_with_friendly_message — the direct-vector result, pair shape and callables, exact-signature exclusion, empty-vector and named-module scope without import traversal, the FQ name string, the absence of no-argument and single-`String` forms, and REPL-only availability: a compiled reference, including a cache-restored one, is refused under `--run`, `--link` and `--test`, and an import alone is not. The discovery-time warning is not realized for in-language calls, which exclude a mistyped test silently (design/int/test-runner.md §12; ACT-0986)]

## A.4 Special Forms
<!-- coverage: [Tested] -->

Special forms are keywords processed directly by the compiler. They are **root special forms** — always available with no import and no module path. They are not functions or macros, their names are reserved, and they cannot be shadowed or bound (see [Section 2.9](02-grammar.md#29-reserved-words)).

> **Note.** `discover-tests` and `run-test` were previously listed here as special forms. They are **not** special forms. `discover-tests` is now an ordinary import-required `primitives`-module entry (see §A.3 "Test discovery and error capture"), `run-test` is retired (subsumed — running a test is invoking a discovered callable), and `catch-runtime-error` is removed (user ruling, 2026-11-15; §12.7). Their names are **not** reserved; only `trace` remains reserved among the test-adjacent names.

## A.5 Docstrings for Builtins

All primitive functions (§A.3) and special forms (§A.4) MUST have docstrings available at runtime. The docstring for each builtin is the Description column text from the tables above (or an equivalent concise description). These docstrings MUST be accessible via the `/doc` REPL command and MUST appear in the `; classification - docstring` suffix of the universal output format (`repl/spec/01-display-format.md` §1.1) when the symbol is displayed.

| Form | Description |
|---|---|
| `defn` / `defn-` | Function definition (single or multi-sig); `defn-` is module-private | [Tested tests/spec_appendix_a_builtins::primitive_add_i64]
| `deftype` / `deftype-` | Algebraic data type definition; `deftype-` leaves the type name publicly nameable and makes constructors and generated accessors private (§5.2) | [S130 — cell allocated, red; not built in S130: condition 97, cell G1 (S130 evidence delta §6.20); the row's earlier tag named tests/spec_appendix_a_builtins::primitive_parse_int_valid, which does not read this form]
| `deftrait` / `deftrait-` | Trait declaration; `deftrait-` is module-private | [Tested tests/spec_07_traits::user_trait_simple]
| `impl` | Trait implementation | [Tested tests/spec_05_definitions::deftrait_impl_and_dispatch]
| `defmacro` / `defmacro-` | Macro definition; `defmacro-` is module-private | [Tested tests/repl_introspection::defmacro_display_single_clause]
| `let` | Local bindings: `(let [x e1 y e2] body)` | [Tested tests/spec_04_expressions::let_nested_shadowing]
| `if` | Conditional: `(if cond then else)` | [Tested tests/spec_appendix_a_builtins::primitive_lt_i64]
| `fn` | Lambda expression: `(fn [params] body)` | [Tested tests/spec_04_expressions::lambda_closure_captures]
| `match` | Pattern matching: `(match scrutinee [pat1 body1 ...])` | [Tested tests/spec_appendix_a_builtins::primitive_parse_int_valid]
| `mod` / `mod-` | Submodule declaration; `mod-` is module-private | [Tested tests/spec_08_modules::synthetic_primitives_module_available]
| `import` | Name import: `(import [module [names]])` | [Tested tests/spec_08_modules::import_specific_name_compiles_and_runs]
| `export` | Name re-export: `(export [module [names]])` | [Tested crates/cranelisp-frontend/src/module_extract/tests.rs::test_export_specific]
| `platform` | Platform DLL declaration (entry module only): `(platform stdio)` | [S9]
| `trace` | Execution trace: `(trace expr)` — evaluates `expr` with call instrumentation, returns `Trace` ADT. A root special form (always available, no import, no module path), reserved name. The returned `Trace`/`TraceCall` ADT names require explicit import. | [S76]
