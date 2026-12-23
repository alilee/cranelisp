# 3. Type System
<!-- coverage: [S126 — partial rollup; see the subsections] -->

This section defines the type system of Cranelisp: the set of types, the type inference algorithm, and the rules for type checking programs.

Cranelisp uses Hindley-Milner type inference extended with traits, constrained polymorphism (monomorphisation), and higher-kinded types. All types can be inferred without annotations, but optional type annotations are available to constrain types or add trait requirements (see [Section 2](02-grammar.md) for annotation syntax).

## 3.1 Primitive Types
<!-- coverage: [Tested+Neg tests/spec_03_types::primitive_int_display, tests/spec_03_types::s124_trait_scalar_neg_unimported_parameter, tests/spec_03_types::s124_trait_scalar_neg_unimported_higher_kinded_argument, tests/spec_03_types::s124_trait_scalar_qualified_control, tests/spec_03_types::s124_trait_scalar_imported_control, tests/spec_03_types::s124_trait_scalar_unimported_return_inheriting_impl_refused_neg — an unimported bare primitive name in a trait signature's parameter or higher-kinded position is refused as an unknown type (green from S127 wave 4; S127 evidence delta §19.22, §19.24). In the trailing position it is a default body by §7.1 and, by S127-Q6, an undefined name refused at the declaration, with an inheriting or an overriding impl alike: tests/spec_03_types::s124_trait_scalar_unimported_return_refused_at_declaration_neg, tests/spec_03_types::s124_trait_scalar_unimported_return_inheriting_impl_refused_neg, tests/spec_03_types::s124_trait_scalar_unimported_return_overriding_impl_still_refused_neg (green from S127 wave 6; S127 evidence delta §19.40, §19.43).] -->

Cranelisp has four primitive types. All are immutable and unboxed at runtime.

| Type | Description | Value domain |
|---|---|---|
| `Int` | Signed 64-bit integer | -2^63 to 2^63 - 1 |
| `Bool` | Boolean | `true` or `false` |
| `String` | Immutable UTF-8 string | Sequence of Unicode scalar values | [Tested tests/unicode_string_scalars::s126_str_len_2_run, tests/unicode_string_scalars::s126_str_len_2_link, tests/unicode_string_scalars::s126_str_len_2_repl, tests/unicode_string_scalars::s126_scalar_repl_display]
| `Float` | IEEE 754 double-precision float | 64-bit floating point |

`Int` values use two's complement representation; arithmetic overflow wraps silently. `Float` values follow IEEE 754 semantics including `NaN`, infinities, and signed zero.

`String` is Unicode text. Every string primitive MUST count and index in Unicode scalar values and MUST NOT split a scalar value. A scalar value is the unit of a character here; a displayed grapheme cluster may contain more than one scalar value. [Tested+Neg tests/unicode_string_scalars::s126_str_len_2_run, tests/unicode_string_scalars::s126_char_at_m_1_run, tests/unicode_string_scalars::s126_substring_m_row0_run, tests/unicode_string_scalars::s126_split_empty_2_run, tests/unicode_string_scalars::s126_replace_property, tests/unicode_string_scalars::s126_strings_agree_0, tests/unicode_string_scalars::s126_char_at_whole_scalar, tests/substring_no_abort::s126_substring_unicode_run_does_not_abort — each primitive counts and indexes by scalar value in every mode; the agreement, whole-scalar and no-abort cells reject a split scalar. One displayed grapheme of several scalars: tests/unicode_string_scalars::s126_char_at_k0]

The language MUST provide a primitive for whole-string lexicographic ordering
by Unicode scalar value. The first differing scalar's numeric value determines
the order; a proper prefix precedes the longer string. Ordering MUST NOT apply
locale collation or Unicode normalization. [S130 — no cell: allocated as condition 85 (S130 evidence delta §6.13), written when Q-0003 names the primitive]

Primitive types follow the same import rules as other names in the `primitives` module (see [§8.9.1](08-modules.md#891-the-primitives-module)). Bare-name references (e.g., `:Int`) MUST come into scope through either prelude re-export or an explicit import (e.g., `(import [primitives [Int Bool Float String]])`); otherwise they are a compile-time "unknown type" error. Fully-qualified references (e.g., `:primitives/Int`) are always available regardless of imports. [S70]

## 3.2 Compound Types
<!-- coverage: [S10] -->

### 3.2.1 Function Types
<!-- coverage: [Tested crates/cranelisp-typecheck/src/resolve/tests.rs::test_resolve_fn_type] -->

```
Fn([T1, T2, ..., Tn], R)
```

A function type describes a callable value taking parameters of types `T1` through `Tn` and returning a value of type `R`. Function types are written in source notation as:

```clojure
(Fn [Int Int] Bool)    ; a function from two Ints to Bool
(Fn [String] (IO Int)) ; a function from String to IO Int
```

All functions are first-class values. At runtime, function values are represented as closures (see [Section 12](12-runtime.md)).

### 3.2.2 Algebraic Data Types
<!-- coverage: [S124 — partial / module seam; was Tested crates/cranelisp-typecheck/src/adt/tests.rs::test_resolution_validates_registered_arity (evidence delta §14.14, row 20)] -->

```
ADT(Name, [A1, A2, ..., An])
```

Algebraic data types can be declared with `deftype` (see [Section 5](05-definitions.md)); the compiler also provides the `primitives` ADTs described below. A local declaration with a seeded type's spelling defines a distinct type in its own module. The name is an uppercase identifier; the type arguments are zero or more types.

```clojure
(Option Int)           ; Option applied to Int
(List String)          ; List applied to String
Point                  ; a nullary ADT (no type arguments)
Color                  ; an enum ADT (no type arguments)
```

ADTs may be:
- **Product types** (single constructor with fields): `(deftype Point [:Int x :Int y])`
- **Sum types** (multiple constructors): `(deftype (Option a) None (Some [:a val]))`
- **Enum types** (all constructors nullary): `(deftype Color Red Green Blue)`

The compiler-seeded `primitives/Option` has the shape
`(deftype (Option a) None (Some [:a val]))`. Its constructors are
`primitives/None` and `primitives/Some`; checked primitives and the test protocol
use this type, independently of any library. Bare names require imports under
§8.9.1. A local `Option` in an example does not replace the seeded type.

### 3.2.3 IO Type
<!-- coverage: [Tested+Neg — the opaque type at §10.1; an `IO` value in a non-`IO` position is refused at §10.1.2] -->

```
IO(A)
```

`IO` is an opaque built-in type representing an effectful computation that produces a value of type `A`. Its public operations and the prohibition on user construction and pattern matching are specified in [§10.1](10-io.md#101-io-type).

`IO` is defined in the `primitives` module and participates in standard Hindley-Milner inference. Evaluation never performs an effect. An effect occurs only when the runtime executes an `IO` value ([§10.8](10-io.md#108-deferred-execution-task--trampoline)), so every operation that describes an effect MUST have an `IO` result. “Pure” means that calling a function performs no effect; every Cranelisp function, including `print`, is pure in this sense.

### 3.2.4 Trace Type
<!-- coverage: [Tested crates/cranelisp-typecheck/src/builtins.rs::test_vec_primitives_registered] -->

```
Trace
```

`Trace` is a compiler-seeded algebraic data type representing a recorded execution call tree:

```clojure
(deftype Trace
  (TraceCall [:String          name
              :(SList String)  params
              :String          result
              :(SList Trace)   children
              :Int             nanos]))
```

`Trace` is defined in the `primitives` module and participates in the type system as an ordinary ADT. It is the result type of the `trace` special form (see [Section 4.12](04-expressions.md#412-trace-expression)). Unlike most ADTs, `Trace` is not parameterized -- it captures runtime information as formatted strings using the canonical value display format (see [Section 12.9](12-runtime.md#129-value-display-format)). The `params` and `children` fields use `SList` (from the `macros` module) for list structure, enabling pattern-matching traversal with `SCons`/`SNil`.

**Form/ADT asymmetry.** There is a deliberate asymmetry between the `trace` *form* and the `Trace` *ADT names*: [S76]

- The **`trace` keyword needs no import**. It is a root special form (see [Section 2.3.10](02-grammar.md#2310-trace----execution-trace) and [Section 4.12.4](04-expressions.md#4124-the-trace-adt)) — always available with no import and no module path, and there is **no** `primitives/trace`. Its name is reserved (see [Section 2.9](02-grammar.md#29-reserved-words)).
- The **`Trace`, `TraceCall`, and field accessor names** (`name`, `params`, `result`, `children`, `nanos`) **DO require import**. They are `primitives`-module entries that are NOT auto-imported into user scope. User code must import them explicitly (e.g., `(import [primitives [Trace TraceCall name params result children nanos]])`) or use qualified names (e.g., `primitives/Trace`).

This mirrors the `Sexp`-in-`macros` precedent (see [Section 9.1](09-macros.md#91-sexp-data-model)): quasiquote works without import because the expander emits qualified `macros/Sexp...` constructors, while bare `Sexp` constructors must be imported. Likewise the `trace` form works without import, while destructuring the returned `Trace` value requires importing the ADT names. A standard library MAY re-export the ADT names through a convenience module (e.g., `core.tracing`) using the `export` mechanism (see [Section 8.4](08-modules.md#84-export)).

### 3.2.5 Result Type
<!-- coverage: [S131 — the text gives the placement before S130; the build has no `Result` in `primitives`, held by tests/spec_08_modules::empty_prelude_has_no_result_type (ACT-1117)] -->

```
Result(A, B)
```

`Result` is a compiler-seeded algebraic data type representing a success-or-failure outcome:

```clojure
(deftype (Result a b)
  (Ok  [:a val])
  (Err [:b err]))
```

| Constructor | Fields | Description |
|---|---|---|
| `Ok`  | `val` (a) | Success carrying a value of type `a`. |
| `Err` | `err` (b) | Failure carrying a value of type `b`. |

`Result` is defined in the `primitives` module and participates in the type system as an ordinary parameterised ADT. It is **not** auto-imported into user scope: user code must import it explicitly (e.g., `(import [primitives [Result Ok Err]])`) or use qualified names (e.g., `primitives/Ok`). `catch-runtime-error` is removed (user ruling, 2026-11-15; §12.7); `Result` remains an ordinary error-value type. Both constructors carry data, so both are heap-allocated.

### 3.2.6 Pair Type
<!-- coverage: [Tested+Neg tests/spec_03_types::s126_pair_heterogeneous_fields_all_modes, tests/spec_03_types::s126_pair_requires_import_control — fields of two types construct and destructure in order in every mode, and a swap's type and value; an unimported bare `Pair` is refused and constructs after the import] -->

```
Pair(A, B)
```

`Pair` is a compiler-seeded algebraic data type representing a two-field product:

```clojure
(deftype (Pair a b)
  (Pair [:a first :b second]))
```

| Constructor | Fields | Description |
|---|---|---|
| `Pair` | `first` (a), `second` (b) | A value pairing a `first` of type `a` with a `second` of type `b`. |

`Pair` is defined in the `primitives` module and participates in the type system as an ordinary parameterised ADT. It is **not** auto-imported: user code must import it explicitly (e.g., `(import [primitives [Pair]])`) or use qualified names (e.g., `primitives/Pair`). It is the element type of the `discover-tests` result `(Vec (Pair String (Fn [] (Option String))))` (see [Appendix A.3](appendix-a-builtins.md#test-discovery-and-error-capture)) — each pair carries a test's fully-qualified name and its late-bound callable.

A test function is any zero-argument function whose name begins with `test-` and whose type is exactly `(Fn [] (Option String))`. `None` indicates pass; `Some(reason)` indicates failure with a human-readable reason. The REPL's test commands and `--test` discover and run tests with the compiler's own runner; in the REPL, a program can also compose discovery and execution from ordinary code over `discover-tests` (see [Appendix A.3](appendix-a-builtins.md#test-discovery-and-error-capture) and [repl/spec/16-test-discovery.md §16](../repl/spec/16-test-discovery.md#16-test-discovery-and-execution)); there is no dedicated test-result type.

### 3.2.7 Vec Type
<!-- coverage: [Tested crates/cranelisp-typecheck/src/resolve/tests.rs::test_resolve_applied_builtin_vec_one_arg, crates/cranelisp-typecheck/src/resolve/tests.rs::test_resolve_applied_builtin_vec_wrong_arity] -->

```
Vec(A)
```

`Vec` is a built-in resizable array type parameterized by element type:

```clojure
[1 2 3]          ; Vec Int
["a" "b"]        ; Vec String
```

`Vec` is registered as a built-in type in the `primitives` module. It supports indexed access and functional update operations.

## 3.3 Type Variables
<!-- coverage: [Tested+Neg tests/spec_03_types::polymorphic_identity_at_int, tests/s127_impl_fixed::impl_fixed_display_pasteable, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h1_a_method_that_forces_a_target_variable_is_refused, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h2_an_inherited_default_that_forces_a_target_variable_is_refused, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h5_two_target_variables_are_not_merged, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h6_a_body_that_uses_a_target_variable_abstractly_is_accepted — an impl target's variables are held abstract, by unit; the rest as annotated] -->

Type variables are lowercase identifiers that stand for unknown or universally quantified types:

```
a, b, elem, f
```

Type variables are created in two contexts:

1. **During inference**: The typechecker generates fresh type variables (internally numbered as `t0`, `t1`, ...) when the type of an expression is not yet known. These are unified with concrete types as constraints are discovered.

2. **In type schemes**: After generalization, type variables that remain free are universally quantified. In display output, quantified variables are named alphabetically (`a`, `b`, `c`, ...).

Type variables are implicitly universally quantified at function definition boundaries. There is no explicit `forall` syntax in the source language -- quantification is determined by the inference algorithm.

This applies equally to a type variable the source author **writes** in a parameter or return **type annotation** and to one the inference engine generates: a lowercase identifier appearing free in an annotation -- whether standing alone (`(defn id [:a x] :a x)`) or nested inside an applied type (`:(Maybe a)`) -- is a type variable in exactly the sense above. A written free lowercase variable MUST NOT be treated as a reference to an unknown named type; it is a genuine type variable. [S109]

Inference already provides maximal generality (Algorithm W, [§3.5](#35-type-inference-algorithm-w)); a written type variable does not add rigidity of its own. What a written annotation means depends on **which** of three things is written — a **bare** variable, a **constraint**, or a **concrete type** — and **where** it is written: a **quantified position** (a parameter, or a binding that is generalized so a *caller* picks the type) versus a **value position** (a concrete expression). An impl target is also a quantified position: its variables are held abstract in the method bodies, whether bare or constrained, under [§7.3.5](07-traits.md#735-kind-checking-of-impl-targets). The parameter rules below remain unchanged. [Tested+Neg crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h1_a_method_that_forces_a_target_variable_is_refused, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h2_an_inherited_default_that_forces_a_target_variable_is_refused, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h5_two_target_variables_are_not_merged, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h6_a_body_that_uses_a_target_variable_abstractly_is_accepted — the impl target's clause, by unit; the parameter rules on their rows]

### 3.3.1 A bare type variable is an inference variable with a name
<!-- coverage: [Tested+Neg tests/spec_03_types::written_var_concrete_ascription_pins, tests/spec_03_types::bare_vars_tied_by_body_merge, tests/spec_03_types::defn_param_bare_free_var_quantifies_and_uses_at_two_types, tests/spec_03_types::written_var_vs_inferred_var_identical_scheme_twin — the MUST rows as annotated] -->

Except for a variable introduced by an impl target ([§7.3.5](07-traits.md#735-kind-checking-of-impl-targets)), a **bare** written type variable (a lowercase identifier standing alone, e.g. `:a x`) is an **inference variable with a name**. It is treated exactly as an inference-generated variable that survives generalization (see the generalization rule in [§3.5](#35-type-inference-algorithm-w)), except that it carries a display name. The name does two things and no more:

1. **It relates same-named occurrences.** Every occurrence of one bare variable name within a single definition MUST denote **one and the same** variable — including occurrences inside **nested `fn` closures** (*lexical co-reference*). A nested `fn` MUST NOT open a fresh quantification boundary for a name already in scope; a fresh identifier first appearing in an inner `fn` is still quantified at the enclosing definition's boundary. This is how `[:a x :a y]` ties the two parameters and how an inner `(fn [:a y] …)` co-refers to the enclosing `a`. [S109]
2. **It documents.** The name appears in the definition's displayed scheme.

A bare written variable that is not an impl target variable is **NOT** held abstract, **NOT** a rigid skolem, and imposes **NO** checking obligation. Inference determines what it is, and the **body MAY narrow it to a concrete type — this is never an error**. Ascribing a concrete-typed expression to a bare `:a` (`:a "hello"`, `:a 5`) simply pins `a` to that concrete type, exactly as unifying any inference variable with a concrete type would.

> **MUST (a) — a bare written variable pins freely.** A bare written type variable that is not introduced by an impl target MUST NOT constrain the definition's body. For such a variable, a definition whose body forces a bare-`:a` parameter (or a bare value-position `:a`) to a concrete type MUST be accepted, and its inferred scheme MUST reflect that concrete type. (Rows 2, 4, 11 below.) [Tested+Neg tests/spec_03_types::written_var_concrete_ascription_pins, tests/spec_03_types::bare_vars_tied_by_body_merge, tests/spec_03_types::defn_param_bare_free_var_quantifies_and_uses_at_two_types, tests/spec_03_types::written_var_vs_inferred_var_identical_scheme_twin]

> **MUST (g) — lexical co-reference including nested `fn`.** Every occurrence of one bare variable name within a definition MUST co-refer to a single variable, including occurrences inside nested `fn` closures; a nested `fn` MUST NOT open a fresh quantification boundary for a name already in scope. (Row 8: `(defn g [:a x] (fn [:a y] y))` has type `∀a. (Fn [a] (Fn [a] a))`.) [S109]

> **MUST (h) — caller instantiation is not an error.** A name introduced by an inner `fn` and **not** in the enclosing scope is that lambda's own variable, quantified at the enclosing definition's boundary. Instantiating it by application at a concrete argument MUST NOT be an error — instantiation-at-use ([§3.10](#310-rank-1-hindley-milner)) always sound. (Row 9: `(defn h [x] ((fn [:b y] y) 3))` is accepted — `b` is lambda-owned and `3` instantiates it.) [S109]

### 3.3.2 A constraint is a checkable claim, at a quantified position
<!-- coverage: [Tested+Neg tests/spec_07_traits::method_variable_bound_dispatches_at_two_types_run, tests/spec_07_traits::method_variable_bound_narrowed_by_impl_body_neg, tests/spec_07_traits::method_variable_bound_narrowed_by_inherited_default_neg, tests/spec_07_traits::method_variable_bound_unsatisfied_at_call_neg, tests/spec_07_traits::s130_do10_bounded_parameter_neg_overload_narrowing_at_definition, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h1_a_method_that_forces_a_target_variable_is_refused, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h2_an_inherited_default_that_forces_a_target_variable_is_refused, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h5_two_target_variables_are_not_merged, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h6_a_body_that_uses_a_target_variable_abstractly_is_accepted — the MUST rows as annotated; an impl target's variable by unit] -->

A **constrained** written variable `:C x` — where `C` names a trait ([§3.9.2](#392-trait-constraint-annotations), [§7](07-traits.md)) — is a **claim the compiler checks**, not merely a name. At a **quantified position** (a parameter, or any binding generalized per [§3.5](#35-type-inference-algorithm-w) so that a **caller** chooses the concrete type) the type is **held abstract over `C`** while the body is checked: the body may use only the interface `C` provides. If the body narrows the held-abstract type to a **concrete** type, that is a **skolem escape** and MUST be rejected. The escape arises **only from the body** — never from a caller instantiating the variable at a concrete type, which is always sound (rank-1 instantiation-at-use, [§3.10](#310-rank-1-hindley-milner)). A constraint that the body merely *uses through its interface* keeps the scheme constrained-polymorphic (row 5); a `Num` that inference *derives* from the body's use — rather than the author *asserting* it — is likewise fine and is not held abstract (row 7).

For variables introduced by an impl target, bare and constrained variables alike follow [§7.3.5](07-traits.md#735-kind-checking-of-impl-targets); this parameter asymmetry does not apply to them. [Tested+Neg crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h1_a_method_that_forces_a_target_variable_is_refused, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h2_an_inherited_default_that_forces_a_target_variable_is_refused, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h5_two_target_variables_are_not_merged, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h6_a_body_that_uses_a_target_variable_abstractly_is_accepted — unit; no end-to-end cell]

Note the asymmetry with a bare variable: a bare `:a` narrowed to `Int` by the body (row 2) is accepted, but a constrained `:Num x` narrowed to `Int` by the body (row 6) is an error — because the caller relies on the **constraint**, not the name.

> **MUST (b) — a constraint at a quantified position is held abstract; body narrowing is a skolem escape (body-only).** At a quantified position a constrained written variable `:C x` MUST be held abstract over `C` for the body-check, and MUST be usable only through `C`'s interface. If the definition's own body narrows the variable to a concrete type, the definition MUST be rejected with a skolem-escape type error. The escape MUST arise **only** from the body; a **caller** instantiating the variable at a concrete type MUST NOT be an error. (Row 6 is the error; contrast row 5, accepted as a `Num`-constrained polymorphic scheme, and row 7, where `Num` is inferred from use, not asserted.) [S109]

**Impl-fixed variables are not caller-chosen method variables. [S127]** The
binder in `(deftrait (Trait [a]) …)` has the scope and conformance rules in
§7.1 and §7.3.6. Determining its binding at impl checking is permitted; it does
not narrow an independently caller-chosen variable. A quantified receiver
annotated `:(Trait Int)` remains abstract over the trait interface while its
associated type is fixed to `Int`. Bare `:Trait` permits inference of that
associated binding from body uses (§7.8), not narrowing of the receiver to a
particular implementing type.

### 3.3.3 A value-position annotation is a check or a resolution, not an abstraction
<!-- coverage: [S109] -->

An annotation on a **concrete expression** (a value position, not a generalizable binding) is never held abstract. There are two cases:

- A **constraint** in value position is a pure **satisfaction check**: it verifies that the expression's already-known type implements the trait and changes nothing. `:Num 5` checks that `Int` implements `Num`; it is accepted and does not alter the type of `5` (row 12).
- A concrete **type** annotation in value position **resolves** an otherwise-ambiguous type — including **return-type-polymorphic** trait dispatch ([§7](07-traits.md)). For `zed : ∀a. Zeroable a => (Fn [] a)`, the annotation `:Int (zed)` selects the `Int` impl and yields `0`, while `:Float (zed)` selects the `Float` impl (rows 13–14). Surrounding **context** resolves the same way: `(add-i64 (zed) 5)` fixes the result to `Int` (row 15).

If such a return-type-polymorphic form is left **unresolved** in a codegen-reaching value position — no annotation and no disambiguating context — it is the [§3.11](#311-ambiguous-types) ambiguous-type error, the same disposition as an unpinned empty vec-literal `[]`. A value-position **constraint** does **not** disambiguate — only a concrete **type** does — so `:Zeroable (zed)` remains ambiguous (row 17).

> **MUST (c) — a value-position constraint is a satisfaction check.** A trait-constraint annotation on a concrete value-position expression MUST be a satisfaction check: it MUST be accepted iff the expression's type implements the trait, and it MUST NOT change the expression's type nor hold it abstract. (Row 12.) [S109]

> **MUST (d) — a concrete-type ascription resolves ambiguity.** A concrete type annotation in value position MUST resolve an otherwise-ambiguous type, including selecting the impl for return-type-polymorphic trait dispatch ([§7](07-traits.md)). (Rows 13–15.) [S109]

> **MUST (e) — an unresolved return-type polymorphism is the §3.11 ambiguity error.** A return-type-polymorphic form left unresolved in a codegen-reaching value position — no annotation, no disambiguating context — MUST be rejected as the [§3.11](#311-ambiguous-types) ambiguous-type error (the sibling disposition of an unpinned `[]`), NOT a codegen-level failure. A value-position constraint MUST NOT be treated as disambiguating; only a concrete type is. (Row 16 is the error; row 17 remains ambiguous.) [S109]

### 3.3.4 Rank-1 polymorphic function values are returnable; only rank-2 use is unsupported
<!-- coverage: [S124 — retains with fixture limit; was S109 (evidence delta §14.14, row 21)] -->

A function may freely **return or contain** another function whose type is **rank-1 polymorphic** — every `∀` sits at the enclosing definition's own boundary (prenex; see [§3.10](#310-rank-1-hindley-milner)). `(defn mkid [] (fn [y] y))`, `const` / `(fn [y] x)`, `compose`, and their **written** twins `(defn mk [] (fn [:b y] y))` and `(defn weird [x] (fn [:b y] x))` are **all accepted**: a written `:b` on a returned lambda's parameter is **not** special — a written free type variable is identical to an inference-generated one (written ≡ unwritten, see [§3.3.1](#331-a-bare-type-variable-is-an-inference-variable-with-a-name)). `(defn mk [] (fn [:b y] y))` has type `∀a. (Fn [] (Fn [a] a))` and is **accepted**; each call `(mk)` instantiates `a` fresh, yielding a single monomorphic function instance (row 10). The MUSTs below are consolidated, alongside what the language does *not* support, in the boundary statement at [§3.5.5](#355-the-polymorphism-boundary).

What Cranelisp does **not** support is **rank-2 / first-class polymorphism** — a `∀` that survives *nested inside* a function type and is then used at two different types. This is rejected **not at the definition** but at the point of misuse, by three mechanisms that already exist in the type system:

1. **Value restriction (a single instance used at two types).** The result of an application is a single monomorphic instance, not generalized. Binding it and using it at more than one type is a unification conflict: `(let [f (mkid)] (pair (f "x") (f 5)))` fails because the one instance `f` cannot be both `(Fn [String] String)` and `(Fn [Int] Int)` (row 18). More generally, `let` bindings are monomorphic (no generalization at `let`; see [§3.4](#34-type-schemes)): a `let`-bound value — application result, variable, or lambda alike — carries a monotype within the binding form, so a single polymorphic instance used at two types is rejected however it is bound. Generalization happens only at the enclosing `defn` boundary — that is why `(defn mk3 [] (let [g (fn [:b y] y)] g))` is accepted: `g` is used once, flows to the `defn` boundary, and generalizes there, not at the `let`.

2. **Rank-2 argument.** A polymorphic value passed as an argument and applied at two types inside the callee is rejected by unification: `(defn apply2 [f] (pair (f "x") (f 5)))` fails — the parameter `f` carries a single monotype for the body-check, so it cannot serve both `String` and `Int` (row 19). This is the same restriction [§3.10](#310-rank-1-hindley-milner) states as "a function MUST NOT take a polymorphic function as an argument and use it at two different types within its body."

3. **Result-only variable held unresolved.** A type variable that appears **only in a called function's result** must be fixed to a concrete type by its surrounding use or a concrete type annotation before that use reaches code generation. A named definition that merely returns such a value is admitted and code-less until instantiated (§3.11.3); an unresolved runtime use is the §3.11 ambiguity type error, not a rejection of the returning definition. [Tested+Neg tests/spec_03_types::result_only_var_unused_named_wrapper_accepted, tests/spec_03_types::result_only_var_unresolved_use_ambiguity_not_rank1_neg]

The following definition is accepted:

```clojure
(defn g [] (fn [y] 100))
```

Independent calls are accepted because each is resolved by its own use:

```clojure
(defn main []
  (primitives/pure (add-i64 ((g) 5) ((g) "heap"))))
```

Using one returned function instance at incompatible types is rejected as a
unification conflict; the `let` binding does not generalize it:

```clojure
(defn main []
  (primitives/pure
    (let [f (g)]
      (add-i64 (f 5) (f "heap")))))
```

A runtime result still containing an unresolved type variable is rejected as
an ambiguity type error:

```clojure
(defn main [] (primitives/pure (g)))
```

In the final example, `g` remains an accepted polymorphic definition; the
codegen-reaching use in `main` is rejected. [Tested+Neg tests/shadowing_scope_lookup::result_only_returned_closure_specializes_at_int_and_string, tests/spec_03_types::single_poly_instance_used_at_two_types_value_restriction_neg, tests/spec_03_types::result_only_var_unresolved_use_ambiguity_not_rank1_neg]

> **MUST (f) — a rank-1 polymorphic function value may be returned or contained (written ≡ unwritten).** A definition that returns or contains a function whose type is rank-1 polymorphic (every `∀` at the enclosing definition's own boundary) MUST be accepted, whether or not the returned lambda's parameters carry written annotations. `(defn mk [] (fn [:b y] y))` MUST be accepted with type `∀a. (Fn [] (Fn [a] a))`, and a written `:b` MUST NOT be treated differently from an unwritten parameter. (Row 10.) [S109]

> **MUST (i) — a single polymorphic instance used at two types is rejected (value restriction).** The result of an application bound by `let` MUST NOT be generalized; using that one instance at two distinct types MUST be rejected as a type (unification) conflict. `(let [f (mkid)] (pair (f "x") (f 5)))` MUST be rejected. (Row 18.) [S109]

> **MUST (j) — a polymorphic value applied at two types inside a callee is rejected (rank-2 argument).** A function parameter MUST carry a single monotype for the body-check; a definition whose body applies one parameter at two distinct types MUST be rejected by unification. `(defn apply2 [f] (pair (f "x") (f 5)))` MUST be rejected. This is the [§3.10](#310-rank-1-hindley-milner) "no rank-2 polymorphism" restriction. (Row 19.) [S109]

> **MUST (k) — a result-only variable left unresolved at a codegen-reaching use is the §3.11 ambiguity error, not a rank-1 rejection.** A named definition that returns a value whose free type variable appears only in its result MUST be admitted (sound, code-less until instantiated — [§3.11.3](#3113-a-named-polymorphic-definition-with-result-only-free-variables-is-sound-not-ambiguous), disposition 1). A **use** of such a value that reaches code generation without pinning the variable to a concrete type MUST be rejected as the [§3.11](#311-ambiguous-types) ambiguous-type error, exactly as for an unpinned `[]`/`None` and for return-type dispatch — never as a rejection of the returning definition. [S109]

### 3.3.5 Worked examples
<!-- coverage: [S109] -->

The following table is normative (EBNF `[:a x]` annotation order; `zed : ∀a. Zeroable a => (Fn [] a)` with `Int` and `Float` impls of `Zeroable`; `nadd : (Fn [a a] a)` — numeric add returns `self`; `mkid = (defn mkid [] (fn [y] y)) : ∀a. (Fn [] (Fn [a] a))`; `pair : (Fn [a b] (Pair a b))`). Each row's verdict is a requirement.

| # | Program | Verdict | Why |
|---|---|---|---|
| 1 | `(defn id [:a x] x)` | `∀a. (Fn [a] a)` | bare, never pinned |
| 2 | `(defn f [:a x] (add-i64 1 x))` | `(Fn [Int] Int)`, no error | bare = name; body may pin |
| 3 | `(defn f [:a x :a y] (pair x y))` | ties `x`, `y` | bare relates same-named positions |
| 4 | `(defn f [:a x] :a "hello")` | `(Fn [String] String)`, no error | relate → `String` |
| 5 | `(defn f [:Num x] (nadd x x))` | `∀a. Num a => (Fn [a] a)` | uses only the interface |
| 6 | `(defn f [:Num x] (add-i64 1 x))` | **error** | constraint held abstract; body narrows to `Int` (skolem escape) |
| 7 | `(defn f [:a x] (nadd x x))` | `∀a. Num a => …`, no error | `Num` inferred from use, not asserted |
| 8 | `(defn g [:a x] (fn [:a y] y))` | `∀a. (Fn [a] (Fn [a] a))` | inner `:a` co-refers (lexical) |
| 9 | `(defn h [x] ((fn [:b y] y) 3))` | fine | `b` lambda-owned; `3` is caller-instantiation |
| 10 | `(defn mk [] (fn [:b y] y))` (returned) | `∀a. (Fn [] (Fn [a] a))`, **accepted** | rank-1 poly return; written `:b` ≡ unwritten; each `(mk)` instantiates fresh |
| 11 | `(defn f [] :a 5)` | `(Fn [] Int)`, no error | bare value-position; named, pinned |
| 12 | `(defn f [] :Num 5)` | no error | `Int` satisfies `Num` — value-position constraint = check |
| 13 | `:Int (zed)` | `:Int 0` | value-position concrete type resolves return-type dispatch |
| 14 | `:Float (zed)` | `:Float 0.0` | same method, other impl, chosen by the annotation |
| 15 | `(add-i64 (zed) 5)` | `:Int 5` | surrounding context resolves dispatch |
| 16 | `(zed)` alone | **[§3.11](#311-ambiguous-types) ambiguous-type error** | unresolved return-type poly; sibling of unpinned `[]` |
| 17 | `:Zeroable (zed)` | still [§3.11](#311-ambiguous-types) ambiguous | a value-position constraint does not disambiguate; only a concrete type does |
| 18 | `(let [f (mkid)] (pair (f "x") (f 5)))` | **error** | value restriction: one application-result instance used at two types → unification conflict (MUST i) |
| 19 | `(defn apply2 [f] (pair (f "x") (f 5)))` | **error** | rank-2 argument: param `f` is one monotype, applied at two types (MUST j) |

## 3.4 Type Schemes
<!-- coverage: [Tested tests/spec_03_types::let_polymorphism_identity_two_types; the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_binding_inferred_and_dispatches, tests/s127_impl_fixed::impl_fixed_caller_chosen_variable_not_narrowed_neg, tests/s127_impl_fixed::impl_fixed_display_pasteable] -->

A **type scheme** (or **polytype**) is a type with universally quantified variables and optional trait constraints:

```
forall [v1, v2, ...]. {v1: [T1, T2], v2: [T3]} => T
```

Where:
- `v1, v2, ...` are the quantified type variable identifiers
- The constraints associate each constrained variable with required traits,
  including any required impl-fixed argument. A relation such as
  `receiver: Lookup(a)` requires that receiver's impl to bind its associated
  type to `a`; it does not independently quantify the impl's binding. [S127]
- `T` is the underlying type

A **monomorphic scheme** (or **monotype**) has no quantified variables and no constraints:

```
forall []. {} => Int
```

A type scheme is introduced only at a definition boundary (generalization at `defn`, [§3.5.2](#352-two-pass-checking)); `let` bindings carry monotypes. For the full statement of where the language does and does not admit polymorphism, see [§3.5.5](#355-the-polymorphism-boundary).

### 3.4.1 Constraint Syntax in Display
<!-- coverage: [S131 — partial: the section carried no annotation before S127 and its other text is not assessed; the applied constraint `:(Trait Type) var` in display: Tested tests/s127_impl_fixed::impl_fixed_display_pasteable] -->

Constrained type schemes are displayed using the `:Trait var` notation in parameter position:

```
add :: (Fn [:Num a :Num a] a)
bar :: (Fn [:Num :Eq a :Num :Eq a] a)
```

Multiple constraints on the same variable are listed consecutively before the variable name.

A constraint with an impl-fixed argument uses `:(Trait Type) var`, with the
canonical trait and type names at the REPL. Its argument may itself be a type
variable shared with other positions. The display contract and pasteable
examples are [REPL §1.4](../repl/spec/01-display-format.md#14-type-display). [S127]

### 3.4.2 Examples

```
id       :: forall [a]. {} => (Fn [a] a)
const    :: forall [a, b]. {} => (Fn [a b] a)
add      :: forall [a]. {a: [Num]} => (Fn [a a] a)
show     :: forall [a]. {a: [Display]} => (Fn [a] String)
fmap     :: forall [f, a, b]. {f: [Functor]} => (Fn [(Fn [a] b) (f a)] (f b))
```

## 3.5 Type Inference (Algorithm W)
<!-- coverage: [Tested tests/spec_03_types::defn_return_type_inferred_from_body; the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_binding_inferred_and_dispatches, tests/s127_impl_fixed::impl_fixed_undetermined_or_conflicting_binding_neg, tests/s127_impl_fixed::impl_fixed_caller_chosen_variable_not_narrowed_neg] -->

Cranelisp implements Algorithm W, the classic Hindley-Milner type inference algorithm. The typechecker maintains a mutable substitution map that accumulates type equalities as expressions are checked.

### 3.5.1 Core Operations
<!-- coverage: [S131 — partial: the section carried no annotation before S127 and its other text is not assessed; substitution, instantiation and generalisation keep impl-fixed arguments and their relations: Tested+Neg tests/s127_impl_fixed::impl_fixed_constraint_forms_equivalent, tests/s127_impl_fixed::impl_fixed_call_checked_before_specialisation_neg] -->

The inference algorithm relies on five core operations:

**`fresh_var()`** -- Create a new, unique unification variable `Var(id)`. Each call returns a variable with a globally unique integer identifier.

**`unify(A, B)`** -- Assert that types `A` and `B` are equal. This may extend the substitution map with new bindings. Unification fails (producing a type error) if the types are incompatible. See Section 3.8 for the full unification rules.

**`apply(S, T)`** -- Apply substitution `S` to type `T`, recursively replacing any `Var(id)` that has a mapping in `S` with its resolved type. Application is idempotent when the substitution is fully resolved. It MUST
also substitute through impl-fixed constraint arguments and their type
relations. [S127]

**`instantiate(scheme)`** -- Replace a scheme's quantified variables with fresh unification variables, producing a monotype. Constraints from the scheme are propagated to the fresh variables, including
impl-fixed arguments and their shared-variable relationships; freshening MUST
preserve those relationships. [S127]

**`generalize(T, env)`** -- Quantify over all type variables in `T` that are not free in the environment `env`. Variables with accumulated trait constraints carry those constraints into the resulting scheme.
Generalisation MUST retain impl-fixed constraint arguments and their equations,
including variables occurring in those constraints; callers MUST instantiate
and satisfy them before code specialisation (§7.8). [S127]

### 3.5.2 Two-Pass Checking
<!-- coverage: [S127 — partial: Tested+Neg tests/process_form_dispatch::process_form_dispatch_begin_cluster_resolves_mutual_forward_ref, crates/cranelisp-typecheck/src/program/register/tests.rs::same_cluster_duplicate_direct_definition_is_rejected_during_registration, tests/spec_03_types::helper_after_users_generalised, tests/spec_03_types::recursive_group_generalised_outside, tests/spec_03_types::recursive_group_member_not_generalised_within_group_neg, tests/spec_03_types::parameter_named_like_a_definition_adds_no_dependency — mutual forward reference and the duplicate refusal; a helper written after its users is generalised before them; a recursive group is generalised only when every member is checked; a parameter spelled like a definition adds no dependency (green from S127 wave 4; S127 evidence delta §12 condition 54, §19.23). Pass 2 for an impl's methods: tests/spec_07_traits::default_with_a_result_only_variable_is_used_at_two_types, tests/spec_07_traits::impl_method_with_a_result_only_variable_is_used_at_two_types, tests/spec_07_traits::method_with_a_result_only_variable_is_used_at_two_types_in_later_turns_repl — a method general in a result variable of its own is instantiated independently by two callers in its own cluster and in later turns; tests/spec_03_types::renamed_method_import_caller_before_impl, tests/spec_03_types::renamed_method_reexport_caller_before_impl, tests/spec_03_types::renamed_method_import_impl_before_caller — a caller reaches an impl through a renamed method in either order (green from S127 wave 6; S127 evidence delta §19.32, §19.54, §19.58). **Nonconforming, carried:** a function whose result comes from an overloaded call is generalised before the clause is selected; tests/spec_07_traits::function_result_from_an_overloaded_call_is_typed_before_its_use and tests/spec_07_traits::function_result_from_an_overloaded_call_is_typed_in_a_fixed_position fail on it, older than S127 (S127 evidence delta §19.51, §19.53)] -->

To support forward references and mutual recursion, fully expanded non-macro
definitions are checked as one cluster. At file scope the cluster contains the
module's non-macro definitions; at the REPL it contains the non-macro forms in
one `begin` (see
[§5.13.2](05-definitions.md#5132-repl-input-boundary-and-begin-clusters)).
Macros instead follow the source-ordered checkpoint rule in
[§9.12](09-macros.md#912-bootstrapping-order).

**Pass 1 -- Registration**: Each non-macro binding head and its fresh inference
variables are introduced into private cluster state. For a `defn`, those
variables include its parameter and return types:

```
fact : Fn([t0], t1)    -- parameter and return are unknowns
main : Fn([], t2)
```

This representation is an inference scaffold, not a typechecked or published
provisional signature.

**Pass 2 -- Checking**: Definitions, including explicit impl methods and inherited
defaults under [§7.3.6](07-traits.md#736-inline-constraints-on-type-arguments)
and [§7.1.5](07-traits.md#715-default-method-implementations), are checked and
their function types generalized in dependency order, regardless of textual order. A non-recursive
helper's body is checked and its scheme generalized before its callers are
checked; each caller instantiates that scheme independently. Mutually recursive
functions are checked together with monomorphic recursive references under
[§3.10](#310-rank-1-hindley-milner), then generalized for their callers.
Parameter variables enter the local environment, the inferred body type unifies
with the return variable, and substitutions accumulate within the definitions
being checked.

Generalization inside the cluster does not publish a definition. Only if every
non-macro definition succeeds is the cluster published. A failure publishes
none of the non-macro definitions.

This two-pass approach lets a non-macro definition reference another non-macro
definition in the same cluster regardless of textual order. Recursive and
mutually recursive definitions are handled naturally; it does not make a macro
available before that macro's source-ordered checkpoint succeeds.

### 3.5.3 Inference Rules
<!-- coverage: [S131 — partial: the children unchanged by S127 keep their annotations; the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_binding_inferred_and_dispatches, tests/s127_impl_fixed::impl_fixed_constraint_forms_equivalent, tests/s127_impl_fixed::impl_fixed_call_checked_before_specialisation_neg; registration as the prerequisite of candidate selection is uncovered (S127 evidence delta §11, §12 condition 51)] -->

The following typing judgments define how types are assigned to each expression form. The notation uses:

- `G` for the type environment (mapping names to schemes)
- `S` for the substitution
- `|-` for "entails" (the environment proves the judgment)
- `e : T` for "expression `e` has type `T`"
- `~` for unification

#### Literals

```
-----------
G |- n : Int          (where n is an integer literal)

-----------
G |- x.y : Float      (where x.y is a float literal)

-----------
G |- true : Bool
G |- false : Bool

-----------
G |- "s" : String     (where "s" is a string literal)
```

#### Variable Reference

```
G(x) = forall [a1..an]. C => T
t1..tn = fresh_var()  (one per quantified variable)
T' = T[a1 := t1, ..., an := tn]
constraints from C propagated to t1..tn
--------------------------------------------
G |- x : T'
```

When a variable is referenced, its scheme is looked up in the environment and instantiated with fresh type variables. This is the source of let-polymorphism: each use of a polymorphic name gets independent type variables.

**Module-scope candidate references. [S127 — partial: Tested tests/spec_05_definitions::accessor_cross_type_duplicate_field_name, tests/spec_05_definitions::bare_field_ambiguity_message_lists_both_alternatives; selection among accessors of two types, and the listing of both when unconstrained; registration as its prerequisite is uncovered (S127 evidence delta §11, §12 condition 51)]** After successful registration under §8.6.4, a module-scope spelling may supply several canonical candidates under §8.6.5. Each typed candidate is instantiated independently by the rule above so ordinary unification can eliminate incompatible candidates. The selected declaration is the sole candidate remaining after ordinary constraints settle; if several remain, the reference is a name-ambiguity error rather than a value with a union or overloaded runtime type.

#### Let Binding

```
G |- e1 : T1
G, x : Mono(T1) |- e2 : T2
----------------------------
G |- (let [x e1] e2) : T2
```

The binding value `e1` is inferred, and its type is added to the environment as a monomorphic scheme for the body `e2`. The result type is the type of the body.

Note: `let` bindings use **monomorphic** schemes — there is **no** generalization at `let`. Generalization occurs only at the enclosing `defn` boundary (and the other generalization boundaries per [§3.5](#35-type-inference-algorithm-w)). This is the **language definition**, not an implementation limitation: monomorphic-`let` is a deliberate — and potentially-movable — boundary of the type system, stated in full at [§3.5.5](#355-the-polymorphism-boundary).

#### If Expression

```
G |- c : T_c
unify(T_c, Bool)
G |- e1 : T1
G |- e2 : T2
unify(T1, T2)
----------------------------
G |- (if c e1 e2) : apply(S, T1)
```

The condition MUST unify with `Bool`. Both branches MUST unify with each other. The result type is the (unified) branch type after applying the current substitution.

#### Lambda

```
t1..tn = fresh_var()  (one per parameter)
G, p1:t1, ..., pn:tn |- body : T_body
-------------------------------------------------
G |- (fn [p1 .. pn] body) : Fn([apply(S,t1), ..., apply(S,tn)], apply(S, T_body))
```

Each parameter gets a fresh type variable. The body is inferred in an extended environment. The resulting function type applies the accumulated substitution to both parameter types and return type.

#### Function Application

```
G |- f : T_f
G |- a1 : A1, ..., G |- an : An
t_ret = fresh_var()
unify(T_f, Fn([A1, ..., An], t_ret))
---------------------------------------
G |- (f a1 ... an) : apply(S, t_ret)
```

The callee is inferred, the arguments are inferred left-to-right, and the callee type is unified with a function type constructed from the argument types and a fresh return variable. The result is the return variable after substitution.

If unification fails because the callee accepts more parameters than provided, auto-currying is attempted (see [Section 4](04-expressions.md)).

#### Vec Literal

```
t_elem = fresh_var()
G |- e1 : T1, unify(T1, t_elem)
...
G |- en : Tn, unify(Tn, t_elem)
---------------------------------------
G |- [e1 ... en] : Vec(apply(S, t_elem))
```

All elements MUST have the same type. The result is `Vec` applied to the element type.

#### Match Expression

```
at least one arm has a constructor pattern (§6.1)
G |- scrut : T_scrut
t_result = fresh_var()
for each arm (pattern_i => body_i):
    bindings_i = check_pattern(pattern_i, T_scrut)
    G, bindings_i |- body_i : T_i
    unify(T_i, t_result)
---------------------------------------
G |- (match scrut [pattern1 body1 ...]) : apply(S, t_result)
```

The scrutinee is inferred, then each arm's pattern is checked against the scrutinee type (producing bindings for pattern variables), and the arm body is inferred in the extended environment. All arm bodies MUST unify with a single result type.

Pattern checking rules:
- **Constructor pattern** `(Ctor x y ...)`: The constructor's type MUST unify with the scrutinee type. Each binding variable gets the type of the corresponding field.
- **Variable pattern** `x`: Binds `x` to the scrutinee type.
- **Wildcard pattern** `_`: Matches anything, introduces no bindings.

#### Trace Expression
<!-- coverage: [S20] -->

```
G |- expr : T
---------------------------------------
G |- (trace expr) : Trace
```

The body expression `expr` is inferred normally. The result type of `(trace expr)` is always `Trace`, regardless of the type of `expr`. The type `T` is not preserved in the result type — trace captures runtime information as formatted strings. See [Section 4.12](04-expressions.md#412-trace-expression) for the full evaluation semantics.

### 3.5.4 Worked Example

Consider the factorial function:

```clojure
(defn fact [n]
  (if (= n 0) 1 (* n (fact (- n 1)))))
```

**Pass 1**: Register `fact : Fn([t0], t1)` in private cluster state. This is an
inference scaffold, not a published signature.

**Pass 2**: Infer body with `n : t0`:

1. `(= n 0)`:
   - `=` is an `Eq` trait method: `(Fn [a a] Bool)` with fresh `a = t2`
   - `n : t0`, unify `t0 ~ t2`
   - `0 : Int`, unify `t2 ~ Int`, therefore `t0 ~ Int`
   - Result: `Bool`

2. `(if (= n 0) 1 (* n (fact (- n 1))))`:
   - Condition `Bool` -- matches
   - Then branch: `1 : Int`
   - Else branch: `(* n (fact (- n 1)))`
     - `(- n 1)`: `n : Int`, `1 : Int`, result `Int`
     - `(fact (- n 1))`: `fact : Fn([Int], t1)`, arg `Int`, result `t1`
     - `(* n ...)`: `* : Fn([Int, Int], Int)`, so `t1 ~ Int`
   - Unify branches: `Int ~ Int`

3. Result after substitution: `fact :: (Fn [Int] Int)`

### 3.5.5 The polymorphism boundary
<!-- coverage: [S110] -->

Cranelisp draws a deliberate line through the space of polymorphism: it supports **rank-1 (prenex) polymorphism with generalization only at definition boundaries**, and it does **not** support let-polymorphism or rank-2 / first-class polymorphism. This subsection states that line in full and consolidates requirements that also appear at [§3.3.4](#334-rank-1-polymorphic-function-values-are-returnable-only-rank-2-use-is-unsupported), [§3.4](#34-type-schemes), [§3.10](#310-rank-1-hindley-milner), and [§3.11](#311-ambiguous-types). It **changes no behaviour** — it names the existing boundary as one thing and states it unambiguously.

**The boundary is a language definition, not an implementation limitation.** Everything below is a property of *the language*, decided deliberately. The line is drawn where it is because rank-1 + monomorphic-`let` is the precondition under which every reachable function instance has fully concrete parameter and result types after monomorphisation-from-roots ([§3.10](#310-rank-1-hindley-milner)) — the property that lets value representation stay a backend-internal detail ([§12.1](12-runtime.md#121-value-representation)). The boundary **MAY be shifted in a future language revision** — for example by adopting let-generalisation, which would relax the monomorphic-`let` line below — **if** a concrete scenario shows the boundary limiting real programs. Until such a scenario arises the capability question is deliberately **parked**: the boundary is movable, but it is not currently scheduled to move. The point of stating it here is that the spec says it **one way** — where §3.5.3's `let`-rule note previously hedged monomorphic-`let` as "the current implementation," it is here the normative language definition.

**Supported under the spec (the current boundary).**

- **Generalization at definition boundaries.** A top-level `defn` (and the other generalization boundaries per [§3.5](#35-type-inference-algorithm-w)) generalizes its inferred type into a scheme (see [§3.5.2](#352-two-pass-checking)). This is the sole site at which a type scheme is introduced.
- **Instantiation at every use.** Each reference to a polymorphic name instantiates its scheme with fresh unification variables (the Variable Reference rule in [§3.5.3](#353-inference-rules); [§3.10](#310-rank-1-hindley-milner)); distinct uses receive independent instantiations. This is the sole source of polymorphism in the language.
- **Rank-1 (prenex) polymorphism.** Universal quantification appears only at the outermost level of a scheme ([§3.4](#34-type-schemes), [§3.10](#310-rank-1-hindley-milner)) — never nested inside a function parameter, an ADT field, or any other interior position of a type.
- **Returning or containing a rank-1 polymorphic function value.** A definition may **return or contain** a function whose type is rank-1 polymorphic — every `∀` at the returning definition's own boundary — and a *written* parameter annotation on the returned lambda is identical to an inference-generated variable (written ≡ unwritten). `(defn mk [] (fn [:b y] y))` of scheme `∀a. (Fn [] (Fn [a] a))` is accepted; each call `(mk)` instantiates `a` fresh ([§3.3.4](#334-rank-1-polymorphic-function-values-are-returnable-only-rank-2-use-is-unsupported) MUST (f), row 10).
- **Concrete-type ascription / context resolves return-type-polymorphic dispatch.** A concrete type annotation, or a disambiguating surrounding context, in value position resolves an otherwise-ambiguous return-type-polymorphic form ([§3.3.3](#333-a-value-position-annotation-is-a-check-or-a-resolution-not-an-abstraction) MUST (d), rows 13–15).
- **A result-only-variable definition is sound, code-less until instantiated.** A named definition whose free type variables appear **only in its result** is a legitimate polymorphic scheme — sound, and dead for code generation until a concrete use pins it ([§3.11.3](#3113-a-named-polymorphic-definition-with-result-only-free-variables-is-sound-not-ambiguous); [§3.3.4](#334-rank-1-polymorphic-function-values-are-returnable-only-rank-2-use-is-unsupported) MUST (k); disposition 1 of [§3.11.4](#3114-the-three-dispositions-are-exhaustive-and-consistent)).

**Decisively NOT supported (the boundary line).**

- **Let-polymorphism / let-generalisation.** `let` bindings use **monomorphic** schemes; there is **no** generalization at `let`. A `let`-bound value — application result, variable, or lambda alike — carries a monotype within the binding form, so a single polymorphic instance used at two types is rejected however it is bound. Generalization happens only at the enclosing `defn` boundary; that is why `(defn mk3 [] (let [g (fn [:b y] y)] g))` is accepted (`g` is used once, flows to the `defn` boundary, and generalizes there — not at the `let`) while `(let [f (mkid)] (pair (f "x") (f 5)))` is rejected ([§3.3.4](#334-rank-1-polymorphic-function-values-are-returnable-only-rank-2-use-is-unsupported) MUST (i), row 18). This is the line the former §3.5.3 "current implementation" note stated as tentative and this subsection states as normative.
- **Rank-2 / first-class polymorphism.** A `∀` that survives nested inside a function type and is then used at two different types is unsupported, by two mechanisms already in the type system: a polymorphic *instance* bound as a value and used at two types (value restriction — [§3.3.4](#334-rank-1-polymorphic-function-values-are-returnable-only-rank-2-use-is-unsupported) MUST (i), row 18), and a polymorphic value passed as an argument and applied at two types inside the callee (rank-2 argument — [§3.3.4](#334-rank-1-polymorphic-function-values-are-returnable-only-rank-2-use-is-unsupported) MUST (j), row 19; [§3.10](#310-rank-1-hindley-milner)).
- **A result-only variable at a codegen-reaching use, left unpinned.** Admitting the *definition* (above) does not admit an unpinned *use*: a use that forces code generation with the result variable unpinned is the [§3.11](#311-ambiguous-types) ambiguity error ([§3.3.4](#334-rank-1-polymorphic-function-values-are-returnable-only-rank-2-use-is-unsupported) MUST (k); disposition 2 of [§3.11.4](#3114-the-three-dispositions-are-exhaustive-and-consistent)). Full let-generalisation would lift some such cases; under this boundary that is explicitly the road **not taken**, not a deferred obligation.
- **First-class constrained values / constrained closures.** A constrained function has no concrete monotype until its type variables are pinned at a call site, so it cannot occupy value position ([§3.6.6](#366-restrictions); the constrained-polymorphism corollary of [§3.10](#310-rank-1-hindley-milner)).

## 3.6 Constrained Polymorphism
<!-- coverage: [Tested tests/spec_03_types::constrained_add_int] -->

When a function uses trait methods on type variables and multiple trait implementations exist (e.g., `+` is implemented for both `Num Int` and `Num Float`), the function becomes **constrained polymorphic**. Rather than producing an ambiguity error, the typechecker records the constraints and defers compilation.

### 3.6.1 Constraint Detection

During inference, when a trait method is called on an unresolved type variable and multiple implementations exist for that trait, the type variable acquires a trait constraint:

```clojure
(defn add [x y] (+ x y))
```

Here `+` is a `Num` trait method. The parameter types remain as type variables, but gain the constraint `Num`. The resulting scheme is:

```
add :: forall [a]. {a: [Num]} => Fn([a, a], a)
```

Constraints can also be explicitly annotated on parameters:

```clojure
(defn add [:Num x :Num y] (+ x y))
```

Both forms produce the same constrained scheme.

### 3.6.2 Constraint Propagation

Constraints propagate through three mechanisms:

- **Unification**: When two type variables are unified, their constraint sets are merged.
- **Instantiation**: When a constrained scheme is instantiated, constraints are copied to the fresh type variables.
- **Generalization**: Constraints on variables that are being quantified are preserved in the resulting scheme.

### 3.6.3 Monomorphisation
<!-- coverage: [Tested+Neg tests/shadowing_scope_lookup::result_only_returned_closure_specializes_at_int_and_string, tests/cache::cache_result_only_returned_closure_specializations_agree_uncached_cold_and_warm, tests/spec_03_types::result_only_var_unused_named_wrapper_accepted, tests/spec_03_types::result_only_var_unresolved_use_ambiguity_not_rank1_neg] -->

A polymorphic definition is specialized using the concrete substitutions for
its generalized type variables. These substitutions may be determined by
argument types, by constraints on the result from its surrounding use or a
concrete type annotation, or by both.

Each use independently instantiates the definition's scheme. This includes
zero-argument functions and variables occurring only within the result type,
including returned functions and containers.

Identical argument types do not imply identical specializations when the
required result types differ. Deferred trait resolutions use the resulting
concrete substitutions.

A codegen-reaching use whose type variables remain unresolved MUST produce
the ambiguity type error specified in §3.11. A named polymorphic definition
is not rejected merely because it requires specialization at a later use.

### 3.6.4 Name Mangling
<!-- coverage: [Tested+Neg crates/cranelisp-types/src/module/tests.rs::result_only_substitutions_distinguish_instances_and_reuse_equal_vectors, crates/cranelisp-types/src/module/tests.rs::demand_key_uses_storage_symbol_but_excludes_diagnostic_site] -->

Internal names for generic specializations are implementation-defined. Their
identity MUST distinguish the definition and its concrete generic
substitutions, including substitutions determined only from result context.
The encoding of that identity is not language syntax.

### 3.6.5 Iterative Monomorphisation

If a constrained function calls another constrained function, the inner call generates additional monomorphisation requests. The typechecker processes these iteratively until no new requests remain, ensuring that transitive specialization chains are fully resolved.

### 3.6.6 Restrictions

- **No first-class constrained values**: A constrained function cannot be used as a value (e.g., passed to a higher-order function) because the concrete types are not known. The expression `(let [f add] ...)` where `add` is constrained produces a type error. The function MUST be called with arguments so that the concrete types can be determined.

- **No constrained closures**: Closures that capture constrained functions are not supported.

## 3.7 Higher-Kinded Types
<!-- coverage: [Tested+Neg tests/spec_07_traits::hkt_deftrait_declaration_with_type_constructor_parameter_succeeds, tests/spec_07_traits::hkt_impl_on_primitive_type_is_rejected_neg; Tested tests/spec_07_traits::generic_function_over_every_functor_run_link_repl] -->

Cranelisp supports **type constructor parameters** in trait declarations. This enables abstractions over type constructors -- types that take type arguments to produce concrete types (e.g., `Option`, `List`).

### 3.7.1 Type Constructor Variables

In a trait declaration, a lowercase parameter may range over type constructors (kind `* -> *`) rather than concrete types (kind `*`):

```clojure
(deftrait (Functor f)
  (fmap [:(Fn [a] b) func :(f a) x] (f b)))
```

Here `f` is a **constructor variable**. The expressions `(f a)` and `(f b)` represent the application of `f` to type arguments `a` and `b` respectively.

### 3.7.2 Type Constructor Application

The type system represents constructor variable applications as `TyConApp`:

```
TyConApp(f_id, [A1, ..., An])
```

This represents the type expression `(f A1 ... An)` -- the constructor variable `f` applied to type arguments. `TyConApp` is an intermediate form that exists only during type checking. By code generation time, all `TyConApp` nodes MUST be resolved to concrete `ADT` types through substitution. There is zero runtime cost.

### 3.7.3 TyConApp Unification

When a `TyConApp` unifies with a concrete `ADT`, the constructor variable binds to the unapplied type constructor:

```
TyConApp(f, [Var(a)])  ~  ADT("Option", [Int])
  => f  |-> ADT("Option", [])     (the constructor itself)
  => a  |-> Int
```

After substitution, any other occurrence `TyConApp(f, [Var(b)])` becomes `ADT("Option", [apply(S, Var(b))])` -- the constructor applied to whatever `b` resolves to.

When two `TyConApp` nodes unify:

```
TyConApp(f1, [A1, ..., An])  ~  TyConApp(f2, [B1, ..., Bn])
  => f1 |-> Var(f2)    (if f1 != f2)
  => unify(A1, B1), ..., unify(An, Bn)
```

### 3.7.4 Implementing HKT Traits
<!-- coverage: [Tested+Neg tests/spec_07_traits::qualified_hkt_impl_trait_reference_resolves_canonical_home_and_dispatches, tests/spec_07_traits::hkt_impl_on_user_well_kinded_adt_dispatches, tests/spec_07_traits::hkt_impl_wrong_arity_pair_rejected_neg] -->

Implementations supply a trait-constructor pairing whose constructor target is
a bare type constructor name:

```clojure
(impl (Functor f) (Functor Option)
  (defn fmap [g opt]
    (match opt
      [None None
       (Some x) (Some (g x))])))
```

The slot-2 pairing head is a trait reference and may be bare or
module-qualified; it MUST resolve to the same trait as slot 1. The target
`Option` (not `(Option a)` and not a qualified type name) is matched against
the constructor variable `f`. The typechecker validates that the target's
arity matches the expected constructor arity -- `Option` takes 1 type
parameter, matching the usage `(f a)` in the trait declaration.

Primitive types (`Int`, `Bool`, `String`, `Float`) are rejected as HKT impl targets because they are not type constructors.

### 3.7.5 Kind Checking

Kind checking is **implicit**. There is no explicit kind annotation syntax (e.g., `* -> *`). Instead, the arity of a constructor variable is determined by its usage in method signatures: if `f` appears as `(f a)`, it has arity 1; if as `(f a b)`, arity 2. Validation occurs at impl registration time when the target type's parameter count is checked against the expected arity.

### 3.7.6 Dispatch
<!-- coverage: [S131 — partial: a higher-kinded method with no constructor-bearing parameter (§7.2.2, S125-Q3) has no cell; otherwise Tested+Neg tests/spec_07_traits::generic_function_over_every_functor_run_link_repl] -->

HKT trait methods dispatch through the standard trait resolution mechanism (see [Section 7](07-traits.md)). The dispatch parameter is determined by scanning the method's parameter types for the first one containing a constructor application. For `fmap`, the second parameter `(f a)` carries the constructor, so dispatch uses the second argument. Every HKT method must have such a parameter; declaration-time refusal when none exists is specified in [§7.2.2](07-traits.md#722-method-signatures).

A named generic function may call an HKT method while its constructor variable
is unresolved; the function infers the constructor's trait requirement.
[§7.8](07-traits.md#78-constrained-polymorphism-interaction) specifies these
generic wrappers and their limitations. At a concrete call, the constructor
must satisfy the inferred requirement and selects the method implementation.

### 3.7.7 Examples

```clojure
(fmap inc (Some 5))               ; => (Some 6)    -- dispatches to fmap$Option
(fmap inc (list 1 2 3))           ; => (list 2 3 4) -- dispatches to fmap$List
(fmap inc None)                   ; => None         -- dispatches to fmap$Option
(fmap (fn [x] (* x 2)) (Some 3)) ; => (Some 6)
```

## 3.8 Unification Rules
<!-- coverage: [Tested tests/spec_03_types::unification_int_vs_string_errors] -->

Unification asserts that two types are equal, extending the substitution map as needed. The following table defines all unification cases. Both input types have the current substitution applied before matching.

### 3.8.1 Trivial Cases

| Left | Right | Result |
|---|---|---|
| `Int` | `Int` | Success |
| `Bool` | `Bool` | Success |
| `String` | `String` | Success |
| `Float` | `Float` | Success |

Primitive types unify only with themselves.

### 3.8.2 Variable Binding

```
unify(Var(id), T):
    if T = Var(id):  success (same variable)
    if occurs(id, T):  ERROR "infinite type"
    else:  record id |-> T in substitution
```

When unifying two distinct type variables `Var(id1)` and `Var(id2)`, the constraints of both variables are merged onto the surviving variable.

The **occurs check** prevents construction of infinite types. If variable `id` appears anywhere within type `T` (other than as `T` itself), unification fails. For example, unifying `t0` with `Fn([t0], Int)` would create the infinite type `Fn([Fn([Fn([...], Int)], Int)], Int)`.

### 3.8.3 Function Types

```
unify(Fn([P1..Pn], R1), Fn([Q1..Qm], R2)):
    if n != m:  ERROR "arity mismatch"
    for i in 1..n:  unify(Pi, Qi)
    unify(R1, R2)
```

Function types unify when they have the same number of parameters. Parameters are unified pairwise, then return types are unified.

### 3.8.4 Algebraic Data Types

```
unify(ADT(name1, [A1..An]), ADT(name2, [B1..Bm])):
    if name1 != name2:  ERROR "type mismatch"
    if n != m:  ERROR "type argument count mismatch"
    for i in 1..n:  unify(Ai, Bi)
```

ADTs unify when they have the same name. Type arguments are unified pairwise.

**Type identity is nominal and fully-qualified.** The `name` compared above is the ADT's fully-qualified identity — its home module together with its type name (`FQTypeName`), not the bare name. Two ADTs declared in **different modules** are therefore **distinct types even when they share a bare name and have byte-identical definitions**: `primitives/Option` and `fn.option/Option` do NOT unify, and a value of one does not match a constructor pattern of the other (`primitives/None` does not match `fn.option/Option`'s `None`). This is the standard nominal-typing property; structural coincidence never causes two independently-declared types to be interchangeable. It is the type-system backdrop for the use-site name-resolution discipline in [§8.6.5](08-modules.md#865-use-site-selection-and-ambiguity): because same-named types from different modules are genuinely different, the fully-qualified reference (`module/Name`) is the unambiguous way to name exactly the one intended.

### 3.8.5 Type Constructor Application

```
unify(TyConApp(f, [A1..An]), ADT(name, [B1..Bm])):
    if n != m:  ERROR "arity mismatch"
    record f |-> ADT(name, []) in substitution
    for i in 1..n:  unify(Ai, Bi)

unify(TyConApp(f1, [A1..An]), TyConApp(f2, [B1..Bm])):
    if n != m:  ERROR "arity mismatch"
    if f1 != f2:  record f1 |-> Var(f2) in substitution
    for i in 1..n:  unify(Ai, Bi)
```

When a `TyConApp` meets a concrete `ADT`, the constructor variable is bound to the bare type constructor (the ADT name with empty type arguments). When two `TyConApp` nodes meet, one constructor variable is bound to the other.

### 3.8.6 Incompatible Types

All other combinations produce a type error:

```
unify(Int, Bool):       ERROR "type mismatch: Int vs Bool"
unify(Fn(..), ADT(..)): ERROR "type mismatch"
unify(Int, Fn(..)):     ERROR "type mismatch"
```

Unification is symmetric: `unify(A, B)` and `unify(B, A)` produce the same result.

## 3.9 Type Annotations
<!-- coverage: [Tested+Neg crates/cranelisp-frontend/src/reader/tests.rs::annotation_fold_is_recursive_and_stacks, crates/cranelisp-frontend/src/reader/tests.rs::annotation_fold_rejects_dangling_delimiters_at_introducer, tests/spec_03_types::annotated_params_int, tests/spec_03_types::annotation_expression_standalone, tests/spec_03_types::annotation_expression_neg_not_variable_lookup; the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_constraint_forms_equivalent, tests/s127_impl_fixed::impl_fixed_contradiction_refused_at_definition_neg, tests/s127_impl_fixed::impl_fixed_display_pasteable] -->

The annotation form is **`:Type form`** — the `:Type` (or `:(Applied Type)`) introducer is a reader-macro-style prefix that **binds the immediately-following form**, in **all** positions, and is never a standalone atom or variable reference (e.g. `:(Option Int) None`, `:(Vec Int) []`). It is **not** written `(: Type form)`: a parenthesised bare-colon (or leading-`:Type`) list is an ordinary application, not an annotation. This is the syntax used both to annotate a value expression (see [§4.9](04-expressions.md#49-type-annotation)) and to pin an otherwise-ambiguous polymorphic form to a concrete type (see [§3.11](#311-ambiguous-types)). The remainder of this section covers annotations in parameter position.

Type annotations constrain the inferred type of a parameter. They appear as colon-prefixed symbols before parameter names in `defn` and `fn` forms:

```clojure
(defn add [:Int x :Int y] (+ x y))   ; concrete type annotations
(defn show-it [:Display x] (show x)) ; trait constraint annotation
```

### 3.9.1 Concrete Annotations

A concrete type annotation (`:Int`, `:Bool`, `:String`, `:Float`, or a user-defined type name) unifies the parameter's type variable with the named type. This constrains inference and can catch type errors earlier.

### 3.9.2 Trait Constraint Annotations
<!-- coverage: [Tested+Neg tests/spec_08_modules::fq_stacked_bound_trait_through_alias_resolves_in_aliased_module, tests/spec_03_types::declared_trait_bound_is_checked_at_the_call_site, tests/spec_03_types::declared_bound_pinned_through_recursive_group_without_impl_neg, tests/spec_03_types::declared_bound_pinned_through_recursive_group_with_impl, tests/spec_03_types::declared_bound_same_argument_outside_the_group_neg — a declared bound pinned through a recursive group is checked against the impls (green from S127 wave 5; S127 evidence delta §19.31); Tested+Neg tests/spec_07_traits::bare_bound_on_a_parameterised_trait_is_refused_run_and_repl_neg, tests/spec_07_traits::applied_and_plain_bounds_and_impl_heads_are_unchanged_run_and_repl, tests/spec_07_traits::method_variable_bound_dispatches_at_two_types_run, tests/spec_07_traits::method_variable_bound_narrowed_by_impl_body_neg, tests/spec_07_traits::method_variable_bound_narrowed_by_inherited_default_neg, tests/spec_07_traits::method_variable_bound_unsatisfied_at_call_neg] -->

A trait name annotation (`:Num`, `:Display`, `:Eq`, `:Ord`, etc.) adds a trait constraint to the parameter's type variable without fixing it to a concrete type. The parameter remains polymorphic but is restricted to types that implement the named trait.

A trait method signature MAY constrain a caller-chosen type variable other
than `self`, using the same constraint annotations. In a default or impl
method body, that constrained variable MUST remain abstract under §3.3.2:
the body may use its declared bound's interface but MUST NOT narrow it to a
concrete type. A caller MAY instantiate it at any type satisfying the bound.
This variable is distinct from a declared impl-fixed binder (§7.1, §7.3.6).

Multiple annotations can be stacked on a single parameter:

```clojure
(defn foo [:Num :Display x] ...)  ; x must implement both Num and Display
```

Stacking is **nesting**, not a flat run: each `:` binds the immediately-following form at read time (§1.4.5), so `:Num :Display x` is `Num` applied to (`Display` applied to `x`). A chain of length greater than one denotes the conjunction of its constraints on the innermost subject; a chain of length one is the ordinary single annotation of §3.9.1/§3.9.2. [S115]

**Applied trait constraints. [S127]** For `(deftrait (Lookup [a]) …)`,
`:(Lookup Int) s` requires that the type of `s` implements `Lookup` with its
impl-fixed binding equal to `Int`. It neither gives `s` type `Int` nor denotes
a runtime trait object or container type. `:(Lookup a)` relates the binding to
the type variable `a` in the surrounding definition. No bracket spelling is
used in annotations.

A trait whose declaration head has a parameter MUST NOT be used bare as a
bound, in any bound position. For `(Lookup [a])`, write `:(Lookup a) s` or
`:(Lookup Int) s`; `:Lookup s` MUST be refused. For a constructor-parameter
trait such as `(Functor f)`, `:Functor x` MUST also be refused. Its requirement
is inferred from method use; it has no written bound form today, and
`:(Functor f) x` remains refused. A refusal MUST explain what the writer can
write: an applied bound for an impl-fixed parameter, or method use with an
inferred requirement for a constructor parameter. No exact diagnostic wording
is prescribed. A trait without a declared parameter, such as `Display`, still
admits `:Display x`. These rules concern bounds; `impl` heads are unchanged
(§7.3). [Tested+Neg tests/spec_07_traits::bare_bound_on_a_parameterised_trait_is_refused_run_and_repl_neg, tests/spec_07_traits::applied_and_plain_bounds_and_impl_heads_are_unchanged_run_and_repl]

Without a written bound, inference MUST retain the impl-fixed binding relation
determined by uses, as in §7.8.

### 3.9.3 Annotation Resolution
<!-- coverage: [S131 — partial: the section carried no annotation before S127 and its other text is not assessed; an annotation head that resolves as a trait with an impl-fixed binder: Tested tests/s127_impl_fixed::impl_fixed_constraint_forms_equivalent] -->

When the annotation name could denote either a type or a trait, the typechecker first considers visible concrete-type candidates. If exactly one exists, it supplies the type reading. If several exist, the annotation name is ambiguous and MUST be canonically qualified (§8.6.5). Only when no type candidate exists does the typechecker consider trait candidates, which likewise require qualification when several remain. If neither category has a candidate, a type error is produced. [Tested+Neg crates/cranelisp-typecheck/src/resolve/tests.rs::named_type_ignores_same_spelling_trait_method_candidate, crates/cranelisp-typecheck/src/resolve/tests.rs::named_type_reports_all_same_spelling_type_candidates]

The same resolution precedence applies to an application in an annotation:
a head resolving as a type constructor has the ordinary applied-type meaning;
a head resolving as a trait with an impl-fixed binder has the parameterised
constraint meaning of §3.9.2. Qualification disambiguates names under the same
type-before-trait rule. [S127]

### 3.9.4 Bounds Inside Type Expressions
<!-- coverage: [Tested+Neg tests/spec_03_types::bound_type_variable_in_a_type_annotation, tests/repl_introspection::constraint_inside_an_applied_type_is_displayed, tests/s127_impl_fixed::impl_fixed_display_pasteable] -->

A written type expression MAY constrain a type variable using the same trait
annotation vocabulary as a parameter: `:Display a`, stacked bounds such as
`:Display :Eq a`, or an applied bound such as `:(Lookup Int) a` (§3.9.2).
The subject MUST be a type variable, not a concrete type or `self`.
The grammar is defined in [§2.4](02-grammar.md#24-type-expressions).

A bound inside a type expression MUST follow the bound rules of the
surrounding position. The notation does not admit bounds in a position that
otherwise refuses them. In a required trait-method signature, the written
bound declares part of the method's contract (§3.9.2); in a definition's
parameter annotation it constrains the inferred type (§3.3.2). In a
value-position annotation it is a check or resolution under §3.3.3.

For illustrative user-defined traits `Display` and `Report`:

```clojure
(deftrait Display (show [self] primitives/String))
(deftrait Report
  (report-with [self :(Fn [:Display a] primitives/String) f :a x]
    primitives/String))

(defn format-with [:(Fn [:Display a] primitives/String) formatter :a x]
  (formatter x))
(defn format-any [:(Fn [a] primitives/String) formatter :a x]
  (formatter x))
```

The required method's contract ties `f`'s input and `x` to one caller-chosen
`a` satisfying `Display`. An implementation MUST hold that variable abstract
and MAY use its declared bound's interface, such as calling `show` on `x`.
The annotated wrapper `format-with` likewise requires `Display`; the
unbounded wrapper `format-any` imposes no such requirement. An annotation
MUST NOT substitute for checking the definition's body: it constrains that
check, and a contradiction is a type error.

Occurrences of `a` co-refer under §3.3.1. A bound nested inside a function
type introduces no inner quantification boundary: these examples use one
`a` per call and remain subject to the rank-1 restriction of §3.10.

## 3.10 Rank-1 Hindley-Milner
<!-- coverage: [S124 — partial: tests/regression::mono_tier2_fold_accumulator_not_over_monomorphised is cited on the function-recursion bullet it observes, and the implementation rows below carry their own cells; candidate filtering has no cell] -->

Cranelisp is a **rank-1** (prenex, predicative) Hindley-Milner language. Universal quantification appears only at the outermost level of a type scheme (see [§3.4](#34-type-schemes)) — never nested inside a function parameter, an ADT field, or any other position within a type. This is a normative property of the type system, and the following requirements MUST hold. (Rank-1 with generalization only at definition boundaries — and, correspondingly, no let-polymorphism and no rank-2 polymorphism — is the language's deliberate polymorphism boundary, stated in full at [§3.5.5](#355-the-polymorphism-boundary).)

- **No quantified types in value position.** A value never has a polytype. Every value, binding, parameter, and field carries a **monotype** at the point it is used. A type scheme exists only as the generalized signature of a top-level definition (and other generalization boundaries per [§3.5](#35-type-inference-algorithm-w)); a scheme is not itself a first-class value that can be applied at two different types. There is no rank-2 (or higher) polymorphism: a function MUST NOT take a polymorphic function as an argument and use it at two different types within its body, and a single polymorphic *instance* bound as a value MUST NOT be used at two different types (value restriction — see [§3.3.4](#334-rank-1-polymorphic-function-values-are-returnable-only-rank-2-use-is-unsupported)). A definition MAY, however, **return or contain** a function whose type is rank-1 polymorphic — every `∀` at the returning definition's own boundary (prenex): `(defn mk [] (fn [:b y] y))` of scheme `∀a. (Fn [] (Fn [a] a))` is **accepted**, because each call instantiates it at one concrete type, and the returned function is a value only at that instantiated monotype (see [§3.3.4](#334-rank-1-polymorphic-function-values-are-returnable-only-rank-2-use-is-unsupported)). [S84; rank-1-return corrected S109]

- **Instantiation at every use site.** Each reference to a polymorphic name instantiates its scheme with fresh unification variables (see the Variable Reference rule in [§3.5.3](#353-inference-rules)). Distinct uses of the same polymorphic name receive independent instantiations; this is the sole source of polymorphism in the language. [S84]

- **Candidate filtering does not add overload search. [Uncovered S121 — kept at S127: the edit adds only "after §8.6.4 registration"; no cell shows that filtering never searches combinations of choices across uses]** When one module-scope spelling has several typed candidates after §8.6.4 registration (§8.6.5), inference MAY eliminate a candidate whose freshly-instantiated scheme cannot unify with the ordinary constraints at that use. It MUST NOT branch, backtrack, or enumerate combinations of choices across uses. Constraints may propagate normally and candidate filtering may be revisited to a fixed point; if that process does not leave exactly one candidate at each reference, the source MUST disambiguate with a canonical qualification or a concrete annotation. This deliberately rejects a program whose only resolution could be discovered by combinatorial overload search.

- **Monomorphic recursion (functions).** A recursive (or mutually recursive) call MUST use the *same* monotype instantiation of the recursive definition that is in force while its body is being checked — it MUST NOT instantiate the definition polymorphically at the recursive call. Polymorphic recursion (a recursive call at a type strictly more general than, or otherwise differing from, the enclosing definition's checked instantiation) is **not supported** and MUST be rejected as a type error. This is the standard Hindley-Milner restriction for functions. [Tested+Neg tests/regression::mono_tier2_fold_accumulator_not_over_monomorphised, tests/spec_07_traits::s124_fr_monomorphic_control_run, tests/spec_07_traits::s124_fr_growing_run, tests/spec_07_traits::s124_fr_second_type_run]

- **Implementation re-entry and finite instantiation.** A trait dispatch from an implementation's body to that same implementation at another instantiation is an ordinary dispatch, not polymorphic recursion, whether the re-entry is direct, goes through a constrained helper function, or goes through another implementation. [Tested tests/spec_07_traits::s124_q7_a_int_run, tests/spec_07_traits::s124_q7_a_bool_run, tests/spec_07_traits::s124_q7_a_shrink_run, tests/spec_07_traits::s124_q7_a_grow_once_run, tests/spec_07_traits::s124_q7_b_sibling_run, tests/spec_07_traits::s124_q7_c_helper_run, tests/spec_07_traits::s124_q7_d_box_first_run, tests/spec_07_traits::s124_q7_d_opt_first_run — direct, sibling-member, helper and two-implementation re-entry, each also under `--link` and at the REPL; the `Bool` leg rejects a redirect to the enclosing instance]

  A conforming implementation MUST impose an instantiation depth limit of at least 64 and MUST reject a chain of implementation instantiations exceeding that limit with a type error. [Tested+Neg tests/spec_07_traits::s124_depth_64_run, tests/spec_07_traits::s124_two_member_depth_64_link, tests/spec_07_traits::s124_depth_65_run, tests/spec_07_traits::s124_two_member_depth_65_run, tests/spec_07_traits::s124_f_pr_run, tests/spec_07_traits::s124_f_pr_helper_run, tests/spec_07_traits::s124_f_pr_4_box_first_demand_run, tests/spec_07_traits::s124_f_pr_4_opt_first_demand_run — 64 levels accepted and 65 refused as a type error, counted in implementation instantiations; `s124_two_member_depth_64_run` ends on signal 11 in some runs (ACT-1070)]

  An implementation whose body has a growing re-entry MUST be accepted when declared; the instantiation-depth type error MUST be reported when an instance is demanded, in the REPL on the turn that first demands it. [Tested+Neg tests/spec_07_traits::s124_f_pr_uncalled_control_run, tests/spec_07_traits::s124_f_pr_run, tests/spec_07_traits::s124_f_pr_repl_demand — the declaration is accepted, and the demanding turn reports the error]

  **Limit rationale (informative).** Exact termination of implementation instantiation is undecidable; the depth limit supplies a decisive, testable refusal boundary. Together with the function rule above, this keeps full monomorphisation-from-roots (see [§3.6.3](#363-monomorphisation)) finite and complete.

**Constrained-polymorphism corollary.** The restrictions in [§3.6.6](#366-restrictions) — no first-class constrained values, no constrained closures — are a direct consequence of rank-1: because a constrained function has no concrete monotype until its type variables are pinned at a call site, it cannot occupy value position (where a monotype is required). Rank-1 is the broader guarantee; [§3.6.6](#366-restrictions) is its constrained-polymorphism instance. [S84]

**Why this matters (informative).** Rank-1, monomorphic recursion for functions, and rejection of non-terminating implementation instantiation ensure that **every reachable function instance has fully concrete parameter and result types** once the program is monomorphised from its roots. In an accepted program, the set of `(definition, concrete-type-arguments)` instances reachable from the program entry points is finite, and each is compiled to a concrete specialization. A trait method's type is declared by the trait and the implementation head, so no method type is inferred at re-entry. This is why representation can be a backend-internal detail (see [§12.1](12-runtime.md#121-value-representation)) and why no unresolved type variable ever needs a runtime representation — a property the ambiguity rule in [§3.11](#311-ambiguous-types) makes total by rejecting any *codegen-reaching* use that retains a free variable (a named polymorphic definition stays sound and code-less until a concrete use pins it; a bare polymorphic value at the REPL is displayed by introspection — see [§3.11.4](#3114-the-three-dispositions-are-exhaustive-and-consistent)).

## 3.11 Ambiguous Types
<!-- coverage: [S84] -->

Cranelisp has **no defaulting rule.** There is no Haskell-style numeric defaulting and no implicit selection of a concrete type for an otherwise-unconstrained type variable. An unconstrained type variable is never silently resolved to `Int`, `()`, or any other type.

### 3.11.1 The ambiguity rule is scoped to codegen-reaching value positions
<!-- coverage: [Tested+Neg tests/regression::mono_ambiguous_unconstrained_top_level_var_rejected_neg, tests/spec_05_definitions::unpinned_local_in_clause_matches_standalone_twin_neg, tests/spec_05_definitions::ambiguous_clause_diagnostic_cites_standalone_equivalence] -->

**Typecheck produces only concrete types.** A residual type variable remaining in a **codegen-reaching value form** after inference is a **type error** (ambiguous). The source MUST disambiguate it with a `:Type form` annotation (see [§3.9](#39-type-annotations) and [§4.9](04-expressions.md#49-type-annotation)) for the program to compile. A free type variable is **ambiguous** exactly when a value carrying it must be turned into a runtime value — i.e., when it **reaches code generation** — and no reachable use site pins it to a concrete type. Ambiguity is a property of a *use that forces codegen*, not a property of a type or a definition in isolation.

**The strictness is full concreteness — no type variable — NOT machine-shape determinacy.** There is **no representation-based exemption.** Cranelisp does **not** admit an unpinned form merely because its runtime representation would be the same whatever the type variable resolves to (e.g. "always a heap pointer", "always a closure"). A form whose finalized type retains a free type variable in a codegen-reaching value position is rejected even when its machine shape is determinate. The following are **all type errors** when their type variable is unpinned in a codegen-reaching position:

- `(Vec a)` — e.g. the empty vec-literal `[]` (see [§4.10](04-expressions.md#410-vec-literal)) used at an unresolved element type;
- `(Fn [a] a)` — a polymorphic function value at an unresolved type;
- `(Option a)` — e.g. the bare nullary constructor `None` used at an unresolved payload type;
- any other type retaining a free variable that reaches codegen.

**Ambiguity is a type error.** If a polymorphic value with a free type variable must be **monomorphised for code generation** — because it occupies a value position that is actually evaluated to a runtime value (e.g., a value bound by `let` and consumed at runtime, an argument passed to a function that is itself evaluated, the operand of an arithmetic or constructor application that produces a runtime result) — and **no reachable use site pins the variable to a concrete type**, the program MUST be rejected with a type error. There is no concrete instance to compile (no machine representation is the point — even a determinate one does not rescue an unpinned variable), and Cranelisp does not default; therefore the form is rejected rather than admitted. [S84]

The diagnostic intent is to report this as an **ambiguous type** at the site of the unresolved variable and to direct the user to add a type annotation (see [§3.9](#39-type-annotations) and [§4.9](04-expressions.md#49-type-annotation)) that pins the variable. Worked examples:

- `(is-some None)` — `None` has type `(Option a)`; if `a` is not pinned by any reachable use and the application reaches codegen, this is **ambiguous → error**. Fix by annotating the constructor concrete: `(is-some :(Option Int) None)`.
- `(id [])` — `[]` has type `(Vec a)`; if the element type `a` is unpinned and the application reaches codegen, this is **ambiguous → error**. Fix by annotating the literal concrete: `(id :(Vec Int) [])`.
- `(identity None)` evaluated as a runtime value, whose result type is `(Option a)` with `a` unconstrained and reaching codegen with no pinning use site, is ambiguous; annotating it `:(Option Int) (identity None)` (or pinning `None` itself, `(identity :(Option Int) None)`) resolves the ambiguity (see [§4.9.2](04-expressions.md#492-applied-type-annotations)).
- `(Ok 42)` constructed as a runtime value has type `(Result Int b)`: the `Int` is determined by the payload `42`, but the `Err`-arm payload variable `b` is a **phantom** — it appears in the value's type but no `b`-typed runtime value is ever materialised by the `Ok` constructor. **A phantom variable is NOT exempt.** Any free type variable in a codegen-reaching value position — whether it *occurs in* a materialised payload or is a phantom type-argument with no runtime witness — is ambiguous, because no concrete instance can be chosen and Cranelisp does not default. `(Ok 42)` reaching codegen with `b` unpinned is therefore **ambiguous → error**; fix by annotating the construction concrete: `:(Result Int String) (Ok 42)`. Symmetrically `(Err "oops")` is `(Result a String)` with phantom `a`, pinned by `:(Result Int String) (Err "oops")`. (The rule is full concreteness — *no free variable* — not "every variable that names a materialised value"; phantom and occurring variables are treated identically.) [S84]

In each case the annotation is the `:Type form` form — the `:Type` reader-macro-style introducer binding the immediately-following form (see [§4.9](04-expressions.md#49-type-annotation)). It is **not** written `(: Type form)` (a parenthesised bare-colon list is an application, not the annotation — see [§4.9](04-expressions.md#49-type-annotation) and [§2.3.8](02-grammar.md#238-type-annotation)).

#### 3.11.1.1 Why import-site restriction cannot resolve this (rationale)
<!-- coverage: [S84] -->

Restricting *import* ambiguity does **not** avoid the use-site ambiguity rule, and so cannot replace it. An imported polymorphic type — e.g. `Option` imported as `(Option a)` with **no concrete type specified** at the import — can legitimately be used at **two different concrete types within a single module** (`(Option Int)` in one expression, `(Option String)` in another). There is therefore no single concrete type the import could be pinned to: pinning at the import would be wrong for at least one use. The ambiguity is intrinsically a property of each **use site**, not of the import. The only sound resolution is to require the **source to annotate the ambiguous form** at the use site that reaches codegen without pinning. This is why §3.11.1 is a use-site/codegen rule, and why no amount of import-level discipline removes the need for it.

### 3.11.2 A bare polymorphic value at the REPL is NOT ambiguous
<!-- coverage: [S84] -->

Entering a **bare, unpinned polymorphic value** at the REPL — `None` (type `∀a. (Option a)`), `[]` (type `∀a. (Vec a)`), or any other value whose finalized type retains an unconstrained, legitimately-quantified scheme variable — is **NOT an error.** Such an input does not reach code generation as a runtime value: there is no slot to fill, no specialization to emit, and no machine representation to choose. Instead, the REPL **displays the value's polymorphic type via introspection**, in `:Type value` form (e.g. `:(…/Option a) Option.None`, or the `Vec` type prefix with `[]`). This is the self-documenting-REPL principle: every valid language construct entered at the REPL produces useful feedback — here, the form's polymorphic type — rather than an opaque rejection. §3.11 here fixes only that this case is a **type-display disposition, not an ambiguity error**; the normative display contract for it is owned by `repl/spec/01-display-format.md` §1.5.1. [S84]

This does not weaken the no-defaulting rule: the REPL does **not** pick a concrete type for the displayed value. It reports the value's polymorphic type as-is. The §3.11.1 ambiguity error still fires the moment that same value is placed in a position that forces codegen without pinning the variable (e.g. `(let [x None] (some-runtime-use x))` where `x` must become a runtime value at an unpinned type).

### 3.11.3 A named polymorphic definition with result-only free variables is SOUND, not ambiguous
<!-- coverage: [Tested+Neg tests/spec_03_types::result_only_var_unused_named_wrapper_accepted, tests/spec_03_types::result_only_var_unresolved_use_ambiguity_not_rank1_neg, tests/shadowing_scope_lookup::result_only_returned_closure_specializes_at_int_and_string] -->

A **named top-level definition** whose generalized scheme retains free type variables that appear **only in its result** — `(defn empty [] [])` of type `∀a. (Fn [] (Vec a))`, `(defn ambig [] None)` of type `∀a. (Fn [] (Option a))`, or any `pure`/`empty`-style nullary constructor wrapper — is **admitted, not rejected.** Under rank-1 HM (see [§3.10](#310-rank-1-hindley-milner)), such a definition is a legitimate polymorphic scheme: it is **dead for code generation until instantiated at a concrete use site**, where instantiation-at-use (§3.10) pins the variable and monomorphisation mints a concrete instance for that use. The definition itself emits no specialization; only its concrete uses do. [S84]

This admitting-the-definition / rejecting-the-unpinned-use pair sits on the polymorphism boundary consolidated at [§3.5.5](#355-the-polymorphism-boundary): the result-only-variable definition is supported; a result-only variable at a codegen-reaching use, left unpinned, is decisively not.

The ambiguity error of §3.11.1 is therefore about a **use that forces code generation without pinning the variable** — never about the *definition*. A named polymorphic definition that is never concretely used is sound and simply contributes no code; a named polymorphic definition that *is* concretely used is monomorphised at each pinning use site. Rejecting such definitions would also reject every `empty`/`pure`-style library function, which is not the intent: there is no carve-out needed because there is no rule to carve out — a definition is not a codegen-reaching value position.

**Definitions are mono sources with polymorphic schemes — not ambiguous.** The ambiguity error is a **use-site / codegen property only**. The following are **definitions**, each a single mono source carrying a polymorphic scheme, and **none is ambiguous**:

- A **polymorphic constructor definition** — e.g. `None` declared by `(deftype (Option a) None (Some [:a v]))`. There is **exactly one `None`** (a single polymorphic constructor of scheme `∀a. (Option a)`); there is no definition-site ambiguity because there is nothing to choose between — `None` is one constructor, used at whatever concrete `a` each use site pins. Likewise `Some`, and every other constructor.
- A **generic `defn`** — e.g. `(defn id [x] x)` of scheme `∀a. (Fn [a] a)`. The definition is one function; its uses are monomorphised at the concrete types they pin.
- The **vec-literal special form** itself (`[...]`, see [§4.10](04-expressions.md#410-vec-literal)) — a variadic special form whose zero-element case `[]` has scheme `(Vec a)`. The form is one mono source; an individual unpinned `[]` is ambiguous only at a codegen-reaching *use*, never as "the form."

Ambiguity arises only when a **use** of one of these reaches code generation with its instantiated type variable left unpinned (disposition 2, §3.11.4). The same `None` may be used at `(Option Int)` in one place and `(Option String)` in another; each such use is pinned independently — which is exactly why import-site restriction cannot resolve the ambiguity (see [§3.11.1.1](#31111-why-import-site-restriction-cannot-resolve-this-rationale)) and the *source must annotate* the unpinned use.

### 3.11.4 The three dispositions are exhaustive and consistent
<!-- coverage: [S84] -->

A polymorphic form whose finalized type retains a free type variable falls into exactly one of three dispositions, and these are exhaustive:

1. **Named definition (or any non-concrete definition with result-only free variables) → admitted, code-less until use.** The definition is a legitimate scheme; it produces no specialization on its own and is monomorphised at each concrete use site. (At the implementation level, such a definition is *slot-less* in the symbol table — it carries no code-generation slot until a concrete use mints one; see [§3.6.3](#363-monomorphisation) and [§12.1](12-runtime.md#121-value-representation).)

2. **A use in a codegen-reaching value position with the variable unpinned → ambiguity type error (§3.11.1).** A runtime value must be produced at an unresolved type, no use site pins it, and Cranelisp does not default; the program is rejected with an "ambiguous type; add an annotation" error.

3. **A bare polymorphic value displayed at the REPL → type-display via introspection (§3.11.2), not an error.** No runtime value is produced; the REPL reports the value's polymorphic type.

These three are consistent: each rests on the same principle — *a type variable never reaches code generation*. A non-concrete definition reaches it only after a concrete use pins it (disposition 1); a codegen-forcing use with no pinning use site is rejected before it can (disposition 2); a REPL bare display never reaches codegen at all (disposition 3). No defaulting occurs in any of the three.

**Rationale (informative).** Under full monomorphisation-from-roots (see [§3.6.3](#363-monomorphisation) and [§3.10](#310-rank-1-hindley-milner)), there is no concrete instance to compile for a form whose type retains an unconstrained variable — there is nothing to specialize it to, and no machine representation to choose. Rejecting *codegen-reaching* ambiguous uses (rather than defaulting) keeps value representation a backend-internal detail and makes the invariant "no unresolved type variable reaches code generation" **total**: legitimately-quantified scheme variables are eliminated by instantiation-at-use (§3.10); a residual free variable in a codegen-reaching position is caught as a type error (disposition 2) rather than reaching the backend; and a bare polymorphic value at the REPL is displayed by introspection (disposition 3) rather than forced through codegen. The invariant is preserved *because* the ambiguity check is scoped to the positions that would otherwise violate it — not by rejecting every polymorphic form.

> **Enforcement seam (informative — for implementers).** This is a *rule*; the *check* that realizes it is a typechecker responsibility, performed at the **post-inference generalization/finalization boundary**, before code generation. The check fires for a form that must be monomorphised for codegen (disposition 2) whose finalized type still contains a free unification variable that no reachable instantiation pins; it MUST raise a type error ("ambiguous type; add an annotation"). It MUST NOT fire for a named polymorphic definition with result-only free variables (disposition 1 — sound, dead-for-codegen until instantiated) nor for a bare polymorphic value entered at the REPL for display (disposition 3 — reported via introspection). At the implementation level the structural slot model realizes dispositions 1 and 3: a non-concrete definition is slot-less (it carries no code-generation slot, and is monomorphised at concrete use sites that mint concrete instances), and a bare-value REPL input is read by introspection rather than compiled; the ambiguity check is the typechecker-side complement to the backend's "no type variable reaches codegen" structural property, together making a residual type variable at code generation impossible by construction. The typechecker's `contains_var`-style residual-variable detector, applied at codegen-reaching value positions, is the natural site for this check.
