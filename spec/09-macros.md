# 9. Macros
<!-- coverage: [Uncovered S121] -->

This section defines the compile-time macro system in Cranelisp. Macro clause
bodies obey ordinary Cranelisp function typing and use the same code generation
pipeline as user functions, but `defmacro` introduces a macro declaration rather
than language-visible functions for its clauses. Compiled clauses transform
S-expression values before type checking and are invoked during expansion — no
separate interpreter is required.

Names introduced by macro-produced definitions follow
[§1.4.9](01-lexical.md#149-names-introduced-by-definitions), including its
refusal and diagnostic requirements and its auto-gensym exception.

## 9.1 Sexp Data Model
<!-- coverage: [Uncovered S121] -->

The macro system operates on S-expression values. Two algebraic data types are provided by the compiler in a synthetic `macros` module. These types are immutable and not user-modifiable.

### 9.1.1 SList Type

```clojure
(deftype (SList a)
  SNil
  (SCons [:a shead :(SList a) stail]))
```

`SList` is a singly linked list used to represent sequences of S-expressions. It is distinct from the user-visible `List` type to decouple the macro system from user-modifiable standard library code.

- `SNil` -- the empty list (nullary constructor, tag 0)
- `(SCons shead stail)` -- a cons cell with head element and tail list

### 9.1.2 Sexp Type

```clojure
(deftype Sexp
  (SexpInt [:Int sval])
  (SexpFloat [:Float sval])
  (SexpBool [:Bool sval])
  (SexpStr [:String sval])
  (SexpSym [:String sname])
  (SexpList [:(SList Sexp) sitems])
  (SexpBracket [:(SList Sexp) sitems])
  (SexpAnnotated [:Sexp stype :Sexp sform]))
```

Each variant represents one kind of S-expression:

| Variant | Description | Example source |
|---|---|---|
| `SexpInt` | Integer literal | `42` |
| `SexpFloat` | Float literal | `3.14` |
| `SexpBool` | Boolean literal | `true` |
| `SexpStr` | String literal | `"hello"` |
| `SexpSym` | Symbol (identifiers, operators, keywords) and the rest marker (§1.4.8) | `foo`, `+`, `defn`, `&rest` |
| `SexpList` | Parenthesized list `(...)` | `(+ 1 2)` |
| `SexpBracket` | Bracketed list `[...]` | `[x y z]` |
| `SexpAnnotated` | Annotated form — the read-time `:Type <form>` fold (§1.4.5) | `:Int 5` [S115] |

Payload labels are prefixed with `s` (e.g., `sval`, `sname`, `sitems`) for clear runtime-layout and documentation identities. They belong to sum-constructor arms and therefore generate no callable accessors (§5.2.6); repeated labels such as `sval` and `sitems` do not create module-scope collisions.

**Rest markers are one `SexpSym`.** A rest marker (§1.4.8) is a single `Sexp` value whose `sname` is `&` immediately followed by the parameter name. Both source spellings produce the same value: `&rest` and `& rest` each marshal to `(SexpSym "&rest")`, never to an `&` element followed by a separate name element. This holds wherever the marker occurs, including quoted data and macro arguments: `'[x & rest]` is a bracket of two elements, `(SexpSym "x")` and `(SexpSym "&rest")`. [S122 — no committed evidence of the marshalled value: crates/cranelisp-frontend/src/reader/tests.rs::test_parse_ampersand_in_bracket pins the two-form read result for unquoted source only; nothing observes `(SexpSym "&rest")` in quoted data or a macro argument]

**`SexpAnnotated` — what the annotation halves hold. [S115]** `stype` is the annotation half **with the colon stripped**: `:Int 5` marshals to `(SexpAnnotated (SexpSym "Int") (SexpInt 5))`, and `:(Fn [a] a) f` to `(SexpAnnotated (SexpList …) (SexpSym "f"))`. The half is an ordinary `Sexp`, not a distinguished type value — macros quote, unquote, and destructure it like any other form; that it must denote a type expression (§2.4) is checked when the annotated form is built into an expression, not when it is read or marshalled. `sform` is the annotated subject. Stacked annotations nest (`:A :B x` → `SexpAnnotated` whose `sform` is another `SexpAnnotated`).

### 9.1.3 Module Availability

Both `Sexp` and `SList` live in the synthetic `macros` module, which is compiler-seeded (like the `primitives` module). They are NOT automatically imported — modules that need bare access to Sexp constructors (e.g., for pattern matching on macro arguments) MUST include `(import [macros [*]])`. Qualified access (`macros/SexpSym`, etc.) is always available without import.

Simple quasiquote-based macros work without importing the macros module, because the expander emits qualified constructor references (`macros/SexpSym`, `macros/SCons`, etc.) internally. Only macros that directly reference Sexp constructors in their body (e.g., pattern matching on `SexpList`) require the explicit import.

### 9.1.4 Marshalling

At macro expansion time, the implementation MUST convert between its internal S-expression representation and the runtime `Sexp` ADT values:

- Before calling a macro function, the implementation converts each argument from internal form to a heap-allocated `Sexp` ADT value.
- After the macro function returns, the implementation converts the result from a runtime `Sexp` ADT value back to the internal form.

The heap layout of marshalled values follows the standard ADT representation defined in Section 12.1.4. The details of the marshalling functions are implementation-defined.

## 9.2 Macro Definition
<!-- coverage: [S124 — partial: Tested+Neg tests/spec_09_macros::macro_body_calls_helper_function_in_run_mode, tests/annotation_fold_macro_arg_0708.rs::annotation_folds_in_macro_argument_position, tests/annotation_fold_macro_arg_0708.rs::macro_two_arg_call_without_annotation_control_green; §9.2.3 fails for a clause without a fixed parameter] -->

### 9.2.1 Syntax
<!-- coverage: [Tested+Neg tests/spec_09_macros::s124_r1_rest_tail, tests/spec_09_macros::s124_r1_spaced_rest, tests/spec_09_macros::s124_r1_two_rest, tests/spec_09_macros::s124_r1_nested_tail, tests/spec_09_macros::s124_r1_nested_two, tests/spec_09_macros::s124_r1_trailing, tests/spec_09_macros::s124_r1_rest_destructure_control, tests/spec_09_macros::s124_r1_destructure_control, tests/spec_09_macros::s124_r1_rest_control, tests/spec_09_macros::s124_r1_nested_control, tests/spec_09_macros::s124_r1_zero_control] -->

```ebnf
defmacro_form  = '(' 'defmacro' name docstring? clause+ ')'
               | '(' 'defmacro-' name docstring? clause+ ')'

clause         = params body                    ;; single-clause shorthand
               | '(' params body ')'            ;; explicit clause

name           = symbol
docstring      = string
params         = '[' param* ('&' symbol)? ']'
param          = symbol | bracket_pattern
bracket_pattern = '[' symbol* ('&' symbol)? ']'
body           = expr
```

A macro rest parameter MUST be a simple symbol; `[& [a b]]` MUST be rejected. Fixed bracket parameters and rest capture inside a bracket pattern remain permitted.

The `defmacro` form defines a named compile-time macro. The `defmacro-` variant defines a module-private macro.

```clojure
(defmacro name [params] body)
(defmacro name [params & rest] body)
(defmacro name "docstring" [params] body)
(defmacro- name [params] body)
```

### 9.2.2 Parameters

Each parameter receives a value of type `Sexp`. When the macro is invoked as `(name arg1 arg2 arg3)`, each argument S-expression is passed as a separate `Sexp` value to the corresponding parameter.

The `& rest` syntax captures all remaining arguments as a single value of type `(SList Sexp)`. The `&` MUST appear before exactly one parameter name in the parameter list, and that parameter MUST be the last. The name MAY follow the `&` after whitespace or immediately: `& rest` and `&rest` are equivalent (§1.4.8). [Tested crates/cranelisp-frontend/src/defmacro/tests.rs::parse_rest_param, crates/cranelisp-frontend/src/defmacro/tests.rs::parse_rest_param_with_space, tests/spec_09_macros::repl_defmacro_rest_splice — rest capture and the equivalence of the two spellings only; the "exactly one" and "MUST be the last" constraints have no committed evidence]

**Annotated arguments are ONE argument. [S115]** Because `:Type <form>` folds at read time (§1.4.5), an annotation in a macro-call argument list is **not** a separate argument: the annotation and the form it binds arrive as a **single** `SexpAnnotated` value. Argument counts therefore match what the user wrote — `(def x :Int 5)` is a **two**-argument call to `def` (`x`, and the annotated `5`), and it MUST NOT be reported as a three-argument arity failure. Two obligations follow for macro authors:

- **A macro that only transports an argument is annotation-correct for free.** A clause that binds an argument and splices it into a template (`~value`) carries the `SexpAnnotated` node through unexamined, so the annotation survives into the expansion. `def` and `const` (§9.10) need no special handling.
- **A macro that structurally matches its arguments' constructors owns its arms.** Handing such a macro an annotated argument produces an ordinary match failure at the macro — a located macro-level error, not a compiler artifact. To accept annotated arguments, the macro adds a `(macros/SexpAnnotated t f)` arm (to inspect, re-attach, or discard the annotation).

```clojure
(def x :Int 5)          ; two macro arguments: x, and (SexpAnnotated (SexpSym "Int") (SexpInt 5))
```

```clojure
;; Fixed arity: two Sexp parameters
(defmacro my-if [cond body]
  `(if ~cond ~body 0))

;; Variadic: one Sexp parameter, rest captured as (SList Sexp)
(defmacro my-add [& args]
  `(+ ~@args))

;; Non-normative library illustration: thread-first-fold is an imported helper.
;; Mixed: one fixed Sexp, rest as (SList Sexp)
(defmacro -> [x & forms]
  (thread-first-fold x forms))
```

### 9.2.3 Return Type Constraint
<!-- coverage: [S124 — partial: the fixed-parameter shape is Tested+Neg tests/spec_09_macros::macro_body_non_sexp_int_rejected_neg, tests/spec_09_macros::macro_body_non_sexp_bool_rejected_neg, tests/spec_09_macros::macro_nullary_quoted_body_control; a clause with no fixed parameter is checked too (ACT-1057; tests/spec_09_macros::macro_nullary_non_sexp_rejected_at_definition_neg, tests/spec_09_macros::macro_rest_only_non_sexp_rejected_at_definition_neg, tests/spec_09_macros::macro_multi_clause_nullary_non_sexp_rejected_at_definition_neg, tests/spec_09_macros::macro_nullary_non_sexp_repl_rejects_without_publication_neg; green in S127 wave 4's full run; the turn is older and not dated by `qa`)] -->

The body of a macro MUST return a value of type `Sexp`. If the body has any other type, the implementation MUST report a compile-time error.

```clojure
;; Valid: body returns Sexp
(defmacro always-one [] (SexpInt 1))

;; INVALID: body returns Float — compile-time error
(defmacro bad [] 3.14)
;; Error: macro 'bad' body has type Float, expected Sexp
```

### 9.2.4 Docstrings

An optional string literal MAY appear between the macro name and the parameter list. This string serves as documentation and is accessible via REPL introspection commands.

```clojure
(defmacro list "Construct a list from elements" [& elems]
  (sfold (fn [acc e] `(Cons ~e ~acc)) `Nil (sreverse elems)))
```

### 9.2.5 Macro Body Capabilities

Macro bodies are full Cranelisp expressions. They MAY use:

- Pattern matching (`match`) on `Sexp` and `SList` values
- Lambda functions (`fn`)
- Local bindings (`let`)
- Calls, *at expansion time*, to functions defined in **dependency modules** (modules typechecked before the macro's defining module) and to **macros** defined earlier in the same module. A macro body MUST NOT call a same-module non-macro function at expansion time — same-module `defn`/`def`/`const` definitions are processed after macro expansion (§9.12) and do not exist when the macro expands; such a helper MUST live in a dependency module (see §8.10.3, §8.12.2, §9.3.4)
- Recursive calls (including via helper functions)
- All `Sexp` and `SList` constructors

Macro bodies MUST NOT perform IO operations. Their result type is `Sexp`, not `IO Sexp`.

### 9.2.6 Multi-Clause Macros
<!-- coverage: [Tested+Neg tests/spec_09_macros::defmacro_multi_clause_dispatch, src/expander.rs::no_matching_clause_error_reports_user_span_and_clause_arities] -->

A `defmacro` form MAY contain multiple clauses. Each clause is a `([params] body)` pair enclosed in parentheses:

```clojure
(defmacro cond "Multi-way conditional with mandatory default"
  ([x] x)
  ([x body & rest] `(if ~x ~body (cond ~@rest))))
```

When a single `[params] body` pair is provided without enclosing parentheses, it is treated as a single-clause macro (the original syntax). Multi-clause and single-clause forms are interchangeable when there is only one clause.

At expansion time, clauses are tried in definition order — the first matching clause wins. A clause matches when:

1. The number of positional arguments matches the clause's fixed parameter count (or the clause has a rest parameter `&`).
2. Any bracket pattern parameters (see Section 9.2.7) match the corresponding argument's structure and element count.

If no clause matches, the implementation MUST report a compile-time error naming the macro and the argument count.

Each clause body obeys ordinary function typing and is compiled independently
through the ordinary code generation pipeline. The dispatch occurs at expansion
time, not at compile time of the macro definition.

The `defmacro` form introduces only its named macro into the language namespace.
Any compiler-generated binding used to store or execute an individual clause is
not a module value: it MUST NOT be imported or referenced, whether by an
unqualified or qualified name, and MUST NOT be called except by macro expansion.
The representation and names of such bindings are implementation-defined.

```clojure
;; Recursive base/step pattern:
(defmacro list
  ([] `Nil)
  ([x & rest] `(Cons ~x (list ~@rest))))

;; Arity dispatch:
(defmacro str
  ([] (SexpStr ""))
  ([x] `(show ~x))
  ([x & rest] `(str-concat (show ~x) (str ~@rest))))

;; IO sequencing:
(defmacro do
  ([x] x)
  ([x & rest] `(let [_ ~x] (do ~@rest))))
```

### 9.2.7 Bracket Destructuring Parameters

A parameter in a macro clause MAY be a bracket pattern instead of a plain symbol. A bracket pattern matches an argument that is an `SexpBracket` (square-bracket form) and destructures its contents:

```clojure
;; [name expr] matches a bracket with exactly 2 elements
(defmacro my-let [[name expr] body]
  `(let [~name ~expr] ~body))

;; [a & rest] matches a bracket with 1+ elements
(defmacro first-of [[a & rest]]
  a)

;; [] matches an empty bracket
(defmacro empty? [[]]
  `true)
```

Bracket patterns support the same `&` rest syntax as top-level parameter lists. Without a rest parameter, the bracket MUST contain exactly the number of fixed names. With a rest parameter, it MUST contain at least the number of fixed names; remaining elements are collected into an `(SList Sexp)`.

If a call-site argument is not an `SexpBracket`, or if its element count does not match, the clause does not match (and the next clause is tried in a multi-clause macro, or an error is reported in a single-clause macro).

Bracket destructuring composes with multi-clause dispatch. The `derive` macro uses both:

```clojure
(defmacro derive [& traits] dt]
  ...)  ; traits is a bracket pattern, dt is a plain Sexp
```

## 9.3 Macro Expansion
<!-- coverage: [Tested tests/spec_09_macros::macro_used_before_defmacro_is_unresolved; Tested+Neg tests/spec_09_macros::s130_template_bare_name_binds_in_the_defining_module, tests/spec_09_macros::s130_template_path_reads_the_defining_modules_aliases_and_parent] -->

### 9.3.1 Pipeline Position

Macro expansion occurs after S-expression parsing and before AST construction and type checking:

```
Source text
  --> [S-expression parser] --> Sexp tree
  --> [Macro expander]      --> Expanded Sexp tree
  --> [AST builder]         --> AST
  --> [Type checker]        --> [Code generator] --> Executable
```

### 9.3.2 Expansion Process

When the expander encounters a list form `(name arg1 arg2 ...)` where `name` is a registered macro:

1. For multi-clause macros, each clause is tested in definition order: the argument count and any bracket pattern constraints are checked against the call-site arguments. The first matching clause is selected. If no clause matches, a compile-time error is reported.
2. Each argument `arg1`, `arg2`, ... is marshalled from the internal S-expression representation to a runtime `Sexp` ADT value.
3. For variadic macros (clauses with `&` rest), the arguments beyond the fixed parameters are collected into an `(SList Sexp)` value. For bracket pattern parameters, the argument's bracket contents are destructured into individual bindings.
4. The compiled macro function for the selected clause is called with the marshalled arguments.
5. The return value (a runtime `Sexp` ADT) is marshalled back to the internal S-expression representation.
6. The result replaces the original macro call form.
7. The result is re-expanded (see Section 9.3.3).

### 9.3.3 Re-expansion and Fixed Point

After a macro produces its expansion, the result MUST be re-expanded. This allows macros to expand into calls to other macros. Expansion continues until the result contains no more macro calls (a fixed point is reached).

Implementations SHOULD limit the number of expansion iterations to prevent infinite loops. The recommended limit is 500 iterations. If the limit is exceeded, the implementation MUST report a compile-time error.

```clojure
;; Macro expanding to another macro call:
(defmacro double-list [a b]
  `(list ~a ~a ~b ~b))

(double-list 1 2)
;; First expansion:  (list 1 1 2 2)
;; Second expansion: (Cons 1 (Cons 1 (Cons 2 (Cons 2 Nil))))
;; Fixed point reached (no more macros)
```

### 9.3.4 Macro Availability and Definition Order
<!-- coverage: [Tested+Neg tests/spec_09_macros::s125_q4_macro_private_outside_run, tests/spec_09_macros::s125_q4_macro_private_submodule_run, tests/spec_09_macros::s125_q4_macro_public_run, tests/spec_09_macros::s125_q4_function_private_outside_run, tests/spec_09_macros::s125_q4_function_private_submodule_run, tests/spec_09_macros::s125_q4_function_public_run, tests/spec_09_macros::s125_q4_macro_private_outside_repl, tests/spec_09_macros::s125_q4_macro_private_submodule_repl, tests/spec_09_macros::s125_q4_macro_public_repl, tests/spec_09_macros::s125_q4_function_private_outside_repl, tests/spec_09_macros::s125_q4_function_private_submodule_repl, tests/spec_09_macros::s125_q4_function_public_repl — a reference introduced by an expansion is checked against the caller's visibility (S125-Q4): a private macro or function of the defining module is refused outside its subtree and accepted inside it, and a public one is accepted, REPL and `--run`; Tested+Neg tests/spec_09_macros::s130_template_bare_name_binds_in_the_defining_module, tests/spec_09_macros::s130_template_path_reads_the_defining_modules_aliases_and_parent, tests/template_scope_heap::s130_template_call_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_value_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_name_captured_by_a_closure_under_a_caller_local_balances, tests/spec_09_macros::s130_template_type_names_read_the_defining_module, tests/spec_09_macros::s130_template_name_with_two_candidates_is_selected_by_type, tests/spec_09_macros::s130_template_name_absent_from_its_module_is_refused_neg, tests/cache::s130_template_reference_keeps_its_module_in_a_cached_and_a_generic_caller] [Tested tests/spec_09_macros::s124_macro_sibling_outerq_subject_repl, tests/spec_09_macros::s124_macro_sibling_outerq_subject_run, tests/spec_09_macros::s124_macro_sibling_outerq_subject_link, tests/spec_09_macros::s124_macro_sibling_outer_subject_repl, tests/spec_09_macros::s124_macro_sibling_outer_subject_run, tests/spec_09_macros::s124_macro_sibling_outer_subject_link, tests/spec_09_macros::s125_1100_expand_parity_preserves_user_argument — an expansion that calls a macro of its own module, bare or qualified, expands in a using module that imports only the outer macro, in every mode; a user argument stays as written; Tested+Neg tests/spec_09_macros::s130_template_bare_name_binds_in_the_defining_module, tests/spec_09_macros::s130_template_path_reads_the_defining_modules_aliases_and_parent, tests/template_scope_heap::s130_template_call_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_value_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_name_captured_by_a_closure_under_a_caller_local_balances, tests/spec_09_macros::s130_template_type_names_read_the_defining_module, tests/spec_09_macros::s130_template_name_with_two_candidates_is_selected_by_type, tests/spec_09_macros::s130_template_name_absent_from_its_module_is_refused_neg, tests/cache::s130_template_reference_keeps_its_module_in_a_cached_and_a_generic_caller] [Tested+Neg tests/s76_macro_availability::macro_used_before_defmacro_is_unresolved_neg, tests/s76_macro_availability::macro_defined_before_use_expands, tests/spec_09_macros::macro_persists_across_evals; Tested+Neg tests/spec_09_macros::s130_template_bare_name_binds_in_the_defining_module, tests/spec_09_macros::s130_template_path_reads_the_defining_modules_aliases_and_parent, tests/template_scope_heap::s130_template_call_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_value_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_name_captured_by_a_closure_under_a_caller_local_balances, tests/spec_09_macros::s130_template_type_names_read_the_defining_module, tests/spec_09_macros::s130_template_name_with_two_candidates_is_selected_by_type, tests/spec_09_macros::s130_template_name_absent_from_its_module_is_refused_neg, tests/cache::s130_template_reference_keeps_its_module_in_a_cached_and_a_generic_caller] -->

**A macro MUST be defined before it is used, in source order.** Within a module (and within a REPL `(begin …)` cluster), a `defmacro` is available only to forms that *follow* its successful compilation checkpoint (§9.12.1). A use of a name that appears textually before its `defmacro`, or after a failed `defmacro` attempt for which no prior definition exists, is **not** a macro call: it is an ordinary reference that passes through to the AST builder, and fails name resolution there if the name is otherwise undefined. (This is the *defmacro-before-use* rule; it is the same rule whether the code runs in the REPL or in a batch file — see [Section 5.13.2](05-definitions.md#5132-repl-input-boundary-and-begin-clusters).) Once a checkpoint succeeds, a failure in a later form does not withdraw that macro.

**A macro template's free references may name only:** (a) definitions in modules that are **dependencies** of the macro's defining module — i.e. modules typechecked before it (the compiler typechecks-and-compiles such a dependency just-in-time when an expansion first needs it; per §8.5.4 lazy loading); and (b) **macros**, including macros defined earlier in the same module (macros are the compile-time layer and depend only on prior modules). **Such template references MUST NOT name a same-module non-macro definition** (a `defn`, `def`, `const`, `deftype` constructor, or trait method defined in the same module). Such definitions are processed *after* macro expansion (see the three-pass model, §9.12) and do not exist when the macro expands; a macro that needs a helper MUST place that helper in a dependency module, or inline the logic into the macro body.

Template-authored references MUST retain the defining context specified in
§9.8, for bare names and qualified names alike, including references to other
macros during re-expansion. Caller-supplied arguments and deliberately introduced
names retain the caller's context under that section; the template-reference
restriction above does not move an argument's references into the macro's
dependency scope. [Tested+Neg tests/spec_09_macros::s130_template_bare_name_binds_in_the_defining_module, tests/spec_09_macros::s130_template_path_reads_the_defining_modules_aliases_and_parent, tests/spec_09_macros::s130_argument_and_introduced_binding_keep_the_callers_context]

References introduced by a macro expansion MUST satisfy visibility from the
caller's module (§8.7.3). An expansion that references a private macro of its
defining module MUST be refused when invoked outside that module's subtree.
Qualification conveys identity, not access; it does not bypass this check.

The module dependency graph is **acyclic**: a dependency typechecked before a module cannot in turn depend on that module.

Forbidding same-module non-macro expansion-time references is what makes REPL session regeneration round-trip-safe. A session written back to a single batch file recompiles identically, because every expansion-time reference resolves against a dependency — not against a same-file definition that would not yet exist at expansion in the regenerated file. The rule is therefore uniform across the REPL and batch: there is no REPL-vs-batch macro-availability divergence.

### 9.3.5 Span Attribution

The expanded S-expressions SHOULD carry the source location (span) of the original macro call site. This means that error messages resulting from expanded code point to where the macro was invoked, not where the macro was defined.

### 9.3.6 Qualified Macro References
<!-- coverage: [Tested tests/s76_macro_availability::fq_macro_reference_expands_without_import, tests/process_form_dispatch::process_form_dispatch_macro_after_import_succeeds_in_one_eval; Tested+Neg tests/spec_09_macros::s130_template_bare_name_binds_in_the_defining_module, tests/spec_09_macros::s130_argument_and_introduced_binding_keep_the_callers_context] -->

Macros MAY be invoked through qualified names (`module/macro-name`) without an explicit `import`. A qualified macro reference is resolved during macro expansion (the compile-time pass): the compiler lazy-loads, typechecks, and compiles the referenced module just-in-time (per §8.5.4), then expands the macro. There is no syntactic distinction between a qualified macro call and a qualified function call; the distinction is made when the compiler resolves the entry.

For a qualified macro reference written in a template, §9.8 determines the
referring module; a reference supplied in a caller argument keeps the caller
as its referring module. [Tested+Neg tests/spec_09_macros::s130_template_bare_name_binds_in_the_defining_module, tests/spec_09_macros::s130_argument_and_introduced_binding_keep_the_callers_context — a macro head and an argument]

Qualified macro references are **not** constrained by source order within the referring module — they target a dependency module, which is always typechecked before the referring module (the dependency graph is acyclic, §9.3.4). This asymmetry is intentional: in-module macro availability follows the defmacro-before-use rule (§9.3.4), while cross-module macro references are available as soon as their defining module can be loaded and typechecked.

**Same-spelled macro candidates. [Uncovered S121 — kept at S127: the edit adds only the deferral to §8.6.4, which compares value declarations; no cell selects among same-spelled macro candidates]** Imports, re-exports, and module-local declarations MAY expose several canonical declarations under one bare spelling subject to §8.6.4 registration. Macro expansion occurs before HM inference, so later value-type information MUST NOT select among candidates at a macro call head. If compile-time syntactic resolution does not leave exactly one macro declaration — including when a same-spelled function remains a possible ordinary call — the bare call is ambiguous and MUST use the macro's canonical `module/macro-name`. The macro declaration introduced by `defmacro` is not a value outside invocation position and is eliminated by syntactic context under §8.6.5. Compiler-generated clause bindings are not language-namespace candidates at all (§9.2.6).

## 9.4 Quasiquote
<!-- coverage: [Tested+Neg tests/spec_09_macros::quasiquote_with_unquote, crates/cranelisp-frontend/src/quasiquote/tests.rs::quote_and_quasiquote_preserve_annotated_node_shape, crates/cranelisp-frontend/src/quasiquote/tests.rs::annotation_half_splice_is_rejected_in_quasiquote, crates/cranelisp-frontend/src/quasiquote/tests.rs::annotation_subject_splice_is_rejected_in_quasiquote, crates/cranelisp-frontend/src/quasiquote/tests.rs::unquote_is_processed_in_both_annotated_halves; Tested+Neg tests/spec_09_macros::s130_template_bare_name_binds_in_the_defining_module, tests/spec_09_macros::s130_template_path_reads_the_defining_modules_aliases_and_parent, tests/template_scope_heap::s130_template_call_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_value_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_name_captured_by_a_closure_under_a_caller_local_balances, tests/spec_09_macros::s130_template_type_names_read_the_defining_module, tests/spec_09_macros::s130_template_name_with_two_candidates_is_selected_by_type, tests/spec_09_macros::s130_template_name_absent_from_its_module_is_refused_neg, tests/cache::s130_template_reference_keeps_its_module_in_a_cached_and_a_generic_caller, tests/spec_09_macros::s130_argument_and_introduced_binding_keep_the_callers_context] -->

Quasiquote is reader syntax for template-based S-expression construction. It avoids the verbosity of manually calling `Sexp` constructors.

### 9.4.1 Syntax

| Syntax | Name | Meaning |
|---|---|---|
| `` `form `` | Quasiquote | Wrap `form` as `Sexp` constructor calls |
| `~expr` | Unquote | Evaluate `expr` (MUST produce `Sexp`) and splice result in |
| `~@expr` | Unquote-splicing | Evaluate `expr` (MUST produce `(SList Sexp)`) and splice each element |

Quasiquote is parsed at the S-expression level as syntactic sugar:

- `` `form `` parses as `(quasiquote form)`
- `~expr` parses as `(unquote expr)`
- `~@expr` parses as `(unquote-splicing expr)`

During expansion, quasiquote forms are desugared into explicit `Sexp` constructor calls using `SexpSym`, `SexpInt`, `SexpList`, `SCons`, `SNil`, etc.

### 9.4.2 Quasiquote Semantics
<!-- coverage: [Tested+Neg tests/spec_09_macros::s130_template_bare_name_binds_in_the_defining_module, tests/spec_09_macros::s130_template_path_reads_the_defining_modules_aliases_and_parent, tests/template_scope_heap::s130_template_call_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_value_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_name_captured_by_a_closure_under_a_caller_local_balances, tests/spec_09_macros::s130_template_type_names_read_the_defining_module, tests/spec_09_macros::s130_template_name_with_two_candidates_is_selected_by_type, tests/spec_09_macros::s130_template_name_absent_from_its_module_is_refused_neg, tests/cache::s130_template_reference_keeps_its_module_in_a_cached_and_a_generic_caller, tests/spec_09_macros::s130_argument_and_introduced_binding_keep_the_callers_context, tests/spec_09_macros::s130_hy2_built_symbols_keep_their_text — the paragraphs tagged below; the constructor mapping itself has no cell of its own] -->

Within a quasiquoted form:

- **Literal atoms** (integers, floats, booleans, strings) are wrapped in their corresponding `Sexp` constructor. For example, `42` becomes `(SexpInt 42)`.
- **Symbols** become `SexpSym` calls. For example, `foo` becomes `(SexpSym "foo")`. An auto-gensym symbol `x#` becomes a symbol that holds its generated name (§9.8.1). When a macro template contributes a symbol as a reference in expanded code, its binding context MUST follow §9.8; the symbol-data construction does not make it a caller-authored reference. [Tested+Neg tests/spec_09_macros::s130_template_bare_name_binds_in_the_defining_module, tests/spec_09_macros::s130_template_path_reads_the_defining_modules_aliases_and_parent, tests/template_scope_heap::s130_template_call_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_value_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_name_captured_by_a_closure_under_a_caller_local_balances, tests/spec_09_macros::s130_template_type_names_read_the_defining_module, tests/spec_09_macros::s130_template_name_with_two_candidates_is_selected_by_type, tests/spec_09_macros::s130_template_name_absent_from_its_module_is_refused_neg, tests/spec_09_macros::s130_hy2_built_symbols_keep_their_text, crates/cranelisp-frontend/src/defmacro/tests.rs::a_generated_name_belongs_to_one_template_of_one_call — a reference, and a generated name]
- **Lists** `(a b c)` become `(SexpList (SCons <a> (SCons <b> (SCons <c> SNil))))` where `<a>`, `<b>`, `<c>` are the recursively quasiquoted elements.
- **Brackets** `[a b c]` become `(SexpBracket (SCons <a> (SCons <b> (SCons <c> SNil))))`.
- **Unquote** `~expr` evaluates `expr` in the current scope. The result MUST be of type `Sexp` and is spliced into the template at that position.
- **Unquote-splicing** `~@expr` evaluates `expr` in the current scope. The result MUST be of type `(SList Sexp)`. Each element of the list is spliced into the surrounding list. Unquote-splicing MUST only appear inside a list or bracket form.
- **Annotated forms** `:T f` become `(SexpAnnotated <T> <f>)`, where `<T>` and `<f>` are the recursively quasiquoted halves. [S115] Because the annotation fold is a **read-time** rule (§1.4.5), it applies inside quote and quasiquote templates exactly as it does in expression position: `'(:Int 5)` is a quotation of the annotated form, not of two separate elements.
  - **Unquote is permitted in either half**: `` `(f : ~t x) `` yields an annotated form whose annotation half is the evaluated `t`, and `` `(:Int ~v) `` one whose subject is the evaluated `v`.
  - **Unquote-splicing MUST NOT be either half.** `~@` produces zero or more forms into a surrounding list, whereas each half of an annotated form is exactly one form; `` `(: ~@ts x) `` is a **located error** naming the annotation slot.


Unquote and unquote-splicing insert their results rather than turning them into
template-authored symbols. In particular, caller-supplied argument forms MUST
keep the caller's context, including bare names, qualified names, aliases and
`super`, when inserted by `~` or `~@`. Deliberately introduced bindings and
`x#` names follow §9.8. [Tested+Neg tests/spec_09_macros::s130_argument_and_introduced_binding_keep_the_callers_context, tests/spec_09_macros::s130_template_path_reads_the_defining_modules_aliases_and_parent]

### 9.4.3 Examples

Building an `if` form with quasiquote versus manual constructors:

```clojure
;; With quasiquote:
(defmacro my-if [c t e]
  `(if ~c ~t ~e))

;; Equivalent without quasiquote:
(defmacro my-if [c t e]
  (SexpList (SCons (SexpSym "if") (SCons c (SCons t (SCons e SNil))))))
```

Using unquote-splicing to spread arguments:

```clojure
(defmacro my-add [& args]
  `(+ ~@args))

(my-add 1 2 3)
;; Expands to: (+ 1 2 3)
```

Nested quasiquote with symbol construction:

```clojure
(defmacro when [cond body]
  `(if ~cond (Some ~body) None))

(when (> x 0) "positive")
;; Expands to: (if (> x 0) (Some "positive") None)
```

### 9.4.4 Legal Wherever an Expression Is Legal
<!-- coverage: [Tested+Neg tests/spec_09_macros::s130_hy1_generated_name_outside_a_macro_body_is_refused, crates/cranelisp-frontend/src/quasiquote/tests.rs::a_form_that_is_no_macro_refuses_a_generated_name, crates/cranelisp-frontend/src/quasiquote/tests.rs::a_function_in_a_macros_body_refuses_a_generated_name, crates/cranelisp-frontend/src/quasiquote/tests.rs::a_generated_name_is_accepted_where_it_is_legal, tests/spec_09_macros::s130_rs2_compiler_names_ignore_the_programs_aliases — the limit on `x#`, and constructors that need no import; the rule for a quasiquote in any other position has no cell of its own] -->

Quote (`'`), quasiquote (`` ` ``), unquote (`~`), and unquote-splicing (`~@`) are
**reader-level syntactic sugar** (§1.6): during parsing they desugar to
`(quote form)`, `(quasiquote form)`, `(unquote form)`, and
`(unquote-splicing form)`, and the quasiquote desugaring (§9.4.1) rewrites the
template into ordinary applications of the `macros`-module constructors
(`macros/SexpSym`, `macros/SexpInt`, `macros/SexpList`, `macros/SCons`,
`macros/SNil`, …; emitted qualified so no import is required — §9.1.3). The
result is an **ordinary expression of type `Sexp`**.

Consequently these forms are legal **wherever an expression is legal** — they are
NOT restricted to `defmacro` clause bodies. The desugaring runs on every form, in
any position; there is no dedicated special form and no separate typing rule for
quasiquote. A quasiquoted form evaluated outside a macro simply constructs and
yields a `Sexp` value (an unquote splices an evaluated `Sexp` in place, §9.4.2),
exactly as it would inside a macro body — consistent with §9.4.2's statement that
an unquote "evaluates `expr` in the current scope", whatever that scope is.

Unquote (`~`) and unquote-splicing (`~@`) remain governed by §9.4.2: they are
meaningful only within an enclosing quasiquote template (unquote-splicing only
inside a list or bracket form). Lifting the macro-body restriction concerns
**where a quasiquote may appear**, not those template-internal rules.
Nor does it extend to auto-gensym symbols: a template that contains `x#` is
legal only where §9.8.1 allows it. [Tested+Neg tests/spec_09_macros::s130_hy1_generated_name_outside_a_macro_body_is_refused, crates/cranelisp-frontend/src/quasiquote/tests.rs::a_form_that_is_no_macro_refuses_a_generated_name, crates/cranelisp-frontend/src/quasiquote/tests.rs::a_function_in_a_macros_body_refuses_a_generated_name, crates/cranelisp-frontend/src/quasiquote/tests.rs::a_generated_name_is_accepted_where_it_is_legal]

## 9.5 Bare-Symbol Expansion
<!-- coverage: [Tested tests/spec_11_stdlib::prelude_loads_without_errors] -->

Zero-argument macros expand when referenced as bare symbols, without parentheses. This enables named constants and value aliases.

Macro bodies must explicitly construct `Sexp` values — literals are not automatically lifted. Writing `(defmacro PI [] 3.14159)` is a compile-time error because the body has type `Float`, not `Sexp`. The `const` macro (Section 9.10.1) provides a more ergonomic way to define named constants that substitute literal values inline.

```clojure
(defmacro PI [] (SexpFloat 3.14159))
PI         ; expands to 3.14159 (no parentheses needed)
(* PI 2.0) ; expands to (* 3.14159 2.0)

(defmacro always-one [] (SexpInt 1))
always-one ; -> 1
```

An implementation MUST check for zero-argument macros during expansion whenever a bare symbol is encountered.

This mechanism can be used to implement named constants. For example, the reference implementation provides `const` and `def` macros (Section 9.10.1, 9.10.2) built on bare-symbol expansion.

## 9.6 Multi-Form Expansion (`begin`)
<!-- coverage: [Tested tests/spec_09_macros::macro_expanded_begin_impl_before_deftype_dispatches, tests/spec_09_macros::macro_emitted_definition_batch_lists_all_definitions_in_order, tests/spec_09_macros::macro_expanded_begin_deftype_then_impl_registers_in_source_order — an impl placed before its type in one expansion registers and dispatches, as does the source order (green from S127 wave 4; S127 evidence delta §9, ACT-0985 item 2)] -->

A macro MAY return a form whose head symbol is `begin`. The `begin` form causes the expander to splice multiple top-level forms into the surrounding context:

```clojure
(begin form1 form2 ... formN)
```

Each `form1` through `formN` is treated as a separate top-level form, as if the macro call had been replaced by all of them in sequence.

`begin` is handled by the macro expander as a top-level splicing form. Its valid appearances are:

- **In macro output** -- a macro returns `(begin form1 ... formN)` to emit multiple top-level forms. This is the primary use.
- **At the REPL top level** -- as a user-authored cluster boundary for mutual recursion across forms in a single REPL input. See [§5.13.2](05-definitions.md#5132-repl-input-boundary-and-begin-clusters).

`begin` MUST NOT appear nested inside expression positions in user source code, and MUST NOT appear at top level in batch (file) source code (where the file itself already provides the cluster scope per §5.13.1). An implementation SHOULD report an error in these cases.

**Non-normative library illustration** (the builders and imports are those of §9.10):

```clojure
(defmacro def [name value]
  `(begin
    (defn ~(make-def-name name) [] ~value)
    (defmacro ~name [] (SexpList (SCons ~(quote-sexp (make-def-name name)) SNil)))))

(def ten (+ 5 5))
;; Expands to two top-level forms:
;;   (defn ten-def [] (+ 5 5))
;;   (defmacro ten [] (SexpList (SCons (SexpSym "ten-def") SNil)))
```

The `begin` expansion is performed before re-expansion of individual forms. Each
spliced form is then expanded independently. A spliced `defmacro` has the same
source-ordered compilation-checkpoint semantics as an authored `defmacro`;
generation by macro expansion does not join it to a later non-macro publication
cluster (§9.12.1).

### 9.6.1 Redefinition of Macro-Generated Definitions
<!-- coverage: [S125 — partial: a later written form or another call is refused, Tested+Neg tests/generated_definition_persistence::s125_q51_function_turn_redefinition_neg, tests/generated_definition_persistence::s125_q51_type_turn_redefinition_neg, tests/generated_definition_persistence::s125_q51_impl_turn_redefinition_neg, tests/generated_definition_persistence::s125_q52_arguments_neg, tests/generated_definition_persistence::s125_q52_other_macro_neg, tests/generated_definition_persistence::s125_q51_written_redefinition_control, tests/generated_definition_persistence::s125_q51_function_file_redefinition_neg, tests/generated_definition_persistence::s125_q51_type_file_redefinition_neg, tests/generated_definition_persistence::s125_q51_impl_file_redefinition_neg, tests/repl_persist::s125_w7_r2_generated_macro_turn_redefinition_refused, tests/repl_persist::s125_w7_r2_generated_macro_file_redefinition_refused — functions, types, impls and macros, generated at the REPL or by a file's call, the macro case through its checkpoint; identical re-entry replaces, Tested tests/generated_definition_persistence::s125_q52_same_replaces, tests/generated_definition_persistence::s125_q52_qualified_replaces; a shrinking re-entry is refused naming the dropped definition, with live definitions and backing file unchanged, Tested+Neg tests/generated_definition_persistence::s125_q9_shrinking_reentry_refused_without_changing_live_definitions_or_file, tests/generated_definition_persistence::s125_q9_superset_reentry_control, tests/generated_definition_persistence::s125_q9_unchanged_reentry_control; a reload whose file drops the call accepts a written definition, Tested+Neg tests/generated_definition_persistence::s125_q53_reload_retires_generated_origin, tests/generated_definition_persistence::s125_q53_one_file_duplicate_neg_run, tests/generated_definition_persistence::s125_q53_one_file_duplicate_neg_link, tests/generated_definition_persistence::s125_q53_one_file_duplicate_neg_reload — a file holding both the call and a written duplicate is refused in every mode. A refused shrinking re-entry names the definitions it would drop and the macros kept in effect: Tested+Neg tests/s127_module_rules::shrinking_reentry_diagnostic_names_the_macros_kept, tests/s127_module_rules::shrinking_reentry_without_a_checkpointed_macro_names_none_kept_control (green from S127 wave 6; S127 evidence delta §19.39, §19.47). Named residual: a definition generated by a continuation resumed inside an expansion (S125 evidence delta §19.3)] -->

A definition generated by a live macro call MUST NOT be redefined by a later
form, including a different call to the same macro or a call to another macro.
This restriction applies in REPL turns and within a reloaded file, even where
ordinary redefinition, including `impl` hot reload (§5.4.5), would otherwise
allow replacement.

Identically re-entering a macro call at the REPL (same macro, same arguments)
MAY replace the definitions previously generated by that call. If, after the
macro is redefined, the identical call's new expansion would omit any name
previously defined by that call, the re-entry MUST be refused with a diagnostic
naming both the definitions it would drop and the macros kept in effect. The
live definitions MUST remain unchanged except for macros already in effect
through successful checkpoints under [§9.12.1](#9121-defmacro-compilation-checkpoints);
those macros MUST remain in effect. The re-entry's other definitions MUST NOT
publish, and the backing file MUST remain unchanged. This refusal rule
does not apply when the new expansion
retains every previously defined name, with or without additional names. A call to the same macro with
different arguments is refused if it would redefine a live generated
definition. To change a generated definition otherwise, the user edits the
generating macro call in its file and reloads the file.

A reloaded file replaces the module. If it no longer contains the macro call,
a hand-written definition of a previously generated name MUST be accepted
under this rule: it is not a redefinition of a live generated definition.

## 9.7 SList Helper Functions
<!-- coverage: [Uncovered S121] -->

Macro authors typically need helper functions for `SList`. A standard library may provide functions such as the following; these optional library helpers are distinct from the public primitive `macros/sconcat` (§9.7.3), also used by unquote-splicing (§9.7.0).

### 9.7.0 Visibility

The descriptions of `sfold`, `sreverse`, `sempty?` and `slist` below are non-normative library illustrations. They are expressible using `macros/SCons`, `macros/SNil`, `match`, functions and macros; no helper name or module layout is required. A library may expose them through an explicitly imported module such as `core.syntax`.

Unquote-splicing (`~@`) MUST work without any library function. The compiler provides the concatenation required by its expansion; no library-provided `sconcat` or prelude re-export is required. [Tested tests/spec_09_macros::repl_defmacro_rest_splice, tests/spec_09_macros::unquote_splicing_at_top_level_desugars — with a primitives-only prelude and no library on the path; tests/spec_09_macros::s124_splice_without_prelude_or_import_run, tests/spec_09_macros::s124_splice_without_prelude_or_import_repl — with no prelude and no import]

### 9.7.1 `sfold`

```clojure
sfold :: (fn [b a b] b) -> b -> (SList a) -> b
```

Left fold over an SList. Applies the function to the accumulator and each element, left to right.

```clojure
(sfold (fn [acc x] (+ acc x)) 0 (SCons 1 (SCons 2 (SCons 3 SNil))))
;; -> 6
```

### 9.7.2 `sreverse`

```clojure
sreverse :: (fn [(SList a)] (SList a))
```

Reverse an SList.

```clojure
(sreverse (SCons 1 (SCons 2 (SCons 3 SNil))))
;; -> (SCons 3 (SCons 2 (SCons 1 SNil)))
```

### 9.7.3 `sconcat`

```
macros/sconcat :: (Fn [(SList Sexp) (SList Sexp)] (SList Sexp))
```

`macros/sconcat` is a public primitive. It concatenates two SLists of `Sexp`: all elements of the first list appear before all elements of the second. A library may offer a general SList concatenation function under its own name.

```clojure
(macros/sconcat (macros/SCons (macros/SexpInt 1) macros/SNil)
               (macros/SCons (macros/SexpInt 2) macros/SNil))
;; -> (SCons (SexpInt 1) (SCons (SexpInt 2) SNil))
```

### 9.7.4 `sempty?`

```clojure
sempty? :: (fn [(SList a)] Bool)
```

Test whether an SList is empty (`SNil`). Returns `true` for `SNil`, `false` for any `SCons`.

```clojure
(sempty? SNil)                   ; -> true
(sempty? (SCons 1 SNil))         ; -> false
```

### 9.7.5 `slist` Macro

```clojure
(slist e1 e2 ... eN)
```

A convenience macro that constructs an `(SList a)` from its arguments. Expands to nested `SCons`/`SNil` calls.

```clojure
(slist 1 2 3)
;; Expands to: (SCons 1 (SCons 2 (SCons 3 SNil)))
```

### 9.7.6 SList payload extraction

`shead` and `stail` are payload labels on the sum constructor `SCons`, not
helper-function names or callable accessors. Code extracts the two payloads by
matching `(SCons head tail)`; the bindings are positional and need not repeat
the declaration labels (§5.2.6, §6.2).

```clojure
(match (SCons 1 (SCons 2 SNil))
  [(SCons head tail) head
   SNil 0])                         ; -> 1
```

## 9.8 Hygiene
<!-- coverage: [S131 — partial: the place of an error at an `x#` that a macro call's argument holds (§9.8.1), red: tests/spec_09_macros::s130_mx1_misplaced_generated_name_in_a_macro_argument_is_located; otherwise Tested+Neg tests/spec_09_macros::auto_gensym_introduced_binding_does_not_capture_outer, tests/spec_09_macros::s130_template_bare_name_binds_in_the_defining_module, tests/spec_09_macros::s130_template_path_reads_the_defining_modules_aliases_and_parent, tests/template_scope_heap::s130_template_call_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_value_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_name_captured_by_a_closure_under_a_caller_local_balances, tests/spec_09_macros::s130_template_type_names_read_the_defining_module, tests/spec_09_macros::s130_template_name_with_two_candidates_is_selected_by_type, tests/spec_09_macros::s130_template_name_absent_from_its_module_is_refused_neg, tests/cache::s130_template_reference_keeps_its_module_in_a_cached_and_a_generic_caller, tests/spec_09_macros::s130_argument_and_introduced_binding_keep_the_callers_context, tests/spec_09_macros::s130_reference_to_a_declaration_a_later_inner_macro_makes, tests/spec_09_macros::s130_hy1_generated_name_outside_a_macro_body_is_refused] -->

Names the macro author writes as references in a template MUST bind in the
macro's defining context. A free reference is one not bound by a binding
introduced within the generated code. Free bare names use the defining module's
name-resolution scope, including its imports; qualified references use that
module's aliases and parent for `super` under §8.6.6 and §8.3.8. A same-spelled
caller local, definition, import or alias MUST NOT capture or redirect such a
reference. A name absent from the defining context MUST NOT fall back to the
caller's context. [Tested+Neg tests/spec_09_macros::s130_template_bare_name_binds_in_the_defining_module, tests/spec_09_macros::s130_template_path_reads_the_defining_modules_aliases_and_parent, tests/template_scope_heap::s130_template_call_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_value_under_a_same_spelled_caller_local_balances, tests/template_scope_heap::s130_template_name_captured_by_a_closure_under_a_caller_local_balances, tests/spec_09_macros::s130_template_type_names_read_the_defining_module, tests/spec_09_macros::s130_template_name_with_two_candidates_is_selected_by_type, tests/spec_09_macros::s130_template_name_absent_from_its_module_is_refused_neg, tests/cache::s130_template_reference_keeps_its_module_in_a_cached_and_a_generic_caller — a bare name, a path, a caller local with the heap balanced, type names, several candidates, an absent name, and a cached caller]

Caller-supplied argument forms MUST retain the caller's context, including when
inserted through unquote or unquote-splicing (§9.4.2). Names deliberately
introduced as bindings or declarations in expanded code, and references bound
by those introductions, take the caller's context. For example,
`` `(let [doubled ~x] ~body) `` deliberately introduces `doubled` in the
expansion's lexical scope: a caller-supplied `body` can refer to it, and it can
shadow a same-spelled caller binding. A generated declaration name belongs to
the caller's module. These introductions do not turn unrelated free template
references into caller-context references. [Tested+Neg tests/spec_09_macros::s130_argument_and_introduced_binding_keep_the_callers_context, tests/spec_09_macros::s130_reference_to_a_declaration_a_later_inner_macro_makes]

Auto-gensym names retain §9.8.1's uniqueness and capture prevention; they do not
name a definition in the macro's module. Template binding identity does not
convey private access or relax macro availability: §9.3.4 still governs both.
[Tested+Neg tests/spec_09_macros::auto_gensym_introduced_binding_does_not_capture_outer, tests/spec_09_macros::s130_hy1_two_emitted_calls_have_distinct_names and the `s125_q4` cells of §9.3.4]

### 9.8.1 Auto-Gensym
<!-- coverage: [S131 — partial: the place of the error when a macro call's argument holds the `x#`, red: tests/spec_09_macros::s130_mx1_misplaced_generated_name_in_a_macro_argument_is_located; the paragraphs carry their own cells] -->

Symbols ending in `#` inside quasiquote templates are **auto-gensym** symbols.
Each stands for a generated name, which prevents accidental variable capture.

**Where `x#` is legal.** A template that contains `x#` MUST be written in the
body of a `defmacro` clause, and not inside a `fn` in that body. In any other
template, for example one in a `defn`, `x#` is a compile-time error located at
the `x#`. A `fn` or `defn` that is part of the template's own text does not
count: `` `(fn [x#] x#) `` is legal in a macro's body.
The rule applies to the code that is left when macro calls have been expanded.
Until then, a template in a macro call's argument is only data. [S131 — partial: the place of the error when a macro call's argument holds the `x#`, red: tests/spec_09_macros::s130_mx1_misplaced_generated_name_in_a_macro_argument_is_located; otherwise Tested+Neg tests/spec_09_macros::s130_hy1_generated_name_outside_a_macro_body_is_refused, crates/cranelisp-frontend/src/quasiquote/tests.rs::a_form_that_is_no_macro_refuses_a_generated_name, crates/cranelisp-frontend/src/quasiquote/tests.rs::a_function_in_a_macros_body_refuses_a_generated_name, crates/cranelisp-frontend/src/quasiquote/tests.rs::a_generated_name_is_accepted_where_it_is_legal, tests/spec_09_macros::s130_hy1_generated_definitions_survive_both_restarts — every other place, in each mode, and the legal places]

**Which name it gives.** In each macro call, each `x#` of each written template
is given one name:

- every occurrence of the same `x#` in one written template gives the same name;
- a different symbol, such as `y#`, gives a different name;
- `x#` in another written template gives a different name;
- `x#` in another macro call gives a different name. Identical top-level calls
  in one module are the same call, as in §9.6.1, and give the same names.

[Tested+Neg tests/spec_09_macros::s130_hy1_recursive_macro_keeps_each_accumulator, tests/spec_09_macros::s130_hy1_two_emitted_calls_have_distinct_names, tests/spec_09_macros::s130_hy1_identical_calls_in_one_file_refused, tests/spec_09_macros::s130_hy1_cached_macro_names_match_uncached_in_all_shapes, tests/spec_09_macros::s130_hy1_expand_names_match_compilation_fresh_and_cached, crates/cranelisp-frontend/src/defmacro/tests.rs::a_generated_name_belongs_to_one_template_of_one_call, src/expander/template_scope/tests.rs::each_invocation_of_a_form_has_its_own_identity_and_keeps_it — the same symbol, another symbol and another template by unit; another call, and identical calls, end to end]

```clojure
(defmacro my-let [v body] `(let [x# ~v] ~body))

(let [x 100]
  (my-let 42 (+ x 1)))
;; x# becomes a generated name, so the outer x (100) is not captured.
;; Result: 101
```

[Tested tests/spec_09_macros::auto_gensym_introduced_binding_does_not_capture_outer]

**What a macro can observe.** A generated name is an ordinary symbol. A macro
can bind it, insert it in several templates, pass it to a function and read its
text; the text it reads is the text in the expansion. The spelling of a
generated name is not specified. No form of text is reserved for generated
names: a symbol that a macro builds from a string keeps that text in the
expansion. [Tested+Neg tests/spec_09_macros::s130_hy2_built_symbols_keep_their_text]

**A name for each item of a list.** One `x#` gives one name in a call, however
often the macro inserts it. A macro that needs a name for each item can call
itself once for each item, since each call has its own name:

```clojure
;; Binds each argument to its own name, then calls f with the names.
(defmacro in-order
  ([f [& names]] `(~f ~@names))
  ([f [& names] arg & args]
    `(let [g# ~arg] (in-order ~f [~@names g#] ~@args))))

(in-order sub-i64 [] 9 2)
;; Expands to (let [g1 9] (let [g2 2] (sub-i64 g1 g2))),
;; where g1 and g2 stand for two different generated names.
;; Result: 7
```

A function cannot make the names, because `x#` is an error in a `defn`. A
function that needs a generated name takes it as an argument from the macro.
[S131 — partial: no cell reads the result 7 or compares the two names; otherwise Tested tests/user_samples::samples_macros — the user guide's sample of the same program runs without an error]

### 9.8.2 Manual Strategies

For cases where auto-gensym is not sufficient, macro authors MAY also use:

- Naming conventions (e.g., prefixing introduced bindings with `__`)
- Using fixed internal names unlikely to conflict (e.g., `__case__` in the `case` macro)

```clojure
;; The 'case' macro uses a fixed internal name:
(defmacro case [expr & clauses]
  (SexpList (SCons (SexpSym "let")
    (SCons (SexpBracket (SCons (SexpSym "__case__") (SCons expr SNil)))
      (SCons (case-fold "__case__" clauses) SNil)))))
```

## 9.9 Macro Errors
<!-- coverage: [S124 — partial: Tested tests/spec_09_macros::defmacro_malformed_no_params; §9.9.1 fails] -->

### 9.9.1 Return Type Mismatch
<!-- coverage: [Tested+Neg tests/spec_09_macros::macro_return_mismatch_located_at_definition_neg, tests/spec_09_macros::macro_rest_only_non_sexp_rejected_at_definition_neg, tests/spec_09_macros::s124_q3_clauses, tests/spec_09_macros::s124_q3_shorthand] -->

If a macro body's inferred type is not `Sexp`, the implementation MUST report a compile-time error at the offending clause body within the `defmacro` form.

```clojure
(defmacro bad [] 42)
;; Error: macro 'bad' body has type Int, expected Sexp
```

### 9.9.2 Expansion Limit Exceeded

If macro expansion does not reach a fixed point within the implementation's iteration limit, the implementation MUST report a compile-time error indicating that expansion diverged.

### 9.9.3 Type Error in Macro Body

Macro bodies are type-checked like any other function. Type errors in the body
(e.g., constructing `SCons` with a non-`SList` tail) are compile-time errors
reported at the `defmacro` form.

```clojure
(defmacro bad [x]
  (SCons x 1))
;; Error: SCons expects an (SList a) tail, got Int
```

### 9.9.4 Runtime Error During Expansion
<!-- coverage: [Tested+Neg tests/robust_primitive_results::s126_macro_division_none_run, tests/robust_primitive_results::s126_macro_division_none_link, tests/robust_primitive_results::s126_macro_division_none_repl — a clause dividing by zero expands through its `None` arm in every mode, and no compile error names a runtime error. The defect and trap sentence is a permission with no cell] -->

Expansion executes robust primitives under [§12.7](12-runtime.md#127-error-model). Operation failure is a typed value, not a runtime error converted into a compile-time error at the call site. A compiler or runtime defect, including an otherwise unspecified hardware trap in a compiled macro clause, MAY end the compiler process on its signal without a language reporting or recovery guarantee (§12.7.8).

### 9.9.5 Arity Mismatch

Calling a macro with the wrong number of arguments is a compile-time error. For non-variadic macros, the number of arguments MUST exactly match the number of parameters. For variadic macros, the number of arguments MUST be at least the number of fixed parameters.

## 9.10 Example Prelude Macros
<!-- coverage: [S124 — library-only; was Tested tests/spec_11_stdlib::macro_when_true, tests/spec_11_stdlib::macro_cond_first_match, tests/spec_11_stdlib::macro_thread_first_single, tests/spec_11_stdlib::macro_vec_elements (evidence delta §14.14, row 36)] -->

This subsection is non-normative. These optional library macros illustrate the
macro system; their names, helper names, validation rules and expansions are not
language requirements. Examples assume the illustrated macros and their
dependencies have been explicitly imported or defined. No prelude content is
required. Library module layout and library-call semantics belong to the library.

The named builders (`make-def-name`, `do-build`, `bind!-fold`,
`thread-first-fold`, `thread-last-fold`, `cond-fold`, `case-fold`, `str-fold`)
stand for library Sexp transformations, not missing primitives. Their functions
can be defined in dependency modules and imported (§9.2.5); recursive macro
clauses can also express these transformations without helper functions.
`sfold`, `sreverse` and `slist` have the same optional status (§9.7).
The samples' bare macro-data and primitive names use the explicit example
imports in the [notation conventions](index.md#example-scope).

### 9.10.1 `const` / `const-`

```clojure
(const name value)
(const- name value)
```

Defines a named compile-time constant. The value S-expression is captured and substituted inline wherever the name appears. This works by defining a zero-argument macro that returns the quoted value (Section 9.5).

```clojure
(const PI 3.14159)
(const GREETING "hello")

(* PI 2.0)    ; expands to (* 3.14159 2.0)
GREETING      ; expands to "hello"
```

`const-` creates a module-private constant.

**Implementation:**

```clojure
(defmacro const "Define a named constant (bare symbol expansion)" [name value]
  `(defmacro ~name [] ~(quote-sexp value)))
```

`const` uses the `quote-sexp` primitive (Section 9.11.1) to capture the value S-expression as a quoted form that reproduces the original value when evaluated.

### 9.10.2 `def` / `def-`

```clojure
(def name value)
(def- name value)
```

Defines a named value. Unlike `const`, the value expression is evaluated at runtime (as a zero-argument function). The name is defined as a macro that expands to a call to that function.

```clojure
(def ten (+ 5 5))

(show ten)    ; ten expands to (ten-def), which returns 10
```

`def-` creates a module-private value.

**Implementation:**

```clojure
(defmacro def "Define a named value (zero-arg function, bare symbol)" [name value]
  `(begin
    (defn ~(make-def-name name) [] ~value)
    (defmacro ~name [] (SexpList (SCons ~(quote-sexp (make-def-name name)) SNil)))))
```

This uses `begin` (Section 9.6) to emit two forms: a `defn` for the backing function and a `defmacro` for the bare-symbol expansion.

### 9.10.3 `list`

```clojure
(list e1 e2 ... eN)
```

Constructs a `List` value from its arguments. Expands to nested `Cons`/`Nil` constructor calls.

```clojure
(list 1 2 3)
;; Expands to: (Cons 1 (Cons 2 (Cons 3 Nil)))
```

**Implementation:**

```clojure
(defmacro list "Construct a list from elements" [& elems]
  (sfold (fn [acc e] `(Cons ~e ~acc)) `Nil (sreverse elems)))
```

Note: `list` builds user-visible `List` values (using `Cons`/`Nil`), while `slist` builds `SList` values (using `SCons`/`SNil`) for macro internals.

### 9.10.4 `do`

```clojure
(do e1 e2 ... eN)
```

An illustrative IO-sequencing macro, expanding to `primitives/bind` and
anonymous continuations (§10.4). All operands produce IO values. Expression
sequencing without executing IO values instead uses nested `let` bindings;
discarding a constructed IO value in `let` does not execute its effect (§10.8).

```clojure
(do (print "a") (print "b") (print "c"))
;; Expands to:
;; (primitives/bind (print "a")
;;   (fn [_] (primitives/bind (print "b") (fn [_] (print "c")))))
```

**Implementation:**

```clojure
(defmacro do "Sequence expressions, return last value" [& body]
  (do-build body))
```

### 9.10.5 `bind!`

```clojure
(bind! [name1 io-expr1
        name2 io-expr2
        ...]
  body)
```

Monadic bind sugar. Desugars to nested `bind`/`fn` chains, avoiding deeply indented continuations.

```clojure
(bind! [line (read-line)
        n    (pure (parse-int line))]
  (print (show n)))

;; Expands to:
;; (bind (read-line) (fn [line]
;;   (bind (pure (parse-int line)) (fn [n]
;;     (print (show n))))))
```

The bindings argument MUST be a bracket form containing alternating name-expression pairs.

**Implementation:**

```clojure
(defmacro bind! "Monadic bind sugar" [bindings body]
  (let [items (match bindings [(SexpBracket xs) xs])]
    (bind!-fold items body)))
```

### 9.10.6 `->` (Thread-First)

```clojure
(-> initial form1 form2 ... formN)
```

Threads the initial value through a sequence of forms. Each form receives the accumulated result as its **first** argument. If a form is a list, the value is inserted after the function name. If a form is a bare symbol, it is called with the value as its sole argument.

```clojure
(-> 5 inc (* 2))
;; Step 1: (inc 5)
;; Step 2: (* (inc 5) 2)
;; Expands to: (* (inc 5) 2)

(-> "hello" (str-concat " ") (str-concat "world"))
;; Expands to: (str-concat (str-concat "hello" " ") "world")
```

**Implementation:**

```clojure
(defmacro -> "Thread value through forms as first argument" [x & forms]
  (thread-first-fold x forms))
```

### 9.10.7 `->>` (Thread-Last)

```clojure
(->> initial form1 form2 ... formN)
```

Threads the initial value through a sequence of forms. Each form receives the accumulated result as its **last** argument.

```clojure
(->> (list 1 2 3) (map inc) (reduce + 0))
;; Step 1: (map inc (list 1 2 3))
;; Step 2: (reduce + 0 (map inc (list 1 2 3)))
;; Expands to: (reduce + 0 (map inc (list 1 2 3)))
```

**Implementation:**

```clojure
(defmacro ->> "Thread value through forms as last argument" [x & forms]
  (thread-last-fold x forms))
```

### 9.10.8 `cond`

```clojure
(cond test1 body1
      test2 body2
      ...
      default)
```

Multi-way conditional. Tests are evaluated top to bottom; the body of the first true test is returned. The last form is the mandatory default (returned if no test is true).

```clojure
(cond (< x 0) "negative"
      (= x 0) "zero"
      "positive")

;; Expands to:
;; (if (< x 0) "negative"
;;   (if (= x 0) "zero"
;;     "positive"))
```

The argument list MUST have an odd number of forms: zero or more test-body pairs followed by a single default expression.

**Implementation:**

```clojure
(defmacro cond "Multi-way conditional with mandatory default" [& clauses]
  (cond-fold clauses))
```

### 9.10.9 `case`

```clojure
(case expr
  val1 body1
  val2 body2
  ...
  default)
```

Value dispatch using equality. The expression is evaluated once, then compared against each value. The body of the first matching value is returned. The last form is the mandatory default.

```clojure
(case color
  "red" 1
  "green" 2
  "blue" 3
  0)

;; Expands to:
;; (let [__case__ color]
;;   (if (= __case__ "red") 1
;;     (if (= __case__ "green") 2
;;       (if (= __case__ "blue") 3
;;         0))))
```

The expression is bound to an internal variable (`__case__`) to avoid multiple evaluation. The argument list MUST have an odd number of forms after the expression: zero or more value-body pairs followed by a default.

**Implementation:**

```clojure
(defmacro case "Dispatch on value equality with mandatory default" [expr & clauses]
  (SexpList (SCons (SexpSym "let")
    (SCons (SexpBracket (SCons (SexpSym "__case__") (SCons expr SNil)))
      (SCons (case-fold "__case__" clauses) SNil)))))
```

### 9.10.10 `vec`

```clojure
(vec e1 e2 ... eN)
```

Constructs a `Vec` from its arguments. Expands to a bracket form `[e1 e2 ... eN]`, which the AST builder interprets as a vector literal.

```clojure
(vec 1 2 3)
;; Expands to: [1 2 3]
;; AST builder produces a Vec literal node
```

**Implementation:**

```clojure
(defmacro vec "Construct a vec from elements" [& elems]
  (SexpBracket elems))
```

### 9.10.11 `str`

```clojure
(str e1 e2 ... eN)
```

String concatenation via `show`. Each argument is converted to a string with `show`, then all strings are concatenated with `str-concat`.

```clojure
(str "x = " x ", y = " y)
;; Expands to:
;; (str-concat (str-concat (str-concat (show "x = ") (show x)) (show ", y = ")) (show y))
```

With zero arguments, returns the empty string `""`.

**Implementation:**

```clojure
(defmacro str "Concatenate string representations of all arguments" [& args]
  (match args
    [SNil (SexpStr "")
     (SCons x rest)
       (str-fold (SexpList (SCons (SexpSym "show") (SCons x SNil))) rest)]))
```

### 9.10.12 `when` / `unless`
<!-- coverage: [S124 — library-only / partial; was S121 (evidence delta §14.14, row 37)] -->

```clojure
(when test body)
(unless test body)
```

One-armed conditionals. `when` evaluates `body` if `test` is true; `unless` evaluates `body` if `test` is false. Because Cranelisp `if` requires both branches to have the same type ([§4.4](04-expressions.md#44-if-expression)), a one-armed conditional has no value to return on the untaken branch, so both macros return an **`Option`**: the body's value wrapped in `Some` on the taken branch, and `None` otherwise. The result type is `(Option a)` for a body of any type `a` — the wrap is unconditional and does not collapse when the body is itself an `Option`, so `(when true (Some 1))` is `(Some (Some 1))`.

```clojure
(when (> x 0) "positive")     ; => (Some "positive") when x > 0, else None
(unless (> x 0) "negative")   ; => None when x > 0, else (Some "negative")
```

**Implementation:**

```clojure
(defmacro when "Conditional returning (Some body) when test holds, else None" [test body]
  `(if ~test (Some ~body) None))

(defmacro unless "Conditional returning (Some body) when test fails, else None" [test body]
  `(if ~test None (Some ~body)))
```

## 9.11 Primitives for Macro Authors
<!-- coverage: [Tested tests/spec_09_macros::quasiquote_with_unquote] -->

### 9.11.1 `quote-sexp`

```clojure
quote-sexp :: (fn [Sexp] Sexp)
```

Converts a runtime `Sexp` value into a new `Sexp` that, when evaluated, reconstructs the original. This is used internally by `const` and `def` to capture values as self-reproducing S-expressions.

```clojure
(quote-sexp (SexpInt 42))
;; -> (SexpList (SCons (SexpSym "SexpInt") (SCons (SexpInt 42) SNil)))
;; i.e., source code that evaluates to (SexpInt 42)
```

### 9.11.2 `str-concat`

```clojure
str-concat :: (fn [String String] String)
```

Concatenates two strings. Available as a primitive and commonly used in macro helpers that build symbol names.

```clojure
(str-concat "foo" "-def")   ; -> "foo-def"
```

## 9.12 Bootstrapping Order
<!-- coverage: [Tested tests/spec_09_macros::macro_persists_across_evals, tests/s76_macro_availability::macro_generates_defmacro_available_to_later_use, tests/s76_macro_availability::generated_macro_checkpoint_is_not_replayed_after_later_dependency_gap_neg — pass 1's checkpoint order; the paragraph on executing clauses: §9.9.4's cells] -->

Execution of macro clauses follows [§9.9.4](#994-runtime-error-during-expansion) and the error model of §12.7, including in the REPL and during embedded-agent validation.

A module is compiled in **three passes**:

1. **Pass 1 — Process macros and expansion in source order.** A macro call
   (unqualified or qualified as `module/macro`) expands using only macros whose
   compilation checkpoints have already succeeded. On encountering a
   `defmacro`, the compiler typechecks and compiles its complete expansion-time
   closure; only a successful checkpoint makes it available to following
   forms. Dependency-module forms a macro clause needs are
   typechecked-and-compiled just in time. A macro generated by expansion (for
   example, via `def` → `(begin (defn …) (defmacro …))`) enters the same
   source-ordered traversal; expansion runs to a fixed point. This is the
   compile-time layer.

2. **Pass 2 — Register non-macro binding heads** from the fully expanded form
   set, including macro-generated definitions, in the private cluster state
   defined by [§3.5.2](03-types.md#352-two-pass-checking). This pass does not
   typecheck a body or publish a provisional signature.

3. **Pass 3 — Check and publish the non-macro cluster.** Every non-macro body is
   checked against that shared private state. The §3.5.2 finalization and
   publication step runs only if every definition succeeds.

Because Pass 1 runs before Passes 2–3, the module's own non-macro definitions do not yet exist when a macro expands — this is **why** a macro's expansion cannot reference a same-module non-macro definition (§9.3.4): the restriction is a structural consequence of the pass order, not a separate rule the compiler must police.

This ordering ensures that:
- Macro bodies may call functions defined in dependency modules, and may use macros defined earlier in the same module.
- User code can use all macros defined above it (defmacro-before-use, §9.3.4).
- A macro that needs a type constructor at expansion time references one from a dependency module (same-module constructors are Pass-2/3 entities and do not exist when the macro expands).

A `defmacro` MAY appear at any point in a source file, interleaved with other definitions. It is available to the forms that **follow** it in the same file (§9.3.4) and to any module that imports it.

### 9.12.1 `defmacro` Compilation Checkpoints
<!-- coverage: [Uncovered S121] -->

A `defmacro` is a source-ordered compilation checkpoint. The checkpoint succeeds
only after its macro declaration, every clause, and all required expansion-time
dependencies and generated realizations have successfully typechecked and
compiled. Dependency modules publish independently as they succeed and are
outside the macro's publication transaction. The checkpoint atomically
publishes the macro declaration, all active clauses, and the generated
realizations owned by the defining module.

If the checkpoint fails, none of that attempt's macro declaration, compiled
clauses, or defining-module generated realizations are committed. Dependency
results published before the failure remain available. If the checkpoint
succeeds, it commits as a unit and becomes available to following forms;
failure of a later form MUST NOT undo it. This includes a checkpoint reached
inside an identically re-entered macro call whose expansion is later refused
for dropping a previously defined name: [§9.6.1](#961-redefinition-of-macro-generated-definitions)
governs that refusal and its diagnostic.

When a successful checkpoint is a redefinition, it affects future expansions
only. Definitions already expanded and compiled retain that expansion until
their authored forms are typechecked again. Reload and restart re-expand
persisted authored calls with the then-current macro. Macro invocations create
no stable runtime caller edge; ordinary calls and value uses inside the macro
clause body remain ordinary stored `callees`. The full rule is
[`repl/spec/18-redefinition.md` §18.4](../repl/spec/18-redefinition.md#184-macro-redefinition).

The checkpoint does not permit a live visibility change for an existing
canonical macro name. Changing between `defmacro` and `defmacro-` is rejected
atomically with the prior macro unit and backing source retained. The user must
reload/restart from changed persisted source or introduce a new name.

This rule applies equally to authored and macro-generated `defmacro` forms, to
first definitions and successful redefinitions, and during REPL, batch, and
reload compilation. It does not expose an incompletely loaded module to another
module or permit evaluation from a module in the reload error state: the
whole-module visibility rule remains §8.5.4 edge 7, and reload error blocking
remains [`repl/spec/14-file-watching.md` §14.4–§14.5](../repl/spec/14-file-watching.md#144-error-blocking).

The fully expanded non-macro definitions remain one HM binding cluster. They
publish together only after registration, body checking, and finalization all
succeed (§5.13); they do not roll back an earlier successful `defmacro`
checkpoint.

## 9.13 REPL Integration
<!-- coverage: [Tested+Neg tests/spec_09_macros::defmacro_display_clause_signature, tests/spec_09_macros::macro_persists_across_evals, tests/spec_09_macros::repl_error_recovery_no_partial_macro, tests/repl_introspection::expand_user_defmacro; Tested tests/repl_introspection::s130_expand_template_reference_names_its_defining_module] -->

In a REPL session:

- A successful `defmacro` checkpoint at the REPL compiles and registers the macro immediately. All subsequent input is expanded through the updated macro environment. A later failure in the same input does not remove that macro; a failed checkpoint leaves no partial macro attempt (§9.12.1).
- The `/expand` (or `/e`) REPL command shows the result of macro expansion without evaluating it. [REPL §11.1](../repl/spec/11-macro-introspection.md#111-expand-command) governs display of template references: resolved full names and the reading-module comment fallback. [Tested tests/repl_introspection::s130_expand_template_reference_names_its_defining_module, src/repl/commands/expand_display_tests.rs::a_reference_is_decided_by_position — the full name e2e; the comment form by unit]
- Macros appear in REPL introspection commands (`/list`, `/info`, `/sig`, `/doc`) alongside functions and types.

For example, with module `h` loaded and exporting `(defn seven [] 7)`:

```
user> (defmacro mk [] `(h/seven))
:(Fn [] macros/Sexp) user/mk ; defmacro
user> /expand (mk)
(h/seven)
user> (mk)
:primitives/Int 7
```

## 9.14 Limitations
<!-- coverage: [Tested tests/spec_09_macros::repl_error_recovery_no_partial_macro; Tested+Neg tests/spec_09_macros::s130_argument_and_introduced_binding_keep_the_callers_context — limitation 1] -->

The following features are NOT supported by the macro system:

1. **Deliberately introduced bindings can capture caller forms**: Under [§9.8](#98-hygiene), a binding deliberately introduced without auto-gensym can bind a same-spelled reference in a caller-supplied form. Auto-gensym (`x#`) prevents that capture; free template references retain the macro's defining context. [Tested+Neg tests/spec_09_macros::s130_argument_and_introduced_binding_keep_the_callers_context, tests/spec_09_macros::auto_gensym_introduced_binding_does_not_capture_outer]
2. **Define-before-use for macros (both REPL and batch)**: A macro must be defined before it is used in source order. A macro's expansion may reference dependency-module definitions and same-module macros, but not same-module non-macro definitions (see §9.3.4, §9.12).
3. **No user-defined reader macros**: Reader-level extensions (`'`, `` ` ``, `~`, `~@`, `#(...)`) are hardcoded. User-extensible reader macros (`defreader`) are planned but not yet implemented.
4. **No compile-time type access**: Macro bodies cannot inspect or query the types of their arguments. Macros operate on syntactic structure only.
5. **Error span limitation**: Error messages from expanded code point to the macro call site, not to the specific location within the macro definition body that produced the problematic form.
