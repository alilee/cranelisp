# 4. Expressions
<!-- coverage: [S21] -->

This section defines the evaluation semantics for each expression form in Cranelisp. All expressions evaluate to a value of a statically known type. Cranelisp uses strict (eager) evaluation -- sub-expressions are fully evaluated before their results are used.

## Notation

Evaluation rules use the following notation:

- `E |- expr => v : T` means "in environment E, the expression `expr` evaluates to value `v` of type `T`"
- `E[x -> v]` means "environment E extended with binding `x` to value `v`"
- `->` denotes an evaluation step
- `;` separates sequenced steps (left-to-right)
- `E |- expr => v` is used when the type is clear from context

The environment `E` is a chain of lexical scopes: local bindings (from `let`, `fn`, `match`) shadow module-scope names.

## 4.1 Literals
<!-- coverage: [Tested] -->

Literal expressions evaluate to themselves. They carry no free variables and require no environment lookup.

### 4.1.1 Integer Literals
<!-- coverage: [Tested tests/spec_04_expressions::literal_integer_positive] -->

An integer literal evaluates to the corresponding signed 64-bit integer value.

```
E |- 42 => 42 : Int
E |- -7 => -7 : Int
E |- 0 => 0 : Int
```

```clojure
42      ; => 42
-7      ; => -7
```

### 4.1.2 Float Literals
<!-- coverage: [Tested tests/spec_04_expressions::literal_float_positive] -->

A float literal evaluates to the corresponding IEEE 754 double-precision floating-point value.

```
E |- 3.14 => 3.14 : Float
E |- -0.5 => -0.5 : Float
```

```clojure
3.14    ; => 3.14
-0.5    ; => -0.5
```

### 4.1.3 Boolean Literals
<!-- coverage: [Tested tests/spec_04_expressions::literal_boolean_true] -->

The keywords `true` and `false` evaluate to their respective boolean values.

```
E |- true => true : Bool
E |- false => false : Bool
```

```clojure
true    ; => true
false   ; => false
```

### 4.1.4 String Literals
<!-- coverage: [Tested tests/spec_04_expressions::literal_string_basic] -->

A string literal evaluates to the corresponding string value. Escape sequences are resolved during parsing (see [section 1.3.4](01-lexical.md#134-string-literals)).

```
E |- "hello" => "hello" : String
E |- "" => "" : String
```

```clojure
"hello"         ; => "hello"
"line1\nline2"  ; => a string containing a newline
```

## 4.2 Variable Reference
<!-- coverage: [Tested tests/spec_04_expressions::data_constructor_undefined_error_names_constructor_strict] -->

A variable reference looks up a name in the current lexical environment. Resolution follows the scope chain: local bindings (from `let`, `fn` parameters, `match` pattern bindings) are searched first, then module scope. An unbound name is a compile-time error.

```
E |- x => E(x)         when x is bound in E
E |- x => error         when x is not bound
```

```clojure
(let [x 42] x)         ; => 42, x resolves to the let binding
```

### 4.2.1 Constructor References
<!-- coverage: [Tested+Neg tests/spec_05_definitions::single_ctor_product_constructor_as_first_class_value, tests/spec_04_expressions::data_constructor_undefined_error_names_constructor_strict, tests/generic_ctor_tag_threshold::nullary_constructor_at_1024_matches_run, tests/generic_ctor_tag_threshold::unfit_type_low_constructor_matches_run — a constructor is a value and an undefined one is refused by name; a nullary constructor of a type whose nullary tags do not fit the inline range is written and matched the same way, at tag 1,024 and at tag 3] -->

Constructor names are resolved through the module system like any other name.

**Nullary constructors** (constructors with no fields) evaluate to constructor values, without a function call. Under the bare-tag representation they evaluate directly to their integer tag value, as in these examples. For a sum type with both nullary constructors and constructors with fields whose nullary tags do not all fit the inline range, they instead evaluate to blocks with no fields ([§C.6.2](appendix-c-nfr.md#c62-allocation-pressure)); their value syntax is unchanged:

```
E |- None => 0 : (Option a)
E |- Red => 0 : Color
E |- Green => 1 : Color
```

```clojure
None    ; => None (tag 0)
Red     ; => Red (tag 0)
Green   ; => Green (tag 1)
```

A nullary constructor is a **value**, so it is written **bare** — `None`, `Red`, `Unit`. The parenthesized `(None)` / `(Unit)` is **not** the value: parens denote **application**, and a nullary constructor is not a function, so applying it is ill-formed (not callable). `Unit` and `(Unit)` are not interchangeable — a value and its (non-)application are different things. This is the value-position instance of the one principle that governs `(Ctor)` in every position (§5.2.2, *A nullary constructor is a value, so no position spells it `(Ctor)`*); cf. the parallel note at [§4.9](#49-type-annotation) that applying a non-`Fn` value such as `None` is ill-formed. [S115]

**Data constructors** (constructors with fields) evaluate to constructor functions. Referencing a data constructor by name produces a function value that, when called with the appropriate field arguments, allocates and returns the constructed value:

```
E |- Some => <constructor function> : (fn [a] (Option a))
E |- Cons => <constructor function> : (fn [a (List a)] (List a))
```

```clojure
Some        ; => constructor function (fn [val] ...)
(Some 42)   ; => (Some 42) : (Option Int)
```

### 4.2.2 Qualified and Dotted References
<!-- coverage: [Tested tests/spec_08_modules::qualified_name_resolution] -->

Qualified references (`module/name`) and dotted references (`Type.Constructor`, `Trait.method`) resolve through the module system. The resolution rules are defined in [section 8: Modules](08-modules.md).

```clojure
Option.Some         ; => constructor function for Some
Display.show        ; => trait method (resolved at call site)
math/sin            ; => function from the math module
```

## 4.3 Let Expression
<!-- coverage: [Tested+Neg tests/spec_04_expressions::let_single_binding, tests/dotted_binder_reject_0702.rs::let_dotted_binder_rejected_binder_neg, tests/dotted_binder_reject_0702.rs::let_bare_binder_accepts_twin_green, tests/same_form_rebinding::user_example_same_form_rebinding_evaluates_to_two_in_repl, tests/same_form_rebinding::tail_transfer_releases_the_displaced_same_name_binder_run_and_link] -->

```clojure
(let [x1 e1 x2 e2 ... xn en] body)
```

A `let` expression introduces a sequence of local bindings. Bindings are evaluated left-to-right. Each binding's value is computed in the environment extended by all preceding bindings. The body is evaluated in the environment extended by all bindings. The result of the `let` expression is the value of `body`.

```
E |- e1 => v1
E[x1 -> v1] |- e2 => v2
...
E[x1 -> v1, ..., xn -> vn] |- body => v
-----------------------------------------------
E |- (let [x1 e1 x2 e2 ... xn en] body) => v
```

Bindings go out of scope after `body` is evaluated. Any heap-allocated values bound by `let` that are not captured by a closure or returned from the body become eligible for deallocation.

**Sequential visibility**: Each binding can refer to previously bound names in the same `let`:

```clojure
(let [x 1 y (+ x 1)] y)    ; => 2, y's binding sees x
```

**Repeated names**: A binding name MAY appear more than once in one binding vector. Each occurrence is an ordinary sequential binding that shadows the preceding binding of that name. A binding becomes visible only after its own value has been computed, so a repeated binding's expression sees the preceding binding of that name, while every later expression and the body see the most recent one. The environment extension in the judgment above is left-to-right: for a repeated name, the later binding takes precedence over the earlier one. [Tested+Neg tests/same_form_rebinding::same_form_rebinding_initializer_reads_preceding_binding_run_and_link, tests/same_form_rebinding::lenient_spark_reads_the_rebound_value_not_the_displaced_one, tests/same_form_rebinding::displaced_same_form_binding_heap_value_is_not_leaked, tests/same_form_rebinding::distinctly_named_displaced_binder_control_reads_the_rebound_value]

```clojure
(let [a 1 a (+ a 1)] a)    ; => 2, the second a's expression sees a = 1
```

**Shadowing**: A binding MAY shadow an outer binding of the same name. The inner binding takes precedence within its scope: [Tested tests/spec_04_expressions::let_nested_shadowing, tests/shadowed_param_reach_stale_rc_dec::shadowed_param_binder_run_does_not_abort_with_stale_rc_dec, tests/shadowed_param_reach_stale_rc_dec::renamed_binder_control_run_exits_clean]

```clojure
(let [x 10]
  (let [x 20] x))          ; => 20, inner x shadows outer x
```

**Single binding**:

```clojure
(let [x (+ 1 2)] (* x x))  ; => 9
```

**Multiple bindings**:

```clojure
(let [a 3
      b (+ a 1)
      c (* a b)]
  c)                        ; => 12
```

The binding list MUST contain an even number of forms -- alternating names and expressions. An odd number is a compile-time error.

Each binding name is a **local binder** — it introduces a fresh binding into the `let`'s lexical scope. It MUST be a **bare (unqualified) symbol**; a qualified **or dotted** spelling (`(let [m/x 1] …)`, `(let [a.x 1] …)`) is a compile-time error, span at the binder. [S115] A lexical scope has no cross-module addressing, so a module qualifier is meaningless on a binder — and `.` is type/trait qualification syntax, never a name-introducing device — only *references* carry qualifiers (§5, *Binder positions*; §8.5). [S113]

## 4.4 If Expression
<!-- coverage: [Tested+Neg tests/spec_04_expressions::if_true_branch] -->

```clojure
(if cond then-expr else-expr)
```

An `if` expression evaluates a condition and selects one of two branches. Both branches are required -- there is no single-armed `if`.

The evaluation proceeds as follows:

1. Evaluate `cond` in the current environment. The result MUST be of type `Bool`.
2. If `cond` evaluates to `true`, evaluate `then-expr` and return its value.
3. If `cond` evaluates to `false`, evaluate `else-expr` and return its value.

```
E |- cond => true;  E |- then-expr => v
-----------------------------------------
E |- (if cond then-expr else-expr) => v

E |- cond => false;  E |- else-expr => v
-----------------------------------------
E |- (if cond then-expr else-expr) => v
```

**Short-circuit**: Only the selected branch is evaluated. The other branch is never executed. This is observable when branches contain side effects (IO operations).

**Type constraint**: Both branches MUST have the same type. This is enforced at compile time via unification. A type mismatch between branches is a compile-time error:

```clojure
; Valid: both branches have the same type
(if true 1 2)                ; => 1 : Int

; Valid: both branches return (IO Int)
(if (> x 0)
  (print (show x))
  (pure 0))

; ERROR: branch types differ (Int vs String)
(if true 1 "hello")
```

**Condition type**: The condition MUST be `Bool`. A non-`Bool` condition is a compile-time error:

```clojure
; ERROR: condition has type Int, expected Bool
(if 42 "yes" "no")
```

## 4.5 Lambda Expression
<!-- coverage: [Tested tests/spec_04_expressions::lambda_immediate_call] -->

```clojure
(fn [param1 param2 ... paramN] body)
```

A lambda expression creates an anonymous function value (closure). The result is a first-class value that can be called, bound with `let`, passed as an argument, or returned from a function.

**`fn` is single-arity.** A lambda takes exactly one parameter list and one body: `(fn [params] body)`. The parenthesised multi-arity clause form — multiple `([params] body)` clauses dispatched by arity — is **`defn`-only** ([§5.1.2](05-definitions.md#512-multi-signature)) and is **not** valid for anonymous `fn`. Writing `(fn ([p] …) ([p q] …))` is a compile-time (parse) error; use `defn` (or a single clause) instead. This asymmetry is deliberate: multi-arity dispatch is a named-function feature — dispatch is resolved by the definition's name at each call site (§5.1.2) — and an anonymous value has no name to dispatch on.

```
captures = free_vars(body) - {param1, ..., paramN} - globals
for each c_i in captures: E |- c_i => v_i
--------------------------------------------------------------
E |- (fn [params...] body) => <closure: code, [v_0, ..., v_k]>
```

The type of a lambda `(fn [p1 p2 ... pn] body)` where each `p_i` gets type `T_i` and `body` has type `R` is:

```
(fn [T1 T2 ... Tn] R)
```

### 4.5.1 Free Variable Capture
<!-- coverage: [Tested tests/spec_04_expressions::lambda_closure_captures, tests/spec_04_expressions::lambda_closure_multi_captures, tests/spec_04_expressions::closure_composition_returns_capturing_two_fn_args] -->

A lambda captures the values of all free variables referenced in its body -- variables that are neither parameters of the lambda nor top-level (global) definitions. Captured values are **copied** at the time the lambda is created. There is no shared mutable state between the lambda and the enclosing scope.

```clojure
(defn make-adder [n]
  (fn [x] (+ n x)))        ; captures n by value

(let [add5 (make-adder 5)]
  (add5 10))                ; => 15
```

Top-level function names and builtins are NOT captured -- they are accessed via direct calls or the global function table.

### 4.5.2 Parameter Type Annotations
<!-- coverage: [Tested+Neg tests/spec_03_types::annotated_params_int, tests/qualified_binder_expansion_0670::fn_param_qualified_binder_rejected_neg, tests/spec_04_expressions::fn_parameter_trait_annotation_adds_a_constraint, tests/spec_04_expressions::fn_parameter_trait_bound_is_enforced_neg — a concrete and a trait annotation, and the binder rule] -->

Lambda parameters support optional type annotations using the `:Type name` syntax:

```clojure
(fn [:Int x :Bool y] (if y x 0))
```

Concrete annotations (`:Int`, `:String`, `:(Option Int)`) constrain the parameter to that exact type. Trait annotations (`:Num`, `:Display`) add trait constraints. Unannotated parameters receive fresh type variables and are inferred from usage.

Each parameter name is a **local binder** and MUST be a **bare (unqualified) symbol** (§5, *Binder positions*); a qualified **or dotted** spelling (`(fn [m/x] …)`, `(fn [a.x] …)`) is a compile-time error, span at the parameter. [S115] The same rule holds for `defn`/`defmacro` parameters (§5.1, §5.5). [S113]

### 4.5.3 Calling Convention
<!-- coverage: [Tested tests/spec_04_expressions::lambda_closure_captures, tests/spec_04_expressions::closure_composition_returns_capturing_two_fn_args] -->

All lambda bodies are compiled with a closure calling convention: the closure pointer is passed as an implicit first argument, followed by the declared parameters. This allows the body to access captured values via offsets from the closure pointer. See [section 12.2: Calling Convention](12-runtime.md#122-calling-convention) for runtime details.

```clojure
; Lambda with no captures
(fn [x] (+ x 1))           ; closure: [code_ptr]

; Lambda with captures
(let [n 10]
  (fn [x] (+ n x)))        ; closure: [code_ptr, 10]
```

## 4.6 Function Application
<!-- coverage: [Tested tests/spec_04_expressions::application_chained, tests/spec_04_expressions::lambda_passed_as_argument_invoked_inside_callee] -->

```clojure
(callee arg1 arg2 ... argN)
```

A function application evaluates the callee and all arguments left-to-right, then applies the function to the arguments. The callee can be any expression that evaluates to a function -- a named function, a variable bound to a closure, a lambda expression, or a constructor.

```
E |- callee => f;  E |- arg1 => v1;  ...;  E |- argN => vN
f applied to (v1, ..., vN) => result
--------------------------------------------------------------
E |- (callee arg1 ... argN) => result
```

```clojure
(+ 1 2)                        ; => 3, direct call to trait method
(fact 10)                       ; => 3628800, direct call to named function
((fn [x] (* x x)) 7)           ; => 49, call lambda directly
(let [f (fn [x] (* x 2))]
  (f 5))                        ; => 10, call via variable
```

### 4.6.1 Direct Calls
<!-- coverage: [Tested tests/spec_04_expressions::application_chained, tests/build_confidence::mode_equiv_primitive_arithmetic] -->

When the callee is a known function name (symbol resolving to a top-level definition), the implementation emits a direct call. This avoids closure allocation and the closure calling convention overhead.

```clojure
(fact 10)                       ; direct call to 'fact'
(+ 1 2)                         ; direct call to resolved trait method '+$Int'
```

### 4.6.2 Indirect Calls
<!-- coverage: [Tested tests/spec_04_expressions::lambda_closure_captures, tests/spec_04_expressions::lambda_passed_as_argument_invoked_inside_callee] -->

When the callee is an arbitrary expression (variable, lambda, function application result), the call goes through the closure calling convention: load the code pointer from offset 0 of the closure, then call it with the closure pointer as the first argument followed by the evaluated arguments.

```clojure
(let [f (fn [x] (+ x 1))]
  (f 5))                        ; indirect call through closure

(defn apply-fn [f x] (f x))
(apply-fn inc 5)                ; f is a closure; indirect call
```

### 4.6.3 Auto-Currying
<!-- coverage: [S126 — partial: Tested+Neg tests/spec_04_expressions::auto_curry_two_param_partial_apply, tests/spec_04_expressions::auto_curry_three_param_partial_apply, tests/spec_04_expressions::auto_curry_passed_to_higher_order_fn, tests/spec_04_expressions::auto_curry_on_anonymous_lambda_partial_apply_rejected_neg, tests/spec_04_expressions::auto_curry_wrong_type_error_neg, tests/spec_04_expressions::multi_sig_fn_used_as_bare_value_rejected_neg, tests/ownership_fences::curried_partial_and_static_call_of_same_fn_in_one_body_compiles, tests/spec_07_traits::trait_op_plus_single_arg_auto_curries_then_applies, tests/fn_as_value_carrier_loss::trait_operator_partial_app_impl_present_has_got_carrier, tests/spec_04_expressions::make_adder_constrained_auto_curry_monomorphises_for_int, tests/spec_04_expressions::make_adder_constrained_auto_curry_monomorphises_for_float, tests/shadowing_scope_lookup::let_shadowed_trait_operator_auto_curry_resolves_to_local, tests/shadowing_scope_lookup::local_closure_auto_curry_non_trait_control_resolves_to_local — a named function curries at any depth and is refused for an anonymous lambda or a wrong-typed argument; a multi-signature name is refused as a bare value; a trait method defined by the suite's test prelude, `+` and `=`, curries and keeps its constraint until the call site fixes `Int` or `Float`; a local `+` shadowing the trait method curries as the local. The `(- 5)` example and multi-signature arity selection have no cell] -->

When a function is called with fewer arguments than it declares parameters, the result is a **closure** capturing the applied arguments. This applies to named function references and variables bound to closures — the callee MUST be a variable reference. Anonymous lambda expressions (e.g., `((fn [a b] ...) 1)`) MUST be bound to a variable first.

```
f : (fn [T1 T2 ... Tn] R)      where n > k
E |- arg1 => v1; ...; E |- argk => vk
----------------------------------------------------------
E |- (f arg1 ... argk) => <closure capturing v1..vk,
                            awaiting args of types Tk+1..Tn,
                            returning R>
```

The returned closure, when called with the remaining arguments, produces the same result as if all arguments had been supplied at once:

```clojure
; Assume a library defines + as integer addition: (fn [Int Int] Int).
(defn add [x y] (+ x y))
(let [add5 (add 5)]            ; auto-curry: returns (fn [y] (+ 5 y))
  (add5 10))                    ; => 15

(+ 1)                           ; => (fn [y] (+ 1 y)) : (fn [Int] Int)
((+ 1) 2)                       ; => 3
```

Auto-currying works at any depth -- supplying k of n arguments returns a function expecting the remaining n - k:

```clojure
(defn add3 [x y z] (+ x (+ y z)))
(let [f (add3 1)]               ; f : (fn [Int Int] Int)
  (let [g (f 2)]                ; g : (fn [Int] Int)
    (g 3)))                     ; => 6
```

**Constrained polymorphic functions**: Auto-currying applies to trait methods and constrained polymorphic functions. For example, if a library defines `+` as a trait method with type `(fn [:Num a a] a)`, calling it with one argument produces a curried closure whose type retains the trait constraint until a concrete type is known:

```clojure
(+ 5)                           ; => #closure : (Fn [Int] Int)
((+ 5) 10)                      ; => 15
(- 5)                           ; => #closure : (Fn [Int] Int)
((- 5) 10)                      ; => -5  (i.e., 5 - 10)
```

A constrained polymorphic function that returns a curried closure inherits the constraint. The closure is monomorphised at the call site where concrete types become known:

```clojure
(defn make-adder [n] (+ n))     ; make-adder :: (Fn [:Num a] (Fn [a] a))

(make-adder 10)                 ; => #closure : (Fn [Int] Int)
                                ;    monomorphised because 10 : Int
((make-adder 10) 32)            ; => 42

(make-adder 1.5)                ; => #closure : (Fn [Float] Float)
                                ;    monomorphised for Float
((make-adder 1.5) 2.5)          ; => 4.0
```

The monomorphisation rules for constrained polymorphic functions are defined in [section 3.6: Constrained Polymorphism](03-types.md#36-constrained-polymorphism). Auto-currying does not change the monomorphisation process -- it produces a closure whose captured values and remaining parameter types are specialised to the concrete types at the call site.

**Free variables in residual closures. [Tested+Neg tests/spec_04_expressions::make_adder_constrained_auto_curry_monomorphises_for_int, tests/spec_04_expressions::make_adder_constrained_auto_curry_monomorphises_for_float, tests/spec_04_expressions::auto_curry_wrong_type_error_neg]** During inference of one expression or definition, partial application may produce a residual closure containing unresolved monotype variables. Those variables remain in the same inference context and may be constrained by a use of that closure. Auto-currying does not generalize them. After inference, the ordinary [§3.11](03-types.md#311-ambiguous-types) ambiguity rules apply.

**Multi-signature disambiguation**: For multi-signature functions (see section 4.7), auto-currying uses the expected return type arity to select the correct variant. If the call site expects a function of arity m, only variants with exactly k + m parameters are candidates.

**Restriction**: A multi-signature function name MUST NOT be used as a bare value (without any arguments). This is a compile-time error because the reference is ambiguous -- the compiler cannot determine which variant to reference. Use auto-curry with at least one argument, or wrap in a lambda.

## 4.7 Multi-Signature Dispatch
<!-- coverage: [Tested tests/spec_04_expressions::multi_sig_arity_dispatch] -->

```clojure
(defn name
  ([params1...] body1)
  ([params2...] body2)
  ...)
```

A multi-signature function defines multiple variants of the same name, differing in parameter count, parameter types, or both. At each call site, the compiler selects the matching variant based on the concrete argument types after type inference.

### 4.7.1 Dispatch Rules

Dispatch proceeds as follows:

1. The compiler infers the types of all arguments at the call site.
2. Each variant's parameter types are compared against the argument types.
3. A variant matches if it has the same arity as the call and each parameter type unifies with the corresponding argument type.
4. Exactly one variant MUST match. Zero matches is an error (no applicable variant). Multiple matches is an error (ambiguous dispatch).

```
E |- arg1 => v1 : T1;  ...;  E |- argN => vN : TN
variant_i has params of types (S1, ..., SN) where each S_j unifies with T_j
---------------------------------------------------------------------------------
E |- (name arg1 ... argN) => apply variant_i's body with args (v1, ..., vN)
```

### 4.7.2 Name Mangling

Each variant is compiled as a separate function with a mangled name encoding its parameter types. The mangled name is `name$T1+T2+...+Tn` where each `Ti` is the short name of the concrete parameter type:

| Type | Mangled Name |
|---|---|
| `Int` | `Int` |
| `Bool` | `Bool` |
| `String` | `String` |
| `Float` | `Float` |
| `Fn(...)` | `Fn` |
| `ADT(name, ...)` | `name` (e.g., `Vec`, `List`, `Option`) |

Zero-parameter variants mangle as `name$`.

### 4.7.3 Examples

**Arity-based dispatch**:

```clojure
(defn add
  ([x y] (+ x y))
  ([x y z] (+ x (+ y z))))

(add 1 2)       ; => 3, dispatches to add$Int+Int
(add 1 2 3)     ; => 6, dispatches to add$Int+Int+Int
```

**Type-based dispatch**:

```clojure
(defn choose
  ([x y] (+ x y))          ; y : Int
  ([x y] (if y x 0)))      ; y : Bool

(choose 10 20)      ; => 30, dispatches to choose$Int+Int
(choose 5 true)     ; => 5, dispatches to choose$Int+Bool
```

**Collection dispatch** (the primary use case):

```clojure
(defn map
  ([f v] (lazy-map f (vec-to-seq 0 v)))    ; v : (Vec a)
  ([f l] (lazy-map f (list-to-seq l)))      ; l : (List a)
  ([f s] (lazy-map f s)))                   ; s : (Seq a)

(to-list (map inc [1 2 3]))           ; Vec dispatch -> (list 2 3 4)
(to-list (map inc (list 1 2 3)))      ; List dispatch -> (list 2 3 4)
```

### 4.7.4 Interaction with Auto-Currying

Multi-signature functions support auto-currying. When fewer arguments are supplied than any variant expects, the compiler narrows candidates by matching the expected return type arity against the remaining parameter count of each variant:

```clojure
(defn add
  ([x y] (+ x y))
  ([x y z] (+ x (+ y z))))

(let [f (add 10)] (f 5))       ; => 15, curries the 2-arg variant
```

## 4.8 Match Expression
<!-- coverage: [Tested crates/cranelisp-backend/src/compiler/match_codegen.rs::test_compile_match_with_fields] -->

```clojure
(match scrutinee [pattern1 body1 pattern2 body2 ...])
```

A `match` expression deconstructs a value by testing it against a sequence of patterns. The scrutinee is evaluated once, then patterns are tested top-to-bottom. The first matching pattern's body is evaluated and its value is the result of the `match` expression.

```
E |- scrutinee => v
pattern_i matches v, producing bindings {b1 -> w1, ...}
E[b1 -> w1, ...] |- body_i => result
-------------------------------------------------------------
E |- (match scrutinee [pattern_i body_i ...]) => result
```

### 4.8.1 Evaluation Order
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_nullary_constructor, tests/spec_06_pattern_matching::nested_match_in_arm_body] -->

1. The scrutinee is evaluated first, producing a value.
2. Patterns are tested top-to-bottom against the scrutinee value.
3. The first pattern that matches wins. Its body is evaluated in the current environment extended with any pattern bindings.
4. Exhaustiveness checking governs admission (§6.5). The generated safety net is addressed in §6.5.3; it has no runtime-panic outcome.

Only the body of the matching arm is evaluated. Bodies of non-matching arms are never executed.

### 4.8.2 Pattern Bindings
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_variable_binds_value, tests/spec_06_pattern_matching::pattern_data_constructor_binds_fields] -->

Variables introduced by a pattern are in scope only within that arm's body. They are not visible in other arms or after the `match` expression.

```clojure
(match opt
  [(Some x) (+ x 1)]       ; x is bound only in this body
  [None 0])                 ; x is not in scope here
```

### 4.8.3 Type Constraint
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_nullary_constructor] -->

All arm bodies MUST have the same type. This is enforced at compile time via unification:

```clojure
; Valid: all arms return Int
(match color
  [Red 0]
  [Green 1]
  [Blue 2])

; ERROR: arm types differ (Int vs String)
(match color
  [Red 0]
  [Green "green"])
```

### 4.8.4 Examples
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_wildcard_catchall, tests/spec_06_pattern_matching::pattern_variable_binds_value] -->

**Simple ADT matching**:

```clojure
(match (Some 42)
  [(Some x) x]
  [None 0])                 ; => 42
```

**Nested expressions in bodies**:

```clojure
(defn describe [:Color c]
  (match c
    [Red "red"]
    [Green "green"]
    [Blue "blue"]))
```

**Wildcard and variable patterns**:

```clojure
(match opt
  [(Some x) x]             ; variable pattern binds the field
  [_ 0])                   ; _ matches anything, binds nothing
```

> **Patterns are constructor / wildcard / variable only.** `match` does NOT support literal patterns — an integer, float, string, or boolean literal MUST NOT appear in pattern position (see [§6.2](06-pattern-matching.md#62-pattern-kinds) for the authoritative grammar and [§6.6.2](06-pattern-matching.md#662-no-literal-patterns) for the prohibition). To dispatch on a scalar value, use `if`/`case` in the arm body or as the surrounding form. (FIXME 0433 reconciled this example to the §6.2 grammar — a prior revision showed a literal-`0` pattern that the grammar forbids.)

See [section 6: Pattern Matching](06-pattern-matching.md) for the complete pattern syntax, including constructor patterns, wildcard patterns, and variable patterns.

## 4.9 Type Annotation
<!-- coverage: [Tested] -->

```clojure
:Type expr
:(Applied Type) expr
```

A type annotation constrains the inferred type of an expression. The annotation is checked at compile time by unifying the annotation type with the expression's inferred type. If unification fails, it is a compile-time error. Annotations have no runtime effect -- they produce no code and do not change the value.

**Annotation syntax is `:Type form`.** The `:Type` (or `:(Applied Type)`) introducer is a reader-macro-style prefix that **binds the immediately-following form**, in **all** positions — it is never a standalone atom or variable reference (see [§1.4.5](01-lexical.md#145-colon-prefixed-symbols) and [§2.3.8](02-grammar.md#238-type-annotation)). Worked examples:

```clojure
:(Option Int) None          ; annotation binds None  → None : (Option Int)
:(Vec Int) []               ; annotation binds []    → [] : (Vec Int)
```

**`(: Type form)` is NOT the annotation.** A parenthesised list with a leading bare colon (or any leading `:Type` introducer) is an ordinary **application**, not an annotation of the list. The `:Type` introducer binds only the single following element; the enclosing list is then the application of that element. For a non-`Fn` value such as `None` or `[]`, applying it is ill-formed (not callable) — so the parenthesised forms `(: (Option Int) None)` / `(:(Option Int) None)` do **not** express the annotation and are rejected. Always write the annotation unparenthesised as `:Type form` (e.g. `:(Option Int) None`, `:(Vec Int) []`). See the disambiguation table in [§2.3.8](02-grammar.md#238-type-annotation) for the precise reader behaviour.

```
E |- expr => v : T
unify(T, Annotation) succeeds
-------------------------------
E |- :Annotation expr => v : T
```

### 4.9.1 Simple Annotations
<!-- coverage: [Tested tests/spec_03_types::annotation_expression_standalone, tests/spec_03_types::annotation_expression_applied_type, tests/spec_03_types::annotated_params_int] -->

```clojure
:Int 42                     ; => 42 : Int (redundant but valid)
:Bool true                  ; => true : Bool
```

### 4.9.2 Applied Type Annotations
<!-- coverage: [Tested tests/spec_03_types::annotated_params_int] -->

For parameterized types, use the `:(Constructor Args...)` syntax:

```clojure
:(Option Int) None          ; => None : (Option Int)
:(List Int) Nil             ; => Nil : (List Int)
```

This is particularly useful for disambiguating polymorphic constructors. Without the annotation, `None` has type `(Option a)` with `a` unconstrained, which can cause ambiguity in type inference:

```clojure
; Without annotation: ambiguous type variable
None                        ; : (Option a) -- 'a' is unconstrained

; With annotation: concrete type
:(Option Int) None          ; : (Option Int)
```

### 4.9.3 Function Type Annotations
<!-- coverage: [Tested+Neg tests/spec_03_types::unification_int_passed_to_string_arg_errors_neg, tests/spec_03_types::annotated_multiple_params_simultaneously_constrains_each] -->

```clojure
:(fn [Int] Bool) f          ; constrain f to Int -> Bool
```

## 4.10 Vec Literal
<!-- coverage: [Tested tests/spec_04_expressions::vec_literal_int, tests/spec_04_expressions::vec_literal_empty] -->

```clojure
[e1 e2 ... eN]
```

The vec literal `[...]` is a **variadic special form** — it accepts any number of element forms. It is **not** a `Fn` and **not** an overloaded function; it cannot be referenced as a value, partially applied, or passed to a higher-order function, and it is not written in application (callee) position. A Vec literal evaluates its elements left-to-right and constructs a `Vec` containing the results. All elements MUST have the same type (enforced at compile time via unification).

The **zero-element case** `[]` is the empty vec literal, typed `(Vec a)` with `a` unconstrained. Because `[...]` is a special form (not a function), you cannot write `[]` as a function application, and an unpinned `[]` in a codegen-reaching value position is the [§3.11](03-types.md#311-ambiguous-types) ambiguity case — a **type error** — fixed by a concrete annotation `:(Vec Int) []` (see **Empty Vec** below and [§3.11.1](03-types.md#3111-the-ambiguity-rule-is-scoped-to-codegen-reaching-value-positions)).

```
E |- e1 => v1 : T;  E |- e2 => v2 : T;  ...;  E |- eN => vN : T
-------------------------------------------------------------------
E |- [e1 e2 ... eN] => <Vec [v1, v2, ..., vN]> : (Vec T)
```

```clojure
[1 2 3]                     ; => [1 2 3] : (Vec Int)
["a" "b" "c"]               ; => ["a" "b" "c"] : (Vec String)
[true false true]            ; => [true false true] : (Vec Bool)
```

**Element type uniformity**: All elements MUST unify to the same type:

```clojure
; ERROR: Int and String in the same Vec
[1 "hello"]
```

**Empty Vec**: An empty Vec literal `[]` has type `(Vec a)` with `a` unconstrained. The element type MUST be pinned concrete — either by a reachable use site (`(vec-push [] 1)` pins `a = Int` from usage) or by an explicit `:(Vec Int) []` annotation — whenever the `[]` reaches code generation. An unpinned `[]` that reaches codegen with no pinning use site is an **ambiguous-type error** under [§3.11.1](03-types.md#3111-the-ambiguity-rule-is-scoped-to-codegen-reaching-value-positions); there is no representation-based exemption (even though every `Vec` has the same machine shape). A bare `[]` entered at the REPL is **not** an error — the REPL displays its polymorphic `(Vec a)` type by introspection (see [§3.11.2](03-types.md#3112-a-bare-polymorphic-value-at-the-repl-is-not-ambiguous)).

```clojure
[]                          ; : (Vec a) -- element type unconstrained (bare REPL display: type shown, not an error)
:(Vec Int) []               ; : (Vec Int) -- disambiguated by annotation
(vec-push [] 1)             ; : (Vec Int) -- disambiguated by usage
(id [])                     ; ERROR: ambiguous element type -- fix: (id :(Vec Int) [])
```

**Nested Vecs**:

```clojure
[[1 2] [3 4]]               ; => [[1 2] [3 4]] : (Vec (Vec Int))
```

## 4.11 Evaluation Order Summary
<!-- coverage: [S124 — partial rollup; was Tested (evidence delta §14.14, row 23)] -->

Cranelisp uses **strict (eager) evaluation** throughout. All sub-expressions are fully evaluated before their results are consumed. The evaluation order within each expression form is:

| Form | Evaluation Order |
|---|---|
| Literal | Immediate -- no sub-expressions |
| Variable | Immediate -- environment lookup |
| `(let [x1 e1 ... xn en] body)` | `e1`, `e2`, ..., `en`, then `body` (left-to-right) |
| `(if cond then else)` | `cond`, then exactly one of `then` or `else` |
| `(fn [params] body)` | Captured values evaluated at closure creation; body deferred |
| `(f arg1 ... argN)` | `f`, then `arg1`, `arg2`, ..., `argN`, then apply (left-to-right) |
| `(match scrut [p1 b1 ...])` | `scrut`, then first matching `b_i` only |
| `:T expr` | `expr` only (annotation is compile-time) |
| `[e1 e2 ... eN]` | `e1`, `e2`, ..., `eN` (left-to-right) |
| `(trace expr)` | `expr` fully evaluated with instrumentation; result is `Trace` ADT |

**Key properties**:

- Arguments are fully evaluated before the function body begins execution.
- Only one branch of `if` is evaluated.
- Only the body of the first matching `match` arm is evaluated.
- Lambda bodies are NOT evaluated at creation time -- only when the closure is called.
- The `Seq` type provides explicit opt-in laziness via thunks (zero-argument closures). This is a library-level construct, not a change to the evaluation model. See [section 12.4.2](12-runtime.md#1242-lazy-sequences).

The left-to-right order shown above for `let` bindings and function arguments is the **observable** evaluation order — it constrains effect sequencing, and a conforming implementation MUST behave as if it holds. Because cranelisp binding values and arguments are pure (effects are sequenced through `IO`/`primitives/bind`, never through raw evaluation), the actual order in which *independent* pure sub-expressions are evaluated is unobservable. Per [§12.4.3](12-runtime.md#1243-lenient-evaluation) (lenient evaluation), an implementation MAY therefore evaluate independent `let` bindings and independent apply-arguments concurrently — exactly because doing so cannot be observed — without weakening this left-to-right guarantee. [S124 — partial; was S92 (evidence delta §14.14, row 24)]

## 4.12 Trace Expression
<!-- coverage: [S126 — partial rollup: §4.12.3 has rows with no cell; see the subsections. Tested+Neg tests/spec_04_expressions::trace_returns_trace_type] -->

The trace form produces a data structure for library functions to format and present. User code produces the trace and passes it to those functions. A library’s own trace forms serve its own tests and follow the ordinary coverage rule in §4.12.3.

```clojure
(trace expr)
```

A `trace` expression evaluates `expr` while instrumenting function calls, and returns a `Trace` value that records the call tree. The result is a **pure data value** -- not a side effect. The `Trace` ADT is a compiler-seeded type defined in the `primitives` module (see [Section 3.2.4](03-types.md#324-trace-type) and [Appendix A.2](appendix-a-builtins.md#a2-built-in-compound-types)).

### 4.12.1 Type
<!-- coverage: [Tested tests/spec_12_runtime::trace_returns_trace_value] -->

`trace` is a special form. For any expression `expr` of type `T`, `(trace expr)` has type `Trace`:

```
E |- expr : T
----------------------------
E |- (trace expr) : Trace
```

The type of the traced expression is not preserved in the static type -- the `Trace` ADT captures runtime information as formatted strings. The original expression's value is discarded; only the call tree is returned.

### 4.12.2 Semantics
<!-- coverage: [Tested crates/cranelisp-intrinsics/src/trace_format/tests.rs::descriptor_int, tests/trace::trace_records_every_call_of_spark_admitted_callee, tests/trace::traced_spark_admitted_callee_releases_every_formatted_string, tests/ownership_reuse::s124_d4_trace_run, tests/trace::trace_records_user_function_calls_in_every_mode, tests/trace::s124_1039_w_subject_run — canonical Int formatting of recorded values; item 2 and the spark face of item 3; item 3's argument format for a one-word ADT; item 3 in every mode and from a cached callee; the root's result is the body's formatted value in every mode: tests/trace::s124_trace_root_call_cold, tests/trace::s124_trace_root_call_cached, tests/trace::s124_trace_root_call_link, tests/trace::s124_trace_root_call_repl, tests/trace::s124_trace_root_literal_cold, tests/trace::s124_trace_root_literal_link, tests/trace::s124_trace_root_heap_result_and_balance, crates/cranelisp-backend/src/compiler/trace_codegen/tests.rs::trace_root_result_is_the_value_display] -->

Evaluation proceeds as follows:

1. If no trace is active and the form is not entered inside an unrecorded form on the same thread, it activates instrumentation for function calls reachable from `expr` within the coverage defined by [§4.12.3](#4123-what-is-traced). Otherwise it follows §4.12.5–§4.12.6. [Tested+Neg tests/trace::trace_records_user_function_calls_in_every_mode, tests/trace_unrecorded_forms::s126_trace_nested_lexical_run, tests/trace_unrecorded_forms::s126_trace_foreign_run, tests/trace_unrecorded_forms::s126_trace_q18_run — a form with no active trace records in every mode; inside an active trace, on another thread and inside an unrecorded form it does not]
2. `expr` MUST be evaluated strictly and sequentially for the whole dynamic
   extent of the trace, including evaluation inside functions called from
   `expr`. The lenient parallel-evaluation permission in
   [§12.4.3](12-runtime.md#1243-lenient-evaluation) does not apply within that
   extent.
3. Every call to an instrumented function during the evaluation of `expr` is recorded: the function name, the arguments formatted using the canonical value display format ([§12.9](12-runtime.md#129-value-display-format)), the return value formatted using the same format, the child calls made within that function, and the wall-clock elapsed time in nanoseconds.
4. When instrumentation is active, on completion a `Trace` value is constructed with a synthetic root named `::trace::`, no parameters, and every recorded call beneath it, and returned.

```
E |- expr => v (with instrumentation active, recording call tree C)
-----------------------------------------------------------------------
E |- (trace expr) => TraceCall("::trace::", SNil, root_result,
                               children, elapsed_nanos) : Trace
```

The expression `expr` is evaluated exactly once. Its value `v` is used only to produce the root trace node's formatted result string -- the value itself is not accessible from the returned `Trace`.

### 4.12.3 What Is Traced
<!-- coverage: [S126 — partial. Tested tests/trace::trace_extern_primitive_appears_as_child (REPL), tests/trace::s124_1087_subject_run_first_launch, tests/trace::s126_1087_subject_repl_first_launch, tests/trace::s126_test_runner_drain_records_dependency_frame, tests/trace::s124_1090_mixed_restore_subject, src/worker/tests.rs::covered_set_at_planning::an_unpublished_member_behind_a_restored_member_is_a_gap_until_it_publishes, src/worker/tests.rs::covered_set_at_planning::a_member_publishing_after_the_table_copy_is_a_gap, tests/trace_unrecorded_forms::s126_trace_division_run, tests/trace_unrecorded_forms::s126_trace_division_link, tests/trace_unrecorded_forms::s126_trace_division_repl — a first launch through the prelude records the module's frames, in a `--test` child too, a restored module's rebuilt dependency is recorded end to end, a dependency still compiling when the form is planned is waited for at the module tier, and a traced division is a `primitives/div-i64` frame; and the rows below. The code-pointer and library-search-path rows have no cell] -->

A trace form MUST record calls into the module containing that form and every module it imports, directly or indirectly, plus the built-in primitives, subject to the function categories and exclusions below. [Tested tests/trace::trace_records_user_function_calls_in_every_mode, tests/trace::s124_1039_w_subject_run, tests/trace::s124_1039_w_subject_link, tests/trace::s124_1039_w_subject_repl, tests/trace::s124_1078_subject_run, tests/trace::s124_1078_subject_link, tests/trace::s124_1088_value_subject_run, tests/trace::s124_1088_value_subject_link, tests/trace::s124_1088_value_subject_repl, tests/trace::s124_1088_partial_subject_run, tests/trace::s124_1088_partial_subject_link, tests/trace::s124_1088_partial_subject_repl — the form's own module and an imported module, cold and from a cached callee, in every mode; a cached object loads under an entry that imports fewer modules; a function of the form's own module taken as a value, whole or partially applied, in the unit that defines it]

A trace form in the entry file or at the REPL prompt MUST cover the whole program, subject to the same function categories and exclusions. [S124 — partial. Tested tests/trace::s124_finished_module_qualified_run, tests/trace::s124_finished_module_qualified_link, tests/trace::s124_finished_module_qualified_repl, tests/trace::s124_finished_module_import_below_run, tests/trace::s124_finished_module_import_above_run — an entry-file form, a module reached only by a qualified name or by an import written below the form, cold and warm; a form at the REPL prompt and a later turn has no cell; a module reached only through a restored module is recorded when rebuilt (tests/trace::s124_1090_mixed_restore_subject) and, while still compiling at planning, is a gap the form waits for (src/worker/tests.rs::covered_set_at_planning::an_unpublished_member_behind_a_restored_member_is_a_gap_until_it_publishes, src/worker/tests.rs::covered_set_at_planning::a_member_publishing_after_the_table_copy_is_a_gap); no end-to-end cell holds that window open]

A trace form in a library module follows the same coverage rule. Calls reached through a caller-passed function are recorded when they fall within that coverage. [Tested+Neg tests/trace::s124_1039_lib_neg_caller_frames_run, tests/trace::s124_1039_lib_neg_caller_frames_link, tests/trace::s124_1039_lib_neg_caller_frames_repl, tests/trace::s124_1086_subject_run, tests/trace::s124_1086_subject_link, tests/trace::s124_1086_subject_repl, tests/trace::s124_1086_helper_run, tests/trace::s124_1086_helper_link, tests/trace::s124_1086_helper_repl, tests/trace::s126_library_own_function_run, tests/trace::s126_library_own_function_link, tests/trace::s126_library_own_function_repl — a caller-passed function outside the library's coverage is not recorded; the library's own function passed back is, which rejects the removed library rule]

Within this coverage, instrumentation applies to **every named function that is compiled with an entry in the implementation's function indirection table** — that is, any callable holding an indirection-table slot with a real code pointer. [Uncovered S124] This includes:

- Top-level functions defined with `defn` (including multi-signature variants and monomorphised specializations)
- Functions in directly or indirectly imported modules, including library modules discovered through the lib search path (standard library and third-party libraries) [Uncovered S124]
- Extern primitives in the synthetic `primitives` module (host-implemented functions reached through their indirection-table slot, e.g. `str-concat`, `int-to-string`)
- Synthetic-module functions (e.g. `macros`-module functions) where they hold an indirection-table slot

The following are NOT instrumented: [S76]

- **Inline primitives**: Arithmetic, comparison, and boolean operations that compile to inline instructions have no callable entry point and cannot be intercepted. This category is structurally invisible.
- **Host-promised extern and intrinsic-backed `primitives` entries**: `primitives`-module entries whose body is a host-supplied extern or runtime intrinsic (e.g. `discover-tests`) hold no indirection-table slot of their own — a call to them has no slot to redirect — so they are likewise structurally untraceable. (Note: the *callables that `discover-tests` returns* are ordinary fn values reached through the indirection table, and so ARE traced when invoked within the coverage above; it is only the `discover-tests` entry itself that is untraceable.) [S124 — no cell; scheduled since S76]
- **Anonymous lambdas**: Closures created by `fn` expressions do not have named entries in the indirection table and are not individually traced. Their effects appear as part of the enclosing traced function's execution.

### 4.12.4 The Trace ADT
<!-- coverage: [Tested tests/trace::trace_nanos_accessor_resolves_in_repl, tests/trace::s124_template_frame_name_run, tests/trace::s124_template_frame_name_link, tests/trace::s124_template_frame_name_repl] -->

`Trace` is a compiler-seeded algebraic data type in the `primitives` module with a single constructor:

```clojure
(deftype Trace
  (TraceCall [:String          name
              :(SList String)  params
              :String          result
              :(SList Trace)   children
              :Int             nanos]))
```

The fields are:

| Field | Type | Description |
|---|---|---|
| `name` | `String` | For the root, the synthetic name specified in §4.12.2 or §4.12.6. For a recorded function call, the fully qualified name of the traced function. For an instance of a generic function, MUST be the template's name alone (for example, `m/helper`), without the instance's type arguments or result type. [S131 — partial: a trait method's frame carries an internal suffix, red: tests/trace::s130_trait_method_frame_name_run, tests/trace::s130_trait_method_frame_name_link, tests/trace::s130_trait_method_frame_name_repl; otherwise Tested tests/trace::s124_template_frame_name_run, tests/trace::s124_template_frame_name_link, tests/trace::s124_template_frame_name_repl, crates/cranelisp-backend/src/compiler/trace_codegen/tests.rs::discovery_names_an_instance_frame_by_its_template — one instance in every mode, cold and warm; two instances of one template at the module tier] |
| `params` | `(SList String)` | Arguments formatted using the canonical value display format ([§12.9](12-runtime.md#129-value-display-format)), one String per argument; the synthetic root has no parameters |
| `result` | `String` | Return value formatted using the canonical value display format ([§12.9](12-runtime.md#129-value-display-format)) |
| `children` | `(SList Trace)` | Child `Trace` values representing calls made within this function, in call order; the synthetic root contains every recorded call beneath it. Uses the `SList` type from the `macros` module (`SCons`/`SNil`). |
| `nanos` | `Int` | Wall-clock elapsed time for this function call, in nanoseconds |

The `children` field is a standard `SList` (from the `macros` module). User code traverses it with pattern matching on `SCons`/`SNil`, just like any other `SList` value. The `params` field is likewise an `SList` of formatted argument strings.

`trace` is a **root special form** — a parser keyword recognised by the parser and typechecker before any name lookup, always available with no import and no module path (there is no `primitives/trace`). Its name is **reserved**: user code MUST NOT define or bind it (see [§2.3.10](02-grammar.md#2310-trace----execution-trace)). The *ADT* it returns is the opposite: `Trace`, `TraceCall`, and the field accessors (`name`, `params`, `result`, `children`, `nanos`) are defined in the `primitives` module and **require explicit import** for pattern matching and field access. This form/ADT asymmetry is deliberate and mirrors the `Sexp`-in-`macros` precedent (quasiquote works without import because the expander emits qualified constructors; bare `Sexp` constructors need the import). See [Section 3.2.4](03-types.md#324-trace-type) for the import requirements on the ADT names. [S76]

Per [§5.2.6](05-definitions.md#526-generated-accessors), each named field in the `TraceCall` constructor generates an accessor function with the same name as the field. To extract the nanosecond timing from a trace result, use the `nanos` accessor: [S52]

```clojure
(import [primitives [Trace TraceCall nanos]])

(nanos (trace (factorial 4)))    ; => Int (wall-clock nanoseconds)
;; nanos :: (Fn [Trace] Int)
```

There is no `trace-nanos` function. The accessor name is `nanos`, matching the field name in the `TraceCall` definition.

### 4.12.5 Nested Trace
<!-- coverage: [Tested+Neg tests/trace_unrecorded_forms::s126_trace_nested_lexical_run, tests/trace_unrecorded_forms::s126_trace_nested_lexical_link, tests/trace_unrecorded_forms::s126_trace_nested_lexical_repl, tests/trace_unrecorded_forms::s126_trace_nested_int_run, tests/trace_unrecorded_forms::s126_trace_nested_int_link, tests/trace_unrecorded_forms::s126_trace_nested_int_repl, tests/trace_unrecorded_forms::s126_trace_foreign_run, tests/trace_unrecorded_forms::s126_trace_foreign_link, tests/trace_unrecorded_forms::s126_trace_foreign_repl, tests/trace_unrecorded_forms::s126_trace_q18_run, tests/trace_unrecorded_forms::s126_trace_q18_link, tests/trace_unrecorded_forms::s126_trace_q18_repl, tests/trace_unrecorded_forms::s126_trace_reenter_subject_run, tests/trace_unrecorded_forms::s126_trace_reenter_subject_link, tests/trace_unrecorded_forms::s126_trace_reenter_subject_repl, tests/trace_unrecorded_forms::s126_trace_reenter_reuse_run, tests/trace_unrecorded_forms::s126_trace_reenter_other_thread_run — a form nested lexically and one reached through a call; a form entered on another thread; a form inside an unrecorded form after the active trace completes; one site entered again while it records. Each reads the outer tree's exact frame counts, so an inner recording or a merged tree fails] -->

The first trace form to activate instrumentation remains the active trace until it completes. Any trace form entered while it is active — lexically nested, reached through a function call, or entered on another thread — MUST evaluate its body normally and return an unrecorded trace as defined in §4.12.6. The active trace continues recording; its coverage alone determines which calls are recorded. There is no independent inner recording or merged inner tree.

A trace form entered inside an unrecorded form on the same thread MUST itself return an unrecorded trace under §4.12.6, even if the active trace has completed before that inner form is entered.

### 4.12.6 Concurrency
<!-- coverage: [Tested+Neg tests/trace_unrecorded_forms::s126_trace_foreign_run, tests/trace_unrecorded_forms::s126_trace_foreign_link, tests/trace_unrecorded_forms::s126_trace_foreign_repl, tests/trace_unrecorded_forms::s126_trace_nested_int_run, tests/trace_unrecorded_forms::s126_trace_nested_string_run, tests/trace_unrecorded_forms::s126_trace_nested_string_link, tests/trace_unrecorded_forms::s126_trace_nested_string_repl, tests/trace_unrecorded_forms::s126_trace_nested_string_balance — the unrecorded root's name, empty parameters and children, and its result as the body's formatted value for an `Int` and a `String`; a form entered on another thread while a trace is active] -->

Only one trace MAY be active at a time within a program. Forms entered while it is active follow §4.12.5 on every thread. An unrecorded trace has a root named `::untraced::`, no parameters and no recorded children. Its result MUST be the body’s value formatted using §12.9; the result MUST NOT be replaced by an empty string merely because the form did not record.

### 4.12.7 Composability
<!-- coverage: [Tested tests/spec_12_runtime::trace_pattern_match_extracts_name] -->

The `Trace` value returned by `(trace expr)` is an ordinary ADT value. It can be bound with `let`, passed to functions, stored in data structures, and pattern-matched:

```clojure
(import [primitives [Trace TraceCall name]])  ; trace form needs no import

(let [t (trace (fact 5))]
  (name t))
; => "::trace::"

;; Or via pattern matching:
(let [t (trace (fact 5))]
  (match t
    [(TraceCall n p r c ns) n]))
; => "::trace::"
```

### 4.12.8 Examples
<!-- coverage: [Tested tests/spec_04_expressions::trace_returns_trace_type] -->

**Basic tracing**:

```clojure
(import [primitives [Trace TraceCall name params result]])  ; trace form needs no import

(defn fact [n]
  (if (= n 0) 1 (* n (fact (- n 1)))))

(trace (fact 5))
; => TraceCall with name="::trace::", no params, result="120", nanos=<elapsed>
;    child: user/fact with params="5", result="120", and recursive calls beneath it
```

**Tracing a composed expression**:

```clojure
(defn double [x] (* x 2))
(defn inc-then-double [x] (double (+ x 1)))

(trace (inc-then-double 3))
; => synthetic TraceCall "::trace::" with no params and result="8"
;    child: user/inc-then-double, with child user/double
```

**Using stdlib display functions**:

```clojure
;; Non-normative library rendering example; assumes this module is supplied.
(import [core [tracing [*]]])  ; optional library module; not required for trace

(defn fib [n]
  (if (< n 2) n (+ (fib (- n 1)) (fib (- n 2)))))

(trace-show-tree (trace (fib 4)))
; => formatted indented call tree as a String
```

**Trace is a value, not an effect**:

```clojure
(let [t (trace (fact 3))]
  t)
; => the Trace value -- no side effects occurred
```

### 4.12.9 Build-Mode Availability
<!-- coverage: [Tested tests/link::link_traced_extern_primitives_appear_as_children_exit_42, tests/trace::trace_records_user_function_calls_in_every_mode, tests/trace::s124_1039_lib_neg_caller_frames_link, tests/trace::s124_finished_module_qualified_link] -->

`(trace ...)` is available in **all** build modes — REPL, `--run`, and `--link` standalone binaries. The trace runtime is part of the language's runtime support and is present in every produced artefact. A `(trace ...)` form behaves identically across modes: the rules of [§4.12.1](#4121-type) through [§4.12.8](#4128-examples) apply unmodified in every mode. [S76]

In JIT modes (REPL and `--run`) the trace runtime is resolved at JIT-build time; in `--link` mode the trace runtime is linked into the standalone staticlib like any other runtime support, so a `(trace ...)` form in a linked program resolves and runs normally rather than failing at link time.
