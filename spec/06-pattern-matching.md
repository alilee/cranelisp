# 6. Pattern Matching
<!-- coverage: [Tested] -->

This section defines the syntax, semantics, and type-checking rules for pattern matching in Cranelisp. Pattern matching is used to inspect algebraic data type values and bind their components to variables.

## 6.1 Match Expression Syntax
<!-- coverage: [S126 — nonconforming: a match with no constructor-pattern arm is accepted (S125-Q6); about 92 test programs use the refused form (S125 evidence delta §7). Tested tests/spec_06_pattern_matching::match_enum_basic] -->

The `match` special form inspects a value (the **scrutinee**) against a series of **arms**, each consisting of a pattern and a body expression.

```ebnf
match_expr   = '(' 'match' expr '[' match_arm+ ']' ')'
match_arm    = pattern expr
```

The scrutinee is any expression. Arms are listed inside square brackets as alternating pattern-body pairs. Arms are tested top-to-bottom; the first arm whose pattern matches the scrutinee value wins, and its body is evaluated.

```clojure
(match scrutinee
  [pattern1 body1
   pattern2 body2
   ...])
```

A `match` expression MUST contain at least one constructor-pattern arm
(§6.2.1–§6.2.2). A match containing only wildcard and/or variable arms MUST
be refused at compile time, for every scrutinee type. Use `let` to bind a
value without inspecting a constructor.

**Example:**

```clojure
(match color
  [Red   "red"
   Green "green"
   Blue  "blue"])
```

## 6.2 Pattern Kinds
<!-- coverage: [Tested tests/examples.rs::every_example_runs_with_documented_exit] -->

```ebnf
pattern      = ctor_pattern | wildcard | var_pattern

ctor_pattern = '(' (symbol | dotted_symbol) symbol+ ')'  ; data constructor — at least one binding
             | symbol | dotted_symbol        ; nullary constructor, matched bare (see 6.2.4 for disambiguation)

wildcard     = '_'

var_pattern  = symbol                       ; variable binding (see 6.2.4 for disambiguation)
```

### 6.2.1 Constructor Pattern (data)
<!-- coverage: [S127 — partial: Tested+Neg tests/spec_06_pattern_matching::pattern_data_constructor_binds_fields, tests/deftype_constructor_form_rulings_s116.rs::match_nullary_constructor_empty_parens_pattern_rejected_neg, tests/deftype_constructor_form_rulings_s116.rs::match_constructor_pattern_binding_subpattern_control_green; registration as the prerequisite of constructor-candidate selection is uncovered (S127 evidence delta §11, §12 condition 51)] -->

```clojure
(Ctor var1 var2 ...)
```

A parenthesized pattern matches a **data constructor** (a constructor with fields). The first symbol MUST name a known data constructor. The remaining symbols are variable names that bind to the constructor's fields, positionally.

The number of variable bindings MUST equal the number of fields declared in the constructor's `deftype`. A mismatch is a compile-time error.

**A parenthesized constructor pattern MUST bind at least one field. [S115]** The `symbol+` in the grammar is deliberate: the empty-binding form `(Ctor)` — parens with no sub-pattern — is **illegal** in pattern position. A nullary constructor (§6.2.2) is matched by its **bare** name (`None`, `Red`, or the dotted `Maybe.None`), never `(None)` / `(Maybe.None)`. This is the pattern-position instance of the principle that governs `(Ctor)` in every position: parens denote application/binding, and a nullary constructor is a value with nothing to bind, so no position spells it `(Ctor)` (§5.2.2). (User ruling 2026-07-21.)

**Example:**

```clojure
;; Given: (deftype Point [:Int x :Int y])
(match p
  [(Point a b) (+ a b)])
; 'a' binds to the 'x' field, 'b' binds to the 'y' field

;; Given: (deftype (Option a) None (Some [:a val]))
(match opt
  [None         0
   (Some v)     v])
; 'v' binds to the 'val' field of Some
```

Binding names are arbitrary — they need not match the field names from the type definition. Bindings are always positional: the first binding corresponds to the first field, the second binding to the second field, and so on.

**Dotted constructor patterns.** The first symbol of a constructor pattern MAY be a dotted canonical constructor name — `(Maybe.Some x)` matches `Maybe`'s `Some` constructor and binds its field. The dotted form always resolves regardless of scrutinee type, and field-binding arity (above) and exhaustiveness (§6.5) are computed against the type it names.

**Contested bare constructor patterns resolve against the scrutinee type. [Tested+Neg tests/spec_06_pattern_matching::contested_bare_pattern_resolves_against_determined_scrutinee, tests/spec_06_pattern_matching::contested_bare_pattern_indeterminate_scrutinee_poisoned_neg, tests/spec_06_pattern_matching::contested_bare_pattern_differing_layout_twins_both_orders]** When two in-scope types share a bare constructor name (`Maybe` and `Option` each own `Some`), a **bare** constructor pattern for that name resolves against the **match scrutinee's type** — in `(match m [(Some x) …])` with `m : Maybe`, the bare `(Some x)` resolves to `Maybe.Some`. This mirrors how every constructor pattern is already checked against the scrutinee type (§6.4.1): the scrutinee provides the type context that selects the constructor. The pattern is ambiguous only when ordinary constraints do not select exactly one constructor; in that case the source MUST write `(Maybe.Some x)` or `(Option.Some x)`.

These candidates must first pass §8.6.4 registration. This is then the same use-site rule as value resolution (§8.6.5). [Tested+Neg tests/s127_overlap_registration::overlap_origin_constructor_function, tests/s127_overlap_registration::overlap_origin_constructor_renamed_control — a constructor and a function whose schemes unify are refused under one spelling; renamed, both register (green from S127 wave 3; S127 evidence delta §12, condition 51)] A constructor in value position may be selected by its arguments, a concrete annotation, or its surrounding expected type; a constructor in pattern position may be selected by the scrutinee type. If ordinary constraints leave several candidates, the dotted canonical form is required. The dotted form is always available in either position.

### 6.2.2 Constructor Pattern (nullary)
<!-- coverage: [Tested+Neg tests/spec_06_pattern_matching::pattern_nullary_constructor, tests/deftype_constructor_form_rulings_s116.rs::match_nullary_constructor_empty_parens_pattern_rejected_neg, tests/deftype_constructor_form_rulings_s116.rs::match_nullary_constructor_bare_name_pattern_control_green] -->

```clojure
Ctor
```

A bare symbol that names a known **nullary constructor** (a constructor with no fields) matches that constructor exactly and binds no variables. The **bare** name is the only spelling — the parenthesized `(None)` / `(Red)` is illegal (§6.2.1), because a nullary constructor is a value with no fields to bind (§5.2.2).

**Example:**

```clojure
;; Given: (deftype Color Red Green Blue)
(match color
  [Red   "red"
   Green "green"
   Blue  "blue"])
```

The scrutinee-directed rule of §6.2.1 applies to nullary constructor patterns exactly as to data ones: when two in-scope types share a bare nullary constructor name, a bare `None` pattern resolves against the scrutinee type (`(match m [None …])` with `m : Maybe` → `Maybe.None`), and is ambiguous only when ordinary constraints cannot select one; the dotted form `Maybe.None` / `Option.None` always resolves. [Tested tests/spec_06_pattern_matching::contested_bare_pattern_resolves_against_determined_scrutinee]

### 6.2.3 Wildcard Pattern
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_wildcard_catchall] -->

```clojure
_
```

The wildcard pattern matches any value and binds nothing. It is typically used as a catch-all in the final arm.

**Example:**

```clojure
(match color
  [Red "red"
   _   "not red"])
```

### 6.2.4 Variable Pattern
<!-- coverage: [Tested+Neg tests/spec_06_pattern_matching::pattern_variable_binds_value, tests/dotted_binder_reject_0702.rs::match_dotted_var_pattern_rejected_binder_neg, tests/dotted_binder_reject_0702.rs::match_bare_var_pattern_accepts_twin_green] [S126 — tests/spec_06_pattern_matching::pattern_variable_binds_value uses a variable-only match, refused under §6.1] -->

```clojure
name
```

A bare symbol that is NOT a known constructor and is NOT `_` is a **variable pattern**. It matches any value and binds that value to `name` within the arm body.

A variable pattern is a **local binder**: `name` MUST be a **bare (unqualified) symbol**; a qualified **or dotted** spelling (`m/x`, `a.x`) is a compile-time error, span at the pattern (§5, *Binder positions*). [S115] This is distinct from a **constructor** pattern head, which is a *reference* and MAY be dotted (`(Maybe.Some x)`, §6.2.1) — a dotted head is always a constructor pattern, never a variable binder (see below). [S113]

**Disambiguation rule:** When a bare symbol appears as a pattern, the implementation MUST resolve it as follows:

1. If the symbol is `_`, it is a **wildcard pattern**.
2. If the symbol names a known constructor (registered via `deftype`), it is a **nullary constructor pattern**.
3. Otherwise, it is a **variable pattern**.

This means that if a constructor and a local variable have the same name, the constructor takes precedence. Constructor names are capitalized by convention, so this conflict is rare in practice.

A **dotted** symbol in head position of a pattern is always a constructor pattern (never a variable pattern), resolving directly via its parent type per §8.5.2 — the bare-symbol precedence rule above is reached only for bare symbols.

**Example:**

```clojure
;; Variable pattern: 'x' is not a constructor
(match (Some 42)
  [(Some x) x
   _        0])
; x is bound to 42 in the first arm

;; Binding the entire value without constructor inspection uses let
(let [result some-value]
  (+ result 1))
```

## 6.3 Pattern Matching Semantics
<!-- coverage: [Tested] -->

### 6.3.1 Evaluation Order
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_first_match_wins] -->

1. The scrutinee expression is evaluated exactly once.
2. Patterns are tested in order, top-to-bottom. The first pattern that matches the scrutinee wins.
3. Variable bindings introduced by the winning pattern are brought into scope.
4. The winning arm's body expression is evaluated with those bindings in scope.
5. The result of the body is the result of the entire `match` expression.

### 6.3.2 Binding Scope
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_some_binds_value] -->

Variable bindings from a pattern are in scope ONLY within that arm's body expression. They are NOT visible in other arms or outside the `match`.

```clojure
(match (Some 42)
  [(Some x) (+ x 1)    ; x is in scope here
   None     0])         ; x is NOT in scope here
; x is NOT in scope here
```

### 6.3.3 Arm Body Type Agreement
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_match_arm_body_type_mismatch_names_both_types_strict_neg] -->

All arm bodies MUST have the same type. The type checker unifies the types of all arm body expressions. If unification fails, it is a compile-time error.

```clojure
;; Valid: both arms produce Int
(match opt
  [(Some x) x
   None     0])

;; INVALID: first arm produces Int, second produces String
(match opt
  [(Some x) x
   None     "missing"])    ; compile-time type error
```

## 6.4 Type Checking Patterns
<!-- coverage: [Tested] -->

### 6.4.1 Constructor Patterns
<!-- coverage: [Tested crates/cranelisp-typecheck/src/infer/tests.rs::test_infer_match_data_constructor_pattern] -->

When a constructor pattern appears in a `match`, the type checker:

1. Looks up the constructor's parent type and instantiates the type scheme with fresh type variables.
2. Unifies the scrutinee type with the constructor's parent type. If the constructor belongs to `(Option a)` and the scrutinee has type `(Option Int)`, unification binds `a = Int`.
3. Assigns each binding variable the type of the corresponding field, with substitutions applied. In the `(Some x)` example with `a = Int`, `x` gets type `Int`.

All constructor patterns in a `match` MUST be compatible with the scrutinee type. A pattern for constructor `Red` (of type `Color`) in a match on an `(Option Int)` scrutinee is a compile-time error.

### 6.4.2 Variable Patterns
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_int_match_with_wildcard] -->

A variable pattern introduces a binding with the same type as the scrutinee. No type constraint is added — the variable simply receives the scrutinee's type.

### 6.4.3 Wildcard Pattern
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_wildcard_catchall] -->

The wildcard pattern adds no type constraints and introduces no bindings.

### 6.4.4 Return Type
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_arms_type_unify] -->

The type of a `match` expression is the unified type of all arm bodies. The type checker unifies the body types pairwise. If any two bodies have incompatible types, it is a compile-time error.

## 6.5 Exhaustiveness
<!-- coverage: [Tested] -->

Every `match` expression MUST be statically guaranteed to handle all possible values of the scrutinee type. The exhaustiveness rules depend on whether the scrutinee type is a concrete ADT or not.

### 6.5.1 ADT Scrutinee Types
<!-- coverage: [Tested+Neg tests/spec_06_pattern_matching::pattern_non_exhaustive_match_on_adt_neg] -->

When the scrutinee type resolves to a concrete ADT (a type defined via `deftype`), a `match` expression MUST satisfy §6.1's constructor-arm requirement and be **exhaustive**: either every constructor of the ADT appears as a constructor pattern in at least one arm, or at least one arm uses a wildcard or variable pattern (which covers all remaining cases).

A non-exhaustive match on a concrete ADT type is a **compile-time error**. The error message MUST name the type and list the uncovered constructors.

**Example:**

```clojure
(deftype Color Red Green Blue)

;; VALID: all constructors covered
(match c [Red 1 Green 2 Blue 3])

;; VALID: wildcard covers remaining cases
(match c [Red 1 _ 0])

;; INVALID: missing Blue — compile-time error
(match c [Red 1 Green 2])
```

### 6.5.2 Non-ADT Scrutinee Types
<!-- coverage: [S126 — nonconforming: wildcard- and variable-only matches on non-ADT scrutinees are accepted (S125-Q6); was Tested+Neg tests/spec_06_pattern_matching::pattern_int_match_with_wildcard, which asserts the superseded rule] -->

The constructor-arm requirement (§6.1) applies to non-ADT scrutinees too.
A scrutinee type with no available constructor patterns, such as `Int`,
`Bool`, `Float`, `String`, or a function type, cannot satisfy it: wildcard
or variable arms alone MUST NOT make the match admissible. Literal patterns
are not supported (§6.6.2). Use `let` for binding and `if` for conditional
selection on these types.

```clojure
;; REFUSED: no constructor-pattern arm
(match n [x (+ x 1)])
(match s [_ "matched"])
(match b [x (if x 1 0)])

;; Bind without matching
(let [x n] (+ x 1))
```

A type variable constrained by a constructor pattern must resolve compatibly
with that constructor (§6.4.1); it is not exempt from §6.1.

### 6.5.3 Runtime Safety Net
<!-- coverage: [Uncovered S126 — a permission with no observable: no runtime safety net is required. The compile-time refusal that makes the case unreachable is §6.5.1's: tests/spec_06_pattern_matching::pattern_non_exhaustive_match_on_adt_neg] -->

The exhaustiveness requirements of §6.5.1–§6.5.2 remain in force. The implementation is not required to generate a runtime safety net for a no-arm case that compile-time exhaustiveness excludes.

## 6.6 Limitations
<!-- coverage: [Tested] -->

The following pattern features are NOT supported:

### 6.6.1 No Nested Patterns
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_nested_constructor_rejected_neg] -->

Patterns MUST NOT contain sub-patterns. Each binding position in a constructor pattern MUST be a plain variable name — not another constructor pattern.

```clojure
;; NOT VALID: nested constructor pattern
(match val
  [(Some (Point x y)) (+ x y)])    ; compile-time error
```

Use nested `match` expressions as a workaround (see Section 6.7.6).

### 6.6.2 No Literal Patterns
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_int_match_with_wildcard (positive workaround); Neg owed S93 — literal-pattern rejection (FIXME 0433)] -->

Integer, float, string, and boolean literals MUST NOT appear as patterns. A
literal in pattern position is rejected at compile time (the implementation
reports `invalid pattern`).

```clojure
;; NOT VALID: literal pattern
(match n
  [0 "zero"
   1 "one"
   _ "other"])    ; compile-time error: invalid pattern
```

Use `if` expressions or constructor-based wrappers instead. For a scalar,
use `let` to bind it and `if` to select a result; a variable-only match is
refused under [§6.1](#61-match-expression-syntax).

### 6.6.3 No Or-Patterns
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_first_match_wins] -->

A single pattern MUST NOT combine multiple alternatives.

```clojure
;; NOT VALID: or-pattern
(match color
  [(Red | Blue) "extreme"
   Green        "middle"])    ; compile-time error
```

### 6.6.4 No Guards
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_first_match_wins] -->

Pattern arms MUST NOT have guard conditions.

```clojure
;; NOT VALID: guarded pattern
(match opt
  [(Some x) when (> x 0) x
   _        0])    ; compile-time error
```

Use `if` inside the arm body instead:

```clojure
(match opt
  [(Some x) (if (> x 0) x 0)
   _        0])
```

## 6.7 Examples
<!-- coverage: [Tested] -->

### 6.7.1 Matching on Option
<!-- coverage: [Tested tests/spec_06_pattern_matching::match_enum_basic] -->

```clojure
(deftype (Option a) None (Some [:a val]))

(defn unwrap-or [:Int default :Option opt]
  (match opt
    [(Some x) x
     None     default]))

(unwrap-or 0 (Some 42))    ; -> 42
(unwrap-or 0 None)          ; -> 0
```

### 6.7.2 Matching on a Custom Sum Type
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_data_constructor_binds_fields] -->

```clojure
(deftype Shape
  (Circle [:Float radius])
  (Rect [:Float width :Float height]))

(defn area [s]
  (match s
    [(Circle r) (* (* 3.14159 r) r)
     (Rect w h) (* w h)]))

(area (Circle 2.0))     ; -> 12.56636
(area (Rect 3.0 4.0))   ; -> 12.0
```

### 6.7.3 Enum Matching
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_nullary_constructor] -->

```clojure
(deftype Color Red Green Blue)

(defn color-name [c]
  (match c
    [Red   "red"
     Green "green"
     Blue  "blue"]))

(color-name Green)    ; -> "green"
```

### 6.7.4 Variable Binding
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_variable_binds_value] -->

A variable pattern can bind the entire scrutinee value, which is useful as a catch-all that still needs the value:

```clojure
(deftype (Result a b)
  (Ok [:a ok])
  (Err [:b err]))

(defn describe [r]
  (match r
    [(Ok v)  (str-concat "ok: " (show v))
     (Err e) (str-concat "err: " (show e))]))
```

### 6.7.5 Wildcard Usage
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_wildcard_catchall] -->

The wildcard is useful for ignoring variants or fields:

```clojure
;; Ignore some variants
(defn is-some [opt]
  (match opt
    [(Some _) true
     None     false]))

;; Catch-all arm
(defn is-red [c]
  (match c
    [Red true
     _   false]))
```

Note: When `_` appears inside a constructor pattern — `(Some _)` — it is a binding name (a variable named `_`), not the wildcard pattern. It binds the field value but by convention the binding is not used.

### 6.7.6 Nested Match Workaround
<!-- coverage: [Tested tests/spec_06_pattern_matching::nested_match_in_arm_body] -->

Since nested patterns are not supported, use nested `match` expressions to destructure multi-level values:

```clojure
(deftype Point [:Int x :Int y])
(deftype (Option a) None (Some [:a val]))

;; Goal: extract x from (Option Point)
;; Cannot write: (Some (Point x y)) — nested patterns not allowed

(defn get-x [opt]
  (match opt
    [(Some p) (match p
                [(Point x y) x])
     None     0]))

(get-x (Some (Point 3 4)))    ; -> 3
(get-x None)                   ; -> 0
```

### 6.7.7 Product Type Destructuring
<!-- coverage: [Tested tests/spec_06_pattern_matching::pattern_data_constructor_binds_fields] -->

Product types (single-constructor types) can be destructured like any other constructor:

```clojure
(deftype Point [:Int x :Int y])

(defn manhattan-distance [p]
  (match p
    [(Point x y) (+ x y)]))

(manhattan-distance (Point 3 4))    ; -> 7
```

Note: For product types, field accessor functions (e.g., `x`, `y`) are also available and may be more convenient than `match` when only one field is needed.

### 6.7.8 Match in Trait Implementations
<!-- coverage: [Tested tests/spec_07_traits::trait_impl_on_enum_adt_with_match_over_all_constructors] -->

Pattern matching is commonly used in trait implementations for ADTs:

```clojure
(deftype (Option a) None (Some [:a val]))

(impl Display (Option :Display a)
  (defn show [self]
    (match self
      [None     "None"
       (Some x) (str-concat "(Some " (str-concat (show x) ")"))])))
```
