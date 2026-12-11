# Everyday expressions — bindings, branches and collections

An expression computes a value. Use parentheses to call a function, `let` to
name intermediate values, and `if` or `match` to choose a result. These examples
use a fresh REPL with the default prelude. Each transcript omits startup and
the prompt's timing prefix.

## Call a function

Put the function first, followed by its arguments:

<!-- sample: {"kind":"repl"} -->
```
user> (+ 3 (* 4 5))
:primitives/Int 23
```

The inner call computes `20`; the outer call adds `3`. Names such as `+` are
ordinary library functions or trait methods. Parentheses mean a call, so `(7)`
is not a way to group an integer. See [function application](../../spec/04-expressions.md#46-function-application).

## Name intermediate values with `let`

A `let` bracket alternates names and expressions. Later bindings can use
earlier ones; the body computes the result:

<!-- sample: {"kind":"repl"} -->
```
user> (let [width 6 height 7 area (* width height)] (+ area 1))
:primitives/Int 43
user> (let [n 10] (let [n (+ n 1)] n))
:primitives/Int 11
```

These names exist only inside their lexical scope. The inner `n` shadows the
outer one; it does not change it. Bindings hold immutable values. Use a new
binding for a changed value. A binder is a bare name, such as `area`, rather
than a qualified reference such as `math/area`. See
[`let`](../../spec/04-expressions.md#43-let-expression).

## Choose between two values with `if`

Supply a Boolean condition and both branches:

<!-- sample: {"kind":"repl"} -->
```
user> (let [n 7] (if (> n 0) "positive" "zero or negative"))
:primitives/String "positive"
```

Only the selected branch runs. Both branches describe the same result type:
`(if true 1 "one")` is a type error even though the string branch is not taken.
An integer is not a Boolean condition. See
[`if`](../../spec/04-expressions.md#44-if-expression).

## Inspect an `Option` with `match`

Operations that can fail often return `Option`: `Some` carries a result and
`None` means there is none. A match bracket alternates patterns and result
expressions:

<!-- sample: {"kind":"repl"} -->
```
user> (match (primitives/div-i64 20 4) [(Some n) (+ n 1) None 0])
:primitives/Int 6
user> (match (primitives/div-i64 20 0) [(Some n) (+ n 1) None 0])
:primitives/Int 0
```

`n` is bound only in its arm. Cover every constructor, or use `_` as a final
catch-all. All arms return one result type. Match on constructors to unpack
data; use `if` for numeric comparisons. Nested constructor patterns, literal
patterns and guards are unavailable; use another `match` or `if` inside an arm
when needed. See [pattern matching](../../spec/06-pattern-matching.md),
[constructors](constructors.md), and
[operation failures](../getting-started.md#handle-operation-failures-as-values).

## Pass and return functions

`fn` creates a function value. It can capture an enclosing binding:

<!-- sample: {"kind":"repl"} -->
```
user> (let [offset 10 add-offset (fn [n] (+ n offset))] (add-offset 5))
:primitives/Int 15
user> (let [add-five (+ 5)] (add-five 8))
:primitives/Int 13
```

The second example supplies only one argument to a two-argument function;
the result is a function waiting for the remaining argument. See
[auto-currying](../../spec/04-expressions.md#463-auto-currying) and the
[functions guide](functions.md) for named functions and multiple arities.

## Build and read vectors

In an expression, brackets construct a `Vec`. Its elements share one type:

<!-- sample: {"kind":"repl"} -->
```
user> [10 20 30]
:(primitives/Vec primitives/Int) [10 20 30]
user> (primitives/vec-len [10 20 30])
:primitives/Int 3
user> (match (primitives/vec-get [10 20 30] 1) [(Some n) n None 0])
:primitives/Int 20
user> :(primitives/Vec Int) []
:(primitives/Vec primitives/Int) []
```

Indices start at zero. `vec-get` returns `None` for an out-of-range index,
so handle it just like division failure. `[1 "two"]` mixes element types and
is rejected. An empty vector can need an annotation to identify its element
type when surrounding code does not determine it. See
[vector literals](../../spec/04-expressions.md#410-vec-literal) and
[ambiguous types](../../spec/03-types.md#311-ambiguous-types).

Brackets also delimit function parameters, `let` bindings and match arms;
those positions describe the enclosing form rather than constructing a vector.
For example, `[n]` in `(fn [n] n)` introduces a parameter.

## Add a type when context needs one

A colon annotation applies to the next form:

<!-- sample: {"kind":"repl"} -->
```
user> :Int (+ 2 3)
:primitives/Int 5
```

It checks or resolves the type; it does not convert a value. For example,
`:String 3` cannot turn an integer into text. Use a conversion function instead.
See [annotations](../../spec/04-expressions.md#49-type-annotation).

Continue with [functions](functions.md) to define reusable computations,
[constructors](constructors.md) to model your own data, or
[platforms and IO](../getting-started.md#platforms-and-io) to sequence effects.
