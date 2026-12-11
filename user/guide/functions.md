# Functions: `fn` and multi-arity `defn`

Cranelisp has two ways to write a function: the anonymous lambda `fn`, and the
named definition `defn`. They differ in one place that trips up newcomers —
**multiple arities** — so it is worth pinning down which form supports what.

Read [getting started](../getting-started.md) first for expressions and REPL
output. Start with one named function, then a function value, then multiple
signatures. The REPL saves a multi-signature family as one definition;
see [persistence](live-development.md#persistence-and-failed-turns) for how
replacements and macro-generated definitions are saved.

## Define and call a function

`defn` gives a function a name. Its parameter vector introduces names for the
arguments, and its body computes the result:

<!-- sample: {"kind":"repl"} -->
```
user> (defn increment [x] (primitives/add-i64 x 1))
:(Fn [primitives/Int] primitives/Int) user/increment ; defn
user> (increment 4)
:primitives/Int 5
```

Here `add-i64` fixes `x` and the result to `Int`. You can also write a type
annotation before a parameter: `[:Int x]` declares one parameter named `x`,
and `[:Int x :Bool enabled]` declares two. An annotation applies to the next
form. See [parameter annotations](../../spec/05-definitions.md#51-function-definition-defn--defn--tested).

## `fn` is single-arity

A lambda takes **exactly one** parameter list and one body:

<!-- sample: {"kind":"definition"} -->
```clojure
(fn [x] (+ x 1))
(fn [:Int x :Bool y] (if y x 0))
```

A parameter name is a **binder**, so it must be **bare** — `x`, never `mod/x`; a
qualified spelling in a parameter (as in a `let` name or a `match` variable) is a
compile-time error, because a binder *introduces* a name rather than referencing
one (see the [errors catalogue](../errors/trait-impl-diagnostics.md#qualified-name-in-a-binder-position)).

That is the whole shape: one `[params]` bracket, one body expression. There is no
multi-clause `fn`. If you try to write one — several `([params] body)` clauses
inside a single `fn` — you get a parse error that tells you exactly what to reach
for instead:

<!-- sample: {"kind":"repl"} -->
```
user> (fn ([x] x) ([x y] y))
Error: parse error at 0..22: fn is single-arity: it takes one [params] bracket and a body. The parenthesised multi-arity clause form `(fn ([p] …) ([p q] …))` is defn-only — use defn for multiple arities (spec §4.5)
```

The asymmetry is deliberate: multi-arity dispatch is a *named*-function feature —
the compiler picks the matching clause using the definition's name at each call
site — and an anonymous value has no name to dispatch on. When you want more than
one arity, give the function a name with `defn`.

## `defn` supports multiple arities

The examples below use user-defined types; read [constructors](constructors.md)
first if `deftype` is new to you.

A `defn` may provide several **variants**, each a parenthesised `([params] body)`
clause with a different parameter list. The compiler dispatches to the matching
variant by the argument types at each call site:

<!-- sample: {"kind":"definition","group":"rp"} -->
```clojure
(deftype Position [:Int x])
(deftype Rotation [:Int angle])

(defn rp
  ([:Position p :Rotation rot]          (rp p rot 0))
  ([:Position p :Rotation rot :Int idx] idx))
```

<!-- sample: {"kind":"repl","group":"rp"} -->
```
user> (defn rp ([:Position p :Rotation rot] (rp p rot 0)) ([:Position p :Rotation rot :Int idx] idx))
:(Fn [user/Position user/Rotation] primitives/Int) user/rp ; defn
:(Fn [user/Position user/Rotation primitives/Int] primitives/Int) user/rp
```

The REPL confirms it by reporting **both** arity signatures.

A multi-signature `defn` carries any **constraints** into every signature it
reports. A constrained parameter is written with a trait annotation — `:Num x` is
one parameter `x` bound to `Num` (the `:Num` annotation binds the single following
form). Both signatures echo the constraint:

<!-- sample: {"kind":"repl"} -->
```
user> (defn h ([:Num x] (+ x x)) ([:Num x :Num y] (+ x y)))
:(Fn [:num.num/Num a] a) user/h ; defn
:(Fn [:num.num/Num a :num.num/Num a] a) user/h
```

### Clauses infer like separate mutually-recursive functions

Here is the rule that governs inference across the clauses: **a multi-signature
`defn` type-checks exactly as if its clauses were written as separate,
mutually-recursive functions that happen to share one dispatched name.** Type
flows across clauses through ordinary call resolution, not through a barrier.

A **self-call from one clause to a sibling is an ordinary call.** It resolves —
by arity, then among same-arity clauses by argument type — to a specific sibling
clause, and unifies its argument types with that clause's parameters, exactly as
a call to any other function would. So types *do* flow across clauses: a
delegating call from one clause into another carries the callee clause's
parameter types back into the caller. You do **not** have to re-annotate a
parameter that a sibling self-call already pins.

<!-- sample: {"kind":"definition"} -->
```clojure
(import [primitives [add-i64]])

(defn rp4
  ([p rot]     (let [q (rp4 p rot 0)] p))        ; => (Fn [Int Int] Int)
  ([p rot idx] (add-i64 p (add-i64 rot idx))))   ; => (Fn [Int Int Int] Int)
```

`add-i64` fixes the 3-arg clause to `(Fn [Int Int Int] Int)`; the 2-arg clause's
`(rp4 p rot 0)` resolves to that sibling and pins `p` and `rot` to `Int` — even
though the 2-arg clause carries no annotations. This type-checks and runs;
`(rp4 7 4)` is `7`.

A clause parameter is an ambiguous-type error **only when the same code written
as a standalone function would also fail to infer it** (genuine [`§3.11`](../../spec/03-types.md)
ambiguity) — never merely because it belongs to a multi-signature form. A clause
left genuinely polymorphic — e.g. `([:a x] x)` — is admissible on the same terms
as any standalone polymorphic function.

### Same-arity clauses must be distinguishable for dispatch

Two clauses of **different arity** always dispatch by argument count. Two clauses
of the **same arity** dispatch by the concrete argument types. Two same-arity
clauses whose signatures — **as written**, i.e. their pre-inference parameter
annotations — *could* both match one concrete argument tuple are a
**dispatch-ambiguity error, reported at the definition** (both colliding clauses
named), not silently resolved by clause order. The remedy is to annotate a clause
so the written signatures no longer overlap. This constrains dispatch
*ambiguity*, not the presence of polymorphism.

## Call a helper defined later

Non-macro definitions in one module can call helpers written later. The compiler
infers dependencies before their callers, so a helper's own generic type can be
used independently at different types:

<!-- sample: {"kind":"definition"} -->
```clojure
(begin
  (defn number [] (later-id 7))
  (defn word [] (later-id "seven"))
  (defn later-id [x] x))
```

The `begin` submits these definitions together at the REPL; in a module file,
write them as separate top-level definitions. This also applies to ordinary
helpers used by implementation methods. Macros
still need to be available before use. A remaining limitation affects a plain
function result inferred from an overloaded call; pin that result with a type
annotation if inference stays ambiguous. See
[dependency-ordered inference](../../spec/03-types.md#352-two-pass-checking)
and [macro availability](macros.md#put-expansion-helpers-in-dependencies).

## See also

- [`spec/04-expressions.md §4.5`](../../spec/04-expressions.md) — the lambda `fn`:
  single-arity, parameter annotations, capture, and why the multi-arity clause
  form is a parse error for `fn`.
- [`spec/05-definitions.md §5.1.2`](../../spec/05-definitions.md) — multi-signature
  `defn`: variant dispatch, and the inference rule (clauses are inference-equivalent
  to separate mutually-recursive functions — sibling self-calls carry types across
  clauses; the same-arity dispatch-ambiguity rule is judged on the written
  signatures).
