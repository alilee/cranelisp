# Traits and impls

A **trait** names a set of methods a type can support; an **impl** supplies those
methods for one concrete type (or type constructor). Calls to a trait method
**dispatch** on the type at the call site — the compiler picks the right impl.
This is Cranelisp's mechanism for ad-hoc polymorphism (the `Num`, `Eq`, `Ord`,
`Display` operators in the prelude are all trait methods).

This guide teaches the shapes you write and verifies each against the compiler.
The normative rules live in [`spec/07-traits.md`](../../spec/07-traits.md) and
[Trait declarations and implementations, sections 5.3–5.4](../../spec/05-definitions.md); reach for
them at the edges.

> **About the transcripts.** Every `user>` transcript on this page was checked
> against the real binary; the prompt's timing prefix (`3+0ms; user>`) is elided
> to `user>` for readability; startup is omitted. Use the default prelude for
> these groups. Keep the preceding declarations and shown primitive imports
> when replaying a dependent transcript. The return-type group imports
> `default` explicitly; the higher-kinded group uses the prelude's `Option`,
> `Some`, `None` and `+` alongside the `Functor` declared in that group.

## Declaring a trait — `deftrait`

A trait is a bare (uppercase) name followed by one or more **method signatures**.
Each signature is `(name [params] ReturnType)`:

<!-- sample: {"kind":"definition","group":"describe"} -->
```clojure
(deftrait Describe
  (describe [self] String))
```

Two things to know about the parameter list:

- A **bare** parameter name has the **implementing type**. In `[self]` above,
  `self` is the conventional spelling for "the type this trait is implemented
  for". Writing `(describe [self] String)` means: for each impl, `describe` takes
  one value of the implementing type and returns a `String`.
- Every signature must mention the implementing type **somewhere** — see
  [the occurrence rule](#every-method-must-mention-the-implementing-type) below.
  There is no capitalized `Self`; the keyword is the lowercase `self`
  ([spec §7.1.1](../../spec/07-traits.md#711-the-self-type)).

A trait may declare several methods:

<!-- sample: {"kind":"definition"} -->
```clojure
(deftrait SameValue
  (same-value? [a b] Bool)
  (different-value? [a b] Bool))
```

Here the bare params `a` and `b` both take the implementing type, so for
`(impl SameValue Int …)` the methods are `Int -> Int -> Bool`.
The trait and method names here are distinct from the prelude's `Eq`, `=` and
`!=`, so you can declare them with the default prelude loaded.

### The return type is written without a colon

Inside the parameter bracket, `:Type name` is how you annotate a parameter. In
the **return** position there is no colon: you write the type bare.

<!-- sample: {"kind":"definition"} -->
```clojure
(deftrait Describe
  (describe [self] String))     ; String — not :String
```

This looks like an inconsistency with `defn`, and it is worth understanding why
it is not. A `defn` has a **body**:

<!-- sample: {"kind":"definition"} -->
```clojure
(import [primitives [mul-i64]])
(defn area [:Int r] :Int (mul-i64 r r))
```

That `:Int` is not a "return type slot" at all — it is the ordinary value-position
annotation, and it binds **the form that follows it**, which is the body
expression. It says "this expression is an `Int`", the same thing `:Int` means
anywhere else ([spec §3.3.3](../../spec/03-types.md#333-a-value-position-annotation-is-a-check-or-a-resolution-not-an-abstraction)).

A trait method signature has **no body**. There is no following form for a `:` to
bind, so its trailing element *is* the return type itself — a plain type
expression, colon-free. `(zed [] self)`, never `(zed [] :self)`;
`(show [x] String)`, never `(show [x] :String)`.

The same reading explains the one place a colon *does* appear after the bracket:
a [default method](#default-methods--a-body-instead-of-a-return-type) has a body,
so it may annotate that body just like a `defn` does. Normative:
[spec §7.1.1](../../spec/07-traits.md#711-the-self-type).

### Every method must mention the implementing type

A trait exists to be dispatched on. Cranelisp has no way to say "call *this*
impl's version" explicitly — there is no `<Foo as Trait>::method` spelling — so
the compiler must be able to work out the impl from the types at the call site.
That means **every method signature must mention the implementing type at least
once**, in a parameter or in the return type. Three spellings satisfy it:

- a **bare** parameter — `(size [x] Int)`;
- an explicit **`:self`** annotation — `(cmp [:self a :self b] Bool)`;
- **`self` in the return type** — `(zed [] self)`.

A signature with none of them has nothing to dispatch on and is rejected. It is
an **occurrence** rule, not a rule about parameter counts — a non-empty parameter
list does not rescue a signature if every parameter is annotated with some *other*
type:

<!-- sample: {"kind":"repl"} -->
```
user> (deftrait Zeroable (zed [] Int))
Error: type error at 19..31: trait `Zeroable` method `zed`: no occurrence of the implementing type to dispatch on — a trait method MUST mention the implementing type at least once: either a parameter carries it (a bare name `[x …]` or a `:self` annotation), or the return type is `self`

user> (deftrait Conv (cvt [:String s] Int))
Error: type error at 15..36: trait `Conv` method `cvt`: no occurrence of the implementing type to dispatch on — a trait method MUST mention the implementing type at least once: either a parameter carries it (a bare name `[x …]` or a `:self` annotation), or the return type is `self`
```

Both are the same mistake: `Zeroable`'s `zed` returns `Int` where it meant `self`,
and `Conv`'s `cvt` describes a `String -> Int` function that has nothing to do
with the type being implemented — that is a plain `defn`, not a trait method.

**The rule bites only on the *absence* of the implementing type.** It places no
restriction on any other type variables a method wants to introduce, so a method
may be generic in its own right as long as the implementing type also occurs:

<!-- sample: {"kind":"repl"} -->
```
user> (deftrait Mappable (map-val [:(Fn [a] b) f x] self))
:user/Mappable ; deftrait
; defn:
;  map-val
```

Here `a` and `b` are the method's own type variables, `x` is bare (the
implementing type) and the return is `self` — accepted. Higher-kinded traits are
exempt from the rule entirely: an HKT method dispatches on its applied
constructor variable `(f a)` instead ([below](#higher-kinded-traits--trait-f)).
Normative: [spec §7.1.1](../../spec/07-traits.md#711-the-self-type).

### Marker traits are not available

A **marker trait** — a trait with no methods at all, existing only to be asserted
by an impl and required as a bound, like other languages' `Send` or `Sized` — has
**no form in Cranelisp today**. A trait must declare at least one method:

<!-- sample: {"kind":"repl"} -->
```
user> (deftrait Marker)
Error: parse error at 0..17: deftrait requires a trait head and at least one method
```

The honest answer is that there is no workaround, and in particular the obvious
one does not work. Declaring a dummy method that ignores the implementing type —
`(deftrait Marker (mark [:Int x] Int))` — is rejected by the
[occurrence rule](#every-method-must-mention-the-implementing-type) above, and it
would be a different thing anyway: an undispatchable method, not a marker.

This is a **parked boundary, not a principle**. Nothing in the design forecloses
marker traits, and the machinery that would consume one (inline trait constraints,
[spec §7.3.6](../../spec/07-traits.md#736-inline-constraints-on-type-arguments))
already exists; the capability may be specified in a future revision if a real
program shows its absence limiting. Until then the answer is a clear "not
specified" rather than a hedge — see
[spec §7.1.1](../../spec/07-traits.md#711-the-self-type) and
[§7.12.1](../../spec/07-traits.md#7121-current-restrictions).

## Implementing a trait — `impl`

An `impl` block names the trait, then the target type, then a `defn` for each
method. The `defn` parameter counts must match the trait's signatures:

<!-- sample: {"kind":"definition","group":"describe"} -->
```clojure
(deftype Dog [:Int age])

(impl Describe Dog
  (defn describe [self] "a dog"))
```

Now `describe` dispatches on `Dog`:

<!-- sample: {"kind":"repl","group":"describe"} -->
```
user> (describe (Dog 3))
:primitives/String "a dog"
```

The trait in slot 1 is a **reference** to an existing declaration, so you may
write its module-qualified name when that is clearer or when you have not
imported its bare name:

<!-- sample: {"kind":"definition","group":"describe"} -->
```clojure
(impl user/Describe Dog
  (defn describe [self] "a dog"))
```

`Describe` and `user/Describe` mean the same thing here because both resolve to that <!-- doc-check: literal reason="Illustrative language symbols" -->
one trait. The qualifier identifies the trait's home; it does not become part
of the generated method name. This is different from `(deftrait Describe …)`:
that `Describe` introduces a new name and is therefore a bare-only
**binder**. See [spec §5.4](../../spec/05-definitions.md#54-trait-implementation-impl)
and [§7.3](../../spec/07-traits.md#73-trait-implementation).

An impl MUST provide every method the trait declares, except those with a
[default body](#default-methods--a-body-instead-of-a-return-type).
Re-entering an `impl` for the same (trait, type) pair in its declaring module
**replaces** it. A second module cannot replace that pair; all implementations
loaded into a REPL session meet the same coherence check, even without a common
importer. See [impl coherence](../../spec/07-traits.md#73-trait-implementation) and
[live development](live-development.md#other-definitions).
Choose trait method names that do not collide with field accessors in scope.
Before relying on a shared bare spelling, check the
[registration and selection rules, spec §8.6.4–§8.6.5](../../spec/08-modules.md#864-module-scope-candidate-registration);
qualifying calls does not make an overlapping pair valid. See also the
[field-accessor guide](field-accessors.md).

### Impl declaration needs a resolvable trait reference

Writing `(impl Trait Type …)` requires the **trait** to resolve at the impl site
(slot 1 is a reference to the trait). A bare `Trait` must be in scope; a
module-qualified `module/Trait` reaches the same declaration directly and does
not need a separate bare import. Importing only a *method* of the trait is
**not** enough to make the bare trait name available for an impl — declaration
reaches the trait; dispatch reaches the method (see
[Importing trait methods](#importing-trait-methods-a-method-reference-is-enough)
below, and
[spec §7.11.2(d)](../../spec/07-traits.md#7112-method-import-dispatch--a-method-reference-suffices)).

## Implementing a family of types

A parametric implementation covers a type constructor with constrained payloads.
This example delegates to another instance of the same trait, reducing the
nesting each time:

<!-- sample: {"kind":"definition","group":"counted"} -->
```clojure
(deftype (Box a) [:a value])
(deftrait Counted (counted [self] Int))
(impl Counted Int (defn counted [n] n))
(impl Counted (Box :Counted a)
  (defn counted [b] (counted (Box.value b))))
```

<!-- sample: {"kind":"repl","group":"counted"} -->
```
user> (counted (Box (Box 7)))
:primitives/Int 7
```

`:Counted a` requires the payload type to support `Counted`. The call walks
from `(Box (Box Int))` to `(Box Int)` to `Int`. Implementation bodies can also
call generic helper functions or other parametric implementations. See
[spec §7.3.3](../../spec/07-traits.md#733-polymorphic-implementation-with-constraints).

A body that demands ever more deeply nested instances is accepted as a
declaration, but refused when a call first needs it. For example, in a separate
session:

<!-- sample: {"kind":"definition","group":"growing"} -->
```clojure
(import [primitives [add-i64]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Size (size [self] Int))
(impl Size Int (defn size [n] n))
(impl Size (Opt :Size a)
  (defn size [o]
    (match o [Nope 0
              (Yep x) (add-i64 1 (size (Yep o)))])))
```

Calling `(size (Yep 3))` then reports a type error saying the implementation's
instantiation exceeds the depth limit of `64`. It wraps `o` again instead of
recursing on the smaller `x`. This is a compile-time refusal, not a runtime
stack limit. See [spec §3.10](../../spec/03-types.md#310-rank-1-hindley-milner).

A remaining inference limitation affects a plain function whose result comes
from an overloaded call. If the result stays ambiguous, add an explicit result
type or constrain the call's type; see [ambiguous types](../../spec/03-types.md#311-ambiguous-types).

## Impl-fixed trait variables — `(Trait [a])`

Use a bracketed head when each implementing type chooses an associated type.
Here `Table` determines that the result of `lookup` is `Int`:

<!-- sample: {"kind":"definition","group":"lookup"} -->
```clojure
(deftrait (Lookup [a]) (lookup [self] a))
(deftype Table [:Int value])
(impl Lookup Table (defn lookup [t] (Table.value t)))
```

<!-- sample: {"kind":"repl","group":"lookup"} -->
```
user> (lookup (Table 9))
:primitives/Int 9
```

All methods in one implementation share that binding, including inherited
defaults. An undetermined or conflicting binding is refused. This differs from
`(Functor f)`, where `f` is a type constructor, and from a method-local variable,
which remains caller-chosen. See
[impl-fixed binding](../../spec/07-traits.md#736-inline-constraints-on-type-arguments).

## Numeric operators and integer division

The reference prelude's `Num` trait supplies `+`, `-` and `*` for `Int` and
`Float`. `/` belongs to `Fractional`, which has a `Float` implementation only.
Use floating-point operands for `/`, or import `quot` for integer division:

<!-- sample: {"kind":"repl"} -->
```
user> (/ 7.0 2.0)
:primitives/Float 3.5
user> (import [num.int [quot rem]])
user> (quot 7 -2)
:(primitives/Option primitives/Int) (Option.Some -3)
user> (quot 10 0)
:(primitives/Option primitives/Int) Option.None
user> (quot -9223372036854775808 -1)
:(primitives/Option primitives/Int) Option.None
user> (rem 7 -2)
:(primitives/Option primitives/Int) (Option.Some 1)
user> (rem 10 0)
:(primitives/Option primitives/Int) Option.None
user> (rem -9223372036854775808 -1)
:(primitives/Option primitives/Int) (Option.Some 0)
```

`quot : (Fn [Int Int] (Option Int))` truncates toward zero. Match its result
before using the quotient, as in [getting started](../getting-started.md#handle-operation-failures-as-values).
`rem` has the dividend's sign and fails only for a zero divisor. These are
library choices, rather than compiler-supplied traits; see
[spec §7.5](../../spec/07-traits.md#75-operators-as-trait-methods),
[§7.7.1](../../spec/07-traits.md#771-num) and
[primitive arithmetic policy](../../spec/12-runtime.md#1273-arithmetic-policy).

## Standard-library implementations

With the standard library, `Option`, `Result`, `Pair`, `List` and `Either`
support `Eq`, `Ord` and `Display` when their payload types support the
corresponding trait. `Option` also supports `Default` without a payload bound:
its default is `None`. Import the defining library module when it is not
already in the prelude; the [stdlib map](../../stdlib/plan-stdlib.md) lists them.

`Result`, `Ok` and `Err` are library definitions in `fn.result`, also exported
by the default prelude; they are not in `primitives`. With an empty prelude,
import them explicitly or define your own result type. For example:

<!-- sample: {"kind":"repl"} -->
```
user> (import [fn.result [Result Ok Err]])
user> :(Result Int String) (Ok 7)
:(fn.result/Result primitives/Int primitives/String) (Result.Ok 7)
```

For example, with the default prelude:

<!-- sample: {"kind":"repl"} -->
```
user> (import [default [default]])
user> :(Option Int) (default)
:(primitives/Option primitives/Int) Option.None
user> (show (Some 7))
:primitives/String "Some(7)"
```

For your own data types, import `derive`:

<!-- sample: {"kind":"definition","group":"derive"} -->
```clojure
(import [derive [derive]])
(derive [Eq Ord Display] (deftype Color Red Blue))
```

<!-- sample: {"kind":"repl","group":"derive"} -->
```
user> (= Red Red)
:primitives/Bool true
user> (< Red Blue)
:primitives/Bool true
user> (show Blue)
:primitives/String "Blue"
```

The combined form defines the type and generates implementations. The individual
`derive-Eq`, `derive-Ord` and `derive-Display` macros take the description of an
already defined type. Selectively importing `derive` is enough: its expansion
resolves companion macros in the defining module, without requiring you to
import those helpers. See [macro definition-site names](../../spec/09-macros.md#934-macro-availability-and-definition-order),
[derive's source](../../stdlib/derive.cl), and
[spec §7.13](../../spec/07-traits.md).

## Default methods — a body instead of a return type

Most trait methods are **required**: the trait declares the signature and every
impl must supply the body. But a method can carry a body of its own in the
`deftrait`, and then impls get it for free. That is a **default method**.

The distinction is made by the single element after the parameter bracket:

- a **type** there (`Int`, `String`, `self`) means "no implementation here" — the
  method is **required**;
- anything else is an **expression**, and it is the method's **default body**.

<!-- sample: {"kind":"definition"} -->
```clojure
(import [primitives [add-i64]])
(deftrait Sized
  (size [x] Int)                            ; required — impls must define it
  (tag  [x] (add-i64 (size x) 1000)))       ; default — a body, so impls need not
```

A default method's type is **inferred** from its body in the context of its
parameters, exactly like any other expression's type. There is no return-type
slot to fill in — and if you want to pin the type, you annotate the *body* with
the ordinary `:Type` annotation, the same one you would use anywhere else:

<!-- sample: {"kind":"illustrative","reason":"Default-method fragment belongs inside a trait declaration"} -->
```clojure
(<= [a b] :Bool (not (> a b)))
```

That is the governing idea, and it is worth carrying around: **types are
inferred; annotations add constraints.** A default method is not a special form
of signature — it is a parameter list and an expression.

### Names in a default belong to the trait's module

A default body's module-scope names use the trait's declaring module, including
its imports and aliases. A helper in the implementing module with the same
spelling does not redirect that body. An undefined name is reported when the
trait's declaring module or REPL turn completes; declaring the trait does not
defer a typo until somebody inherits the default.

For a generic impl, an inherited default is checked against the declared target
and bounds. Add the needed bound or override the method; one successful concrete
call cannot justify an otherwise unconstrained generic implementation. See
[default templates](../../spec/07-traits.md#715-default-method-implementations).

### An impl inherits the default, or overrides it

<!-- sample: {"kind":"repl"} -->
```
user> (import [primitives [add-i64]])
user> (deftrait Sized (size [x] Int) (tag [x] (add-i64 (size x) 1000)))
:user/Sized ; deftrait
; defn:
;  size tag

user> (deftype Box [:Int n])
:(Fn [primitives/Int] user/Box) user/Box ; deftype

user> (impl Sized Box (defn size [b] (match b [(Box v) v])))
impl user/Sized for user/Box

user> (tag (Box 5))
:primitives/Int 1005
```

The impl defined only `size`; `tag` came from the trait, and the default body's
call to `size` reached *this impl's* `size`. Supply your own `tag` in the impl
and yours wins instead — the default is simply not used for that type.

### A default is a per-impl template, not a trait-level promise

This is the part worth being precise about, because it is easy to assume the
wrong thing. When a default body calls something — a method of *another* trait,
say — that requirement belongs to **the method, and only for impls that actually
use the default**. It does **not** become a requirement of the trait.

So a type that cannot satisfy what the default body needs can still implement the
trait perfectly well, by overriding the method:

<!-- sample: {"kind":"repl"} -->
```
user> (import [primitives [str-len]])
user> (deftrait Display2 (show2 [x] String))
:user/Display2 ; deftrait
; defn:
;  show2

user> (deftrait Named (nm [x] String) (label [x] (show2 x)))
:user/Named ; deftrait
; defn:
;  label nm

user> (deftype A [:Int n])
:(Fn [primitives/Int] user/A) user/A ; deftype

user> (impl Display2 A (defn show2 [a] "an A"))
impl user/Display2 for user/A

user> (impl Named A (defn nm [a] "A"))       ; no label — takes the default
impl user/Named for user/A

user> (str-len (label (A 1)))
:primitives/Int 4

user> (deftype B [:Int n])
:(Fn [primitives/Int] user/B) user/B ; deftype

user> (impl Named B (defn nm [b] "B") (defn label [b] "own label"))
impl user/Named for user/B

user> (str-len (label (B 1)))
:primitives/Int 9
```

`A` instantiates the default, so `A` owes a `Display2` impl. `B` overrides
`label`, so **`B` owes nothing** — and the `Named` trait itself never required
`Display2` of anybody.

**This is not a supertrait.** Cranelisp has no supertraits, and default methods
do not sneak one in: a constraint induced by a default body is per-impl, never a
trait-level obligation
([spec §7.12.1](../../spec/07-traits.md#7121-current-restrictions),
[§7.1.5](../../spec/07-traits.md#715-default-method-implementations)).

## Return-type dispatch and the `:Type` remedy

A method can be dispatched purely on its **return** type — an empty parameter
list with `self` in return position:

<!-- sample: {"kind":"definition"} -->
```clojure
(deftrait Zeroable
  (zed [] self))
```

There is no argument to dispatch on, so the call site must pin the return type.
The `:Type` annotation is the disambiguator. The prelude's `Default` trait works
this way — `(default)` returns "the default value of the expected type":

<!-- sample: {"kind":"repl"} -->
```
user> (import [default [default]])
user> :Int (default)
:primitives/Int 0
user> :String (default)
:primitives/String ""
```

`:Int (default)` reads as "the annotation `:Int` binds the following form
`(default)`" — the annotation both *asks for* an `Int` and *selects* the `Int`
impl. A `:Type` annotation binds the single form that immediately follows it,
in any position ([spec §3.3.3](../../spec/03-types.md#333-a-value-position-annotation-is-a-check-or-a-resolution-not-an-abstraction)).

If nothing — no argument, annotation, or surrounding context — pins the return
type, the call is ambiguous and the compiler says so (the
[errors catalogue](../errors/trait-impl-diagnostics.md#return-type-polymorphic-ambiguity)
covers the exact message and remedy).

## Higher-kinded traits — `(Trait f)`

A trait can range over a **type constructor** rather than a plain type. The head
is parenthesised with a lowercase **constructor variable**, applied in the method
signatures as `(f a)`:

<!-- sample: {"kind":"definition","group":"functor"} -->
```clojure
(deftrait (Functor f)
  (fmap [:(Fn [a] b) g :(f a) x] (f b)))
```

`f` ranges over one-argument constructors (kind `* -> *`), like `Option` or
`List`. `fmap` takes a function `(Fn [a] b)` and a container `(f a)`, returning
`(f b)`.

An HKT impl **echoes the declared head** `(Functor f)` in slot 1, and names a
**trait-constructor pairing** `(Functor Option)` in slot 2 — the trait applied to
the concrete constructor being implemented:

<!-- sample: {"kind":"definition","group":"functor"} -->
```clojure
(impl (Functor f) (Functor Option)
  (defn fmap [g x]
    (match x
      [None      None
       (Some v)  (Some (g v))])))
```

<!-- sample: {"kind":"repl","group":"functor"} -->
```
user> (fmap (fn [n] (+ n 1)) (Some 4))
:(primitives/Option primitives/Int) (Option.Some 5)
```

The rules that shape the two slots:

- **Slot 1 keeps the declaration's shape and binder** — it uses the same
  constructor-variable spelling `f`. The trait component is still a reference,
  so `(Functor f)` and `(user/Functor f)` are equivalent when they reach
  the same trait.
- **Slot 2's head names the trait** — `(Functor Option)`, not some other trait;
  it is matched to slot 1 by resolved identity. It may also be qualified:
  `(user/Functor Option)`.
- **The constructor's arity must match** the trait's constructor variable
  (`Option` is `* -> *`, matching `f`'s single application `(f a)`). The target
  constructor itself remains a bare constructor name.

For example, these two references deliberately use different spellings but
still name the same trait:

<!-- sample: {"kind":"definition","group":"functor"} -->
```clojure
(impl (user/Functor f) (Functor Option)
  (defn fmap [func opt]
    (match opt [None None (Some x) (Some (func x))])))
```

The inverse also works: a bare slot 1 and
`(user/Functor Option)` in slot 2. In both cases `Functor` is resolved
by identity; `f` is the binder whose spelling is echoed.

See [spec §7.2](../../spec/07-traits.md#72-higher-kinded-traits) and
[§7.3.4](../../spec/07-traits.md#734-higher-kinded-implementation). The
[errors catalogue](../errors/trait-impl-diagnostics.md) explains the diagnostics
when a slot is malformed.

## Inspecting constraints and implementations

The REPL keeps trait identity visible when inference adds a constraint. Here
`double` works for every type implementing the prelude's `Num` trait:

<!-- sample: {"kind":"repl"} -->
```
user> (defn double [x] (+ x x))
:(Fn [:num.num/Num a] a) user/double ; defn

user> /sig double
:(Fn [:num.num/Num a] a) user/double ; defn
```

The canonical `num.num/Num` home appears in both displays, even though the
function used the bare `+`. That qualification tells you which trait the
constraint means; it is not syntax you must copy into the function.

For an implementation, ask the same relationship from either end:

<!-- sample: {"kind":"repl"} -->
```
user> (deftrait Sizeable (size [x] Int))
:user/Sizeable ; deftrait
; defn:
;  size
user> (deftype Box (MkBox [:Int w :Int h]))
:user/Box ; deftype
; match:
;  MkBox
user> (impl Sizeable Box (defn size [b] (match b [(MkBox w h) (+ w h)])))
impl user/Sizeable for user/Box
user> /info Sizeable
:user/Sizeable ; deftrait
; defn:
;  size
; impl:
;  Box
  (deftrait Sizeable (size [x] Int))

user> /info Box
:user/Box ; deftype
; match:
;  MkBox
; impl:
;  Sizeable
  (deftype Box (MkBox [:Int w :Int h]))
```

`/info Sizeable` answers “which types implement this trait?” while `/info Box`
answers “which traits does this type implement?” They are inverse views of the
same live pair. Local implementations appear before imported ones, and
re-entering the impl replaces its row rather than adding an edit-history row.
See the [live-development guide](live-development.md#other-definitions) for
replacement behavior.

## Importing trait methods — a method reference is enough

You do **not** have to import a trait to call its methods. Importing the
**method** alone is sufficient for dispatch. Given a module `shapes` that declares
`(deftrait Area (area [self] Int))` with an impl for `Circle`:

<!-- sample: {"kind":"definition","group":"shapes","files":{"shapes.cl":"(deftype Circle [:Int radius])\n(deftrait Area (area [self] Int))\n(impl Area Circle (defn area [c] (primitives/mul-i64 (Circle.radius c) (Circle.radius c))))\n"}} -->
```clojure
(import [shapes [area Circle]])   ; the method `area`, not the trait `Area`
```

<!-- sample: {"kind":"repl","group":"shapes"} -->
```
user> (area (Circle 3))
:primitives/Int 9
```

This works because a method reference carries the method's full identity, which
already names its owning trait and that trait's home module — reaching the method
reaches everything dispatch needs ([spec §7.11.2](../../spec/07-traits.md#7112-method-import-dispatch--a-method-reference-suffices)).
Two consequences worth knowing:

- **Diagnostics still name the trait.** If there is no impl for the dispatch type,
  the error names the owning trait even though you never imported it — e.g.
  `no impl of trait shapes/Area for type Int`.
- **Use distinct local names for methods from different traits.** If two
  imported methods share a spelling, use an
  [import rename](modules.md#choose-bare-or-qualified-access).
  A qualified call alone does not avoid a collision during registration; see
  [spec §8.6.4–§8.6.5](../../spec/08-modules.md#864-module-scope-candidate-registration).

Remember the one asymmetry from above: this covers **dispatch**. To **declare**
an `(impl Area …)` you still need the trait `Area` itself in scope.

## Definition heads are bare names

Every definition head — `deftrait`, `deftype`, `defn`, a trait method name, an
impl method — is a **binder**, so it must be a **bare, unqualified** name. A
qualified spelling like `(deftrait fmt/Foo …)` or `(deftype user/Circle …)` is a
compile-time error: you can only *define* a name into the current module, never
into another.

The rule is not limited to definition heads. **Every** binder is bare — including
the *value-level* ones: a `defn`/`fn` parameter, a `let` name, and a `match`
variable pattern all reject a qualified spelling too (only a `match` pattern's
constructor *name* stays a reference and may be qualified). And a name is malformed
outright if either half around a `/` is empty — `foo/` or `/bar` are *dangling
qualifiers*, rejected in any position.

A **dotted** spelling is rejected in a binder too — `(deftype A.B …)`,
`(defn a.b [x] x)`, `(let [a.b 5] …)`. In Cranelisp `.` is *type/trait
qualification*: a way of **reaching** an existing name (`Maybe.Just` in a
pattern, `Pt.x` as an accessor, `platform.posix` in an import), never a way of
introducing one. The
[errors catalogue](../errors/trait-impl-diagnostics.md#qualified-name-in-a-binder-position)
covers the qualified-binder messages, the
[dotted-binder](../errors/trait-impl-diagnostics.md#dotted-name-in-a-binder-position)
ones, and the
[dangling-qualifier](../errors/trait-impl-diagnostics.md#dangling-qualifier--an-empty-module-or-local-half)
ones; the rule is [spec §5](../../spec/05-definitions.md)'s binder-positions table.

## See also

- [`spec/07-traits.md`](../../spec/07-traits.md) — traits, `self`, HKT, impl
  kind-checking, method-import dispatch, deriving.
- [Trait declarations and implementations, sections 5.3–5.4](../../spec/05-definitions.md) —
  `deftrait`/`impl` as definition forms; the binder-positions table (§5).
- [Errors catalogue — trait/impl diagnostics](../errors/trait-impl-diagnostics.md)
  — every rejection message this guide points at, with its remedy.
- [Functions](functions.md) — multi-arity `defn` and dispatch, which trait
  methods build on.
- [Live development](live-development.md#other-definitions) — what happens when
  you re-enter an `impl` in a running session.
