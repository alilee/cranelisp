# 7. Traits [S21]

This section defines the trait system of Cranelisp -- the mechanism for ad-hoc polymorphism. Traits declare method signatures parameterized over a type (or type constructor). Implementations provide concrete method bodies for specific types. All trait method calls are resolved at compile time via static dispatch.

## 7.1 Trait Declaration [Tested+Neg tests/spec_07_traits::deftrait_declaration_succeeds, tests/nondispatchable_trait_method_0709::nondispatchable_method_rejected_at_declaration_with_occurrence_reason]

A trait declares one or more method signatures parameterized over an implementing type.

```ebnf
trait_decl     = '(' 'deftrait' trait_head docstring? method_sig+ ')'
trait_head     = trait_name                  (* simple trait *)
               | '(' trait_name con_var ')'  (* higher-kinded trait, see 7.2 *)
trait_name     = uppercase_symbol
method_sig     = '(' method_name docstring? '[' param* ']' ( type_expr | expr ) ')'
param          = ':' type_expr symbol | symbol
method_name    = symbol
```

The `deftrait` form introduces a named trait with one or more method signatures. All methods use named parameters in square brackets.

**One production, one trailing element. [S115]** A method signature has **exactly one** element after the parameter bracket, and that element decides what kind of method it is:

- a **type expression** (a type name and nothing else — **no** leading `:`) ⇒ the method is **required**, and every `impl` of the trait MUST define it;
- any **other expression** ⇒ the method is a **default method**, and that expression is its body (§7.1.5).

There is **no** three-element `[params] ret_type body` form: writing a *type* in the trailing slot **is** saying "no implementation here." A default method's type is **inferred in the context of its parameters**, exactly as any expression's type is inferred; to pin it, annotate the body with the ordinary optional `:Type` annotation that any expression may carry — `(<= [a b] :Bool (not (> a b)))`. (User ruling 2026-07-21: *types are inferred; annotations add constraints* — a trait constraint, or the pinning of a single type. There is no special return-type slot for a form that has a body.)

The parameter list is `param*` in **both** cases: a default method MAY take zero parameters (`(greet [] "hi")`), just as a return-type-dispatched required method may (`(zed [] self)`, §7.1.1). *The grammar does not forbid what the type rules already govern* — whether a nullary method is dispatchable is settled by the occurrence rule in §7.1.1, not by an arity restriction in the grammar.

**The trait head is a binder. [S113]** `trait_name` binds a **new** trait name into the current module, so it MUST be a **bare (unqualified) uppercase symbol** ([§5](05-definitions.md#5-definitions), *Declaration heads are binders*). A **qualified** head — `(deftrait (fmt/Foo f) …)` or `(deftrait fmt/Foo …)` — is a **compile-time error** (user ruling 2026-07-18); there is no mechanism for declaring a trait into another module. A **dotted** head (`(deftrait A.Foo …)`) is likewise a compile-time error, and so is a dotted or qualified **con_var** — `.` is type/trait qualification syntax, never a binder (user ruling 2026-07-21; §5, *Binder positions*). [S115]

**Kind is determined by usage.** The two head shapes are not interchangeable; a trait's kind is fixed by how the head variable is used, not by a written annotation:

- A **bare head** `(deftrait X …)` declares a **conventional trait** of kind `*`. The implementing type is `self`: bare (unannotated) method parameters have the implementing type, and `self` names it in return/type positions (§7.1.1). A conventional trait carries **no** trait-level type variable in its head.
- A **parenthesized head** `(deftrait (X a) …)` declares a **higher-kinded trait** of kind `* -> *` **iff** the head variable `a` is **applied** — written `(a b)` — somewhere in the method signatures (as Functor's `(f a)`, §7.2). The head variable is a **constructor variable**.
- A parenthesized head `(deftrait (X a) …)` whose head variable is **never applied** anywhere in the method signatures is **malformed** and MUST be rejected. A conventional (kind-`*`) trait MUST be written with the bare-head form and `self`; it MUST NOT smuggle a non-applied type variable into the head. For example, `(deftrait (Sizeable a) (size [:a x] Int))` is **not** the higher-kinded form (its `a` is never applied) and is rejected; the conventional trait is written `(deftrait Sizeable (size [x] Int))`, where the bare parameter `x` has the implementing type and `size` returns `Int`.

This makes the head shape carry exactly one bit of meaning — conventional vs. higher-kinded — and removes the surface ambiguity between "a higher-kinded head" and "a conventional head with a spare type variable." See §7.2 for the higher-kinded form and §7.2.1 for the arity-by-usage rule.

**Parameters:** Bare parameter names default to the implementing type (`self`). Annotated parameters (`:Type name`) have explicit types. `self` (lowercase) in return type position refers to the implementing type (see §7.1.1).

**How the trailing element is discriminated. [S115]** The trailing element is a **return type if and only if it resolves as a type expression** — every name occurring in it is a type, `self`, or (inside a higher-kinded trait) that trait's declared constructor variable. Otherwise it is a **body expression** and the method is a default method. The rule is stated in terms of **resolution**, not spelling: there is **no case convention**, no marker token, and no positional count involved. `Bool` resolves as a type, so `(< [a b] Bool)` is required; `not` does not resolve as a type, so `(<= [a b] (not (> a b)))` is a default method.

> **Note — a name that resolves both as a type and as a value takes the type reading. [S115]** The rule above is an **iff on resolution as a type**, so a name that resolves *both* ways is **decided, not ambiguous**: the type reading wins and the method is **required**. The live case is the **product type**, whose type name doubles as its sole constructor ([§5.2.1](05-definitions.md#521-product-type-single-constructor)) — given `(deftype Point [:Int x :Int y])`, `Point` names a type *and* a value of type `(Fn [Int Int] Point)`. In `(mk [x] Point)` the trailing `Point` is therefore a **return type** and `mk` is required; the alternative reading — a default method whose body is that constructor function — is **unreachable in that spelling**. (An enum does not raise this: given `(deftype Color Red Green Blue)`, `Red` is a value and not a type, so a trailing `Red` is unambiguously a body expression.) The **unit type** `(deftype Unit [])` has the same doubling — it is the zero-field case of the very same product form ([§5.2.1](05-definitions.md#521-product-type-single-constructor)) — so a trailing `Unit` is likewise a return type; it differs only in that its constructor is nullary and so the value is `Unit :: Unit` rather than a function, and the annotated body spelling is correspondingly `(mk [x] :Unit Unit)`. (A nullary constructor can no longer produce this collision *without* the product form: a nullary constructor may not repeat its type's name, [§5.2.2](05-definitions.md#522-sum-type-multiple-constructors) [S115].) The collision is **invisible in the source** — nothing in `(mk [x] Point)` signals that a value named `Point` also exists — so a reader who intended a default body gets a required method with no diagnostic; that is the whole reason this note exists. **The remedy is to annotate.** A default body that genuinely needs to *be* the constructor value is written with a leading `:` — `(mk [x] :(Fn [Int Int] Point) Point)` — and this follows from rules already stated, with no new machinery: §7.1.1 requires a return position to be a **bare** `type_expr` with **no leading `:`**, so a trailing element carrying a `:` cannot be a return type; [§3.3.3](03-types.md#333-a-value-position-annotation-is-a-check-or-a-resolution-not-an-abstraction) governs `:Type expr` as an ordinary **value-position** annotation. The `:` therefore does double duty — it pins the type *and* selects the body reading — consistent with *types are inferred; annotations add constraints*. "Type wins" stands for the bare spelling; the annotated spelling is how you say you meant the value. This depends on the read-time annotation fold (§[1.4.5](01-lexical.md#145-colon-prefixed-symbols)), under which `:(Fn [Int Int] Point)` binds the following form so the two written elements fold into the **one** trailing element the `method_sig` production allows; before the fold lands the same source reads as *two* trailing elements and is rejected. (User ruling 2026-07-21: "type wins" stands; the precedence is unchanged.)

A return type is a type expression: `self` (the implementing type), a named type (`Int`, `Bool`, `String`), an applied type (`(Option self)`, `(Fn [a] b)`), or a type variable.

> **Implementation note (non-normative).** Recognising the trailing element is a **resolution-time** activity, not a parse-time one: a conforming implementation needs a *try*-resolve that can answer "this is not a type" rather than raising, and the required-vs-default distinction is therefore settled during type checking, not by the reader or the parser. A parser that commits the trailing element to a return-type slot before resolution will reject every conforming default method.

**Example:** A standard library might define traits for arithmetic, equality, and display:

```clojure
(deftrait Display "Convert to string representation"
  (show "Convert value to string" [x] String))

(deftrait Num "Numeric arithmetic operations"
  (+ "Add two values" [a b] self)
  (- "Subtract two values" [a b] self)
  (* "Multiply two values" [a b] self))

(deftrait Eq "Equality comparison"
  (= "Test equality" [a b] Bool))

(deftrait Ord "Ordering comparisons"
  (< "Test less-than" [a b] Bool)
  (> "Test greater-than" [a b] Bool)
  (<= "Test less-than-or-equal" [a b] (not (> a b)))
  (>= "Test greater-than-or-equal" [a b] (not (< a b))))
```

### 7.1.1 The `self` Type [Tested+Neg tests/trait_method_tail_s116.rs::nonnullary_no_self_occurrence_rejected_at_declaration_neg, tests/trait_method_tail_s116.rs::required_method_bare_type_tail_control_green, tests/nondispatchable_trait_method_0709.rs::nondispatchable_method_rejected_at_declaration_with_occurrence_reason, tests/nondispatchable_trait_method_0709.rs::return_dispatch_self_method_control_stays_accepted_green]

Bare (unannotated) parameter names in a method signature have the implementing type. In return type position (or any type-expression position), `self` (lowercase) explicitly refers to the implementing type. When a type implements a trait, the implementing type is substituted for `self` and for all bare parameter types.

> **Note on spelling.** The keyword for the implementing type is the lowercase token `self` — both as the implicit type of a bare parameter and as an explicit return type. There is no capitalized `Self`; writing `Self` denotes an ordinary named type and fails resolution unless such a type exists. This matches the as-built compiler (the frontend maps only the lowercase token `self` to the implementing type) and the standard library, e.g. `(+ [a b] self)`.

```clojure
;; In (deftrait Eq (= [a b] Bool)):
;;   For (impl Eq Int ...): a, b become Int, so = :: Int -> Int -> Bool
;;   For (impl Eq Float ...): a, b become Float, so = :: Float -> Float -> Bool
```

`self` is NOT a type variable -- it is resolved at impl time to the concrete target type. It may appear in return types and in applied type positions (e.g., `(Option self)`).

A trait MUST contain at least one method signature. Each method signature MUST contain at least one **occurrence of the implementing type** in the signature — in **parameter or return position** (a bare parameter, a `:self` annotation, or `self` in the return type) — except for higher-kinded trait methods (see 7.2). A trait dispatched purely on its return type therefore uses the **bare head** and a `self` return: `(deftrait Zeroable (zed [] self))`.

**Return position takes a bare `type_expr` — no leading `:`.** In a `method_sig` the return type is written **without** the colon: the leading `:` is **parameter-annotation syntax only** and is legal only inside the parameter bracket. A return-type-dispatched method is written `(zed [] self)` — **never** `(zed [] :self)` or `(zed [] :a)`. This applies to every required method signature, not only the nullary ones: `(show [x] String)`, not `(show [x] :String)`. (The contrast with `defn` is deliberate and not an inconsistency: a `defn` has a **body**, and `(defn f [:Int x] :Int (+ x 1))` annotates that body expression in value position per [§3.3.3](03-types.md#333-a-value-position-annotation-is-a-check-or-a-resolution-not-an-abstraction) — a required `method_sig` has no body, so its trailing element **is** the return `type_expr` itself.) A **default** method, which does have a body, therefore behaves like `defn`: its body MAY carry a leading `:Type` annotation — `(<= [a b] :Bool (not (> a b)))` — because that annotation binds the following **expression** (§1.4.5), not a return slot. [S115]

> **How the invalid spelling is rejected. [S115]** Under the read-time annotation fold (§1.4.5), a `:` introducer as the **last** element of a required `method_sig` — `(zed [] :self)`, `(show [x] :String)` — has no following form to bind before the closing `)`, so it is a **located reader error** (`annotation missing expression`) at the introducer. The rule above is therefore enforced mechanically by the reader rather than by a trait-specific check; a conforming implementation needs no separate return-position annotation check, and no such spelling can reach the trait checker. (Sequencing consequence: any existing source written with `:`-annotated return positions must be repaired before an implementation adopts the fold — those files stop reading at all, rather than being silently tolerated.)

**Occurrence rule and its diagnostic.** The requirement above is an **occurrence** rule: a method that mentions the implementing type **nowhere** — neither in a parameter nor in the return type — has nothing to dispatch on and MUST be rejected **for "no occurrence of the implementing type to dispatch on."** A **return-type-dispatched** method such as `(zed [] self)` (empty parameter list, `self` in return position) **satisfies** the rule — it mentions the implementing type in return position — and is resolved per [§3.3.3](03-types.md#333-a-value-position-annotation-is-a-check-or-a-resolution-not-an-abstraction): a concrete-type ascription or a disambiguating context at the call site selects the impl (`:Int (zed)` → `0`, per §3.3.3 rows 13–15), and an unresolved use is the §3.11 ambiguity error. The malformed form is one whose signature mentions the implementing type nowhere — e.g. `(zed [] :a)` with `a` unrelated to `self`. This is a distinct check from the higher-kinded kind-check (§7.2.3): rejecting a primitive as an HK impl target is "not a type constructor," whereas rejecting a no-occurrence method is "nothing to dispatch on." The diagnostic MUST name the correct reason; a no-occurrence method MUST NOT be reported as an "HKT-on-primitive" error.

**The occurrence rule is broad, not a nullary corner. [S115]** The rule above is scoped by **occurrence**, not by parameter count. A method of a conventional (bare-head) trait that mentions the implementing type **nowhere** MUST be rejected **whatever its arity** — a parameter list that is non-empty does not rescue it if every parameter is annotated with a type other than the implementing type. Thus `(deftrait Convertible (convert [:String s] Int))` is **rejected** on exactly the same ground as `(deftrait Zeroable (zed [] Int))`: neither signature contains a bare parameter, a `:self` annotation, or a `self` return. The diagnostic reason string is **"no occurrence of the implementing type"** (§7.1.1, above). Ruled by the user 2026-07-21.

*Rationale.* A conventional trait carries **no trait-level type variable** — the implementing type is `self`, and §7.1 already rejects the parenthesized-head spelling of the same mistake (`(deftrait (Sizeable a) (size [:a x] Int))`, whose `a` is never applied). `Trait.method` qualification selects the method declaration, not an implementation. A method whose signature never mentions the implementing type remains undispatchable because no argument or result constraint can select an impl. Even §7.1.1's return-type escape hatch — `self` selected by ascription per §3.3.3 — is unavailable when `self` occurs nowhere. A trait method that cannot select an implementation has no meaning to give it.

**Method-level type variables are unaffected.** The rule bites only on the **absence of the implementing type**; it places no restriction on other type variables. A method MAY introduce its own type variables anywhere in its signature so long as the implementing type also occurs — `(deftrait Mappable (map-val [:(Fn [a] b) f x] self))` is well-formed (`x` is bare, and the return is `self`). Together with the occurrence rule this is the settled answer recorded at [§7.3.6](#736-inline-constraints-on-type-arguments): **method-level type variables only**, subject to the implementing type also occurring. See §7.1.4 for the type-expression forms a signature may use, and §7.2 for the higher-kinded exemption — an HKT method dispatches on its applied constructor variable `(f a)`, so the occurrence rule does not apply to it.

**Zero-method (marker) traits are not currently specified. [Uncovered S121]** A **marker trait** — a trait declaring **no** methods at all, whose only role is to be asserted by an impl and consumed as a bound, as with other languages' `Send`/`Sync`/`Sized` — has **no specified form in Cranelisp**. §7.1's requirement of **at least one method signature** stands, so there is no way to declare one today, and this section specifies no dispatch, bound-checking, or syntax for such a trait.

The boundary is **movable, not principled**: nothing in the design forecloses marker traits — the language already has inline trait constraints ([§7.3.6](#736-inline-constraints-on-type-arguments)), which is the machinery a marker trait would be consumed by — and the capability **MAY be specified in a future language revision** if a concrete scenario shows its absence limiting real programs. Until such a scenario arises the question is deliberately **parked**: the spec is unambiguous today (marker traits are not specified) rather than hedged as a temporary implementation limitation.

What a reader should do today is therefore stated decisively: there is **no** way to declare a marker trait, and the answer is **not** to write a trait whose methods never mention the implementing type. That spelling — `(deftrait Marker (mark [:Int x] Int))` — is **rejected** by the occurrence rule above, and it is a different thing in any case: an **undispatchable method**, not a marker. (User ruling 2026-07-21.)

> **Note (compiler defect, not a language rule).** The legal return-type-dispatched self-form — a resolved `(zed [] self)` call such as `:Int (zed)` — must compile and run. A codegen-layer crash or leak on that resolved case (tracked as defect 0628) is a **compiler bug to be fixed**, not a language-level rejection of the form; §3.3.3 MUST (d)/(e) frame the resolved-vs-ambiguous behaviour and stand.

### 7.1.2 Docstrings

Both traits and individual methods MAY have docstrings. A docstring is a string literal appearing immediately after the trait name (or trait head) or immediately after the method name. Docstrings are accessible through REPL introspection commands.

```clojure
(deftrait Describable "Trait for human-readable descriptions"
  (describe "Return a description string" [x] String))
```

### 7.1.3 Multiple Methods

A trait MAY declare multiple methods. An implementation of the trait MUST provide definitions for all declared methods that do not have default implementations (see 7.1.5).

```clojure
(deftrait Num "Numeric arithmetic operations"
  (+ "Add two values" [a b] self)
  (- "Subtract two values" [a b] self)
  (* "Multiply two values" [a b] self))
```

### 7.1.5 Default Method Implementations [Tested+Neg tests/trait_method_tail_s116.rs::inferred_default_body_is_the_single_tail_and_dispatches, tests/trait_method_tail_s116.rs::annotated_default_body_is_one_structural_tail, tests/trait_method_tail_s116.rs::deleted_return_type_plus_body_spelling_rejected_neg, tests/trait_method_tail_s116.rs::reimpl_default_body_calls_replaced_sibling — the report of an undefined name at an inheriting `impl`, and not at the declaration or an overriding `impl` (S124-Q15), holds by hand and has no cell yet (T-DEFAULT-UNDEFINED)]

A method signature whose trailing element is an **ordinary expression** (rather than a type expression, §7.1) is a **default method**, and that expression is its body. [S115]

**The type is inferred; an annotation constrains it.** A default method's type is inferred **in the context of its parameters**, exactly as any expression's type is inferred — there is no return-type slot to write, and none is needed. Where a specific type is wanted, the body carries the ordinary optional `:Type` annotation that **any** expression may carry ([§3.3.3](03-types.md#333-a-value-position-annotation-is-a-check-or-a-resolution-not-an-abstraction)):

```clojure
(<= "Test less-than-or-equal" [a b] :Bool (not (> a b)))
```

This is the universal annotation mechanism, not a special form of signature. (User ruling 2026-07-21: *types are inferred; annotations add constraints* — trait constraints especially, but also the pinning of a single type.)

A default method MAY take **zero** parameters — `(greet [] "hi")` is a well-formed default method — subject only to §7.1.1's occurrence rule, which governs dispatchability for required and default methods alike.

The default body provides an implementation that is used when an `impl` block does not explicitly override the method. Default methods may call other methods of the same trait.

```clojure
(deftrait Ord "Ordering comparisons"
  (< "Test less-than" [a b] Bool)
  (> "Test greater-than" [a b] Bool)
  (<= "Test less-than-or-equal" [a b] (not (> a b)))
  (>= "Test greater-than-or-equal" [a b] (not (< a b))))
```

In the example above, `<=` and `>=` have default implementations derived from `<` and `>`. An `impl Ord` block need only provide `<` and `>`:

```clojure
(impl Ord MyType
  (defn < [x y] ...)
  (defn > [x y] ...))
;; <= and >= are synthesized from the defaults
```

An impl MAY override a default method by providing an explicit definition:

```clojure
(impl Ord Int
  (defn < [x y] (lt-i64 x y))
  (defn > [x y] (gt-i64 x y))
  (defn <= [x y] (le-i64 x y))   ;; explicit override (e.g. for performance)
  (defn >= [x y] (ge-i64 x y)))
```

**A default method is a per-impl template. [S115]** The default body is not type-checked once for the trait; it is **instantiated per impl**, against that impl's target type. An impl that supplies its own definition for the method **never instantiates the template** and is unaffected by anything the template would have required.

An undefined name in a default method body MUST be reported when an `impl` inherits that default, not when the `deftrait` is declared. An impl that overrides the method does not trigger that error.

**Compilation model:** Default bodies are stored as raw S-expressions on the trait declaration. When an `impl` block omits a method that has a default, a `Defn` is synthesized from the default body with the mangled name (e.g. `<=$MyType`). The synthesized defn is type-checked and compiled identically to an explicit impl method, with the dispatch parameter's type pre-unified with the impl target type.

#### Constraints induced by a default body are per-impl, not trait-level [S115]

A default body MAY use operations that require the implementing type to satisfy some other trait. For example, in

```clojure
(deftrait Loud
  (shout [x] (show x)))       ;; `show` is Display/show — the body needs self : Display
```

the body of `shout` can only be instantiated for a type that implements `Display`.

**That requirement belongs to the default method, not to the trait.** `Loud` does **not** acquire `Display` as an obligation; declaring `Loud` places no constraint on any implementing type. The requirement is discharged only by an impl that **actually instantiates the template**:

| Impl | Outcome |
|---|---|
| `(impl Loud Box)`, where `Box` implements `Display` | Uses the default. **Accepted.** |
| `(impl Loud Widget (defn shout [w] "widget!"))`, `Widget` not `Display` | **Overrides** the method, so the template is never instantiated. **Accepted.** |
| `(impl Loud Widget)`, no override, `Widget` not `Display` | **Error** — and the error is about the **default method**, not about `Loud`. |

**Diagnostic requirement.** The failure in the third row MUST name the **default method** as the thing requiring the constraint (not the trait, and not the impl target in isolation), and MUST offer **both** remedies: implement the required trait for the target type, **or** override the method in the impl. A diagnostic that reports this as "trait `Loud` requires `Display`" is wrong — it describes a supertrait relationship that does not exist (§7.12.1, *No supertraits*).

**Restriction:** Default method implementations are NOT supported on higher-kinded traits. A `deftrait` with type constructor parameters (e.g. `(deftrait (Functor f) ...)`) MUST NOT contain methods with default bodies. Because required-vs-default is discriminated at **resolution** (§7.1), this is checked when the trait's method signatures are resolved, not by the parser. [S115]

### 7.1.4 Type Expressions in Signatures

Return types and parameter annotations MAY use any valid type expression:

- `self` -- the implementing type (in return type or annotation position)
- Concrete types: `Int`, `Bool`, `String`, `Float`
- Parameterized types: `(Option a)`, `(Option self)`
- Function types: `(Fn [a] b)`
- Type variables: lowercase names like `a`, `b`

Bare (unannotated) parameter names always have the implementing type. To give a parameter a different type, use a `:Type name` annotation.

An annotated parameter's type is unconstrained — it may be any type expression, including one unrelated to the implementing type. What the signature as a whole MUST still satisfy is §7.1.1's **occurrence** rule: the implementing type must appear **somewhere** — in a bare parameter, a `:self` annotation, or the return type. Annotating *every* parameter with a non-`self` type and returning a non-`self` type leaves nothing to dispatch on, and is rejected (§7.1.1, [S115]).

```clojure
(deftrait Mappable
  (map-val [:(Fn [a] b) f x] self))   ;; f is a function, x is self, returns self

(deftrait Convertible
  (convert [:String s] self))         ;; s is String, not self; returns self
```

In `map-val` the implementing type occurs twice (the bare parameter `x` and the `self` return) and the method also introduces its own type variables `a` and `b` — method-level type variables are permitted wherever the implementing type also occurs. In `convert` the sole parameter is annotated `String`, and the **return** type carries the occurrence; `(convert [:String s] Int)` — annotated parameter *and* concrete return, no `self` anywhere — would be malformed.

### 7.1.6 Trait Declaration Redefinition [Uncovered S121]

A committed trait interface is immutable. A same-name `deftrait` must preserve
visibility, conventional/HKT shape, the method set, required/default
classification, arities, types and constraints, modulo alpha-renaming of bound
type variables. Documentation may change. A same-interface default-body edit
is a future-realization template change and does not rebuild existing impl
methods. See
[`repl/spec/18-redefinition.md` §18.6](../repl/spec/18-redefinition.md#186-trait-declaration-re-establishment).

## 7.2 Higher-Kinded Traits [Tested+Neg tests/spec_07_traits::hkt_deftrait_declaration_with_type_constructor_parameter_succeeds, tests/spec_07_traits::deftrait_bare_return_convar_never_applied_rejected_neg, tests/spec_07_traits::bare_convar_full_0628_repro_no_leak_and_no_unresolved_var_display_neg]

A higher-kinded trait abstracts over type constructors (kind `* -> *`) rather than concrete types (kind `*`).

```ebnf
hkt_trait_decl = '(' 'deftrait' '(' trait_name con_var ')' docstring? method_sig+ ')'
con_var        = lowercase_symbol
```

The trait head is wrapped in parentheses with a lowercase type constructor variable.

**Higher-kinded methods are exempt from the occurrence rule ([§7.1.1](#711-the-self-type), [S115]).** A conventional trait's methods must each mention the implementing type (`self`); an HKT's methods do not — they dispatch on the applied constructor variable `(f a)` instead, which is the head variable and therefore *is* the implementing-type occurrence in the higher-kinded sense. `self` has no role in an HKT method signature. The head variable must be applied (§7.2.1), and each method must have a parameter carrying that application (§7.2.2).

```clojure
(deftrait (Functor f) "Mappable container"
  (fmap "Apply function to values inside container"
    [:(Fn [a] b) func :(f a) x] (f b)))
```

### 7.2.1 Constructor Variables [Tested+Neg tests/spec_07_traits::deftrait_bare_return_convar_never_applied_rejected_neg, tests/spec_07_traits::deftrait_bare_arg_convar_never_applied_rejected_neg, tests/spec_07_traits::never_applied_head_declaration_reject_is_mode_uniform_neg, tests/spec_07_traits::trait_head_uppercase_convar_rejected_both_forms_neg] [S113 — slash-qualified con_var reject row directed (`(Functor prim/x)` passes the after-slash case check today): plan/s112-0628-ic-wave.md §3.3a TB-26]

The lowercase identifier `f` in `(Functor f)` is a **constructor variable** -- it ranges over type constructors that take one or more type arguments. In method signatures, constructor application is written as `(f a)`, meaning "the constructor `f` applied to type `a`".

The arity of a constructor variable is determined by its usage in method signatures. If `f` appears as `(f a)`, it has arity 1 (kind `* -> *`).

**Application is what makes the head higher-kinded.** A parenthesized head is the higher-kinded form **only if** its head variable is applied at least once. A parenthesized head whose variable is never applied is malformed (§7.1) — there is no "kind-`*` trait with a head type variable"; conventional traits use the bare head and `self`.

### 7.2.2 Method Signatures [S126 — a method whose constructor variable occurs only in its result is refused at the declaration (S125-Q3): unimplemented, no cell]

Each higher-kinded trait method MUST take at least one parameter whose type
contains an application of the trait's constructor variable. A method whose
constructor variable occurs only in its result MUST be refused at the trait
declaration. Dispatch uses the first such parameter (§3.7.6).

In an HKT trait, all method parameters use named params with explicit type annotations (bare names would default to the implementing type, which is a type constructor -- not useful as a value type):

```clojure
(deftrait (Functor f) "Mappable container"
  (fmap [:(Fn [a] b) func :(f a) x] (f b)))
;;        ^function          ^input    ^output
;;       a -> b            f a       f b
```

The method `fmap` takes a function `(Fn [a] b)` named `func` and a value of type `(f a)` named `x`, returning a value of type `(f b)`.

### 7.2.3 Kind Checking [Tested+Neg tests/spec_07_traits::hkt_impl_on_primitive_type_is_rejected_neg, tests/spec_07_traits::hkt_impl_wrong_arity_pair_rejected_neg, tests/spec_07_traits::impl_hkt_arity_neg_prelude_provided_target_wrong_arity_rejected, tests/spec_07_traits::qualified_hkt_impl_trait_reference_resolves_canonical_home_and_dispatches]

An implementation MUST validate that the impl target's type parameter count matches the expected constructor arity. There is no explicit kind annotation syntax; kind checking is implicit.

```clojure
;; OK -- Option takes 1 type param, matches (f a)
(impl (Functor f) (Functor Option) ...)

;; ERROR -- Int is not a type constructor
(impl (Functor f) (Functor Int) ...)
;; => "Int is not a type constructor (trait Functor expects arity 1)"
```

Primitive types (`Int`, `Bool`, `String`, `Float`) MUST be rejected as HKT impl targets.

## 7.3 Trait Implementation [Tested+Neg tests/spec_07_traits::trait_impl_concrete_type, tests/spec_07_traits::user_trait_simple, tests/spec_07_traits::trait_multiple_impls, tests/spec_07_traits::qualified_impl_trait_reference_resolves_canonical_home_and_dispatches, tests/spec_07_traits::qualified_impl_trait_reference_neg_does_not_mint_written_qualifier_into_method_name, tests/spec_07_traits::impl_for_same_named_type_in_another_module_does_not_satisfy_trait_neg]

The `impl` form provides method bodies for a trait applied to a specific type (conventional trait) or type constructor (higher-kinded trait).

**The `impl` form.** Slot 1 **references the trait declared by `deftrait`**;
slot 2 **names the target**. A trait reference accepts either the bare trait
name in scope or its module-qualified name; both resolve to canonical trait
identity under §8.5. The two slots differ in *kind of thing* by design,
mirroring the semantic difference between the two kinds of trait — a
conventional trait is a **property of a type**, so its target is a **type**; a
higher-kinded trait is **about a constructor**, so its target is a
**trait-constructor pairing**:

```ebnf
trait_impl   = '(' 'impl' impl_head impl_target method_def+ ')'

impl_head    = trait_ref                           (* conventional trait reference, kind * *)
             | '(' trait_ref con_var ')'           (* HK trait reference + echoed con_var binder *)

trait_ref    = trait_name
             | module_path '/' trait_name          (* module-qualified reference *)

impl_target  = conventional_target                 (* for a bare (kind-*) impl_head *)
             | hkt_target                          (* for a parenthesized (HK) impl_head *)

conventional_target = type_name                    (* concrete:   Int *)
                    | '(' type_name type_arg+ ')'  (* applied:    (Option Int), (Option :Display a) *)
type_arg     = type_name                           (* concrete type argument *)
             | type_var                            (* bare type variable *)
             | ':' trait_name type_var             (* inline constraint: :Display a *)

hkt_target   = '(' trait_ref con_target ')'        (* trait-constructor pairing: (Functor Option) *)
con_target   = type_constructor_name

method_def   = '(' 'defn' method_name '[' param* ']' body ')'
```

- **Conventional trait** — slot 1 is a bare or module-qualified trait
  reference, slot 2 is a **type**:
  - concrete: `(impl Display Int …)`
  - module-qualified: `(impl text.display/Display Int …)`
  - applied, concrete argument: `(impl Display (Option Int) …)`
  - applied, inline-constrained variable: `(impl Display (Option :Display a) …)`
- **Higher-kinded trait** — slot 1 contains a bare or module-qualified trait
  reference and echoes the declaration's constructor-variable binder in the
  parenthesized shape `(Trait con_var)`; slot 2 is a
  **trait-constructor pairing** `(Trait Constructor)`:
  - `(impl (Functor f) (Functor Option) …)`
  - `(impl (fmt/Functor f) (Functor Option) …)`

**Slot 1 is fixed by identity and shape, not inferable.** For a higher-kinded
impl, slot 1 MUST resolve its `trait_ref` to the declared trait and reproduce
the declaration's constructor-variable binder **verbatim**; the `f` in
`(Functor f)` may be neither renamed nor omitted. The trait reference itself
need not reproduce the declaration's source spelling: bare `Functor` and
qualified `fmt/Functor` are equivalent when they resolve to the same trait. A
conventional impl has no constructor-variable binder to echo; its slot 1 is
simply the bare or qualified reference that resolves to the trait.

**Declaration requires a resolvable trait reference. [Tested+Neg tests/spec_07_traits::qualified_impl_trait_reference_resolves_canonical_home_and_dispatches, tests/spec_07_traits::qualified_impl_trait_reference_neg_does_not_mint_written_qualifier_into_method_name]**
Slot 1 is a trait *reference*, so the trait it names MUST resolve at the
impl site under §8.5 and §7.3.5 step 1. A bare reference requires the trait name
in scope; a module-qualified reference is self-sufficient under the qualified
reference rules and does not require a separate bare import. Importing only a
*method* of the trait is **not** sufficient to make a bare trait reference
resolve, though a module-qualified trait reference remains available. This is
the declaration side of the method-import ruling: **declaration reaches the
trait; dispatch reaches the method** (a method reference alone suffices to
*call* a trait method — see [§7.11.2](#7112-method-import-dispatch--a-method-reference-suffices)
— but not to serve as the trait reference in an `impl`).

The `deftrait` head is categorically different: it is a declaration binder,
not a `trait_ref`, and remains bare-only (§7.1, §5). Accepting a qualified
`impl` reference MUST NOT make `(deftrait fmt/Display …)` or
`(deftrait (fmt/Functor f) …)` legal.

**Redefinition (hot-reload). [S115]** Re-entering an `impl` for a
`(trait, type)` pair replaces the whole previous implementation after the whole
candidate conforms; subsequent dispatch (§7.4) uses the new method bodies.
Omitted defaults use the current trait template. A rejected candidate leaves
the prior implementation intact. Silently ignoring a successful re-`impl` is a
defect. The complete rule is [§5.4.5](05-definitions.md#545-implementation-semantics)
and [`repl/spec/18-redefinition.md` §18.7](../repl/spec/18-redefinition.md#187-impl-redefinition--re-entering-an-impl).

There are three forms of trait implementation, presented below.

### 7.3.1 Concrete Implementation [Tested tests/spec_07_traits::user_trait_simple, crates/cranelisp-typecheck/src/traits/impl_check/tests.rs::test_register_trait_impl, tests/spec_05_definitions::deftrait_impl_and_dispatch]

The simplest form targets a specific concrete type.

**Example:** A standard library typically provides trait implementations for primitive types:

```clojure
(impl Display Int
  (defn show [x] (int-to-string x)))

(impl Eq Int
  (defn = [x y] (eq-i64 x y)))

(impl Ord Int
  (defn < [x y] (lt-i64 x y))
  (defn > [x y] (gt-i64 x y))
  (defn <= [x y] (le-i64 x y))
  (defn >= [x y] (ge-i64 x y)))
```

Each `defn` in the impl block MUST correspond to a method declared in the trait. The parameter count MUST match the number of parameters in the trait's method signature. An impl block MUST provide definitions for all methods in the trait that do not have default implementations (see 7.1.5). Methods with defaults are automatically synthesized if not explicitly provided.

**Method-name vs field-accessor overlap. [Tested+Neg tests/spec_05_definitions::impl_method_named_like_field_accessor_registers_beside_accessor, tests/spec_05_definitions::impl_method_with_distinct_name_registers_beside_accessor, tests/spec_05_definitions::impl_method_named_like_field_accessor_bare_call_is_ambiguous_neg, crates/cranelisp-typecheck/src/adt/tests.rs::contested_accessor_and_trait_method_selects_trait_and_records_dispatch]** An `impl` whose method name equals a field-accessor name of its target type is permitted. Given `(deftype Box [:Int v])`, `(impl HasV Box (defn v [x] …))` realizes the canonical method `HasV.v` for `Box`; it does not redefine the canonical accessor `Box.v`. Both declarations may project the unqualified spelling `v`. A use resolves under §8.6.5: if ordinary type constraints select one declaration it is valid, while a use compatible with both MUST write `Box.v` or `HasV.v`. Impl coherence continues to govern competing implementations of the same trait method for the same target; this permission creates no second `HasV.v` implementation.

### 7.3.2 Concrete Parameterized Implementation

An impl MAY target a fully applied parameterized type:

```clojure
(impl Display (Option Int)
  (defn show [opt]
    (match opt
      [None "None"
       (Some x) (show x)])))
```

This provides a Display implementation specifically for `(Option Int)`.

### 7.3.3 Polymorphic Implementation with Constraints [S122 — partial. Target admission and constant-body dispatch are Tested+Neg: tests/spec_07_traits::conventional_impl_poly_applied_target_accepts_and_dispatches, tests/spec_07_traits::constrained_applied_user_ctor_impl_target_accepts_and_dispatches, tests/spec_07_traits::constrained_applied_user_ctor_impl_target_unknown_trait_rejected_neg. A body that discharges the constraint on its payload, as the canonical example does, is Tested in every mode: tests/spec_07_traits::parametric_impl_instance_calls_same_impl_at_nested_type_all_modes, tests/spec_07_traits::parametric_impl_instance_calls_other_parametric_impl_all_modes, tests/spec_07_traits::unconstrained_parametric_impl_instance_calls_generic_free_fn_all_modes, tests/spec_07_traits::s124_1034_c_imported_run, tests/spec_07_traits::s124_1034_d_self_run, tests/spec_07_traits::s124_1034_e_sibling_run (ACT-1034, resolved). A parametric impl entered after a concrete impl of the same trait keeps the concrete method callable: tests/spec_07_traits::repl_concrete_impl_call_survives_later_parametric_impl, tests/spec_07_traits::concrete_then_parametric_impl_dispatch_run_control]

An impl MAY target a parameterized type with constrained type variables. Constraints are specified with `:TraitName` prefixes on type variables:

```clojure
(impl Display (Option :Display a)
  (defn show [opt]
    (match opt
      [None "None"
       (Some x) (show x)])))
```

This provides a Display implementation for `(Option a)` where `a` itself has a Display implementation. The constraint `:Display a` requires that the inner type supports `show`.

When this polymorphic impl is used at a call site with a concrete type, the method is monomorphised. For example, `(show (Some 42))` resolves `a` to `Int` and generates a specialization `show$Option$Int` that internally calls `show$Int`.

The implementation MUST search for matching impls in the following order:
1. Concrete impls (exact type match)
2. Polymorphic impls (with constraint satisfaction)

### 7.3.4 Higher-Kinded Implementation [Tested+Neg tests/spec_07_traits::qualified_hkt_impl_trait_reference_resolves_canonical_home_and_dispatches, tests/spec_07_traits::hkt_impl_targets_bare_type_constructor_not_applied_form, tests/spec_07_traits::hkt_impl_on_user_well_kinded_adt_dispatches, tests/spec_07_traits::hkt_functor_impl_on_option_dispatches_via_match, tests/spec_07_traits::hkt_impl_pairing_head_qualified_bad_module_rejected_no_dispatch_neg]

A higher-kinded impl echoes the declared head's shape and constructor-variable
binder in slot 1, using either a bare or module-qualified reference to the
trait, and names a **trait-constructor pairing** `(Functor Option)` in slot 2 —
the trait applied to the constructor it is being implemented *about*:

```clojure
(impl (Functor f) (Functor Option)
  (defn fmap [g x]
    (match x
      [None None
       (Some v) (Some (g v))])))

(impl (Functor f) (Functor List)
  (defn fmap [g lst]
    (match lst
      [Nil Nil
       (Cons h t) (Cons (g h) (fmap g t))])))

(impl (Functor f) (Functor Seq)
  (defn fmap [g s]
    (match s
      [SeqNil SeqNil
       (SeqCons h t) (SeqCons (g h) (fn [] (fmap g (t))))])))
```

The constructor named in the slot-2 pairing (`Option`, `List`, `Seq`) is a bare type constructor, never an applied type. The implementation MUST validate that this constructor's arity matches the trait's constructor variable (§7.2.3). The pairing's **head** (`Functor` in `(Functor Option)`) is a **trait-name reference**, resolved under the normal reference rules (§8.5); it MUST resolve to the **same trait** slot 1 echoes — matched by **resolved identity, not written spelling** (see §7.3.5, Case 3, *Pairing-head identity*).

### 7.3.5 Kind-Checking of Impl Targets [Tested+Neg — matrix as-built: plan/s112-0628-ic-wave.md §3 + §3.3a; per-row cites on the worked examples below]

The `impl` **syntax** of §7.3 is settled: a conventional (kind-`*`) trait takes a **type** target, a higher-kinded trait takes a **trait-constructor pairing** `(Trait Constructor)`. This section settles the **impl-target kind-matching table** — exactly which targets are well-kinded for a given trait head, and which are rejected and with what diagnostic.

**Governing principle.** An impl target's kind MUST equal the kind the trait abstracts over: **`*`** for a conventional (bare-head, `self`-based) trait, and the con_var's **usage-derived kind** (e.g. `* -> *`, §7.2.1) for a higher-kinded (parenthesized-head) trait. The three cases below are unfoldings of this one rule.

#### Case 1 — Conventional (kind-`*`) trait target

For a conventional trait, the slot-2 target MUST be **kind `*`** (a type). Worked:

- `(impl Display Int)` ✓ — a primitive is a type. [Tested tests/spec_07_traits::user_trait_simple]
- `(impl Display (Option Int))` ✓ — a concrete applied type. [Tested tests/spec_07_traits::polymorphic_impl_on_concrete_adt_instantiation, tests/spec_07_traits::conventional_impl_exactly_arity_target_accepts_arity_gate_fence]
- `(impl Display (Option a))` ✓ — polymorphic impl; `a` ranges and is discharged by monomorphisation (§7.3.3). [Tested tests/spec_07_traits::conventional_impl_poly_applied_target_accepts_and_dispatches]
- `(impl Display Option)` ✗ — **kind-mismatch.** `Option` is a constructor (`* -> *`), not a type. The diagnostic MUST name the fix: apply the constructor, `(Option a)` or `(Option Int)`. [Tested tests/spec_07_traits::conventional_impl_bare_constructor_target_rejected_neg]

A bare / under-applied constructor is the **sole** rejection for a conventional target. [Tested+Neg — over-APPLIED (`(Option Int Int)`, not a well-formed type: arity `!=`) also rejects, at the type-application arity gate rather than this kind rule: tests/spec_07_traits::conventional_impl_over_applied_target_rejected_no_dispatch_neg]

#### Case 2 — Higher-kinded trait target

Anchor on `(deftrait (Functor f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))` — `f` is applied, so its usage-derived kind is `* -> *` (§7.2.1). The impl echoes the head's shape and `f` binder in slot 1 (while its trait reference may be bare or qualified) and names a **trait-constructor pairing** `(Functor C)` in slot 2; the kind-check lands on `C`, which MUST be a **bare constructor whose arity matches** `f`'s usage-derived kind. Worked:

- `(impl (Functor f) (Functor Option) …)` ✓ and `(impl (Functor f) (Functor List) …)` ✓ — arity matches (both `* -> *`). [Tested tests/spec_07_traits::hkt_impl_on_user_well_kinded_adt_dispatches, tests/spec_07_traits::hkt_functor_impl_on_option_dispatches_via_match]
- `(impl (Functor f) (Functor Int) …)` ✗ — **"not a type constructor"** (`Int` is a primitive, §7.2.3). [Tested tests/spec_07_traits::hkt_impl_on_primitive_type_is_rejected_neg]
- `(impl (Functor f) (Functor (Option Int)) …)` ✗ — **kind-mismatch.** Slot 2 wants the *bare* constructor `Option`, not a fully-applied type. [Tested tests/spec_07_traits::hkt_impl_applied_type_in_pairing_rejected_neg — reject lands at the parse layer; this rule's kind-mismatch WORDING is unit-tier reachable only]
- `(impl (Functor f) (Functor Pair) …)`, where `Pair : * -> * -> *` ✗ — **arity-mismatch** (two args vs. one). [Tested tests/spec_07_traits::hkt_impl_wrong_arity_pair_rejected_neg, tests/spec_07_traits::impl_hkt_arity_neg_prelude_provided_target_wrong_arity_rejected]

#### Case 3 — The cross-check [Tested+Neg tests/spec_07_traits::qualified_hkt_impl_trait_reference_resolves_canonical_home_and_dispatches, tests/spec_07_traits::hkt_impl_pairing_head_qualified_resolves_to_slot1_trait_accepts_and_dispatches, tests/spec_07_traits::hkt_impl_pairing_head_nonexistent_trait_rejected_no_dispatch_neg, tests/spec_07_traits::hkt_impl_pairing_head_different_real_trait_rejected_not_registered_neg, tests/spec_07_traits::hkt_impl_pairing_head_qualified_bad_module_rejected_no_dispatch_neg, tests/spec_07_traits::hkt_impl_pairing_head_qualified_different_module_same_named_trait_rejected_not_registered_neg] [Settled 2026-07-18 (user ruling, TB-25): pairing-head QUALIFICATION resolves by identity — a qualified slot-1 + bare pairing head naming the SAME resolved trait (`(impl (fmt/Functor f) (Functor Option) …)`) ACCEPTS; a head resolving to a different trait or failing to resolve is the bad-pairing rejection; the previously-unpinned cell is now pinnable (plan/s112-0628-ic-wave.md §3.3a TB-25)]

`(impl (Functor f) (Functor Option))` and `(impl Display (Option a))` are disambiguated by ONE deterministic path — no ambiguity, and no redundant independent check:

1. Resolve the trait **by reference** — from slot 1 (a bare or
   module-qualified conventional reference such as `Display` or
   `text.display/Display`, or the reference head of a parenthesized HKT form
   such as `(Functor f)` or `(fmt/Functor f)`).
2. The trait's **declaration** is authoritative on its kind: a bare head ⇒ conventional, kind `*`; a parenthesized applied-con_var head ⇒ higher-kinded.
3. Slot 1 MUST **echo that declared head shape** (§7.3, "Slot 1 is fixed, not inferable"); a mismatch is rejected here.
4. Slot 2 is interpreted **strictly per the trait's known kind** — a type target (Case 1) for a conventional trait, a trait-constructor pairing (Case 2) for a higher-kinded trait.

**Consequence.** The two forms **never collide for the same trait**. `Functor` is higher-kinded, so only `(impl (Functor f) (Functor C) …)` is legal for it; `Display` is conventional, so only `(impl Display <type> …)` is legal for it. Every malformed slot 2 is caught by interpreting it in the single mode the trait's kind dictates: a higher-kinded pairing whose head does **not resolve to the trait** (*Pairing-head identity*, below) fails as a bad pairing; a conventional target that isn't a well-formed type fails as "not a type." **No separate "is the slot-2 head a trait vs. a type-constructor" classifier is needed or wanted** — it would be pure redundancy, only ever agreeing with the kind-driven interpretation. The surface parallelism between `(Functor Option)` (a trait-constructor pairing) and `(Option a)` (a type application) is resolved **before** slot 2 is inspected, by the trait's declared kind.

**Pairing-head identity (settled 2026-07-18, user ruling — TB-25).** The slot-2 pairing `(Trait Constructor)` names the trait it is *about*; its **head** is an ordinary **trait-name reference**, resolved under the normal reference rules (§8.5). It is well-formed **iff it resolves to the same trait that slot 1 resolves to** — the match is by **resolved identity, not written spelling**. A **qualified** head (`(impl (Functor f) (fmt/Functor Option) …)`), an **imported bare** name, and **two different import paths** that all name the one `Functor` trait are equally valid: valid references to the same thing are the same thing, whatever reference syntax they use. A pairing head that resolves to a **different** trait, or that **fails to resolve** at all, is the "bad pairing" rejection. This contrasts with **slot 1's con_var** (`f` in `(Functor f)`), whose echo is matched by **spelling** (§7.3, "Slot 1 is fixed, not inferable"): the con_var is a **binder**, not a reference, so its verbatim spelling is what must be reproduced — whereas the pairing head is a **reference**, so only its **referent** matters. (The parallel to §5's declaration heads: a binder fixes a spelling where it is written; a reference is satisfied by anything that resolves to the intended target.)

### 7.3.6 Inline Constraints on Type Arguments

An inline trait constraint `:Trait` **attaches to the type variable it immediately precedes, at the position where that variable is introduced**. In `(Option :Display a)`, the constraint reads "**`Option` of `a`, where `a` is `Display`**": `a` is the constructor argument, and `:Display` requires that whatever `a` resolves to at a call site implements `Display`. The constraint is discharged by monomorphisation (§7.3.3): `(show (Some 42))` resolves `a` to `Int`, checks `Int : Display`, and specializes `show$Option$Int`.

**Type parameters in a conventional trait are method-level only. [Uncovered S121]** A conventional (kind-`*`) trait carries **no trait-level type variable** — its head is bare and the implementing type is `self` ([§7.1](#71-trait-declaration)). Genericity over a type that is neither `self` nor concrete is expressed **per method**: a method MAY introduce its own type variables freely, anywhere in its signature ([§7.1.4](#714-type-expressions-in-signatures) — `a` and `b` in `(map-val [:(Fn [a] b) f x] self)` are bound by that method alone). **And** every method MUST carry the implementing type in at least one parameter or in the return type — the occurrence rule of [§7.1.1](#711-the-self-type). Those two rules are together the complete answer: method-level type variables, subject to the occurrence rule; there is no trait-level non-`self` parameter and no further mechanism. (User ruling 2026-07-21.)

*Rationale.* Method-level variables already give a method all the genericity it needs over types unrelated to the implementing type, so a trait-level parameter would add no expressive power — and it would collide with §7.1's one-bit head rule, under which a parenthesized head means *higher-kinded* and nothing else. The occurrence requirement is the other half: `Trait.method` can select a declaration, but the implementing type must occur in the signature for a call site to select an impl. A trait-level variable would let a method be written with no `self` at all, which is exactly the undispatchable shape §7.1.1 rejects.

*(The former sub-question 2 — precise kind-checking rules for impl targets, including the fully-applied HK slot-2 case `(Functor (Option Int))` and the under-applied conventional target `(impl Display Option)` — is settled: see the impl-target kind-matching table in [§7.3.5](#735-kind-checking-of-impl-targets). The former sub-question 3 — whether a higher-kinded impl's slot 1 is verbatim-as-declared or inferable — is settled too: its head shape and constructor-variable binder are echoed, while its trait name is an ordinary bare-or-qualified reference; a conventional slot 1 is likewise a bare-or-qualified trait reference. See [§7.3](#73-trait-implementation), “Slot 1 is fixed by identity and shape, not inferable.” No sub-question of §7.3.6 remains open.)*

## 7.4 Method Resolution (Static Dispatch) [Tested tests/spec_05_definitions::deftrait_impl_and_dispatch]

ALL trait method calls MUST be resolved at compile time. There is no runtime dispatch mechanism. Every call to a trait method resolves to a specific implementation based on the concrete type at the call site.

### 7.4.1 Resolution Process

After ordinary name and type constraints select a trait method declaration under §8.6.5, the typechecker resolves its implementation as follows:

1. Obtain the selected method's canonical identity and polymorphic type from its trait declaration.
2. Instantiate the scheme with fresh type variables.
3. Infer the types of the call's arguments and unify with the instantiated parameter types.
4. Record a **pending resolution**: the call site, method name, and the (possibly still-unresolved) dispatch type.
5. After all expressions in the compilation unit are type-checked, apply the final substitution to resolve the dispatch type to a concrete type.
6. Look up the matching impl for the concrete dispatch type and record the resolved mangled name.

**A method reference suffices for dispatch (§7.11.2). [S113]** The method looked up in step 1 need only be *in scope* — its trait need not separately be in scope. Resolution roots at the method's fully-qualified home, and the impl for the resolved dispatch type (step 6) is found there by keyed lookup on the method's identity and the concrete type (impl coherence is global, §7.11.2 edge (a)). Where an impl for the concrete dispatch type cannot be found or is ambiguous, the diagnostic MUST name the owning trait even when that trait is not in the current module's scope (§7.11.2 edge (c)).

### 7.4.2 Name Mangling

Each resolved trait method call maps to a **trait-qualified** mangled name of the form `Trait.method$Type`. The trait name prefix ensures no collisions when different traits define the same method name (e.g., `Text.render$Int` vs `Debug.render$Int` for the locally declared traits in §7.4.2a).

**Example:** Given traits like those in Section 7.7, typical mangled names would be:

| Call | Mangled Name |
|---|---|
| `(show 42)` | `Display.show$Int` |
| `(show true)` | `Display.show$Bool` |
| `(show 3.14)` | `Display.show$Float` |
| `(+ 1 2)` | `Num.+$Int` |
| `(+ 1.0 2.0)` | `Num.+$Float` |
| `(= 1 1)` | `Eq.=$Int` |
| `(< 3 4)` | `Ord.<$Int` |
| `(fmap inc (Some 5))` | `Functor.fmap$Option` |
| `(fmap inc (list 1 2 3))` | `Functor.fmap$List` |
| `(show (Some 42))` | `Display.show$Option$Int` |

For HKT methods, the mangled name uses the bare constructor name (e.g., `Functor.fmap$Option`), not the fully applied type.

For polymorphic impl specializations, the mangled name includes the concrete inner types (e.g., `Display.show$Option$Int`).

### 7.4.2a Same-Named Methods and Disambiguation [Uncovered S122 — partial: `Trait.method` call tests/spec_07_traits::trait_qualified_method_call_dispatches, tests/spec_07_traits::trait_method_bare_call_and_qualified_value_dispatch, tests/spec_05_definitions::impl_method_named_like_field_accessor_bare_call_is_ambiguous_neg, crates/cranelisp-typecheck/src/traits/dispatch/tests.rs::trait_qualified_primitive_operator_collapses_to_builtin, tests/spec_07_traits::trait_qualified_nullary_return_dispatch_unpinned_is_ambiguous_neg, tests/spec_07_traits::trait_qualified_nullary_return_dispatch_pinned_dispatches; imported-trait dotted access tests/spec_08_modules::imported_trait_dotted_method_resolves_via_import_and_prelude_reexport, crates/cranelisp-typecheck/src/traits/dispatch/tests.rs::dotted_trait_method_dispatches_through_imported_trait_head; selection and ambiguity among same-named methods of different traits remain untested, including this section's `Text.render`/`Debug.render` example and its ambiguous bare `(render 1)`, and dispatch-index selection (design/typecheck/traits.md §11, the bare-name dispatch-index scan)]

Different traits MAY define methods with the same name, and multiple such methods MAY be visible under one unqualified spelling. Ordinary argument, result, annotation, and surrounding expected-type constraints select the declaration when exactly one candidate remains (§8.6.5). If several same-named methods remain compatible, the use is ambiguous and MUST be qualified.

**Disambiguation syntax:** Use `Trait.method` to specify which trait's method to call. For example, given these locally declared traits and implementations:

```clojure
(deftrait Text (render [x] String))
(deftrait Debug (render [x] String))
(impl Text Int (defn render [x] "integer"))
(impl Debug Int (defn render [x] "Int"))

(Text.render 1)   ; → "integer"
(Debug.render 1)  ; → "Int"
```

Both methods are compatible with `(render 1)`, so that bare use requires qualification; merely making both declarations visible is permitted.

### 7.4.3 Impl Search Order

When resolving a method call on a given type, the implementation MUST search in the following order:

1. **Concrete impls**: An exact match for the fully applied type (e.g., `impl Display (Option Int)`).
2. **Bare impls**: A match for the outer type constructor (e.g., `impl Functor Option` for any `(Option a)`).
3. **Polymorphic impls**: A match where the type structure matches and all constraints are satisfied (e.g., `impl Display (Option :Display a)` matches `(Option Int)` because `Int` has a Display impl).

The first matching impl is used. If no impl matches, a compile-time error MUST be reported.

### 7.4.4 Resolution Ordering

Resolution happens in phases after type inference, in a specific order:

1. **Constrained function detection**: Identify functions that use trait methods on unresolved type variables (see 7.8).
2. **First method resolution pass**: Resolve trait methods where types are concrete. When the dispatch type is still a type variable with multiple candidate impls, defer resolution and record a constraint.
3. **Overload dispatch**: Resolve multi-signature function calls using concrete parameter types.
4. **Second method resolution pass**: Resolve remaining methods, including those whose types became concrete after overload resolution.

This ordering is critical. Method resolution must accommodate the possibility that some types are not yet concrete during early passes.

<a id="75-operators-as-trait-methods"></a>

## 7.5 Operators as Trait Methods (Library Choice) [Tested+Neg tests/spec_05_definitions::deftrait_impl_and_dispatch, tests/spec_07_traits::operator_plus_int, tests/spec_07_traits::operator_plus_float, tests/spec_07_traits::s126_operator_global_direct_call_control, tests/spec_07_traits::s126_operator_global_value_run_calls_own_body, tests/spec_07_traits::s126_operator_global_value_link_calls_own_body, tests/spec_07_traits::s126_operator_global_value_repl_calls_own_body, tests/spec_07_traits::s126_operator_global_value_all_ten_spellings_call_own_body, tests/spec_07_traits::s126_operator_global_string_value_calls_own_body, tests/spec_07_traits::s126_operator_global_plus_spelling_control — an operator-spelled trait method dispatches per type as any method does; an operator-spelled global resolves to its own body in call and value position, in every mode, for all ten spellings and a `String` signature, and no primitive is substituted. The `Num` example is non-normative and not graded]

Operator symbols (§1.4.2) are ordinary symbols. The language does not prescribe how a library or developer uses them, whether as trait methods, plain functions or other bindings. `(+ 1 2)` is an ordinary function application whose callee is the binding resolved for `+`. An operator-spelled global resolves like any other global in both call and value positions; its spelling does not cause substitution of a primitive. When defined as a trait method, it dispatches like any other trait method.

**Example (non-normative):** The symbols `+`, `-` and `*` could be methods of a trait `Num`, resolved at compile time:

| Operator | Trait | Signature |
|---|---|---|
| `+` | `Num` | `self -> self -> self` |
| `-` | `Num` | `self -> self -> self` |
| `*` | `Num` | `self -> self -> self` |

```clojure
(+ 1 2)       ; → 3    (resolved to +$Int)
(* 3.0 4.0)   ; → 12.0 (resolved to *$Float)
```

## 7.6 Operators as First-Class Values [Tested+Neg tests/spec_07_traits::operator_as_first_class_value, tests/spec_07_traits::s126_operator_global_value_all_ten_spellings_call_own_body, tests/spec_07_traits::s126_operator_global_string_value_calls_own_body — a trait operator bound as a value dispatches; an operator-named global bound as a value calls its own body, never a substituted primitive]

Operator symbols follow the first-class value rules of the bindings they name. Trait methods MAY be bound to variables and passed as arguments to higher-order functions, regardless of their spelling.

For example, if a library defines `+` and `<` as trait methods:

```clojure
(let [f +] (f 1 2))           ; → 3
(let [cmp <] (cmp 3 4))       ; → true
```

When a trait method is used as a value rather than called directly, the implementation MUST wrap it in a closure-compatible representation. The resulting closure captures no environment but carries a code pointer to a wrapper function that dispatches to the correct implementation.

Note: When a trait method is used as a value, it retains its fully polymorphic trait method type. For example, if a library defines `+` as a method of `Num` with type `Num a => a -> a -> a`, that is its type in value position. The concrete dispatch type is determined at the point where the closure is actually called.

## 7.7 Standard Library Traits (Non-Normative) [Uncovered S123 — partial: each subsection's `true`-valued examples are asserted on the suite's test prelude; §7.7.1's `(* 3.0 4.0)`, the `false`-valued examples of §7.7.2 and §7.7.3, and the `Bool` and `String` rows of §7.7.4 have no cell. §7.7.2 to §7.7.4 are cited from this heading: tests/stdlib_trait_impls::stdlib_eq_int_inline_path, tests/stdlib_trait_impls::stdlib_eq_float_inline_path, tests/stdlib_trait_impls::stdlib_ord_int_inline_path, tests/stdlib_trait_impls::stdlib_ord_float_inline_path, tests/stdlib_trait_impls::stdlib_display_int_inline_path, tests/stdlib_trait_impls::stdlib_display_float_inline_path]

This section is **non-normative**. The traits below (Num, Eq, Ord, Display, Functor) are not language primitives — they are ordinary `deftrait` declarations defined in the standard library's core modules. They appear here as illustrative examples of the trait mechanism defined in §§7.1–7.6. The authoritative home for these definitions is the standard library itself (e.g., `core/numerics`, `core/formats`); the REPL displays them under their stdlib-qualified names (e.g., `core.numerics/+`), not as builtins.

These declarations, their primitive-type implementations and their methods
belong to the library. None is compiler-seeded or required in the prelude.
Primitive operations support user-written implementations. The compiler's
canonical value renderer (§12.9) does not depend on a `Display` implementation.
The illustrated `Functor` instances are ordinary implementations on ADTs;
`Seq` uses a thunk field for its tail (§4.11).

### 7.7.1 Num [S126 — partial: `+` on `Int` and `Float` on the suite's test prelude, tests/stdlib_trait_impls::stdlib_num_int_inline_path, tests/stdlib_trait_impls::stdlib_num_float_inline_path; `-` and `*` on `Int` on the reference library, through its self-tests run by tests/stdlib_conformance::s124_stdlib_selftests_num (a maintenance check). `-` and `*` on `Float`, including the `(* 3.0 4.0)` example, have no cell. No overflow behaviour is claimed, so none is graded; the primitives' arithmetic is graded under §12.7.3]

For example, a library could define `Num` with the methods `+`, `-` and `*`.

**Declaration:**

```clojure
(deftrait Num "Numeric arithmetic operations"
  (+ "Add two values" [a b] self)
  (- "Subtract two values" [a b] self)
  (* "Multiply two values" [a b] self))
```

**Illustrative implementations:** A library could implement this trait for
`Int` and `Float`. These declarations and implementations are library choices,
not language requirements (§8.8.3).

**Semantics:**

How a standard library's `Num` implementation for `Int` treats overflow and other arithmetic failures is that library's choice. The language's arithmetic rules govern the primitives; see [§12.7.3](12-runtime.md#1273-arithmetic-policy).

| Trait | Type | Operations |
|---|---|---|
| `Num` | `Int`, `Float` | `+`, `-`, `*` |

**Example:**

```clojure
(+ 1 2)       ; → 3
(- 10 3)      ; → 7
(* 3.0 4.0)   ; → 12.0
```

### 7.7.2 Eq

Equality comparison.

**Declaration:**

```clojure
(deftrait Eq "Equality comparison"
  (= "Test equality" [a b] Bool))
```

**Typical implementations:** A standard library typically provides `Eq` implementations for `Int` and `Float`.

**Semantics:**

| Type | `=` |
|---|---|
| `Int` | Bitwise equality of 64-bit integers |
| `Float` | IEEE 754 equality (`NaN /= NaN`) |

**Example:**

```clojure
(= 1 1)       ; → true
(= 1 2)       ; → false
(= 1.0 1.0)   ; → true
```

### 7.7.3 Ord

Ordering comparisons.

**Declaration:**

```clojure
(deftrait Ord "Ordering comparisons"
  (< "Test less-than" [a b] Bool)
  (> "Test greater-than" [a b] Bool)
  (<= "Test less-than-or-equal" [a b] (not (> a b)))
  (>= "Test greater-than-or-equal" [a b] (not (< a b))))
```

**Typical implementations:** A standard library typically provides `Ord` implementations for `Int` and `Float`.

**Semantics:**

| Type | Ordering |
|---|---|
| `Int` | Signed integer comparison |
| `Float` | IEEE 754 ordered comparison |

**Example:**

```clojure
(< 1 2)       ; → true
(> 5 3)       ; → true
(<= 4.0 4.0)  ; → true
(>= 3 5)      ; → false
```

### 7.7.4 Display

String conversion for human-readable output.

**Declaration:**

```clojure
(deftrait Display "Convert to string representation"
  (show "Convert value to string" [x] String))
```

**Typical implementations:** A standard library typically provides `Display` implementations for `Int`, `Float`, `Bool`, and `String`.

**Semantics:**

| Type | `show` result |
|---|---|
| `Int` | Decimal string representation (e.g., `"42"`, `"-7"`) |
| `Float` | Decimal string representation (e.g., `"3.14"`, `"-0.5"`) |
| `Bool` | `"true"` or `"false"` |
| `String` | The string itself (identity) |

**Example:**

```clojure
(show 42)       ; → "42"
(show true)     ; → "true"
(show "hello")  ; → "hello"
(show 3.14)     ; → "3.14"
```

### 7.7.5 Functor [Tested tests/spec_07_traits::hkt_deftrait_declaration_with_type_constructor_parameter_succeeds]

Maps a function over a type constructor. This is a higher-kinded trait (see 7.2).

**Declaration:**

```clojure
(deftrait (Functor f) "Mappable container"
  (fmap "Apply function to values inside container"
    [:(Fn [a] b) func :(f a) x] (f b)))
```

**Typical implementations:** A standard library typically provides `Functor` implementations for `Option`, `List`, and `Seq`.

**Type:** `fmap :: (a -> b) -> f a -> f b`

**Semantics:** `fmap` applies a function to every element inside a container, preserving the container's structure.

| Type | `fmap` behavior |
|---|---|
| `Option` | Applies function to the value inside `Some`; `None` maps to `None` |
| `List` | Applies function to every element, producing a new list |
| `Seq` | Applies function lazily to each element of the lazy sequence |

**Example:**

```clojure
(fmap inc (Some 5))                     ; → (Some 6)
(fmap inc None)                         ; → None
(fmap inc (list 1 2 3))                 ; → (list 2 3 4)
(fmap (fn [x] (* x 2)) (Some 3))       ; → (Some 6)
```

**Functor laws:** Implementations SHOULD satisfy the functor laws, though these are not enforced by the compiler:

1. **Identity**: `(fmap identity x)` is equivalent to `x`
2. **Composition**: `(fmap (comp g f) x)` is equivalent to `(fmap g (fmap f x))`

## 7.8 Constrained Polymorphism Interaction [Tested tests/spec_07_traits::constrained_polymorphism_int_then_float]

When a trait method is called on a type that is still an unresolved type variable during inference, and multiple implementations exist for that trait, the enclosing function becomes a **constrained polymorphic function**. Rather than producing a type error, the type variable acquires a trait constraint.

```clojure
(defn add [x y] (+ x y))
;; add :: (fn [:Num a a] a)
```

The function `add` uses `+` (a `Num` method) on unresolved type variables. Since both `Int` and `Float` have `Num` implementations, the typechecker cannot resolve the call statically. Instead, `add` is typed as `(fn [:Num a a] a)` -- polymorphic with a `Num` constraint on `a`.

### 7.8.1 Monomorphisation

Constrained polymorphic functions are monomorphised at call sites. Each call with concrete argument types generates a specialization:

```clojure
(add 1 2)       ; generates add$Int+Int, uses +$Int
(add 1.0 2.0)   ; generates add$Float+Float, uses +$Float
```

Each specialization resolves its deferred trait method calls with the concrete types. The same `+` call in the function body resolves to `+$Int` in one specialization and `+$Float` in another.

See section 3 (Type System) for full details on constrained polymorphism and monomorphisation.

### 7.8.2 Explicit Constraints

Constraints MAY be annotated explicitly on parameters using the `:TraitName param` syntax:

```clojure
(defn add [:Num x :Num y] (+ x y))
```

Explicit annotations and inferred constraints produce identical results. Explicit annotations serve as documentation and MAY help produce clearer error messages.

### 7.8.3 Limitations

- Constrained polymorphic functions MUST NOT be used as first-class values. `(let [f add] ...)` where `add` is constrained polymorphic produces a compile-time error -- the concrete type must be known at the call site.
- HKT trait methods are NOT constrained polymorphic functions. They dispatch through the trait resolution mechanism, not through monomorphisation. Writing a generic function like `(defn map-inc [xs] (fmap inc xs))` that is polymorphic over all Functors is not supported.

## 7.9 User-Defined Traits [Tested tests/spec_07_traits::user_trait_simple — S124 re-judgment: retains with spelling limit (evidence delta §14.14, row 32)]

Users MAY define their own traits using the same `deftrait` and `impl` forms. User-defined traits are first-class citizens of the trait system and participate in the same dispatch mechanism as library traits.

### 7.9.1 Declaration and Implementation

```clojure
(deftrait Describable "Types that can describe themselves"
  (describe "Return a human-readable description" [x] String))

(impl Describable Int
  (defn describe [x]
    (show x)))

(impl Describable Bool
  (defn describe [x]
    (if x "yes" "no")))
```

### 7.9.2 Usage

User trait methods are called with the same syntax as any function:

```clojure
(describe 42)       ; → "42"  (resolved to describe$Int)
(describe true)     ; → "yes" (resolved to describe$Bool)
```

### 7.9.3 Polymorphic ADT Implementations

User traits MAY have polymorphic implementations for algebraic data types, using the same constraint syntax as library traits:

```clojure
(deftrait Describable
  (describe [x] String))

(impl Describable (Option :Describable a)
  (defn describe [self]
    (match self
      [None "nothing"
       (Some x) (describe x)])))
```

## 7.10 REPL Introspection [Tested tests/spec_07_traits::deftrait_display_shows_classification]

Implementations that provide a REPL SHOULD support introspection of traits, methods, and operators.

### 7.10.1 Trait Descriptions

Entering a trait name at the REPL SHOULD display its declaration:

```
cranelisp> Display
Display :: trait (show :: (fn [a] String))
```

HKT trait declarations display with their type parameters:

```
cranelisp> Functor
Functor :: (deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))
```

### 7.10.2 Method Descriptions

Entering a trait method name SHOULD display its polymorphic type with trait qualification:

```
cranelisp> show
show :: Display a => (fn [a] String)

cranelisp> +
+ :: Num a => (fn [a a] a)

cranelisp> =
= :: Eq a => (fn [a a] Bool)

cranelisp> <
< :: Ord a => (fn [a a] Bool)

cranelisp> fmap
Functor.fmap :: (Fn [(Fn [a] b) (:Functor f a)] (f b))
```

## 7.11 Scope and Visibility [Tested tests/spec_07_traits::trait_deftrait_impl_in_child_module_imported_dispatch_from_parent]

Trait declarations and implementations participate in the module system (see section 8).

- A `deftrait` form registers the trait and all its method names in the declaring module.
- An `impl` form's method implementations are visible per the rule in [§5.11.1](05-definitions.md#5111-impl-visibility--transitive-import-closure) (visibility = reachability of the trait + type names). Where the implementation internally records the impl entry — which module's symbol table holds it — is **implementation-defined**, not pinned by this spec.
- Trait methods are accessible via import like any other symbol. Importing a method **without** its trait is sufficient to dispatch it — see [§7.11.2](#7112-method-import-dispatch--a-method-reference-suffices).
- Method names from different traits MAY share an unqualified spelling. Importing or otherwise exposing both is permitted; each use resolves under §8.6.5. [Uncovered S121]

Same-named trait methods are selected explicitly with `Trait.method` (§7.4.2a;
§8.5.2). A bare method name is valid when ordinary constraints leave one
candidate; otherwise the compiler reports the surviving canonical alternatives
and the caller uses a form such as `Display.show` or `Debug.show`.

### 7.11.1 Impl Visibility — Transitive Import Closure [S66]

`impl` has no private variant. A trait implementation declared in module L is visible at any call site in module N where **both** the trait and the type are reachable from N through the transitive closure of N's `import` declarations. N does not need to import L directly; the impl follows the trait and type wherever those names propagate (via re-export chains, glob imports, etc.).

This rule has three consequences for trait method resolution (see §7.4):

1. **Impl discovery is bounded by the import graph, not the universe of compiled modules.** When the typechecker resolves a trait method call, it looks for impls only among modules reachable from the current module's import closure.
2. **Re-exporting a trait or type implicitly re-exports its impls.** See [§8.4.8](08-modules.md#848-implicit-impl-re-export). Authors do not — and cannot — enumerate impls in `export` lists.
3. **Impl visibility is determined by the visibility of the trait + type pair.** An impl becomes invisible from a module only when at least one of the trait or the type is unreachable. Private declarations (`deftrait-`, `deftype-`) bound impl reach the same way they bound name reach.

The full normative statement and worked example live in [§5.11.1](05-definitions.md#5111-impl-visibility--transitive-import-closure). The lookup mechanism (pre-computed index vs. on-demand walk) is implementation-defined.

### 7.11.2 Method-Import Dispatch — a method reference suffices [S113]

**Settled 2026-07-19 (user ruling).** A trait method is dispatchable whenever the **method** is in scope: **importing a trait method without importing its trait is sufficient for dispatch.** A call `(m …)` — or a return-type-dispatched `(m)`, §7.1.1 — resolves and compiles when `m` resolves to a trait-method reference, whether `m` entered scope by importing its **trait** (a `deftrait`/`import` of the trait registers all the trait's method names, §7.1/§7.11) or by importing the **method binding directly** (`(import [home [m]])`). The trait *name* need not separately be in scope.

The reason is identity, not search. A method reference carries the method's **fully-qualified identity**, which names the one trait that declares it and hence that trait's **canonical (home) module**. Resolution roots at that home — a bounded keyed-lookup chain, never a scan (consistent with the resolve-once principle) — where the trait's impls are found by key on the method's identity together with the concrete dispatch type (§7.4). Reaching the method therefore reaches everything dispatch needs.

The following edge cells are normative [Uncovered S121]:

**(a) Impl coherence is global.** Dispatch never depends on an impl being *separately* visible at the call site. Once the method is in scope and the dispatch type is concrete, the matching impl is found by keyed lookup on (method identity, dispatch type); the impl's declaring module need not be named at the call site, and the trait name need not be in scope. (This refines §5.11.1/§7.11.1: a method reference is itself a sufficient trait-side entry point — it brings the trait's canonical home, where impl reach is anchored, into the current module's import closure — so the "reach the trait" leg of the visibility rule is satisfied by reaching *any of its methods*.)

**(b) Two same-named method imports form a candidate set.** Importing a method named `m` from two different modules — two different traits' `m` — is permitted on the same terms as any other distinct canonical declarations (§8.6.4). Each bare use may resolve by ordinary type constraints; a use compatible with both methods MUST qualify the intended trait or canonical home (§8.6.5). Import order never selects a method.

**(c) Diagnostics name the owning trait even when the trait is not in scope.** A resolution or dispatch error on `m` — no impl for the concrete dispatch type, ambiguity, and so on — MUST name the **owning trait** (`m` belongs to trait `T`), even though `T` was never brought into the module's scope. The method's identity is known at the point of error, so the diagnostic MUST surface the trait it belongs to.

**(d) Declaring an impl still requires a resolvable trait reference.** This
ruling governs **dispatch**, not **declaration**. Writing `(impl T Type …)` —
or the higher-kinded form — requires slot 1 to resolve the trait at the impl
site (§7.3, §7.3.5 step 1). Importing only a *method* of `T` does not make the
bare reference `T` resolve and is therefore not sufficient for that spelling.
A module-qualified slot-1 reference such as `home/T` is independently
self-sufficient under §8.5 and needs no bare trait import. Declaration reaches
the trait reference; dispatch reaches the method reference.

**(e) The nullary return-type-dispatched method-only-import cell must accept and compile.** A **return-type-dispatched** method (empty parameter list, `self` in return position, §7.1.1) imported **without** its trait and used at a resolving site (`:Int (zed)`, §3.3.3) MUST typecheck **and** compile to a working call — this closes S112 defect D2 on the **accept** side (the earlier codegen leak on this cell was a compiler bug, not a language rejection; cf. the §7.1.1 note on defect 0628). By the same ruling the **unary** method-only-import case **inverts to accept**: a unary method imported without its trait — previously reported as "no impl in scope" because the trait was absent — dispatches on its argument's concrete type exactly as it would had the trait itself been imported.

## 7.12 Restrictions and Future Extensions [S124 — rollup; was Tested (evidence delta §14.14, row 33)]

### 7.12.1 Current Restrictions

- **No default methods on HKT traits.** Higher-kinded traits (those with type constructor parameters) do not support default method implementations.
- **Deriving is library code.** The illustrative `derive` macro is described non-normatively in §7.13; it does not restrict which traits user macros can derive.
- **No supertraits.** A trait cannot require that implementing types also implement another trait (e.g., `Ord` cannot require `Eq`). This stays true in the presence of default methods: a constraint induced by a **default body** belongs to that **method**, not to the trait, and is owed only by an impl that actually instantiates the default — an impl that overrides the method owes nothing (§7.1.5, *Constraints induced by a default body are per-impl*). No trait-level obligation is ever created. [S115]
- **No orphan rules.** There are no restrictions on which module may define an impl for a given trait-type pair.
- **No multi-parameter type classes.** Traits are parameterized over a single type (or single type constructor for HKT).
- **No associated types.** Traits cannot declare type members.
- **No marker traits.** A zero-method trait is not specified; every trait declares at least one method signature, and each method must mention the implementing type (see the parked-boundary note in [§7.1.1](#711-the-self-type)).

### 7.12.2 Future Extensions

These are non-normative future directions, not present requirements. The existing
language is to be stabilized before expanding to multi-parameter traits;
§7.12.1's single-parameter restriction stands.

| Feature | Description |
|---|---|
| Result-directed HKT dispatch | Select an implementation from the result constructor, allowing methods with no constructor-bearing parameter; a future direction only, not current method admission (§7.2.2) |
| Default methods on HKT traits | Extend default implementations to higher-kinded traits |
| Deriving additional traits | Extend `derive` beyond `Eq`, `Ord`, `Display` |
| Supertraits | Declare that one trait requires another (e.g., `Ord` requires `Eq`) |
| Monad / Applicative | HKT traits for monadic sequencing and applicative composition |
| Multi-parameter traits | Traits such as `(Indexed c a)` parameterized over container and element type; future collection abstraction (Appendix C §C.2.4) |
| HKT over arity-2 constructors | Traits like `(deftrait (Bifunctor f) ...)` for arity-2 constructors |
| Trait-dispatched collection verbs | A unified `Functor`/`Foldable`-style abstraction owning bare `map`/`filter`/`reduce`/`count`/`get`/`conj`/`assoc` and `first`/`rest` as single overload-unified entry points across `List`/`Vec`/`Seq`. A standard library reserves these bare names so an interim curated surface stays forward-compatible — see the non-normative naming reservation in [§11.4a](11-stdlib.md#114a-curated-collection-verb-naming-reservation-non-normative). |

## 7.13 Deriving [S124 — library illustration; was S21 (evidence delta §14.14, row 34)]

The `derive` macro automatically generates trait implementations for user-defined algebraic data types by structural recursion over constructors. This subsection is a non-normative library illustration, not a language requirement. A user or library supplies the macro and its helper macros using §9; no particular set of derivable traits is required.

### 7.13.1 Syntax

```
(derive [Trait1 Trait2 ...] deftype-form)
```

The first argument is a bracket list of trait names to derive. The second argument is the complete `deftype` form (which is also emitted, so `derive` replaces the standalone `deftype`).

```clojure
(derive [Eq Ord Display]
  (deftype Color Red Green Blue))

(derive [Eq Display]
  (deftype (Option a) None (Some [:a val])))
```

### 7.13.2 Supported Traits

| Trait | Generated method(s) | Algorithm |
|---|---|---|
| `Eq` | `=` | Structural equality: match on constructor tag, then recursively compare all fields with `=`. Nullary constructors compare by identity. Different constructors return `false`. |
| `Ord` | `<`, `>` | Constructor ordering follows definition order (earlier constructors are "less than" later ones). For same-constructor comparison: lexicographic field comparison using `<` and `=`. `>` is derived as `(< b a)`. Default methods provide `<=` and `>=`. |
| `Display` | `show` | Nullary constructors produce their name as a string. Data constructors produce `"Name(field1 field2 ...)"` where each field is rendered via `show`. |

### 7.13.3 Polymorphic Types

For polymorphic types, `derive` propagates trait constraints to type parameters that appear in constructor fields. Only parameters used in field positions receive constraints:

```clojure
(derive [Eq Display]
  (deftype (Pair a b) (MkPair [:a first :b second])))
;; Generates:
;;   (impl Eq (Pair :Eq a :Eq b) ...)
;;   (impl Display (Pair :Display a :Display b) ...)
```

Parameters that do not appear in any field position (phantom types) receive no constraint.

### 7.13.4 Expansion

`derive` expands via the `begin` multi-form mechanism. The expansion output contains the original `deftype` form followed by one `impl` block per requested trait. Each `impl` is generated by a per-trait helper macro (`derive-Eq`, `derive-Ord`, `derive-Display`) that introspects the `deftype` S-expression at compile time.

### 7.13.5 Restrictions

- Only `Eq`, `Ord`, and `Display` are supported. Requesting an unsupported trait name generates a macro with that name (e.g. `derive-Foo`) which will fail at expansion time.
- Nested constructor patterns are not supported in the generated `match` arms — each field is compared or shown via a function call (`=`, `<`, `show`), which requires that field types have the appropriate trait implementation.
- `derive` MUST appear in place of the `deftype` it wraps — the `deftype` form is included in the expansion output.
