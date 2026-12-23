# 7. Traits
<!-- coverage: [S21] -->

This section defines the trait system of Cranelisp -- the mechanism for ad-hoc polymorphism. Traits declare method signatures parameterized over a type (or type constructor). Implementations provide concrete method bodies for specific types. All trait method calls are resolved at compile time via static dispatch.

## 7.1 Trait Declaration
<!-- coverage: [Tested+Neg tests/spec_07_traits::deftrait_declaration_succeeds, tests/nondispatchable_trait_method_0709::nondispatchable_method_rejected_at_declaration_with_occurrence_reason; the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_declaration_accepted] -->

A trait declares one or more method signatures parameterized over an implementing type.

```ebnf
trait_decl     = '(' 'deftrait' trait_head docstring? method_sig+ ')'
trait_head     = trait_name                  (* simple trait *)
               | '(' trait_name con_var ')'  (* higher-kinded trait, see 7.2 *)
               | '(' trait_name '[' type_var ']' ')' (* conventional trait with impl-fixed variable *)
trait_name     = uppercase_symbol
method_sig     = '(' method_name docstring? '[' param* ']' ( type_expr | expr ) ')'
param          = ':' type_expr symbol | symbol
method_name    = symbol
```

The `deftrait` form introduces a named trait with one or more method signatures. All methods use named parameters in square brackets. Each method's result MUST be determined at the trait declaration under §7.1.5. [Tested+Neg tests/repl_redefinition::s130_dt1_undetermined_default_is_refused_before_publication, tests/repl_redefinition::s130_dt1_annotations_repair_and_failed_clusters_publish_nothing, tests/repl_redefinition::s130_dt1_free_parts_and_unbroken_default_cycles_are_refused]

**One production, one trailing element. [S115]** A method signature has **exactly one** element after the parameter bracket, and that element decides what kind of method it is:

- a **type expression** (a type name and nothing else — **no** leading `:`) ⇒ the method is **required**, and every `impl` of the trait MUST define it;
- any **other expression** ⇒ the method is a **default method**, and that expression is its body (§7.1.5).

There is **no** three-element `[params] ret_type body` form: writing a *type* in the trailing slot **is** saying "no implementation here." A default method's type is **inferred in the context of its parameters**, exactly as any expression's type is inferred; to pin it, annotate the body with the ordinary optional `:Type` annotation that any expression may carry — `(<= [a b] :Bool (not (> a b)))`. (User ruling 2026-07-21: *types are inferred; annotations add constraints* — a trait constraint, or the pinning of a single type. There is no special return-type slot for a form that has a body.)

The parameter list is `param*` in **both** cases: a default method MAY take zero parameters (`(greet [] "hi")`), just as a return-type-dispatched required method may (`(zed [] self)`, §7.1.1). *The grammar does not forbid what the type rules already govern* — whether a nullary method is dispatchable is settled by the occurrence rule in §7.1.1, not by an arity restriction in the grammar.

**The trait head is a binder. [S113]** `trait_name` binds a **new** trait name into the current module, so it MUST be a **bare (unqualified) uppercase symbol** ([§5](05-definitions.md#5-definitions), *Declaration heads are binders*). A **qualified** head — `(deftrait (fmt/Foo f) …)` or `(deftrait fmt/Foo …)` — is a **compile-time error** (user ruling 2026-07-18); there is no mechanism for declaring a trait into another module. A **dotted** head (`(deftrait A.Foo …)`) is likewise a compile-time error, and so is a dotted or qualified **con_var** — `.` is type/trait qualification syntax, never a binder (user ruling 2026-07-21; §5, *Binder positions*). [S115]

**Declaration heads distinguish variable roles. [S127]**

- A bare head `(deftrait X …)` declares a conventional trait of kind `*`.
  The implementing type is `self` (§7.1.1).
- `(deftrait (X f) …)` declares a higher-kinded trait. Its constructor variable
  `f` MUST be applied somewhere in the method signatures; usage determines its
  kind (§7.2.1). An unapplied constructor variable is malformed, so
  `(deftrait (Sizeable a) (size [:a x] Int))` remains rejected.
- `(deftrait (X [a]) …)` declares a conventional trait with one **impl-fixed
  variable**: a type determined by the implementing type's impl, shared by all
  methods. The bracketed binder is a bare lowercase type variable, subject to
  §5's binder rules. It is in scope throughout the trait's signatures and
  default templates. Other signature variables remain method-local and
  caller-chosen. The implementing type remains `self`; `a` is not another
  dispatch input. Multiple impl-fixed binders and mixed constructor/impl-fixed
  heads are not specified by this form.

For example:

```clojure
(deftrait (Lookup [a])
  (contains? [:a needle stack] Bool))
```

Here `stack` is `self`; the impl determines the needle type `a` under §7.3.6.
In contrast, `a` and `b` in `Functor`'s `(f a)` and `(f b)` are caller-chosen
method variables. Brackets distinguish these roles only in declarations;
constraints use ordinary application syntax (§3.9.2).

**Parameters:** Bare parameter names default to the implementing type (`self`). Annotated parameters (`:Type name`) have explicit types. `self` (lowercase) in return type position refers to the implementing type (see §7.1.1).

**How the trailing element is discriminated. [Tested tests/spec_03_types::s124_trait_scalar_qualified_control, tests/spec_03_types::s124_trait_scalar_imported_control — a trailing name that resolves as a type is a return type (green from S127 wave 4; S127 evidence delta §19.22). That one which does not is a default body is observed through S127-Q6's refusal of the undefined name at the declaration: tests/spec_03_types::s124_trait_scalar_unimported_return_refused_at_declaration_neg (green from S127 wave 6; S127 evidence delta §19.40, §19.43). A declared impl-fixed variable is in scope: tests/s127_impl_fixed::impl_fixed_declaration_accepted]** The trailing element is a **return type if and only if it resolves as a type expression** — every name occurring in it is a type, `self`, a type variable in scope (including a declared impl-fixed variable), or the trait's declared constructor variable. Otherwise it is a **body expression** and the method is a default method. The rule is stated in terms of **resolution**, not spelling: there is **no case convention**, no marker token, and no positional count involved. `Bool` resolves as a type, so `(< [a b] Bool)` is required; `not` does not resolve as a type, so `(<= [a b] (not (> a b)))` is a default method.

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

### 7.1.1 The `self` Type
<!-- coverage: [Tested+Neg tests/trait_method_tail_s116.rs::nonnullary_no_self_occurrence_rejected_at_declaration_neg, tests/trait_method_tail_s116.rs::required_method_bare_type_tail_control_green, tests/nondispatchable_trait_method_0709.rs::nondispatchable_method_rejected_at_declaration_with_occurrence_reason, tests/nondispatchable_trait_method_0709.rs::return_dispatch_self_method_control_stays_accepted_green; the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_declaration_accepted] -->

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

**The occurrence rule is broad, not a nullary corner. [S115]** The rule above is scoped by **occurrence**, not by parameter count. A method of a conventional trait that mentions the implementing type **nowhere** MUST be rejected **whatever its arity** — a parameter list that is non-empty does not rescue it if every parameter is annotated with a type other than the implementing type. Thus `(deftrait Convertible (convert [:String s] Int))` is **rejected** on exactly the same ground as `(deftrait Zeroable (zed [] Int))`: neither signature contains a bare parameter, a `:self` annotation, or a `self` return. The diagnostic reason string is **"no occurrence of the implementing type"** (§7.1.1, above). Ruled by the user 2026-07-21.

*Rationale.* `Trait.method` selects a declaration, not an implementation.
An impl-fixed variable does not replace the implementing-type occurrence:
without `self` in an argument or result, no call context can select the impl.

**Method-local and impl-fixed variables. [S127]** A method MAY introduce its
own caller-chosen variables wherever the implementing type also occurs, for
example `(deftrait Mappable (map-val [:(Fn [a] b) f x] self))`.
A variable declared by `(Trait [a])` instead has the trait-wide scope and
impl-fixed meaning specified in §7.1 and §7.3.6. Both conventional head forms
MUST satisfy the same implementing-type occurrence rule. Higher-kinded methods
use their applied constructor variable for dispatch (§7.2).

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

### 7.1.5 Default Method Implementations
<!-- coverage: [S131 — partial: a default that fixes the associated type is refused, red: tests/spec_07_traits::s130_ad1_default_fixing_the_associated_type_is_judged_at_each_impl; an override of a default whose result is the bound's binding, red: tests/spec_07_traits::s130_lo1_override_keeps_the_binding_its_default_returns; otherwise Tested+Neg tests/trait_method_tail_s116.rs::inferred_default_body_is_the_single_tail_and_dispatches, tests/trait_method_tail_s116.rs::annotated_default_body_is_one_structural_tail, tests/trait_method_tail_s116.rs::deleted_return_type_plus_body_spelling_rejected_neg, tests/trait_method_tail_s116.rs::reimpl_default_body_calls_replaced_sibling , tests/spec_07_traits::s124_default_undefined_inherited_reports_name, tests/spec_07_traits::default_body_calls_home_module_function, tests/spec_07_traits::default_body_calls_home_module_overloaded_function, tests/spec_07_traits::default_body_home_overload_does_not_capture_impl_module_name, tests/spec_07_traits::impl_with_no_methods_inherits_every_default, tests/spec_07_traits::impl_with_one_override_inherits_the_rest — S127-Q6, an undefined name in a default body is an error at the declaration: tests/spec_07_traits::s124_default_undefined_refused_at_declaration_repl_neg, tests/spec_07_traits::s124_default_undefined_override_still_refused_neg, tests/spec_07_traits::default_body_helper_defined_later_in_file, tests/spec_07_traits::default_body_helper_defined_in_a_later_turn_refused_repl_neg, tests/spec_07_traits::default_body_name_defined_only_in_the_implementing_module_refused_neg, tests/spec_07_traits::default_body_undefined_name_reported_once_with_many_impls_neg, tests/spec_07_traits::default_body_defined_names_are_not_reported, tests/spec_07_traits::default_body_two_undefined_names_reported_one_at_a_time_neg, tests/spec_07_traits::default_body_calls_an_imported_overloaded_function_qualified_accepted, tests/spec_07_traits::default_body_names_a_missing_member_beside_an_imported_family_refused_neg, tests/spec_07_traits::default_body_pattern_names_an_undefined_constructor_refused_neg, tests/spec_07_traits::default_body_pattern_names_a_defined_constructor_accepted, tests/spec_07_traits::default_body_pattern_names_a_qualified_undefined_constructor_refused_neg, tests/spec_07_traits::impl_after_a_refused_deftrait_turn_reports_the_trait_unknown_repl — reported once, located on the name, with later definitions of the same file counted, imported families and pattern constructors included, and a refused `deftrait` leaving the trait undeclared (green from S127 wave 6; S127 evidence delta §19.40, §19.43, §19.44); the former per-impl template claim requires reassessment under the declaration-time result rule (the accepted `[]` defaults in tests/spec_07_traits::deferred_default_generic_independent_same_cluster and tests/spec_07_traits::deferred_default_generic_independent_later_cluster are no longer conforming acceptance cells), tests/spec_07_traits::deferred_default_generic_decided_later_cluster, tests/spec_07_traits::deferred_default_generic_independent_same_cluster, tests/spec_07_traits::deferred_default_concrete_decided_same_cluster, tests/spec_07_traits::default_result_from_an_overloaded_call_is_typed_by_the_impl_repl with their siblings (green from S127 wave 6; S127 evidence delta §19.49, §19.55, §19.58); a default body's names resolve in the trait's module, for a plain and an overloaded callee, and do not capture the implementing module's own; an `impl` with no method inherits every default (green from S127 wave 4; S127 evidence delta §19.22 to §19.25); each impl's inherited copy of a default calls its own sibling method and keeps its own value representation when two impls in one file inherit it: tests/default_method_impl_order::bool_default_calls_its_sibling_after_parametric_impl, tests/default_method_impl_order::earlier_concrete_default_calls_its_own_sibling_not_the_later_impls, tests/default_method_impl_order::later_concrete_default_calls_its_own_sibling, tests/default_method_impl_order::default_local_type_differs_by_impl, tests/default_method_impl_order::earlier_copy_keeps_scalar_locals_with_constant_siblings, tests/default_method_impl_order::earlier_copy_releases_heap_locals_with_constant_siblings, with the single-copy, other-module and single-impl controls (red first, green from S127 Phase 6b; S127 evidence delta §19.68 to §19.70); Tested+Neg tests/repl_redefinition::s130_dt1_undetermined_default_is_refused_before_publication, tests/repl_redefinition::s130_dt1_annotations_repair_and_failed_clusters_publish_nothing, tests/repl_redefinition::s130_dt1_free_parts_and_unbroken_default_cycles_are_refused, tests/spec_07_traits::s130_ci1_first_impl_matches_the_default_result, tests/spec_07_traits::s130_bd1_bounded_caller_uses_determined_default_result] -->

A method signature whose trailing element is an **ordinary expression** (rather than a type expression, §7.1) is a **default method**, and that expression is its body. [S115]

**The type is inferred; an annotation constrains it.** A default method's type is inferred **in the context of its parameters**, exactly as any expression's type is inferred, subject to the declaration-time result rule below — there is no special return-type slot. Where a specific type is wanted, the body carries the ordinary optional `:Type` annotation that **any** expression may carry ([§3.3.3](03-types.md#333-a-value-position-annotation-is-a-check-or-a-resolution-not-an-abstraction)):

```clojure
(<= "Test less-than-or-equal" [a b] :Bool (not (> a b)))
```

This is the universal annotation mechanism, not a special form of signature. (User ruling 2026-07-21: *types are inferred; annotations add constraints* — trait constraints especially, but also the pinning of a single type.)

> **Example — overriding a default with a fixed result type (non-normative).**
> In `(deftrait Z (zz [self] 7))`, the literal body fixes the result type as
> `Int`. For target `Int`, the instantiated method signature is therefore
> `(Fn [Int] Int)`. Under [§5.4.5](05-definitions.md#545-implementation-semantics),
> which checks method bodies against the instantiated trait signature,
> `(impl Z Int (defn zz [x] "abc"))` fails conformance even when it is the
> first implementation; `(impl Z Int (defn zz [x] 8))` conforms. Overriding
> avoids instantiating the default template and owing its per-impl constraints
> (below); it does not discard this fixed result type. This example does not
> imply that every default can be fully typed before its impl target is known.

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

**A default method is a per-impl template. [Tested+Neg crates/cranelisp-typecheck/src/traits/default_type/tests.rs::df8_no_implementation_is_consulted, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h2_an_inherited_default_that_forces_a_target_variable_is_refused, tests/spec_07_traits::s130_bd1_narrowing_default_fixes_bounded_callers_result, tests/spec_07_traits::s130_ci1_first_impl_matches_the_default_result — a default is checked for each implementation, and an override owes none of its argument requirements]** The default body is **instantiated per impl**, against that impl's target type. An impl that supplies its own definition for the method **never instantiates the template** and owes none of the default body's argument requirements. The declaration-time result check and the undefined-name check below still apply.

**An independently fixed result remains part of the method's promise.** An
override MUST preserve a result type the default fixes independently of
satisfying its argument requirements, even when the default body cannot accept
the impl's target. A generic caller MAY rely on that result without requiring
its argument to satisfy the default body's requirements. For example:

```clojure
(deftrait Z (zz [self] (primitives/add-i64 self 1)))
(impl Z primitives/Bool (defn zz [x] "abc")) ; refused: result must be Int
(impl Z primitives/Bool (defn zz [x] 8))     ; accepted
(defn relay [:Z x] (zz x))                  ; returns Int for every Z
```

The default requires an `Int` argument, but the override does not. Likewise,
if a default calls a method requiring `Display` and declaring a `String`
result, an override for a type without `Display` MUST still return `String`.
[Tested+Neg tests/spec_07_traits::s130_ci1_first_impl_matches_the_default_result, tests/spec_07_traits::s130_bd1_narrowing_default_fixes_bounded_callers_result, crates/cranelisp-typecheck/src/traits/default_type/tests.rs::df1_a_written_method_has_the_type_its_default_fixes]

**Declaration-time result.** A trait declaration MUST determine each method's
result by its declared signature or, for a default without a result annotation,
by inference from its body to a concrete type, the implementing type, a
parameter's type, or a declared parameter of the trait. A default whose result
remains dependent on which implementation of another trait is selected MUST
be refused at the `deftrait`, whether or not that implementation is already
present. Every part of the inferred result MUST be determined by those types;
a fresh free type variable in the result does not satisfy this rule.
[Tested+Neg tests/repl_redefinition::s130_dt1_undetermined_default_is_refused_before_publication, tests/repl_redefinition::s130_dt1_annotations_repair_and_failed_clusters_publish_nothing, tests/repl_redefinition::s130_dt1_free_parts_and_unbroken_default_cycles_are_refused, tests/repl_redefinition::s130_df8_called_default_result_survives_implementation_entry_and_restart, crates/cranelisp-typecheck/src/traits/default_type/determined_tests.rs::rd1_each_default_of_the_verdict_table, crates/cranelisp-typecheck/src/traits/default_type/determined_tests.rs::rd3_a_known_receiver_is_not_read_from_its_implementation]

For an overloaded call in such a default, the result is determined when every
clause that can fit the arguments returns the same type; otherwise the
`deftrait` MUST be refused. A call to a required method of the enclosing trait
has that method's declared result, including the trait's own declared
parameter. Defaults that only call each other and have no independently
determined result MUST be refused at the `deftrait`. A default whose result
retains a free type of its own, as with `[]` or `None`, MUST be refused;
`:(Vec a) []` repairs the result when `a` is fixed by the trait. A default
that returns a part of the implementing type whose type the trait does not
fix, as `(match self [(Bx v) v])` for `(deftype (Box a) (Bx [:a v]))`,
MUST likewise be refused. [Tested+Neg tests/repl_redefinition::s130_dt1_free_parts_and_unbroken_default_cycles_are_refused, tests/repl_redefinition::s130_dt1_annotations_repair_and_failed_clusters_publish_nothing, crates/cranelisp-typecheck/src/traits/default_type/determined_tests.rs::rd2_each_refused_row_with_its_repair, crates/cranelisp-typecheck/src/traits/default_type/determined_tests.rs::rd5_a_cycle_of_defaults]

The declaration-time refusal MUST identify the trait and default method,
locate the undetermined result at the default body, explain what leaves its
type undetermined, and indicate that a body type annotation, using a concrete
type or a declared parameter of the trait, can determine the result. Its
wording is not fixed. [Tested+Neg tests/repl_redefinition::s130_dt1_undetermined_default_is_refused_before_publication, tests/repl_redefinition::s130_dt1_annotations_repair_and_failed_clusters_publish_nothing, tests/repl_redefinition::s130_dt1_free_parts_and_unbroken_default_cycles_are_refused, crates/cranelisp-typecheck/src/traits/default_type/determined_tests.rs::rd8_the_first_default_is_named — located, naming the trait and the default]

For example, these defaults are refused; the result parameter of `E` alone
does not determine a result for `R` or `R1`:

```clojure
(deftrait (E [a]) (el [self] a))
(deftrait R (pr [self] (el 3)))
(deftrait R1 (pr1 [self] (el self)))
```

The declaration of `E` is legal: its required method declares its result as
`E`'s own parameter. The same parameter also determines a default in that
trait, for example `(deftrait (R [a]) (el [self] a) (pr [self] (el self)))`.

A concrete annotation or an annotation using the enclosing trait's declared
parameter repairs the undetermined result:

```clojure
(deftrait R2 (p2 [self] :primitives/String (el 3)))
(deftrait (R4 [a]) (p4 [self] :a (el self)))
```

**Returning the implementing type.** If a default returns `self`, an override
MUST return the implementing type, even when the default body's argument
requirements allow that body to run for only one type. A generic caller MAY
rely on that relationship. [Tested+Neg tests/repl_redefinition::s130_dt1_annotations_repair_and_failed_clusters_publish_nothing, tests/spec_07_traits::s130_ci1_first_impl_matches_the_default_result, crates/cranelisp-typecheck/src/traits/default_type/caller_tests.rs::bc2_a_result_that_is_the_receivers_type — the repairs; an override of a default that returns `self`; the caller by unit]

```clojure
(deftrait Z
  (zz [self] (let [k (primitives/add-i64 self 1)] self)))
(impl Z primitives/Bool (defn zz [x] x)) ; accepted
; (impl Z primitives/Bool (defn zz [x] 5)) ; refused: result must be Bool
(defn relay [:Z x] (zz x)) ; result has the same type as x
```

For a generic impl, the template is type-checked once at the impl's target
type, with its type variables still unknown, under
[§3.5.2](03-types.md#352-two-pass-checking). An overloaded call that cannot
select a clause at that type is refused at the impl; it is not deferred until
a concrete instance is monomorphised (§7.3.3). [Tested+Neg tests/spec_07_traits::generic_impl_default_with_a_type_dependent_family_call_refused_neg, tests/spec_07_traits::generic_impl_written_method_with_a_type_dependent_family_call_refused_neg, tests/spec_07_traits::generic_impl_default_with_pending_family_call_is_instantiated_for_its_caller, tests/spec_07_traits::deferred_default_generic_decided_later_cluster_annotated_result_control — a call that needs the impl's type variable known is refused once, on the call, naming the trait, target and method, for an inherited default and a written method alike; a call that does not is accepted (S127 wave 6; S127 evidence delta §19.60, §19.63; the refusals are asserted, written after the behaviour)]

For a trait with an impl-fixed binder, the template uses the binding shared
by the impl's methods; inherited-default conformance follows §7.3.6. [S127]

An undefined name in a default method body MUST be reported as an error at
the `deftrait` declaration once the trait's module (or REPL turn) completes.
Later definitions in the same file count; a helper defined in a later REPL
turn does not. The error MUST identify the undefined name where it was
written, even if every impl overrides the default. For example,
`(size [self] Int)` without `Int` in scope is a default body under §7.1's
unchanged trailing-element discrimination and produces "undefined name `Int`"
at the declaration. A helper needed by a default at the REPL must be defined
first.

Under the [non-macro cluster atomicity rule in §5.13.2](05-definitions.md#5132-repl-input-boundary-and-begin-clusters), a first `deftrait` refused by this check leaves the trait undeclared.

**Name resolution. [Tested+Neg tests/spec_07_traits::default_body_calls_home_module_function, tests/spec_07_traits::default_body_calls_home_module_overloaded_function, tests/spec_07_traits::default_body_home_function_also_imported, tests/spec_07_traits::default_body_home_function_impl_in_home_module_control, tests/spec_07_traits::default_body_home_overload_does_not_capture_impl_module_name, tests/spec_07_traits::default_body_impl_module_calls_unimported_home_name_neg — a default body's module-scope names resolve in the trait's module, for a plain and an overloaded callee, whatever the implementing module imports; they do not capture the implementing module's own name, and the implementing module does not gain the trait module's (user ruling S127-Q5; S127 evidence delta §19.22, §19.25, §19.39)]** An inherited default body's module-scope references MUST
resolve in the trait's declaring module, using that module's imports and
aliases. Local bindings retain their priority under §8.6.1. Per-impl type
constraints select among the trait module's candidates. The inheriting module
need not import the default's helpers, and its own same-named definitions MUST
NOT capture the default's references.

**Compilation model:** Default bodies are stored as raw S-expressions on the trait declaration. When an `impl` block omits a method that has a default, a `Defn` is synthesized from the default body with the mangled name (e.g. `<=$MyType`). Subject to the name-resolution rule above, the synthesized defn is type-checked and compiled identically to an explicit impl method, with the dispatch parameter's type pre-unified with the impl target type.

#### Constraints induced by a default body are per-impl, not trait-level
<!-- coverage: [S115] -->

A default body MAY use operations that require the implementing type to satisfy some other trait. For example, in

```clojure
(deftrait Loud
  (shout [x] (show x)))       ;; `show` is Display/show — the body needs self : Display
```

the body of `shout` can only be instantiated for a type that implements `Display`.

A default body MAY also require a concrete implementing type: for example,
`(zz [self] (primitives/add-i64 self 1))` can be inherited only at `Int`.
As with the `Display` requirement, another target may implement the trait by
overriding the method, subject to the independently fixed result rule above.
A trait keeps one default body per method.

**That requirement belongs to the default method, not to the trait.** `Loud` does **not** acquire `Display` as an obligation; declaring `Loud` places no constraint on any implementing type. The requirement is discharged only by an impl that **actually instantiates the template**:

| Impl | Outcome |
|---|---|
| `(impl Loud Box)`, where `Box` implements `Display` | Uses the default. **Accepted.** |
| `(impl Loud Widget (defn shout [w] "widget!"))`, `Widget` not `Display` | **Overrides** the method, so the template is never instantiated. **Accepted.** |
| `(impl Loud Widget)`, no override, `Widget` not `Display` | **Error** — and the error is about the **default method**, not about `Loud`. |

**Diagnostic requirement.** The failure in the third row MUST name the **default method** as the thing requiring the constraint (not the trait, and not the impl target in isolation), and MUST offer **both** remedies: implement the required trait for the target type, **or** override the method in the impl. A diagnostic that reports this as "trait `Loud` requires `Display`" is wrong — it describes a supertrait relationship that does not exist (§7.12.1, *No supertraits*).

**Restriction:** Default method implementations are NOT supported on higher-kinded traits. A `deftrait` with type constructor parameters (e.g. `(deftrait (Functor f) ...)`) MUST NOT contain methods with default bodies. Because required-vs-default is discriminated at **resolution** (§7.1), this is checked when the trait's method signatures are resolved, not by the parser. [S115]

### 7.1.4 Type Expressions in Signatures
<!-- coverage: [S131 — partial: the section carried no annotation before S127 and its other text is not assessed; an impl-fixed variable is in scope from the trait head: Tested tests/s127_impl_fixed::impl_fixed_declaration_accepted] -->

Return types and parameter annotations MAY use any valid type expression:

- `self` -- the implementing type (in return type or annotation position)
- Concrete types: `Int`, `Bool`, `String`, `Float`
- Parameterized types: `(Option a)`, `(Option self)`
- Function types: `(Fn [a] b)`
- Type variables: lowercase names like `a`, `b`, including the impl-fixed binder
  in scope from the trait head (§7.1). [S127]

Bare (unannotated) parameter names always have the implementing type. To give a parameter a different type, use a `:Type name` annotation.

An annotated parameter's type is unconstrained — it may be any type expression, including one unrelated to the implementing type. What the signature as a whole MUST still satisfy is §7.1.1's **occurrence** rule: the implementing type must appear **somewhere** — in a bare parameter, a `:self` annotation, or the return type. Annotating *every* parameter with a non-`self` type and returning a non-`self` type leaves nothing to dispatch on, and is rejected (§7.1.1, [S115]).

```clojure
(deftrait Mappable
  (map-val [:(Fn [a] b) f x] self))   ;; f is a function, x is self, returns self

(deftrait Convertible
  (convert [:String s] self))         ;; s is String, not self; returns self
```

In `map-val` the implementing type occurs twice (the bare parameter `x` and the `self` return) and the method also introduces its own type variables `a` and `b` — method-level type variables are permitted wherever the implementing type also occurs. In `convert` the sole parameter is annotated `String`, and the **return** type carries the occurrence; `(convert [:String s] Int)` — annotated parameter *and* concrete return, no `self` anywhere — would be malformed.

### 7.1.6 Trait Declaration Redefinition
<!-- coverage: [Tested+Neg tests/repl_redefinition::retrait_renamed_binder_is_accepted, tests/repl_redefinition::retrait_moved_binder_neg, tests/repl_redefinition::retrait_changed_parameter_or_result_type_neg, tests/repl_redefinition::retrait_docstring_updates_live_documentation, tests/repl_redefinition::retrait_default_body_is_the_template_for_later_impls] -->

A committed trait interface is immutable. A same-name `deftrait` must preserve
the interface defined in REPL §18.6, including the impl-fixed binder
and its relationships to method types, modulo alpha-renaming of bound
variables. [S127] Documentation may change. A same-interface default-body edit
is subject to the loaded-inheritor admission check in REPL §18.6. A successful
edit is a future-realization template change and does not rebuild existing impl
methods. See
[`repl/spec/18-redefinition.md` §18.6](../repl/spec/18-redefinition.md#186-trait-declaration-re-establishment).

## 7.2 Higher-Kinded Traits
<!-- coverage: [Tested+Neg tests/spec_07_traits::hkt_deftrait_declaration_with_type_constructor_parameter_succeeds, tests/spec_07_traits::deftrait_bare_return_convar_never_applied_rejected_neg, tests/spec_07_traits::bare_convar_full_0628_repro_no_leak_and_no_unresolved_var_display_neg; the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_declaration_accepted] -->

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

### 7.2.1 Constructor Variables
<!-- coverage: [S131 — partial: Tested+Neg tests/spec_07_traits::deftrait_bare_return_convar_never_applied_rejected_neg, tests/spec_07_traits::deftrait_bare_arg_convar_never_applied_rejected_neg, tests/spec_07_traits::never_applied_head_declaration_reject_is_mode_uniform_neg, tests/spec_07_traits::trait_head_uppercase_convar_rejected_both_forms_neg; the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_declaration_accepted] [S113 — slash-qualified con_var reject row directed (`(Functor prim/x)` passes the after-slash case check today): plan/s112-0628-ic-wave.md §3.3a TB-26] -->

The lowercase identifier `f` in `(Functor f)` is a **constructor variable** -- it ranges over type constructors that take one or more type arguments. In method signatures, constructor application is written as `(f a)`, meaning "the constructor `f` applied to type `a`".

The arity of a constructor variable is determined by its usage in method signatures. If `f` appears as `(f a)`, it has arity 1 (kind `* -> *`).

**Application determines constructor kind.** The unbracketed head `(Trait f)` requires `f` to be applied at least once; otherwise it is malformed. The bracketed `(Trait [a])` head is conventional and follows §7.1, not this constructor-variable rule. [S127]

### 7.2.2 Method Signatures
<!-- coverage: [Tested+Neg tests/spec_07_traits::s127_hkt_result_only_constructor_neg_run, tests/spec_07_traits::s127_hkt_result_only_constructor_neg_repl, tests/spec_07_traits::s127_hkt_fmap_declaration_control_run, tests/spec_07_traits::s127_hkt_fmap_declaration_control_repl — a method whose constructor variable occurs only in its result is refused at the declaration (S125-Q3); one that takes a constructor-bearing parameter is accepted (green from S127 wave 4; S127 evidence delta §8.3)] -->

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

### 7.2.3 Kind Checking
<!-- coverage: [Tested+Neg tests/spec_07_traits::hkt_impl_on_primitive_type_is_rejected_neg, tests/spec_07_traits::hkt_impl_wrong_arity_pair_rejected_neg, tests/spec_07_traits::impl_hkt_arity_neg_prelude_provided_target_wrong_arity_rejected, tests/spec_07_traits::qualified_hkt_impl_trait_reference_resolves_canonical_home_and_dispatches] -->

An implementation MUST validate that the impl target's type parameter count matches the expected constructor arity. There is no explicit kind annotation syntax; kind checking is implicit.

```clojure
;; OK -- Option takes 1 type param, matches (f a)
(impl (Functor f) (Functor Option) ...)

;; ERROR -- Int is not a type constructor
(impl (Functor f) (Functor Int) ...)
;; => "Int is not a type constructor (trait Functor expects arity 1)"
```

Primitive types (`Int`, `Bool`, `String`, `Float`) MUST be rejected as HKT impl targets.

## 7.3 Trait Implementation
<!-- coverage: [Tested+Neg tests/spec_07_traits::trait_impl_concrete_type, tests/spec_07_traits::user_trait_simple, tests/spec_07_traits::trait_multiple_impls, tests/spec_07_traits::qualified_impl_trait_reference_resolves_canonical_home_and_dispatches, tests/spec_07_traits::qualified_impl_trait_reference_neg_does_not_mint_written_qualifier_into_method_name, tests/spec_07_traits::impl_for_same_named_type_in_another_module_does_not_satisfy_trait_neg; Tested+Neg tests/spec_07_traits::hkt_impl_echo_renamed_convar_accepted, crates/cranelisp-typecheck/src/traits/impl_check/constructor_variable_tests.rs::hb1_another_spelling_is_the_same_implementation, crates/cranelisp-typecheck/src/traits/impl_check/constructor_variable_tests.rs::hb2_shape_trait_and_arity_are_still_required] -->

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
             | '(' trait_ref con_var ')'           (* HK trait reference + con_var binder *)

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
  reference and a constructor-variable binder in the
  parenthesized shape `(Trait con_var)`; slot 2 is a
  **trait-constructor pairing** `(Trait Constructor)`:
  - `(impl (Functor f) (Functor Option) …)`
  - `(impl (fmt/Functor f) (Functor Option) …)`

**Slot 1 is fixed by identity and shape, not inferable.** For a higher-kinded
impl, slot 1 MUST resolve its `trait_ref` to the declared trait and reproduce
the declaration's head shape, up to renaming the bound constructor variable.
The constructor variable MUST NOT be omitted, but its spelling MAY differ
from the declaration. For example, `(deftrait (Functor h) …)` admits
`(impl (Functor f) (Functor Option) …)`. The trait reference itself
need not reproduce the declaration's source spelling: bare `Functor` and
qualified `fmt/Functor` are equivalent when they resolve to the same trait. A
conventional impl has no constructor-variable binder to echo; its slot 1 is
simply the bare or qualified reference that resolves to the trait. This also
applies to `(Trait [a])`: write `(impl Trait Target …)`, without echoing `[a]`
or writing the associated binding in either head slot. [S127]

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

**Impl coherence and declaring module. [Tested+Neg tests/impl_redefinition_dispatch::impl_for_a_pair_held_by_another_module_refused_repl, tests/impl_redefinition_dispatch::two_modules_with_impls_of_one_pair_meet_refused, tests/impl_redefinition_dispatch::two_library_modules_with_impls_of_one_pair_meet_refused, tests/impl_redefinition_dispatch::impl_for_a_pair_held_by_another_module_refused_after_restart, tests/impl_redefinition_dispatch::session_starting_with_a_saved_impl_for_another_modules_pair_refused, tests/impl_redefinition_dispatch::unrelated_modules_with_impls_of_one_pair_that_never_meet — an impl of a pair another module holds is refused at the REPL, when two files meet and at a session's start, naming both modules; one REPL session is one program for the meeting rule (user 2026-12-09); modules that never meet are accepted (green from S127 wave 6; S127 evidence delta §19.39, §19.41)]** A later turn MAY replace an
implementation of a `(trait, type)` pair only in the module that declared that
implementation. A turn in another module proposing an implementation of a pair
already held by a different module MUST be refused, and the diagnostic MUST
name the declaring module. Two different implementations of one pair that
meet in one program MUST be refused. For this coherence rule, one REPL session
counts as one program: every implementation loaded into that session meets,
even when their declaring modules share no common importer. Loading a second
module's implementation of a pair already held by another module in the
session MUST therefore be refused. Unrelated modules whose implementations
never meet in a program remain legal under
[§8.6.7](08-modules.md#867-impl-resolution-boundary).

**Redefinition (hot-reload). [S115]** Subject to the declaring-module rule
above, re-entering an `impl` for a `(trait, type)` pair replaces the whole
previous implementation after the whole candidate conforms; subsequent dispatch (§7.4) uses the new method bodies.
Omitted defaults use the current trait template. A rejected candidate leaves
the prior implementation intact. Silently ignoring a successful re-`impl` is a
defect. The complete rule is [§5.4.5](05-definitions.md#545-implementation-semantics)
and [`repl/spec/18-redefinition.md` §18.7](../repl/spec/18-redefinition.md#187-impl-redefinition--re-entering-an-impl).

The concrete, applied and higher-kinded target forms are presented below.
Conventional traits with an impl-fixed variable use the same type targets
and kind checks, with the additional conformance rules in §7.3.6. [S127]

### 7.3.1 Concrete Implementation
<!-- coverage: [Tested tests/spec_07_traits::user_trait_simple, crates/cranelisp-typecheck/src/traits/impl_check/tests.rs::test_register_trait_impl, tests/spec_05_definitions::deftrait_impl_and_dispatch] -->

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

Each `defn` in the impl block MUST correspond to a method declared in the trait. The parameter count MUST match the number of parameters in the trait's method signature. An impl block MUST provide definitions for all methods in the trait that do not have default implementations (see 7.1.5). Methods with defaults are automatically synthesized if not explicitly provided. An override MUST preserve the result determined by the trait declaration under §7.1.5, including the relationship to the implementing type when the default returns `self`. [Tested+Neg tests/spec_07_traits::s130_ci1_first_impl_matches_the_default_result, crates/cranelisp-typecheck/src/traits/default_type/tests.rs::df1_a_written_method_has_the_type_its_default_fixes, tests/repl_redefinition::s130_df8_inherited_default_missing_implementation_is_refused]

**Method-name vs field-accessor overlap. [Tested+Neg tests/spec_05_definitions::impl_method_named_like_field_accessor_registers_beside_accessor, tests/spec_05_definitions::impl_method_named_like_field_accessor_bare_call_is_ambiguous_neg, tests/spec_05_definitions::impl_method_with_distinct_name_registers_beside_accessor — a field accessor and a trait method whose schemes unify are refused under one spelling, with or without a bare call; a method of a distinct name registers beside the accessor (green from S127 wave 3; S127 evidence delta §11.1, §12 condition 51). crates/cranelisp-typecheck/src/adt/tests.rs::contested_accessor_and_trait_method_selects_trait_and_records_dispatch is a module test at its own seam and is `dev`'s to keep in step]**
`Box.v` and `HasV.v` retain distinct canonical identities. Their exposure under
one bare spelling is subject to §8.6.4: when their complete schemes unify,
registration MUST be refused, including the accessor/trait-method case for
`Box`. Qualification of calls does not permit the overlapping registration.
Impl coherence still governs competing implementations of the same trait
method for the same target.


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

### 7.3.3 Polymorphic Implementation with Constraints
<!-- coverage: [S122 — partial. Target admission and constant-body dispatch are Tested+Neg: tests/spec_07_traits::conventional_impl_poly_applied_target_accepts_and_dispatches, tests/spec_07_traits::constrained_applied_user_ctor_impl_target_accepts_and_dispatches, tests/spec_07_traits::constrained_applied_user_ctor_impl_target_unknown_trait_rejected_neg. A body that discharges the constraint on its payload, as the canonical example does, is Tested in every mode: tests/spec_07_traits::parametric_impl_instance_calls_same_impl_at_nested_type_all_modes, tests/spec_07_traits::parametric_impl_instance_calls_other_parametric_impl_all_modes, tests/spec_07_traits::unconstrained_parametric_impl_instance_calls_generic_free_fn_all_modes, tests/spec_07_traits::s124_1034_c_imported_run, tests/spec_07_traits::s124_1034_d_self_run, tests/spec_07_traits::s124_1034_e_sibling_run (ACT-1034, resolved). A parametric impl entered after a concrete impl of the same trait keeps the concrete method callable: tests/spec_07_traits::repl_concrete_impl_call_survives_later_parametric_impl, tests/spec_07_traits::concrete_then_parametric_impl_dispatch_run_control] -->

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

### 7.3.4 Higher-Kinded Implementation
<!-- coverage: [Tested+Neg tests/spec_07_traits::qualified_hkt_impl_trait_reference_resolves_canonical_home_and_dispatches, tests/spec_07_traits::hkt_impl_targets_bare_type_constructor_not_applied_form, tests/spec_07_traits::hkt_impl_on_user_well_kinded_adt_dispatches, tests/spec_07_traits::hkt_functor_impl_on_option_dispatches_via_match, tests/spec_07_traits::hkt_impl_pairing_head_qualified_bad_module_rejected_no_dispatch_neg; Tested+Neg tests/spec_07_traits::hkt_impl_echo_renamed_convar_accepted, crates/cranelisp-typecheck/src/traits/impl_check/constructor_variable_tests.rs::hb1_another_spelling_is_the_same_implementation, crates/cranelisp-typecheck/src/traits/impl_check/constructor_variable_tests.rs::hb2_shape_trait_and_arity_are_still_required] -->

A higher-kinded impl matches the declared head's shape up to bound-variable
renaming in slot 1 (§7.3), using either a bare or module-qualified reference
to the trait, and names a **trait-constructor pairing** `(Functor Option)` in slot 2 —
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

### 7.3.5 Kind-Checking of Impl Targets
<!-- coverage: [Tested+Neg — matrix as-built: plan/s112-0628-ic-wave.md §3 + §3.3a; per-row cites on the worked examples below; Tested+Neg crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h1_a_method_that_forces_a_target_variable_is_refused, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h2_an_inherited_default_that_forces_a_target_variable_is_refused, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h5_two_target_variables_are_not_merged, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h6_a_body_that_uses_a_target_variable_abstractly_is_accepted] -->

The `impl` **syntax** of §7.3 is settled: a conventional (kind-`*`) trait takes a **type** target, a higher-kinded trait takes a **trait-constructor pairing** `(Trait Constructor)`. This section settles the **impl-target kind-matching table** — exactly which targets are well-kinded for a given trait head, and which are rejected and with what diagnostic.

**Governing principle. [S127]** An impl target's kind MUST equal the kind the trait abstracts over: **`*`** for a conventional (`self`-based) trait, including `(Trait [a])`, and the con_var's **usage-derived kind** (e.g. `* -> *`, §7.2.1) for a higher-kinded (parenthesized-head) trait. The three cases below are unfoldings of this one rule.

#### Case 1 — Conventional (kind-`*`) trait target

For a conventional trait, the slot-2 target MUST be **kind `*`** (a type). Worked:

- `(impl Display Int)` ✓ — a primitive is a type. [Tested tests/spec_07_traits::user_trait_simple]
- `(impl Display (Option Int))` ✓ — a concrete applied type. [Tested tests/spec_07_traits::polymorphic_impl_on_concrete_adt_instantiation, tests/spec_07_traits::conventional_impl_exactly_arity_target_accepts_arity_gate_fence]
- `(impl Display (Option a))` ✓ — polymorphic impl; `a` ranges over every type, subject to any written trait constraints, and is instantiated at a call (§7.3.3). Its method bodies must satisfy the target-variable rule below. [Tested tests/spec_07_traits::conventional_impl_poly_applied_target_accepts_and_dispatches]
- `(impl Display Option)` ✗ — **kind-mismatch.** `Option` is a constructor (`* -> *`), not a type. The diagnostic MUST name the fix: apply the constructor, `(Option a)` or `(Option Int)`. [Tested tests/spec_07_traits::conventional_impl_bare_constructor_target_rejected_neg]

A bare / under-applied constructor is the **sole kind-checking** rejection for a conventional target. [Tested+Neg — over-APPLIED (`(Option Int Int)`, not a well-formed type: arity `!=`) also rejects, at the type-application arity gate rather than this kind rule: tests/spec_07_traits::conventional_impl_over_applied_target_rejected_no_dispatch_neg]

**Target variables in method bodies.** Every variable introduced by an impl
target MUST be held abstract while checking the impl's method bodies, whether
written bare (`(Option a)`) or constrained (`(Option :Display a)`). A method
body that forces such a variable to a particular type MUST cause the impl to
be refused. A call may instantiate the variable with a concrete type; the body
must work for every type admitted by the target and its constraints.
[Tested+Neg crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h1_a_method_that_forces_a_target_variable_is_refused, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h2_an_inherited_default_that_forces_a_target_variable_is_refused, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h5_two_target_variables_are_not_merged, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h6_a_body_that_uses_a_target_variable_abstractly_is_accepted, crates/cranelisp-typecheck/src/traits/impl_check/held_target_tests.rs::h4_a_target_variable_a_discharged_obligation_forces_is_refused_at_the_use, crates/cranelisp-typecheck/src/traits/impl_check/applicability_tests.rs::a_target_variable_the_drain_pins_is_refused_at_the_call — unit; no end-to-end cell]

For example, these local definitions illustrate a refused bare target; adding
`:Show` before `a` in the target does not make the body valid:

```clojure
(deftrait Show (show [x] primitives/Int))
(deftype (Opt a) (Som [:a v]) Non)
(impl Show (Opt a)
  (defn show [o] (match o [(Som v) v Non 0])))
;; Refused: the body forces a to primitives/Int.
```

#### Case 2 — Higher-kinded trait target

Anchor on `(deftrait (Functor f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))` — `f` is applied, so its usage-derived kind is `* -> *` (§7.2.1). The impl matches the head's shape up to bound-variable renaming in slot 1 (§7.3, while its trait reference may be bare or qualified) and names a **trait-constructor pairing** `(Functor C)` in slot 2; the kind-check lands on `C`, which MUST be a **bare constructor whose arity matches** `f`'s usage-derived kind. Worked:

- `(impl (Functor f) (Functor Option) …)` ✓ and `(impl (Functor f) (Functor List) …)` ✓ — arity matches (both `* -> *`). [Tested tests/spec_07_traits::hkt_impl_on_user_well_kinded_adt_dispatches, tests/spec_07_traits::hkt_functor_impl_on_option_dispatches_via_match]
- `(impl (Functor f) (Functor Int) …)` ✗ — **"not a type constructor"** (`Int` is a primitive, §7.2.3). [Tested tests/spec_07_traits::hkt_impl_on_primitive_type_is_rejected_neg]
- `(impl (Functor f) (Functor (Option Int)) …)` ✗ — **kind-mismatch.** Slot 2 wants the *bare* constructor `Option`, not a fully-applied type. [Tested tests/spec_07_traits::hkt_impl_applied_type_in_pairing_rejected_neg — reject lands at the parse layer; this rule's kind-mismatch WORDING is unit-tier reachable only]
- `(impl (Functor f) (Functor Pair) …)`, where `Pair : * -> * -> *` ✗ — **arity-mismatch** (two args vs. one). [Tested tests/spec_07_traits::hkt_impl_wrong_arity_pair_rejected_neg, tests/spec_07_traits::impl_hkt_arity_neg_prelude_provided_target_wrong_arity_rejected]

#### Case 3 — The cross-check
<!-- coverage: [Tested+Neg tests/spec_07_traits::qualified_hkt_impl_trait_reference_resolves_canonical_home_and_dispatches, tests/spec_07_traits::hkt_impl_pairing_head_qualified_resolves_to_slot1_trait_accepts_and_dispatches, tests/spec_07_traits::hkt_impl_pairing_head_nonexistent_trait_rejected_no_dispatch_neg, tests/spec_07_traits::hkt_impl_pairing_head_different_real_trait_rejected_not_registered_neg, tests/spec_07_traits::hkt_impl_pairing_head_qualified_bad_module_rejected_no_dispatch_neg, tests/spec_07_traits::hkt_impl_pairing_head_qualified_different_module_same_named_trait_rejected_not_registered_neg; Tested+Neg tests/spec_07_traits::hkt_impl_echo_renamed_convar_accepted, crates/cranelisp-typecheck/src/traits/impl_check/constructor_variable_tests.rs::hb1_another_spelling_is_the_same_implementation, crates/cranelisp-typecheck/src/traits/impl_check/constructor_variable_tests.rs::hb2_shape_trait_and_arity_are_still_required] [Settled 2026-07-18 (user ruling, TB-25): pairing-head QUALIFICATION resolves by identity — a qualified slot-1 + bare pairing head naming the SAME resolved trait (`(impl (fmt/Functor f) (Functor Option) …)`) ACCEPTS; a head resolving to a different trait or failing to resolve is the bad-pairing rejection; the previously-unpinned cell is now pinnable (plan/s112-0628-ic-wave.md §3.3a TB-25)] -->

`(impl (Functor f) (Functor Option))` and `(impl Display (Option a))` are disambiguated by ONE deterministic path — no ambiguity, and no redundant independent check:

1. Resolve the trait **by reference** — from slot 1 (a bare or
   module-qualified conventional reference such as `Display` or
   `text.display/Display`, or the reference head of a parenthesized HKT form
   such as `(Functor f)` or `(fmt/Functor f)`).
2. The trait's **declaration** is authoritative on its kind: bare and bracketed impl-fixed heads are conventional, kind `*`; an unbracketed applied-constructor head is higher-kinded. [S127]
3. Slot 1 MUST use the conventional trait reference or higher-kinded constructor-variable head required by §7.3; a conventional impl never echoes the bracketed binder. A mismatch is rejected here. [Tested+Neg tests/spec_07_traits::hkt_impl_pairing_head_different_real_trait_rejected_not_registered_neg, tests/spec_07_traits::hkt_echo_shape_mismatch_reject_is_mode_uniform_neg, crates/cranelisp-typecheck/src/traits/impl_check/constructor_variable_tests.rs::hb2_shape_trait_and_arity_are_still_required, crates/cranelisp-frontend/src/ast_builder/tests.rs::impl_slot_one_refuses_the_bracketed_head_at_the_bracket]
4. Slot 2 is interpreted **strictly per the trait's known kind** — a type target (Case 1) for a conventional trait, a trait-constructor pairing (Case 2) for a higher-kinded trait.

**Consequence.** The two forms **never collide for the same trait**. `Functor` is higher-kinded, so only `(impl (Functor f) (Functor C) …)` is legal for it; `Display` is conventional, so only `(impl Display <type> …)` is legal for it. Every malformed slot 2 is caught by interpreting it in the single mode the trait's kind dictates: a higher-kinded pairing whose head does **not resolve to the trait** (*Pairing-head identity*, below) fails as a bad pairing; a conventional target that isn't a well-formed type fails as "not a type." **No separate "is the slot-2 head a trait vs. a type-constructor" classifier is needed or wanted** — it would be pure redundancy, only ever agreeing with the kind-driven interpretation. The surface parallelism between `(Functor Option)` (a trait-constructor pairing) and `(Option a)` (a type application) is resolved **before** slot 2 is inspected, by the trait's declared kind.

**Pairing-head identity (settled 2026-07-18, user ruling — TB-25).** The slot-2 pairing `(Trait Constructor)` names the trait it is *about*; its **head** is an ordinary **trait-name reference**, resolved under the normal reference rules (§8.5). It is well-formed **iff it resolves to the same trait that slot 1 resolves to** — the match is by **resolved identity, not written spelling**. A **qualified** head (`(impl (Functor f) (fmt/Functor Option) …)`), an **imported bare** name, and **two different import paths** that all name the one `Functor` trait are equally valid: valid references to the same thing are the same thing, whatever reference syntax they use. A pairing head that resolves to a **different** trait, or that **fails to resolve** at all, is the "bad pairing" rejection. Slot 1's `con_var` (`f` in `(Functor f)`) is a bound constructor variable and may be renamed under §7.3; both trait references still match by resolved identity.

### 7.3.6 Inline Constraints on Type Arguments
<!-- coverage: [S131 — partial: a receiver that an overloaded call determines does not fix the binding, red: tests/spec_07_traits::s130_gs20_overloaded_receiver; otherwise Tested+Neg tests/spec_07_traits::applied_bound_on_an_impl_target_is_an_applicability_condition, tests/spec_07_traits::bare_bound_on_a_parameterised_trait_is_refused_run_and_repl_neg, tests/spec_07_traits::impl_applicability_bound_unused_by_the_body_is_enforced_neg, tests/spec_07_traits::s130_gs14_direct_bound, tests/spec_07_traits::s130_gs14_helper_bound, tests/spec_07_traits::s130_gs14_group_method, tests/spec_07_traits::s130_gs14_unrelated_caller_control, tests/spec_07_traits::s130_gs14_group_unrelated_method_control, tests/spec_07_traits::impl_fixed_binding_cannot_be_determined_by_a_later_caller_neg, tests/spec_07_traits::method_variable_bound_dispatches_at_two_types_run, tests/spec_07_traits::method_variable_bound_narrowed_by_impl_body_neg, tests/spec_07_traits::method_variable_bound_narrowed_by_inherited_default_neg, tests/spec_07_traits::method_variable_bound_unsatisfied_at_call_neg] -->

An inline trait constraint **attaches to the type variable it immediately precedes, at the position where that variable is introduced**. The bound forms and refusals of [§3.9.2](03-types.md#392-trait-constraint-annotations) apply here, including applied bounds on an `impl` target's type arguments:

```clojure
(deftype (Wrap t) [:t inner])
(deftrait Ready (ready? [x] Bool))
(impl Ready (Wrap :(Lookup Int) t) (defn ready? [x] true))
```

With `Lookup` declared in §7.1, this implementation requires the wrapped type
`t` to implement `Lookup` with its impl-fixed binding equal to `Int`.
`(Wrap :(Lookup a) t)` instead relates that binding to the type variable `a`.
The bound does not give `t` type `Int`; `t` remains the wrapped type.
[Tested+Neg tests/spec_07_traits::applied_bound_on_an_impl_target_is_an_applicability_condition, tests/spec_07_traits::s130_bn1_target_applicability_bound]

For a trait without a declared parameter, as in `(Option :Display a)`, the constraint reads "**`Option` of `a`, where `a` is `Display`**": `a` is the constructor argument, and `:Display` requires that whatever `a` resolves to at a call site implements `Display`. The constraint is discharged by monomorphisation (§7.3.3): `(show (Some 42))` resolves `a` to `Int`, checks `Int : Display`, and specializes `show$Option$Int`.

**Impl-fixed binding and conformance. [Tested+Neg tests/spec_07_traits::impl_applicability_bound_unused_by_the_body_is_enforced_neg, tests/spec_07_traits::s130_bn1_target_applicability_bound, tests/spec_07_traits::s130_bn1_direct_call_checks_nested_target_bound]** For a declaration
`(deftrait (Lookup [a]) …)`, an impl MUST determine one binding for `a` while
checking its signatures and bodies against the trait. Every explicit method
and every inherited default template shares that binding. An undetermined
binding, or conflicting determinations within the impl, MUST reject the impl.
An annotation is optional when body checking determines the binding.

A bound required while checking the implementation's bodies MAY determine
its associated binding at that implementation's own target. This includes a
bound required directly or through a helper, including a helper in the same
recursive group, even when the helper calls no trait method. Moving the
requirement into such a helper MUST preserve its determining effect. An
unrelated caller MUST NOT supply an otherwise undetermined implementation
binding. [S131 — partial: a receiver that an overloaded call determines, red: tests/spec_07_traits::s130_gs20_overloaded_receiver; otherwise Tested+Neg tests/spec_07_traits::s130_gs14_direct_bound, tests/spec_07_traits::s130_gs14_helper_bound, tests/spec_07_traits::s130_gs14_group_method, tests/spec_07_traits::s130_gs14_unrelated_caller_control, tests/spec_07_traits::s130_gs14_group_unrelated_method_control, tests/spec_07_traits::impl_fixed_binding_cannot_be_determined_by_a_later_caller_neg, tests/s130_step12_regressions::uh1_only_selected_closed_helper_determines, tests/s130_step12_regressions::uh1_selected_helper_later_turns]

For example, these forms determine `a` as `String` for `P` on `Int`:

```clojure
(deftrait (P [a]) (w1 [self :a y] primitives/Int))
(defn via [:(P b) s :b y] 5)
(impl P primitives/Int
  (defn w1 [x y] (via x "s")))
```

Here `(w1 3 "s")` returns `5`; `(w1 3 4)` is refused because the associated
binding is `String`.

```clojure
(impl Lookup String
  (defn contains? [:String needle s] …))

(impl Lookup (Vec :Eq t)
  (defn contains? [:t needle v] …))
```

These schematic bodies illustrate bindings: `String` for `String`, and `t`
for `(Vec t)` where `t` implements the illustrative library trait `Eq`.
The trait's `a` and the impl's `t` are separate local binders; conformance
relates their types, not their spellings. The target's `Eq` bound is an impl
applicability condition, not a new constraint on a caller-chosen method variable.

**One association per implementing type. [S127]** A trait and implementing
type MUST determine one associated binding, rather than overloads selected by
that binding. Where a polymorphic target and an exact target overlap, their
bindings MUST agree for the overlapping type; a new impl with a conflicting
binding MUST be refused. Existing concrete-versus-polymorphic selection
priority does not waive this agreement. A live replacement MUST preserve the
binding as well as conforming method types (REPL §18.7).

**Caller-chosen variables remain distinct. [S127]** Variables not declared
impl-fixed remain method-local and caller-chosen. After substituting the
implementing type and impl-fixed binding, an impl MUST still conform to those
method variables; it MUST NOT narrow them using the impl-fixed mechanism.
Every conventional method still satisfies §7.1.1's occurrence rule.

## 7.4 Method Resolution (Static Dispatch)
<!-- coverage: [Tested tests/spec_05_definitions::deftrait_impl_and_dispatch; the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_binding_inferred_and_dispatches, tests/s127_impl_fixed::impl_fixed_overlap_bindings_agree, tests/s127_impl_fixed::impl_fixed_call_checked_before_specialisation_neg] -->

ALL trait method calls MUST be resolved at compile time. There is no runtime dispatch mechanism. Every call to a trait method resolves to a specific implementation based on the concrete type at the call site.

### 7.4.1 Resolution Process
<!-- coverage: [S131 — partial: the section carried no annotation before S127 and its other text is not assessed; associated-binding satisfaction at a call: Tested+Neg tests/s127_impl_fixed::impl_fixed_binding_inferred_and_dispatches, tests/s127_impl_fixed::impl_fixed_call_checked_before_specialisation_neg] -->

After ordinary name and type constraints select a trait method declaration under §8.6.5, the typechecker resolves its implementation as follows:

1. Obtain the selected method's canonical identity and polymorphic type from its trait declaration.
2. Instantiate the scheme with fresh type variables.
3. Infer the types of the call's arguments and unify with the instantiated parameter types.
4. Record a **pending resolution**: the call site, method name, and the (possibly still-unresolved) dispatch type.
5. After all expressions in the compilation unit are type-checked, apply the final substitution to resolve the dispatch type to a concrete type.
6. Look up the matching impl for the concrete dispatch type and record the resolved mangled name.

**Associated-binding satisfaction. [S127]** For a trait with an impl-fixed
variable, resolution MUST check the required binding against that of the
selected implementing type, including the impl's applicability bounds.
`(Lookup Int)` checks the binding; it does not select another impl for the
same target. A needle argument alone does not determine `self`; ordinary
argument/result context must determine the implementing type, or §3.11's
ambiguity rule applies. `Trait.method` selects only the declaration.


**A method reference suffices for dispatch (§7.11.2). [S113]** The method looked up in step 1 need only be *in scope* — its trait need not separately be in scope. Resolution roots at the method's fully-qualified home, and the impl for the resolved dispatch type (step 6) is found there by keyed lookup on the method's identity and the concrete type (impl coherence is global, §7.11.2 edge (a)). Where an impl for the concrete dispatch type cannot be found or is ambiguous, the diagnostic MUST name the owning trait even when that trait is not in the current module's scope (§7.11.2 edge (c)).

### 7.4.2 Name Mangling

Each resolved trait method call maps to a **trait-qualified** mangled name of the form `Trait.method$Type`. The trait name prefix ensures no collisions when different traits define the same method name (e.g., `Text.render$Int` vs `Debug.render$Int` in separate scopes).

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

### 7.4.2a Same-Named Methods and Disambiguation
<!-- coverage: [S127 — partial: `Trait.method` call tests/spec_07_traits::trait_qualified_method_call_dispatches, tests/spec_07_traits::trait_method_bare_call_and_qualified_value_dispatch, tests/spec_07_traits::trait_qualified_nullary_return_dispatch_unpinned_is_ambiguous_neg, tests/spec_07_traits::trait_qualified_nullary_return_dispatch_pinned_dispatches; imported-trait dotted access tests/spec_08_modules::imported_trait_dotted_method_resolves_via_import_and_prelude_reexport, crates/cranelisp-typecheck/src/traits/dispatch/tests.rs::dotted_trait_method_dispatches_through_imported_trait_head. Two former covers are withdrawn: tests/spec_05_definitions::impl_method_named_like_field_accessor_bare_call_is_ambiguous_neg now asserts the registration refusal, and the module test of the short-circuit that defect 1103 removed is replaced by crates/cranelisp-typecheck/src/traits/dispatch/tests.rs::trait_qualified_operator_dispatches_as_the_bare_spelling (green from S127 wave 4; S127 evidence delta §8.4, §19.22). A user trait spelled like a prelude trait dispatches through its own implementation: tests/spec_07_traits::s124_trait_spelling_num_direct_uses_impl_or_refuses and five sibling cells; `self` inside a function result selects by annotation: tests/spec_07_traits::s127_1076_self_inside_function_result_dispatches_run, tests/spec_07_traits::s127_1076_self_inside_function_result_unfixed_neg_run (green from S127 wave 4; S127 evidence delta §19.24). The registration refusal is annotated on its sentences below. Selection and ambiguity among same-named methods of different traits that §8.6.4 admits remain untested, with dispatch-index selection (design/typecheck/traits.md §11, the bare-name dispatch-index scan)] -->

Different traits MAY define methods with the same name; exposing multiple such methods under one unqualified spelling is subject to §8.6.4 registration. Unifying complete schemes cause registration refusal. [Tested+Neg tests/s127_overlap_registration::overlap_origin_two_traits, tests/s127_overlap_registration::overlap_origin_renamed_controls — two traits' methods whose schemes unify are refused under one spelling; renamed, both register (green from S127 wave 3; S127 evidence delta §12, condition 51)] Ordinary argument, result, annotation, and surrounding expected-type constraints select the declaration when exactly one candidate remains (§8.6.5). If several same-named methods remain compatible, the use is ambiguous and MUST be qualified.

**Disambiguation syntax:** `Trait.method` selects a canonical method after
successful registration. Two same-spelled methods whose complete schemes unify
cannot coexist under that spelling merely because calls use dotted names;
§8.6.4 refuses their registration. [S127 — partial: Tested tests/s127_overlap_registration::overlap_origin_two_traits, tests/s127_overlap_registration::overlap_qualified_uses_do_not_rescue — the pair is refused with no bare use of the spelling, and when every use is qualified (green from S127 wave 3; S127 evidence delta §12, condition 51). No cell writes a dotted `Trait.method` call beside the refused pair]

### 7.4.3 Impl Search Order

When resolving a method call on a given type, the implementation MUST search in the following order:

1. **Concrete impls**: An exact match for the fully applied type (e.g., `impl Display (Option Int)`).
2. **Bare impls**: A match for the outer type constructor (e.g., `impl Functor Option` for any `(Option a)`).
3. **Polymorphic impls**: A match where the type structure matches and all constraints are satisfied (e.g., `impl Display (Option :Display a)` matches `(Option Int)` because `Int` has a Display impl).

The first matching impl is used. If no impl matches, a compile-time error MUST be reported.

**Example — exact and polymorphic targets together (non-normative).**
With primitive names in scope:

```clojure
(deftype (Box a) (Bx [:a v]))
(deftrait G (gg [self] 0))
(impl G (Box a) (defn gg [b] 1))
(impl G (Box Int) (defn gg [b] 2))
(gg (Bx 3))                         ;; 2: exact target
(gg (Bx "s"))                       ;; 1: polymorphic target
```

The targets `(Box a)` and `(Box Int)` are distinct, although they overlap
at `(Box Int)`. This is the overlap described in §7.3.6; its associated-binding
agreement applies when the trait has an impl-fixed variable. The duplicate-pair
rule in [§5.4.5](05-definitions.md#545-implementation-semantics) does not make
these two targets one pair merely because their outer constructor is `Box`.
At the REPL, adding the exact target likewise adds an implementation; it does
not replace the polymorphic target under
[REPL §18.7](../repl/spec/18-redefinition.md#187-impl-redefinition--re-entering-an-impl).
Re-entering the same target is the separate replacement case, including its
method-type preservation rule.

### 7.4.4 Resolution Ordering

Resolution happens in phases after type inference, in a specific order:

1. **Constrained function detection**: Identify functions that use trait methods on unresolved type variables (see 7.8).
2. **First method resolution pass**: Resolve trait methods where types are concrete. When the dispatch type is still a type variable with multiple candidate impls, defer resolution and record a constraint.
3. **Overload dispatch**: Resolve multi-signature function calls using concrete parameter types.
4. **Second method resolution pass**: Resolve remaining methods, including those whose types became concrete after overload resolution.

This ordering is critical. Method resolution must accommodate the possibility that some types are not yet concrete during early passes.

<a id="75-operators-as-trait-methods"></a>

## 7.5 Operators as Trait Methods (Library Choice)
<!-- coverage: [Tested+Neg tests/spec_05_definitions::deftrait_impl_and_dispatch, tests/spec_07_traits::operator_plus_int, tests/spec_07_traits::operator_plus_float, tests/spec_07_traits::s126_operator_global_direct_call_control, tests/spec_07_traits::s126_operator_global_value_run_calls_own_body, tests/spec_07_traits::s126_operator_global_value_link_calls_own_body, tests/spec_07_traits::s126_operator_global_value_repl_calls_own_body, tests/spec_07_traits::s126_operator_global_value_all_ten_spellings_call_own_body, tests/spec_07_traits::s126_operator_global_string_value_calls_own_body, tests/spec_07_traits::s126_operator_global_plus_spelling_control — an operator-spelled trait method dispatches per type as any method does; an operator-spelled global resolves to its own body in call and value position, in every mode, for all ten spellings and a `String` signature, and no primitive is substituted. The `Num` example is non-normative and not graded] -->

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

## 7.6 Operators as First-Class Values
<!-- coverage: [Tested+Neg tests/spec_07_traits::operator_as_first_class_value, tests/spec_07_traits::s126_operator_global_value_all_ten_spellings_call_own_body, tests/spec_07_traits::s126_operator_global_string_value_calls_own_body — a trait operator bound as a value dispatches; an operator-named global bound as a value calls its own body, never a substituted primitive] -->

Operator symbols follow the first-class value rules of the bindings they name. Trait methods MAY be bound to variables and passed as arguments to higher-order functions, regardless of their spelling.

For example, if a library defines `+` and `<` as trait methods:

```clojure
(let [f +] (f 1 2))           ; → 3
(let [cmp <] (cmp 3 4))       ; → true
```

When a trait method is used as a value rather than called directly, the implementation MUST wrap it in a closure-compatible representation. The resulting closure captures no environment but carries a code pointer to a wrapper function that dispatches to the correct implementation.

Note: When a trait method is used as a value, it retains its fully polymorphic trait method type. For example, if a library defines `+` as a method of `Num` with type `Num a => a -> a -> a`, that is its type in value position. The concrete dispatch type is determined at the point where the closure is actually called.

## 7.7 Standard Library Traits (Non-Normative)
<!-- coverage: [Uncovered S123 — partial: each subsection's `true`-valued examples are asserted on the suite's test prelude; §7.7.1's `(* 3.0 4.0)`, the `false`-valued examples of §7.7.2 and §7.7.3, and the `Bool` and `String` rows of §7.7.4 have no cell. §7.7.2 to §7.7.4 are cited from this heading: tests/stdlib_trait_impls::stdlib_eq_int_inline_path, tests/stdlib_trait_impls::stdlib_eq_float_inline_path, tests/stdlib_trait_impls::stdlib_ord_int_inline_path, tests/stdlib_trait_impls::stdlib_ord_float_inline_path, tests/stdlib_trait_impls::stdlib_display_int_inline_path, tests/stdlib_trait_impls::stdlib_display_float_inline_path] -->

This section is **non-normative**. The traits below (Num, Eq, Ord, Display, Functor) are not language primitives — they are ordinary `deftrait` declarations defined in the standard library's core modules. They appear here as illustrative examples of the trait mechanism defined in §§7.1–7.6. The authoritative home for these definitions is the standard library itself (e.g., `core/numerics`, `core/formats`); the REPL displays them under their stdlib-qualified names (e.g., `core.numerics/+`), not as builtins.

These declarations, their primitive-type implementations and their methods
belong to the library. None is compiler-seeded or required in the prelude.
Primitive operations support user-written implementations. The compiler's
canonical value renderer (§12.9) does not depend on a `Display` implementation.
The illustrated `Functor` instances are ordinary implementations on ADTs;
`Seq` uses a thunk field for its tail (§4.11).

### 7.7.1 Num
<!-- coverage: [S126 — partial: `+` on `Int` and `Float` on the suite's test prelude, tests/stdlib_trait_impls::stdlib_num_int_inline_path, tests/stdlib_trait_impls::stdlib_num_float_inline_path; `-` and `*` on `Int` on the reference library, through its self-tests run by tests/stdlib_conformance::s124_stdlib_selftests_num (a maintenance check). `-` and `*` on `Float`, including the `(* 3.0 4.0)` example, have no cell. No overflow behaviour is claimed, so none is graded; the primitives' arithmetic is graded under §12.7.3] -->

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

### 7.7.5 Functor
<!-- coverage: [Tested tests/spec_07_traits::hkt_deftrait_declaration_with_type_constructor_parameter_succeeds] -->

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

## 7.8 Constrained Polymorphism Interaction
<!-- coverage: [S131 — partial: a bound that arrives through an overloaded call, red: tests/spec_07_traits::s130_lv2_a_late_bound_beside_a_written_one, tests/spec_07_traits::s130_lv3_two_parameters_share_a_late_binding, tests/spec_07_traits::s130_lv4_a_method_and_a_call_on_a_written_parameter, tests/spec_07_traits::s130_lv5_a_written_bound_on_a_parameter_a_form_fixes, tests/spec_07_traits::s130_ob1_a_chosen_forms_requirement_reaches_the_caller; otherwise Tested tests/spec_07_traits::constrained_polymorphism_int_then_float; Tested+Neg tests/spec_07_traits::generic_function_over_every_functor_run_link_repl, tests/spec_07_traits::s130_lv1_a_late_bound_gives_each_use_its_own_binding] -->

When a trait method is called on a type that is still an unresolved type variable during inference, and multiple implementations exist for that trait, the enclosing function becomes a **constrained polymorphic function**. Rather than producing a type error, the type variable acquires a trait constraint.

```clojure
(defn add [x y] (+ x y))
;; add :: (fn [:Num a a] a)
```

The function `add` uses `+` (a `Num` method) on unresolved type variables. Since both `Int` and `Float` have `Num` implementations, the typechecker cannot resolve the call statically. Instead, `add` is typed as `(fn [:Num a a] a)` -- polymorphic with a `Num` constraint on `a`.

**Constraints with an impl-fixed argument. [S127]** A generic definition
MUST retain equations between the receiver's impl-fixed binding and its other
types. With the `Lookup` declaration in §7.1:

```clojure
(defn has-zero? [s] (contains? 0 s))
(defn has-zero-explicit? [:(Lookup Int) s] (contains? 0 s))
(defn member? [:a needle :(Lookup a) stack] (contains? needle stack))
```

The first function infers the requirement; the second writes it explicitly.
They have equivalent `(Lookup Int)` requirements. The
receiver remains abstract over `Lookup`; fixing its associated type to `Int`
does not narrow the receiver to a particular container. A wrapper calling
`has-zero?` MUST propagate that requirement in its scheme.

> **Example — a default's determined result in a bounded caller (non-normative).**
> Given `(deftrait (P [a]) (w1 [self :a y] y)
> (anchor [self :a y] primitives/Int))`, the function
> `(defn relay [:(P primitives/Int) x] (w1 x 4))` returns `Int`:
> the default returns its argument `y`, whose type is the associated binding
> `a`, and the bound fixes that binding to `Int`. The receiver remains
> abstract. A default body of `11` instead fixes `Int` independently of `a`.
> In both cases the result is determined without choosing a concrete
> receiver; it is not a fresh type that the caller may choose. This uses
> §7.1.5's inferred default type and §7.3.6's substitution and conformance,
> just as a required method's written result uses them. A result that still
> depends on the selected implementation is not determined by the bound
> alone. Under §7.1.5, an independently fixed result also remains available
> when the receiver cannot inherit the default body and must override it.

A definition requiring one receiver's binding to equal incompatible types
MUST be rejected at definition checking, even when never called:

```clojure
(defn contradictory? [s]
  (if (contains? 0 s) (contains? "x" s) false))
```

A concrete call MUST satisfy the stored requirement against its target impl
before monomorphisation. With the schematic impls of §7.3.6, `has-zero?` accepts
`(Vec Int)` (given `Eq Int`), but rejects `(Vec String)` and `String` at the
call; direct substring membership accepts a `String` needle for `String` and
rejects an `Int` needle. Monomorphisation generates specialised code after
these checks; it MUST NOT be the first point at which such a mismatch is found.

**Inferred constructor requirements. [Tested+Neg tests/spec_07_traits::generic_function_over_every_functor_run_link_repl — the inferred requirement]** A named generic
function MAY call an HKT trait method and remain polymorphic over the
implementing type constructors. With the `Functor` declaration in §3.7.1:

```clojure
(defn lift [g x] (fmap g x))
(defn map-inc [xs] (fmap inc xs))
```

`lift` infers that the constructor of `x` implements `Functor`. `map-inc`
infers the same requirement for `xs`, with element types determined by `inc`.
Each function may be called at different implementing constructors in the
same program; the requirement does not fix it to one container type.
A concrete call MUST satisfy the inferred constructor requirement; a
constructor without the required implementation MUST be rejected.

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
<!-- coverage: [S131 — partial: the first-class use of a constrained function is not read here; otherwise Tested+Neg tests/spec_07_traits::bare_bound_on_a_parameterised_trait_is_refused_run_and_repl_neg — no written bound for a constructor requirement] -->

- Constrained polymorphic functions MUST NOT be used as first-class values. `(let [f add] ...)` where `add` is constrained polymorphic produces a compile-time error -- the concrete type must be known at the call site.
- An inferred constructor requirement has no written bound form. For a
  trait declared as `(Functor f)`, neither `:Functor x` nor `:(Functor f) x`
  is admitted; leave the requirement to inference (§3.9.2). The generic
  wrappers above remain subject to the first-class limitation.

## 7.9 User-Defined Traits
<!-- coverage: [Tested tests/spec_07_traits::user_trait_simple — S124 re-judgment: retains with spelling limit (evidence delta §14.14, row 32)] -->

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

## 7.10 REPL Introspection
<!-- coverage: [Tested tests/spec_07_traits::deftrait_display_shows_classification; the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_display_pasteable] -->

Implementations that provide a REPL SHOULD support introspection of traits,
methods and operators. The display envelope and canonical-name rules are
[REPL §1.4](../repl/spec/01-display-format.md#14-type-display).

### 7.10.1 Trait Descriptions
<!-- coverage: [S127] -->

Entering a trait name at the REPL SHOULD display its declaration.
Introspection MUST preserve the declaration's binder distinction:
`(deftrait (Lookup [a]) …)` versus `(deftrait (Functor f) …)`.

### 7.10.2 Method Descriptions
<!-- coverage: [S127] -->

Entering a trait method name SHOULD display its polymorphic type with trait
qualification. For a method of an impl-fixed trait, the displayed type MUST
express the same relation as its stored scheme and accepted annotation syntax.
For `Lookup` defined in `user`, its method's
primary line is:

```clojure
:(Fn [a :(user/Lookup a) b] primitives/Bool) user/Lookup.contains?
```

The `Fn` type is pasteable as an annotation. The argument to `Lookup` describes
the receiver impl's associated binding, not a second dispatch input.

## 7.11 Scope and Visibility
<!-- coverage: [S127 — partial: Tested tests/spec_07_traits::trait_deftrait_impl_in_child_module_imported_dispatch_from_parent; registration of same-named methods of different traits is uncovered (S127 evidence delta §11, §12 condition 51)] -->

Trait declarations and implementations participate in the module system (see section 8).

- A `deftrait` form registers the trait and all its method names in the declaring module.
- An `impl` form's method implementations are visible per the rule in [§5.11.1](05-definitions.md#5111-impl-visibility--transitive-import-closure) (visibility = reachability of the trait + type names). Where the implementation internally records the impl entry — which module's symbol table holds it — is **implementation-defined**, not pinned by this spec.
- Trait methods are accessible via import like any other symbol. Importing a method **without** its trait is sufficient to dispatch it — see [§7.11.2](#7112-method-import-dispatch--a-method-reference-suffices).
- Method names from different traits MAY share an unqualified spelling only when §8.6.4 registration succeeds; each subsequent use resolves under §8.6.5. [S127 — partial: Tested+Neg tests/s127_overlap_registration::overlap_origin_two_traits, tests/s127_overlap_registration::overlap_origin_renamed_controls — two traits' methods whose schemes unify are refused; renamed, both register (green from S127 wave 3; S127 evidence delta §12, condition 51). That same-named methods §8.6.4 admits each resolve at a use has no cell, as since S121]

Same-named trait methods are selected explicitly with `Trait.method` (§7.4.2a;
§8.5.2). A bare method name is valid when ordinary constraints leave one
candidate; otherwise the compiler reports the surviving canonical alternatives
and the caller uses a form such as `Display.show` or `Debug.show`.

### 7.11.1 Impl Visibility — Transitive Import Closure
<!-- coverage: [S130 — no cell: an impl on an opaque type answers from outside its module, probed (S130 evidence delta §3.23); was S66] -->

`impl` has no private variant. A trait implementation declared in module L is visible at any call site in module N where **both** the trait and the type are reachable from N through the transitive closure of N's `import` declarations. N does not need to import L directly; the impl follows the trait and type wherever those names propagate (via re-export chains, glob imports, etc.).

This rule has three consequences for trait method resolution (see §7.4):

1. **Impl discovery is bounded by the import graph, not the universe of compiled modules.** When the typechecker resolves a trait method call, it looks for impls only among modules reachable from the current module's import closure.
2. **Re-exporting a trait or type implicitly re-exports its impls.** See [§8.4.8](08-modules.md#848-implicit-impl-re-export). Authors do not — and cannot — enumerate impls in `export` lists.
3. **Impl visibility is determined by the visibility of the trait + type pair.** An impl becomes invisible from a module only when at least one of the trait or the type is unreachable. A private trait (`deftrait-`) bounds impl reach by its name visibility. The type name of a `deftype-` remains publicly nameable (§5.2); privacy of its constructors and generated accessors does not by itself make the type unreachable. The import-closure requirement still applies.

The full normative statement and worked example live in [§5.11.1](05-definitions.md#5111-impl-visibility--transitive-import-closure). The lookup mechanism (pre-computed index vs. on-demand walk) is implementation-defined.

### 7.11.2 Method-Import Dispatch — a method reference suffices
<!-- coverage: [S113] -->

**Settled 2026-07-19 (user ruling).** A trait method is dispatchable whenever the **method** is in scope: **importing a trait method without importing its trait is sufficient for dispatch.** A call `(m …)` — or a return-type-dispatched `(m)`, §7.1.1 — resolves and compiles when `m` resolves to a trait-method reference, whether `m` entered scope by importing its **trait** (a `deftrait`/`import` of the trait registers all the trait's method names, §7.1/§7.11) or by importing the **method binding directly** (`(import [home [m]])`). The trait *name* need not separately be in scope.

The reason is identity, not search. A method reference carries the method's **fully-qualified identity**, which names the one trait that declares it and hence that trait's **canonical (home) module**. Resolution roots at that home — a bounded keyed-lookup chain, never a scan (consistent with the resolve-once principle) — where the trait's impls are found by key on the method's identity together with the concrete dispatch type (§7.4). Reaching the method therefore reaches everything dispatch needs.

The following edge cells are normative [Uncovered S121]:

**(a) Impl coherence is global.** Competing implementations are governed by
[§7.3](#73-trait-implementation). Dispatch never depends on an impl being *separately* visible at the call site. Once the method is in scope and the dispatch type is concrete, the matching impl is found by keyed lookup on (method identity, dispatch type); the impl's declaring module need not be named at the call site, and the trait name need not be in scope. (This refines §5.11.1/§7.11.1: a method reference is itself a sufficient trait-side entry point — it brings the trait's canonical home, where impl reach is anchored, into the current module's import closure — so the "reach the trait" leg of the visibility rule is satisfied by reaching *any of its methods*.)

**(b) Same-named method imports undergo registration.** Importing two distinct traits' methods under `m` is subject to §8.6.4, including refusal when their complete schemes unify. Only after successful registration does ordinary use-site selection apply (§8.6.5). Import order never selects a method. [S127 — partial: Tested tests/s127_overlap_registration::overlap_origin_two_traits — two traits declared in one module whose methods unify are refused (green from S127 wave 3; S127 evidence delta §12, condition 51). Importing the two methods from two modules, and that import order never selects, have no cell, as since S121]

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

## 7.12 Restrictions and Future Extensions
<!-- coverage: [S131 — partial: S124 — rollup; was Tested (evidence delta §14.14, row 33); the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_declaration_accepted, tests/s127_impl_fixed::impl_fixed_binding_inferred_and_dispatches] -->

### 7.12.1 Current Restrictions
<!-- coverage: [S131 — partial: the section carried no annotation before S127 and its other text is not assessed; the impl-fixed binder as a present capability: Tested tests/s127_impl_fixed::impl_fixed_declaration_accepted] -->

- **No default methods on HKT traits.** Higher-kinded traits (those with type constructor parameters) do not support default method implementations.
- **Deriving is library code.** The illustrative `derive` macro is described non-normatively in §7.13; it does not restrict which traits user macros can derive.
- **No supertraits.** A trait cannot require that implementing types also implement another trait (e.g., `Ord` cannot require `Eq`). This stays true in the presence of default methods: a constraint induced by a **default body** belongs to that **method**, not to the trait, and is owed only by an impl that actually instantiates the default — an impl that overrides the method owes none of the body's argument requirements, but preserves its independently fixed result (§7.1.5). No trait-level obligation is ever created. [S115]
- **No orphan rules.** An impl need not be declared in the trait's or type's
  module. Coherence and replacement are governed by
  [§7.3](#73-trait-implementation).
- **One dispatch input.** A trait dispatches on one implementing type, or one
  type constructor for HKT. Independent multi-parameter dispatch is not
  supported. A conventional trait MAY additionally declare the one impl-fixed
  binder `(Trait [a])`, determined by its implementing type (§7.1). [S127]
- **Limited associated types.** The impl-fixed binder is an associated-type
  mechanism governed by §7.3.6, not a general declaration of type members. [S127]
- **No marker traits.** A zero-method trait is not specified; every trait declares at least one method signature, and each method must mention the implementing type (see the parked-boundary note in [§7.1.1](#711-the-self-type)).

### 7.12.2 Future Extensions

These are non-normative future directions, not present requirements. The existing
restriction on independent multi-parameter dispatch remains (§7.12.1).
The impl-fixed binder in §7.1 is a present capability, not that future extension. [S127]

| Feature | Description |
|---|---|
| Result-directed HKT dispatch | Select an implementation from the result constructor, allowing methods with no constructor-bearing parameter; a future direction only, not current method admission (§7.2.2) |
| Default methods on HKT traits | Extend default implementations to higher-kinded traits |
| Deriving additional traits | Extend `derive` beyond `Eq`, `Ord`, `Display` |
| Supertraits | Declare that one trait requires another (e.g., `Ord` requires `Eq`) |
| Monad / Applicative | HKT traits for monadic sequencing and applicative composition |
| Multi-parameter traits | Independent dispatch on multiple types, beyond the present implementing-type-determined binder (§7.1); future collection abstraction (Appendix C §C.2.4) |
| HKT over arity-2 constructors | Traits like `(deftrait (Bifunctor f) ...)` for arity-2 constructors |
| Trait-dispatched collection verbs | A unified `Functor`/`Foldable`-style abstraction owning bare `map`/`filter`/`reduce`/`count`/`get`/`conj`/`assoc` and `first`/`rest` as single overload-unified entry points across `List`/`Vec`/`Seq`. A standard library reserves these bare names so an interim curated surface stays forward-compatible — see the non-normative naming reservation in [§11.4a](11-stdlib.md#114a-curated-collection-verb-naming-reservation-non-normative). |

## 7.13 Deriving
<!-- coverage: [S124 — library illustration; was S21 (evidence delta §14.14, row 34)] -->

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
