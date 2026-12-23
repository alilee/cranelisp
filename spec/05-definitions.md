# 5. Definitions
<!-- coverage: [Uncovered S121] -->

This section specifies the top-level definition forms in Cranelisp. All definitions appear at the top level of a source file or module. They introduce named functions, types, traits, macros, constants, and module structure into the program.

**Declaration heads are binders. [S113]** Every definition form in this section binds a **new** name into the **current** module. A declaration head — the name a definition form introduces — is a **binder, not a reference**, and MUST be a **bare (unqualified) symbol**. This is the settled general principle (user ruling 2026-07-18, generalized to all binder heads; the veto window closed at S112 Phase 7): it holds for **every** binder head, not only the two forms the original ruling named. A **qualified** spelling in declaration-head position — `(defn fmt/foo [x] …)`, `(deftrait (fmt/Foo f) …)`, `(deftype fmt/Foo …)` — is a **compile-time error**, and so is a **dotted** one (`(defn a.foo [x] …)`, `(deftype A.B …)` — user ruling 2026-07-21, *Binder positions* below) [S115]: there is no mechanism for declaring a name into another module; a definition always binds into the module that contains it. This is the dual of the reference rules (§8.5): a **binder** introduces a name where it is written, so it carries no module qualifier; only a **reference** reaches across modules. (`impl` is not an exception — its slot 1 echoes a trait *reference*, not a fresh binder, [§7.3](07-traits.md#73-trait-implementation).)

The **native binder special forms** are `defn`/`defn-`, `deftype`/`deftype-`, `deftrait`/`deftrait-`, and `defmacro`/`defmacro-`, together with the **method definitions inside an `impl` body**, the **method-signature names inside a `deftrait`** (a `deftrait` introduces its method names into the current module, §5.3.3 — a method-signature name such as `show` in `(deftrait Foo (show [x] Int))` is a binder, so a qualified spelling `(deftrait Foo (fmt/show [x] Int))` is a compile-time error on this same principle), the **variant-constructor names introduced by `deftype`**, and **product-type field names** (a variant constructor mints a module-level callable, §5.2.2; a product field mints the total accessor `Type.field`, §5.2.6). A sum-constructor payload label is declaration metadata for its positional payload and does not bind a callable name. [S113] [S121]

**Binder positions — where the bare-symbol rule applies. [S113]** The user's principle (2026-07-19): **you can define a name only into the module — or lexical scope — that contains the definition; you can never define a name *into another module*, only *reference* one.** A binder therefore never carries a module qualifier (`/`, §1.4.3) or a dotted path (`.`, §1.4.4): those are **reference** syntax (§8.5). A qualified or dotted spelling in **any** binder position is a compile-time error, with the diagnostic span on the offending binder name. The table enumerates every name-introducing position in the language and states the rule for each; the dual — **reference** positions, where a name crosses modules and a qualifier is permitted — is listed last for contrast.

| Position | Form / § | Kind | Rule |
|---|---|---|---|
| `defn`/`defn-` head | §5.1 | binder | bare symbol; qualified/dotted rejects [S115] |
| `deftype`/`deftype-` head | §5.2 | binder | bare symbol; qualified/dotted rejects [S115] |
| `deftype` variant-constructor name | §5.2.2 | binder | bare **uppercase** symbol; qualified/dotted/lowercase rejects [S115] |
| `deftype` product field name (mints `Type.field` accessor) | §5.2.6 | binder | bare symbol; qualified/dotted rejects [S115] [S121] |
| `deftype` sum-constructor payload label | §5.2.2, §5.2.6 | declaration metadata, not a binder | bare symbol; qualified/dotted rejects; mints no accessor [S121] |
| `deftype` type parameters | §5.2, §2.2.2 | binder (type var) | bare **lowercase** symbol; qualified/dotted rejects [S115] |
| `deftrait`/`deftrait-` head | §5.3, §7.1 | binder | bare uppercase symbol; qualified/dotted rejects [S115] |
| `deftrait` method-signature name | §5.3.3 | binder | bare symbol; qualified/dotted rejects [S115] |
| `deftrait` constructor variables (`con_var`) | §7.2 | binder (type var) | bare lowercase symbol; qualified/dotted rejects [S115] |
| `deftrait` impl-fixed variable (`(Trait [a])`) | §7.1 | binder (type var) | bare lowercase symbol; qualified/dotted rejects [S127] |
| `defmacro`/`defmacro-` head | §5.5 | binder | bare symbol; qualified/dotted rejects [S115] |
| `impl`-body method-defn head | §5.4, §7.3 | binder | bare symbol; qualified/dotted rejects [S115] |
| `const`/`const-`, `def`/`def-` head (stdlib macros) | §5.6, §5.7 | binder (post-expansion) | bare symbol; qualified/dotted rejects, **span at the written head** [S115] |
| `mod`/`mod-` name | §5.8, §8.1.2 | binder (module) | simple symbol — not qualified, not dotted; reserved words rejected (§2.9); exact `platform` also prohibited when file-derived (§8.1.2), including at top level and as the entry [Tested+Neg tests/s130_platform_refusals::pn1_reserved_platform_entry_import_and_nested_child_are_refused, tests/s130_platform_refusals::pn1_legal_prefixes_and_loaded_platform_remain_usable, crates/cranelisp-frontend/src/module_extract/tests.rs::a_declared_module_name_is_a_simple_symbol, crates/cranelisp-frontend/src/module_extract/tests.rs::a_written_marked_or_operator_module_name_is_refused] |
| `platform` name | §5.10 | binder (composes module path) | simple symbol — not qualified, not dotted |
| `defn`/`defmacro` parameters | §5.1, §5.5 | local binder | bare symbol; qualified/dotted rejects [S115] |
| `fn` (lambda) parameters | §4.5 | local binder | bare symbol; qualified/dotted rejects [S115] |
| `let` binding names | §4.3 | local binder | bare symbol; qualified/dotted rejects [S115] |
| `match` variable pattern | §6.2.4 | local binder | bare symbol; qualified/dotted rejects [S115] |
| `import`/`export` rename local-name, module alias, mount alias | §8.3.4, §8.4.4 | local binder (alias) | bare symbol; qualified/dotted rejects [S115] |
| **Reference (contrast):** `impl` slot-1 trait + slot-2 target | §7.3, §7.3.5 | reference | qualifier **permitted** — resolved by identity |
| **Reference (contrast):** `match` constructor-pattern head | §6.2.1 | reference | dotted canonical form **permitted** (`Maybe.Some`) |
| **Reference (contrast):** variable / call-head / type references | §2.3.2, §8.5 | reference | qualifier/dotted **permitted** |

All binder rows reject decisively — the principle admits no exceptions and no position carries open semantics (a binder that named another module would be defining into it, which the language does not do). The reject is a **binder-position constraint**, enforced at each binder site: a `/`-bearing (qualified, §1.4.3) or `.`-bearing (dotted, §1.4.4) token is not a legal binder, and naming one is a compile-time error with the diagnostic span on the offending name. The reader does **not** reject the token structurally — it produces a single plain symbol (`a/b`), and the qualified-vs-bare classification is applied afterward, at the binder site — so the constraint is stated and checked per-position; it is normative, not incidental to tokenization. (For the value-level local binders — `defn`/`fn` parameters, `let` names, `match` var-patterns — the check runs at the frontend build layer above the int expansion pass, per the S114 ruling on FIXME 0670.)

**Dotted binders reject exactly as qualified ones do — `.` is reserved for type/trait qualification. [S115]** The user ruled (2026-07-21) that a **dotted (`.`) spelling in ANY binder position is a compile-time error**, on the same footing as a `/`-qualified spelling: a **located** error with the diagnostic span on the offending binder name, never a silent bind. `(defn a.b [x] x)`, `(deftype A.B …)`, `(deftype P [:Int a.b])`, `(let [a.b 5] …)`, `(defn g [a.b] 1)` and `(match 1 [a.b a.b])` are all rejected. The ruling is a consequence of the binder principle above, not an addition to it: the language has no notion of defining a name into a nested path, so a dotted binder has no meaning to give. `.` in this language is **type/trait qualification syntax** (§1.4.4) — a *reference* device — and it is never a name-introducing device.

- **Reference positions are untouched.** `.` remains legal wherever a name is *referenced*: the dotted constructor-pattern head `(Maybe.Some x)` (§6.2.1), dotted field accessors `Type.field` (§5.2.6), dotted type/trait references (§8.5), and dotted module paths in `import`/`export` (§8.3, §8.4). Nothing here bans `.` generally — it bans `.` in the binder column only. The binder/reference line is exactly where the rule is drawn.
- **Rider — the qualified type-parameter cell is a clean reject too. [S115]** `(deftype (Pair prim/a b) …)` is a **located binder-reject with the span on the type parameter**, on the same diagnostic footing as every other row. It MUST NOT surface as an incidental downstream failure (e.g. a "module not found" resolution error at a degenerate zero-width span).
- **Scribe's note on the table above.** Before this ruling the table's per-row Rule column named only `/` on most rows while the prose two paragraphs up was already categorical over `/` **and** `.`. That divergence was a *mirror inside the spec* — the same defect class as the §7.1.4 duplicated-rule divergence: one requirement written twice, drifting on the copy nobody re-read. The table rows are now restated from the prose rather than maintained beside it; a future rule change edits the prose and the table together, or the table not at all.

The surface forms **`def`/`def-` and `const`/`const-` are optional library macros** ([§5.7](#57-named-values-def--def-), [§5.6](#56-constants-const--const-), [§9.10](09-macros.md#910-example-prelude-macros)) — **there is no native `def` special form.** In the illustrated library definitions they **expand** to the native binder forms (`defn`/`defmacro`), so the binder rule reaches them **after expansion**: a qualified **or dotted** head such as `(def fmt/x 1)`, `(const fmt/PI 3.14)` or `(def a.x 1)` is rejected on the same principle. [S124 — partial / two bands; was S115 (evidence delta §14.14, row 25)] Because the rejection fires on the expanded `defn`/`defmacro`, the diagnostic span MUST point at the **user's written form** — the `def`/`const` head as typed — not the synthesized expansion. [S124 — partial / two bands; was S113 (evidence delta §14.14, row 25)]

## 5.1 Function Definition (`defn` / `defn-`)
<!-- coverage: [Tested] -->

### 5.1.1 Single-Signature
<!-- coverage: [Tested tests/spec_05_definitions::defn_define_and_call] -->

```ebnf
defn_form       = '(' ('defn' | 'defn-') name docstring? params body ')'
name            = symbol
docstring       = string
params          = '[' annotated_param* ']'
annotated_param = colon_prefix symbol   (* :Type name or :Trait name *)
                | symbol                (* bare name, type inferred *)
body            = expr
```

A function definition binds a name to a function value. The parameter list uses square brackets. Each parameter is optionally preceded by a colon-prefixed type annotation.

```clojure
(defn square [x] (* x x))

(defn add [:Int x :Int y] (+ x y))

(defn show-option [:Display a] (show a))

(defn inc "Increment by one" [:Int x] (+ x 1))
```

**Semantics:**

- The name MUST be a valid **bare (unqualified)** symbol — a declaration head is a **binder**, not a reference (§5, *Declaration heads are binders*); a qualified **or dotted** spelling (`fmt/square`, `a.square`) is a compile-time error (§5, *Binder positions*). [S113] [S115]
- Parameters MUST be listed in square brackets.
- The body MUST be a single expression. Use `do` (a prelude macro) for sequencing multiple expressions.
- An optional docstring (string literal) MAY appear between the name and the parameter list.
- Parameter annotations take two forms:
  - **Concrete type**: `:Int`, `:String`, `:(Option Int)` -- constrains the parameter to that exact type.
  - **Trait constraint**: `:Num`, `:Display` -- constrains the parameter's type variable to types implementing that trait, producing a constrained polymorphic function (see [Section 7: Traits](07-traits.md)).
- When no annotation is provided, the parameter type is inferred via Hindley-Milner unification.
- The return type is always inferred; there is no return type annotation syntax.
- Parameter names MUST be unique within a parameter list, with one exception: the name `_` (underscore) is a **discard parameter** and is exempt from the duplicate name check. Each `_` is an independent discard — the value is bound to a fresh, unreferenceable variable. Multiple `_` parameters MAY appear in the same parameter list. Referencing `_` in the function body is a compile-time error. [S52]

```clojure
(defn fold [f _ acc] (f acc))              ; one discard
(fn [acc _ _] acc)                         ; multiple discards -- each is independent
```

### 5.1.2 Multi-Signature
<!-- coverage: [Tested+Neg tests/spec_05_definitions::defn_multi_clause_arity, tests/multi_arity_clause_param_51_2::rp4_unannotated_backflow_accepted_and_runs, tests/multi_arity_clause_param_51_2::poly_clause_nonoverlapping_arity_accepted_both_dispatch, tests/multi_arity_clause_param_51_2::backflow_pinned_param_call_with_wrong_type_rejected_neg, tests/multi_arity_clause_param_51_2::f3_delegation_chain_backflow_accepted_and_runs, tests/multi_arity_clause_param_51_2::recursive_poly_clause_accepted_matches_standalone_twin, tests/spec_05_definitions::constrained_clause_nonoverlapping_arity_dispatches_two_instantiations — full matrix: plan/s112-0628-ic-wave.md §1] [Tested tests/multi_arity_clause_param_51_2::cross_arity_sibling_self_call_from_poly_clause_accepted_matches_standalone_twin — a cross-arity sibling self-call from a polymorphic clause (green in S127 wave 4's full run; the turn is older and not dated by `qa`)] -->

```ebnf
defn_multi_form = '(' ('defn' | 'defn-') name docstring? variant+ ')'
variant         = '(' params body ')'
```

A multi-signature function definition provides multiple variants with different parameter lists. The implementation dispatches to the appropriate variant based on the concrete argument types at each call site, determined after type inference.

```clojure
(defn size "Return the number of elements"
  ([:(Vec Int) v] (vec-len v))
  ([:(List Int) l] (list-len l)))
```

Each clause's parameters are inferred exactly as for a single-signature `defn`
(§5.1.1). A parametric type still MUST supply its type argument where the
grammar requires it (`:(Vec Int)`, not bare `:Vec` — §5.2, §3). A clause
parameter MAY be left polymorphic on the same terms as a single-signature
`defn`: it is an ambiguous-type error **only when the equivalent standalone
function would also fail to infer it** (§3.11), never merely because it belongs
to a multi-signature form. Type flows across clauses through ordinary call
resolution — see **Inference** below.

**Semantics:**

- All variants MUST share the same function name.
- Each variant is a parenthesized form containing a parameter list in square brackets and a body expression.
- An optional docstring MAY appear between the name and the first variant.
- Dispatch is resolved statically at compile time based on inferred argument types. If no variant matches the concrete types at a call site, it is a compile-time error.
- Variants MAY have different numbers of parameters.
- The mangled name for each variant is the function name followed by `$` and the parameter types joined by `+`. For example, `size` with a `Vec` parameter becomes `size$Vec`.
- **The multi-variant form is available only for `defn`/`defn-`.** The anonymous `fn` ([§4.5](04-expressions.md#45-lambda-expression)) is single-arity — a lambda takes exactly one `[params] body`, and the parenthesised multi-arity clause form is a parse error for `fn`.
- **Clauses must be distinguishable for dispatch.** Two clauses of **different arity** always dispatch by argument count. Two clauses of the **same arity** dispatch by their concrete argument types (after inference, §7.4.4). Two same-arity clauses whose signatures **can unify** — such that one concrete argument tuple could match both — are a **dispatch-ambiguity compile-time error**, reported at the definition (both colliding clauses named), not silently resolved by clause order. **The unifiability judgment is made on the clause signatures *as written* — the pre-inference parameter annotations — never on the types inference later settles.** A same-arity pair whose *written* signatures can unify is a definition-time ambiguity error **even if** inference would later settle the two clauses disjoint (for example when an internal sibling self-call pins one clause to a concrete type). The program `(defn t ([x] x) ([:Int y] y) ([a b] (t "s")))` is rejected **by design**: the `[x]` clause's written signature (`x` unannotated) can unify with the `[:Int y]` clause's `[Int]`, so the two same-arity clauses are a definition-site ambiguity — notwithstanding that the internal `(t "s")` self-call would pin the `[x]` clause to `[String]` and thereby settle the two disjoint. The remedy is to **annotate the clause so the written signatures are disjoint** (here, `([:String x] x)`). This is precisely what §5.1.2 constrains: dispatch *ambiguity*, **not** the presence of polymorphism. A **genuinely-polymorphic** clause is admissible whenever it does not overlap a same-arity sibling (see **Inference** below). [Tested+Neg tests/spec_05_definitions::same_arity_unifiable_clauses_definition_site_error_neg, tests/spec_05_definitions::same_arity_unifiable_clauses_call_site_ambiguous_neg] [Settled 2026-07-18 (user ruling, M1): "can unify" is judged on the WRITTEN (pre-inference) clause signatures; the as-landed pre-drain check implements exactly this reading, and its rejection of the internal-pin program above is correct by design]

**Inference — clause-equivalent to separate mutually-recursive functions.**

A multi-signature `defn` is **inference-equivalent to its clauses written as
separate, mutually-recursive functions that happen to share one dispatched
name.** Each clause is type-checked per §5.1.1, under the two-pass
registration/checking discipline of §5.13.1 (all clause signatures register
first, then all bodies are checked). Type annotations on a clause parameter are
**descriptive, not rigidity-adding** — a written type variable does not add
rigidity of its own ([§3.3](03-types.md#33-type-variables); written ≡ unwritten,
[§3.3.1](03-types.md#331-a-bare-type-variable-is-an-inference-variable-with-a-name));
a parameter's type comes from usage.

A **self-call from one clause to a sibling clause is an ordinary call.** It
resolves (by arity, then — among same-arity clauses — by argument types,
§7.4.4) to a specific sibling clause and unifies the argument types with that
clause's parameter types, **exactly as a call to any other function does.**
There is no independence barrier: matching parameter identifiers across clauses
carry types across clauses precisely because a sibling self-call pins them
through the callee clause's signature, just as calling a separate function would.

```clojure
;; The 2-arg clause's self-call to the 3-arg clause pins p, rot : Int through
;; the 3-arg clause's inferred signature — exactly as calling a separate
;; function would. This MUST type-check.
(defn rp4
  ([p rot]     (let [q (rp4 p rot 0)] p))        ; => (Fn [Int Int] Int)
  ([p rot idx] (add-i64 p (add-i64 rot idx))))   ; => (Fn [Int Int Int] Int)
```

`add-i64` pins the 3-arg clause to `(Fn [Int Int Int] Int)`; the 2-arg clause's
`(rp4 p rot 0)` resolves to that clause and pins `p` and `rot` to `Int`. The
definition type-checks identically to the same logic written as two separate
mutually-recursive functions `rp4a`/`rp4b`.

A clause parameter is an **ambiguous-type compile-time error only when the
equivalent standalone function would also fail to infer it** — i.e. neither the
clause's own body nor any sibling self-call that reaches it pins the parameter's
type at a codegen-reaching position (genuine §5.1.1 / §3.11 ambiguity). A
parameter is **not** an error merely because a sibling clause was "not
consulted": no such barrier exists.

A clause left **genuinely polymorphic** — e.g. `([:a x] x)`, itself a valid
standalone function — is **admissible** in a multi-signature `defn`. The
separate-mutually-recursive-functions equivalence implies it directly, and
§5.1.2 constrains dispatch *ambiguity*, not the presence of polymorphism. Its
coexistence with a same-arity sibling is governed by the overlap rule above: it
is admitted when the two clauses' signatures **cannot** unify (both clauses
compile and dispatch), and is a dispatch-ambiguity error, reported at the
definition, when they **can** — the same rule that governs any two same-arity
clauses.

### 5.1.3 Auto-Currying
<!-- coverage: [Tested tests/spec_05_definitions::defn_auto_curry_call_with_fewer_args] -->

When any function (single or multi-signature) is called with fewer arguments than it declares, the call returns a closure that captures the provided arguments and accepts the remaining ones. This is auto-currying.

```clojure
(defn add [x y] (+ x y))

(let [inc (add 1)]
  (inc 5))              ; -> 6
```

### 5.1.4 Redefinition
<!-- coverage: [Uncovered S121] -->

A `defn` entered in a later compilation cluster may replace an already
committed callable under
[`repl/spec/18-redefinition.md` §18.1](../repl/spec/18-redefinition.md#181-callable-redefinition).
A same-language-type replacement is legal with callers and hot-reloads the
existing slot. A language-type-changing replacement is legal only when the
existing definition has no blocking dependent under §18.2; otherwise it is
rejected before publication and the prior definition remains live.
Changing between `defn` and `defn-` is not a body or type edit: visibility is
immutable during live redefinition, so the change is rejected with the prior
definition and source retained. It requires persisted-source reload/restart or
a new name.

For a multi-signature `defn`, the unit of redefinition is the whole overload
family and its language type is the complete clause-signature set (§18.3).

## 5.2 Type Definition (`deftype` / `deftype-`)
<!-- coverage: [S130 — partial: the opaque type's name written outside its module is uncovered; its cell is allocated, red, and is not built in S130 (condition 97, cell G1; S130 evidence delta §6.20); otherwise Tested+Neg tests/deftype_constructor_form_rulings_s116.rs::deftype_content_free_paren_constructor_rejected_neg, tests/deftype_constructor_form_rulings_s116.rs::deftype_empty_field_list_arm_rejected_neg, tests/deftype_constructor_form_rulings_s116.rs::deftype_nullary_constructor_sharing_type_name_rejected_neg, tests/deftype_constructor_form_rulings_s116.rs::deftype_unit_zero_field_product_control_green] -->

```ebnf
deftype_form   = '(' ('deftype' | 'deftype-') type_head docstring? type_body ')'
type_head      = name                         (* monomorphic *)
               | '(' name type_var+ ')'       (* polymorphic *)
type_var       = symbol                        (* lowercase *)
type_body      = field_list                    (* product type — empty field_list = unit *)
               | constructor+                  (* sum type *)
field_list     = '[' field_def* ']'            (* product position: zero fields legal (the unit type) *)
field_def      = colon_prefix symbol           (* :Type fieldname *)
constructor    = name                                (* nullary — bare name *)
               | '(' name docstring ctor_fields? ')' (* documented ctor; fields optional *)
               | '(' name ctor_fields ')'            (* data constructor *)
ctor_fields    = '[' field_def+ ']'            (* constructor arm: at least one field *)
```

The parenthesized arms require **content** — a docstring, a field list, or both. There is no `'(' name ')'` production: see §5.2.2, *Parentheses on a constructor require content*. [S115] An **empty field list is legal only in product position** (`type_body = field_list`, the unit type `(deftype Unit [])`): a constructor arm's field list is `ctor_fields`, which requires **at least one field**, so `(Ctor [])` inside a sum type is not admitted — see §5.2.2, *An empty field list is legal only in product position*. [S115]

A type definition introduces an algebraic data type (ADT) into scope. Three shapes are supported: product types, sum types, and enums.

`deftype` makes the type name, constructors and generated product accessors
public. `deftype-` defines an **opaque type**: its type name MAY be written
anywhere, including in another module's type annotation (for example,
`:grid/Grid`). All its constructors and generated product accessors are
private under [§8.7.3](08-modules.md#873-private-name-semantics). Constructor
privacy applies both to value uses and to constructor patterns. A product's
shared spelling denotes the publicly nameable type in a type position and
the private constructor in a value or pattern position. [S130 — cell allocated, red; not built in S130: condition 97, cell G1 (S130 evidence delta §6.20)]

Opacity does not change value display: values retain their ordinary type and
constructor display, for example `:grid/Grid (Grid 7)`; no opaque placeholder
is substituted. [S130 — cell allocated; holds today: a clause of cell G1, condition 97 (S130 evidence delta §6.20)]

The `type_head` name is a **binder** (§5, *Declaration heads are binders*) — a **bare (unqualified)** symbol; a qualified **or dotted** head (`(deftype fmt/Point …)`, `(deftype (fmt/Pair a b) …)`, `(deftype A.B …)`) is a compile-time error (§5, *Binder positions*). The type parameters are binders on the same rule — `(deftype (Pair prim/a b) …)` is a **located** reject with the span on the parameter, not an incidental resolution failure. [S113] [S115]

### 5.2.1 Product Type (Single Constructor)
<!-- coverage: [Tested+Neg tests/deftype_constructor_form_rulings_s116.rs::deftype_unit_zero_field_product_control_green, tests/deftype_constructor_form_rulings_s116.rs::deftype_product_constructor_sharing_type_name_control_green, tests/deftype_constructor_form_rulings_s116.rs::deftype_nullary_constructor_sharing_type_name_rejected_neg] -->

When the type body is a bracketed field list, the type name doubles as the sole constructor.

```clojure
(deftype Point [:Int x :Int y])

(deftype (Pair a b) [:a first :b second])
```

- `Point` is both the type name and the constructor: `(Point 3 4)` constructs a value.
- Fields are alternating `:Type name` pairs within brackets.
- The constructor behaves as a function: `Point :: (Fn [Int Int] Point)`.

**The zero-field product is the unit type. [S115]** An empty field list is the degenerate case of this same form, and it is how a **unit type** — a type with exactly one value and no data — is written:

```clojure
(deftype Unit [])
```

This is not a new construct; it is `field_list` with zero `field_def`s, so it needs no grammar of its own. Its sole constructor is nullary, hence a **value, not a function** (§5.2.7): `Unit :: Unit`, and `(defn mk [x] Unit)` has type `(Fn [a] Unit)`. The name doubles as the constructor exactly as in every other product type.

The alternative spelling `(deftype Unit)` — a bare head with no body at all — is **rejected**, and deliberately so (user ruling 2026-07-21): a `deftype` with no body is the shape of a **truncated declaration**, and the compiler's existing `deftype missing constructors` diagnostic is what catches it. Legalising the bare spelling would convert a caught truncation (`(deftype Color)`, where the author meant `(deftype Color Red Green Blue)`) into a silently-declared unit type. The brackets are cheap and they make the intent explicit.

### 5.2.2 Sum Type (Multiple Constructors)
<!-- coverage: [Tested+Neg tests/deftype_constructor_form_rulings_s116::deftype_mixed_bare_nullary_and_fielded_control_green, tests/deftype_constructor_form_rulings_s116::deftype_content_free_paren_constructor_rejected_neg, tests/deftype_constructor_form_rulings_s116::deftype_empty_field_list_arm_rejected_neg, tests/deftype_constructor_form_rulings_s116::deftype_documented_nullary_sharing_type_name_rejected_neg] -->

When the type body contains one or more constructor forms, each introduces a distinct variant.

```clojure
(deftype (Option a)
  None
  (Some [:a val]))

(deftype Shape
  (Circle [:Float radius])
  (Rect [:Float width :Float height]))
```

- **Nullary constructors** (no fields) are written as bare names: `None`, `Red`.
- **Data constructors** carry fields in a bracketed list: `(Some [:a val])`.
- Each constructor MAY have an optional docstring after its name.
- Nullary constructors are values: `None :: (Option a)`.
- Data constructors are functions: `Some :: (Fn [a] (Option a))`.
- A constructor name is a **binder** (§5, *Declaration heads are binders*; user ruling 2026-07-19) — it mints a module-level callable, so it MUST be a **bare uppercase** symbol. A qualified **or dotted** spelling (`(deftype Shape (fmt/Circle …))`, `(deftype Shape (Shape.Circle …))`) is a compile-time error, with the diagnostic span on the constructor name: you can define a constructor only into the module that contains the `deftype`, never into another module. This holds in both constructor arms — the nullary bare-name arm and the parenthesized data-constructor arm. (Lowercase constructor names are separately rejected as ill-formed — a lowercase ctor would be callable but unmatchable, since a lowercase pattern symbol binds a variable, §6.2.4.) [S113]
- A **product field name** is likewise a binder — it mints a module-level total accessor `Type.field` (§5.2.6), so it MUST be a **bare** symbol. A sum-constructor payload label is not a binder and mints no accessor, but it is still declaration syntax and MUST also be bare. A qualified **or dotted** spelling (`(deftype T [:Int fmt/r])`, `(deftype T (C [:Int a.r]))`) is a compile-time error, span at the field name or payload label. [S113] [S115] [S121]

**Constructor and field binders are unique within one type.** Constructor names
within a single `deftype` MUST be pairwise distinct, across bare nullaries,
documented nullaries, and data-constructor arms. Repeating a constructor name is
a compile-time error located at the second occurrence. Thus each variant has one
constructor binder and one canonical `Type.Ctor` referent (§8.5.2); a later arm
MUST NOT replace or overload an earlier arm.

Named product-field binders within a single `deftype` MUST likewise be pairwise
distinct. Repeating one is a compile-time error located at the second
occurrence; `(deftype T [:Int a :Int a])` is rejected at the second `a`.
Payload labels in distinct sum-constructor arms MAY repeat because they mint no
name and are used only as positional declaration metadata. These rules do not
prohibit distinct product types from reusing a field name; cross-type reuse is
governed by the bare-alias ambiguity rules in §8.6.5. (User rulings 2026-07-22
and 2026-09-02.)

**Parentheses on a constructor require content. [S115]** A constructor written in parens is in parens *because* it takes parameters and/or carries a docstring; with neither, the parens are illegal (user ruling 2026-07-21). `(deftype Flag (Flag))` is a **parse error**, and so is the empty `(deftype Flag ())`. The bare-name spelling above is not a stylistic preference for nullary constructors — it is the **only** spelling, save for the documented case:

```clojure
(deftype Color Red Green Blue)                    ; legal — bare nullary names
(deftype Color (Red) Green Blue)                  ; ILLEGAL — empty parens on Red
(deftype Signal (Ping "a documented nullary") Pong) ; legal — the docstring is the content
(deftype (Maybe a) (Nothing) (Just [:a val]))     ; ILLEGAL — write Nothing bare
(deftype (Maybe a) Nothing (Just [:a val]))       ; legal
```

A **documented** nullary keeps its parens and has no other spelling — the docstring has nowhere else to go. (The documented nullary must still not share its type's name; see the same-name rule below — that is why the example uses `Ping` inside `Signal`, not `Flag` inside `Flag`.) The §2.2.2 grammar was tightened to match this prose, which is confirmed rather than softened.

**A nullary constructor is a value, so no position spells it `(Ctor)`. [S115]** This is the principle beneath the rule above, and it reaches **every** position — definition, pattern, and value. Parens denote **application** (and, in pattern position, field-binding); a nullary constructor is a **value**, not an application, and it has no fields to bind, so there is nothing for parens to do. Applying a value is never the same as writing the value elsewhere — `Unit` and `(Unit)` are not interchangeable, and the language does not encourage the confusion (user ruling 2026-07-21). Consequently `(Ctor)` is illegal wherever it appears:

- **Definition:** `(deftype Flag (Flag))` — a parse error (above).
- **Pattern:** `(None)` / `(Red)` — illegal; a nullary is matched by its bare name (§2.5.1, §6.2.1, §6.2.2).
- **Value:** `(None)` / `(Unit)` — ill-formed, because a nullary constructor is not callable (§4.2.1, §5.2.7); the value is written bare as `None` / `Unit`.

**An empty field list is legal only in product position. [S115]** The field-list bracket attaches to two different things, and the empty case `[]` means opposite things in each. A **product type's** field list attaches to the *type* — it sits at the `deftype` level, after the optional docstring — and its zero-field case `(deftype Unit [])` is the **only** spelling of a zero-field product, so it stays legal (§5.2.1). A **constructor arm's** field list attaches to a *variant* — it sits inside the arm's parens — and its zero-field case is **redundant**: the bare name already spells a nullary variant, so an empty bracket pair inside an arm adds nothing and is **illegal** (user ruling 2026-07-21, settling the question left open at S115). Thus `(deftype Something (Unit []))` is illegal (an empty arm field list); `(deftype Unit [])` is legal (a zero-field product). The grammar reflects this: constructor arms take `ctor_fields` (`field_def+`), the product body takes `field_list` (`field_def*`) — §5.2.

```clojure
(deftype Unit [])                        ; legal   — zero-field product (the unit type)
(deftype Something (Unit []))            ; ILLEGAL — empty field list in a constructor arm
(deftype Flag (Flag []))                 ; ILLEGAL — same, and (Flag) is already illegal above
```

**A nullary constructor MUST NOT share its type's name. [S115]** `(deftype Flag Flag)` is **illegal**, and so is the parenthesized `(deftype Flag (Flag))` (already illegal under the parens-require-content rule above). A nullary constructor that repeats the type name declares a type whose single value is spelled identically to the type and carries nothing — the unit type, written the long way round. The unit type has a spelling of its own: the zero-field product `(deftype Unit [])` (§5.2.1). (User ruling 2026-07-21.)

**The docstring never enters this verdict.** [S115] A *documented* nullary sharing its type's name — `(deftype Flag (Flag "a documented nullary"))` — is **illegal** on exactly the same ground: `(Flag "doc")` is a **nullary constructor named `Flag` inside type `Flag`**, and adding a docstring does not change what it is (this closes the S115 question of whether the same-name rule reaches the documented spelling — it does; a docstring is not a rescue). There is therefore **no** legal spelling of a documented nullary that shares its type's name — the undocumented `(deftype Flag Flag)`, the content-free `(deftype Flag (Flag))`, and the documented `(deftype Flag (Flag "doc"))` are all rejected; write the unit type as `(deftype Unit [])` instead. A documented nullary that does **not** share its type's name is unaffected — `(None "Represents absence")` inside `(Opt a)` is legal (§5.2.5), because `None` is not the name of its sum type.

The same-name rule bites **only** on a *nullary* constructor sharing the type name. A **product** constructor sharing the type name is legal, normal, and untouched — that is precisely what §5.2.1 defines:

```clojure
(deftype Point [:Int x :Int y])   ; legal — Point is type and sole constructor
(deftype Unit [])                 ; legal — the zero-field case of the same form
(deftype Flag Flag)               ; ILLEGAL — nullary constructor repeating the type name
```

A nullary constructor sharing the name of some *other* type is unaffected; the rule is about the type being defined.

> **Implementation note (non-normative).** The definition-position and arm-shape rejects in this subsection are not yet live. The implementation at S115 **accepts** `(deftype Flag (Flag))`, `(deftype Color (Red) Green Blue)`, `(deftype (Maybe a) (Nothing) (Just [:a val]))`, `(deftype Flag Flag)`, the documented same-name `(deftype Flag (Flag "a documented nullary"))`, and the empty-arm-field-list `(deftype Something (Unit []))` / `(deftype Flag (Flag []))`; it already rejects `(deftype Flag ())` (`empty constructor`), `(deftype Unit)` (`deftype missing constructors`), and the standalone truncated `(deftype None "…")` (`deftype missing constructors`), and already accepts `(deftype Unit [])`. Enforcement of the new rejects is scheduled for **S116**. In pattern position the implementation likewise accepts `(Red)` / `(None)` today; in value position `(None)` / `(Unit)` are already rejected (a non-`Fn` value is not callable — a type error). Until the definition/pattern enforcement lands, a program using a now-illegal form will compile — that is a known implementation gap, not a licence.

### 5.2.3 Enum (All Nullary)
<!-- coverage: [Tested crates/cranelisp-typecheck/src/adt/tests.rs::test_register_enum_type, tests/repl_introspection.rs::deftype_display_enum, tests/spec_05_definitions.rs::deftype_enum_construct_and_match, tests/examples.rs::every_example_runs_with_documented_exit, tests/generic_ctor_tag_threshold::fieldless_generic_constructor_at_1024_displays_repl, tests/generic_ctor_tag_threshold::fieldless_only_type_at_1024_matched_and_dropped_in_parent — an all-nullary type has no inline-range bound: its constructor at tag 1,024 is displayed, matched and dropped inside a parent] -->

An enum is a sum type where all constructors are nullary.

```clojure
(deftype Color Red Green Blue)
```

This is syntactically a sum type with no field lists. Enum values are represented as bare integer tags at runtime, without the inline-range bound that applies to sum types mixing nullary constructors and constructors with fields ([§C.6.2](appendix-c-nfr.md#c62-allocation-pressure); reference layout in [§12.1.4](12-runtime.md#1214-algebraic-data-types)).

Each variant is a **bare** name — the empty-paren spelling `(deftype Color (Red) Green Blue)` is a parse error (§5.2.2), and no variant may repeat the type's own name, so `(deftype Flag Flag)` is illegal; a type with one valueless inhabitant is the unit type `(deftype Unit [])` (§5.2.1). [S115]

### 5.2.4 Explicit Type Parameters and Field Types
<!-- coverage: [Tested+Neg tests/spec_05_definitions::deftype_omitted_field_types_rejected_without_partial_registration_neg, tests/spec_05_definitions::deftype_bare_head_rejects_undeclared_field_type_variable_neg, crates/cranelisp-typecheck/src/adt/tests.rs::test_explicitly_parameterised_product_type] -->

A bare type head declares no type parameters and therefore defines a monomorphic type. A parenthesized type head declares the polymorphic type's complete ordered parameter list. Every type variable used in a field type MUST name one of those declared parameters; fields MUST NOT introduce or infer type parameters.

Every field MUST carry a written type and has the form `:Type name`. A field name without a preceding type annotation is a syntax error located at that field name, whether the type head is bare or parenthesized. This rule applies equally to product fields and fields in constructor arms.

```clojure
(deftype Point [:Int x :Int y])            ; legal — monomorphic product
(deftype Unit [])                          ; legal — monomorphic zero-field product
(deftype (Pair a b) [:a first :b second])  ; legal — complete polymorphic declaration
(deftype (Maybe a) None (Some [:a value])) ; legal — explicit field type in an arm

(deftype Pair [first second])               ; ILLEGAL — field type required
(deftype (Pair a b) [first second])         ; ILLEGAL — field type required
(deftype Pair [:a first])                   ; ILLEGAL — bare head declares no `a`
(deftype (Box a) [:a value :b extra])       ; ILLEGAL — head does not declare `b`
```

### 5.2.5 Docstrings on Types and Constructors
<!-- coverage: [Tested+Neg tests/spec_05_definitions::deftype_with_docstring_does_not_affect_construct_or_match, tests/deftype_constructor_form_rulings_s116.rs::deftype_documented_nullary_control_green, tests/deftype_constructor_form_rulings_s116.rs::deftype_documented_nullary_sharing_type_name_rejected_neg] -->

An optional docstring MAY appear after the type head (before the body) and after each constructor name (before its field list).

```clojure
(deftype (Option a) "An optional value"
  (None "Represents absence")
  (Some "Wraps a present value" [:a val]))
```

`(None "Represents absence")` is a **documented nullary** constructor: it keeps its parens because the docstring is the content, and this is its only spelling. Dropping the docstring means dropping the parens too — plain `None` — since parens with neither docstring nor field list are a parse error (§5.2.2). [S115] This documented nullary is legal because `None` is **not** the name of its type (`Option`); a documented nullary that *shares* its type's name is illegal — the docstring never rescues a same-name nullary (§5.2.2, *The docstring never enters this verdict*). A documented nullary carries **no** field list — never a spurious `(None "…" [])` (§5.2.2, *An empty field list is legal only in product position*). [S115]

### 5.2.6 Generated Accessors
<!-- coverage: [S130 — partial: an opaque type's accessors refused outside its module are a clause of cell G1, allocated (S130 evidence delta §6.20); otherwise S127 — partial: Tested+Neg tests/spec_05_definitions::accessor_cross_type_duplicate_field_name, tests/spec_05_definitions::bare_field_ambiguity_message_lists_both_alternatives, tests/spec_field_accessor::sum_payload_label_extracts_by_match_and_mints_no_accessor_neg; accessors of two types sharing a field spelling; the registration prerequisite and the accessor and trait-method refusal are uncovered (S127 evidence delta §11, §12 condition 51)] -->

For each named field of a **product type**, a total accessor function is automatically generated. **The canonical name of the accessor is the dotted form `Type.field`** — e.g. `Box.v`, `Point.x` — available wherever `Type` is in bare scope (§8.5.2) and the accessor is accessible under §8.7.3. For `deftype-`, making the type name available does not expose its generated accessors (§5.2). [S130 — cell allocated; holds today: a clause of cell G1, condition 97 (S130 evidence delta §6.20)] This mirrors the language's qualified-display convention used everywhere else (`:primitives/Int`, `:(Fn [a] a) user/id`): the fully-qualified `Type.field` is the primary, displayed/reported name of the accessor (FIXME 0365/0439, settled S91).

The **unqualified accessor name** (`v`, `x`) is a **convenience projection** of the canonical accessor into module scope. It contributes `Type.field` as a candidate for that spelling; it is not a separate function. When several in-scope types contribute the same spelling, registration must first succeed under §8.6.4; ordinary use-site resolution (§8.6.5) then selects one by type, or the source uses the canonical `Type.field` form. [Tested tests/spec_05_definitions::accessor_cross_type_duplicate_field_name, tests/spec_05_definitions::bare_field_ambiguity_message_lists_both_alternatives — accessors of two types are both admitted, a use selects by type, and an unconstrained use lists both; two accessors never overlap under §8.6.4, because their receiver types differ]

Product accessors are total -- they always succeed:

```clojure
(deftype Point [:Int x :Int y])

(Point.x (Point 3 4))   ; -> 3   (canonical accessor)
(x (Point 3 4))         ; -> 3   (bare alias — unambiguous here)
;; Point.x :: (Fn [Point] Int)
;; Point.y :: (Fn [Point] Int)
```

Sum-constructor payload labels do **not** generate accessors. A sum value can
carry different variants at runtime, so a generated `Type.field : Type -> a`
would require a partial runtime check outside the language's explicit matching
construct. Payload extraction therefore uses `match`:

```clojure
(deftype (Option a) None (Some [:a unwrap]))

(match option
  [(Some value) value
   None fallback])

Option.unwrap   ; undefined — `unwrap` is payload metadata, not a member
unwrap          ; undefined — no bare accessor is introduced
```

Product accessor functions are first-class values and can be passed as arguments or bound to variables. The canonical `Type.field` form is always first-class. An unqualified accessor is also first-class when ordinary argument, result, annotation, or surrounding expected-type constraints select exactly one candidate (§8.6.5).

**Duplicate product field names share an unqualified spelling, not a canonical identity.** Two product type definitions MAY use the same field name (for example, `(deftype Box [:Int v])` and `(deftype Cup [:Bool v])`). Their canonical accessors `Box.v : (Fn [Box] Int)` and `Cup.v : (Fn [Cup] Bool)` are distinct and valid wherever the accessors are accessible under §8.7.3. [S130 — cell allocated; holds today: a clause of cell G1, condition 97 (S130 evidence delta §6.20)] In `(v box)`, `box : Box` eliminates `Cup.v`, so the call resolves to `Box.v`; `(v cup)` analogously resolves to `Cup.v`. A use with no constraints that select exactly one candidate is ambiguous and MUST use `Box.v` or `Cup.v` (§8.6.5). The compiler MUST NOT choose a winner by declaration or import order.

After successful registration, and subject to accessor privacy (§8.7.3), the field stays reachable: [S130 — cell allocated; holds today: a clause of cell G1, condition 97 (S130 evidence delta §6.20)]
- via the canonical accessor `Box.v` / `Cup.v` (§8.5.2) — **always valid**, in both the unique and contested cases, same-module and cross-module. This is the primary form; it is never an "escape hatch" because it is the accessor's real name;
- cross-module, via module-qualified names (§8.5.1) — `m/Box.v` (or the bare `m/v` where it resolves) reaches the module's accessor.

The accessor and a same-named trait method retain distinct canonical identities: `Box.v` denotes the accessor, while `HasV.v` denotes the trait method. If their complete schemes unify, exposing both under `v` in one module scope MUST be refused at registration (§8.6.4), even if every call is qualified. [Tested+Neg tests/spec_05_definitions::impl_method_named_like_field_accessor_registers_beside_accessor, tests/spec_05_definitions::impl_method_named_like_field_accessor_bare_call_is_ambiguous_neg, tests/spec_05_definitions::impl_method_with_distinct_name_registers_beside_accessor — a field accessor and a trait method whose schemes unify are refused under one spelling, with or without a bare call; a method of a distinct name registers beside the accessor (green from S127 wave 3; S127 evidence delta §11.1, §12 condition 51)]

Candidate selection is scoped to the shared unqualified spelling only. It never changes either canonical accessor and never affects unrelated names. Sum payload extraction remains positional `match` semantics under §6 and creates no accessor candidate.

### 5.2.7 Constructor Semantics
<!-- coverage: [Tested+Neg tests/deftype_constructor_form_rulings_s116.rs::deftype_content_free_paren_constructor_rejected_neg, tests/deftype_constructor_form_rulings_s116.rs::deftype_empty_field_list_arm_rejected_neg, tests/deftype_constructor_form_rulings_s116.rs::deftype_nullary_constructor_sharing_type_name_rejected_neg, tests/deftype_constructor_form_rulings_s116.rs::deftype_unit_zero_field_product_control_green] -->

- **Nullary constructors** are values, not functions. Entering a nullary constructor at the REPL displays its type. Because a nullary constructor is a value, it is written **bare** in value position — `Unit`, `None` — never `(Unit)` / `(None)`: parens denote application, and applying a non-`Fn` value is ill-formed (§4.2.1). This is the value-position instance of the cross-position principle that no position spells a nullary constructor `(Ctor)` (§5.2.2). [S115]
- **Data constructors** are functions. They participate in auto-currying: `(let [f Some] (f 42))` works.
- Constructor names MUST be capitalized — a **bare uppercase** symbol; a lowercase constructor name is rejected as ill-formed, and a qualified **or dotted** spelling is a compile-time error (§5.2.2). [S115]
- A nullary constructor is written **bare**; parens on a constructor require a docstring and/or a field list, so the content-free `(Ping)` is a parse error while the documented `(Ping "doc")` is legal (§5.2.2) — provided the documented nullary does not share its type's name (a docstring does not rescue a same-name nullary; §5.2.2, *The docstring never enters this verdict*). An empty field list inside an arm — `(Ping [])` — is also illegal (§5.2.2, *An empty field list is legal only in product position*). [S115]
- A **nullary** constructor MUST NOT repeat its type's name (§5.2.2); a **product** constructor sharing the type name is the normal case (§5.2.1), including the zero-field unit type `(deftype Unit [])`. [S115]
- Constructor tags are assigned sequentially starting from 0 in definition order.

### 5.2.8 Redefinition
<!-- coverage: [Uncovered S121] -->

A committed nominal type may be re-established under the same name only with
the same runtime and naming structure. Visibility, product/sum shape,
alpha-equivalent type parameters, constructor identities/order/tags and payload
types/arities are structural; product field/accessor names, types and order are
also structural. Type and constructor docstrings and positional sum-payload
labels are non-structural. The complete rule and atomic-rejection guarantee are
[`repl/spec/18-redefinition.md` §18.5](../repl/spec/18-redefinition.md#185-type-declaration-re-establishment).

## 5.3 Trait Declaration (`deftrait` / `deftrait-`)
<!-- coverage: [the children unchanged by S127 keep their annotations; the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_declaration_accepted, tests/s127_impl_fixed::impl_fixed_binding_inferred_and_dispatches] -->

```ebnf
deftrait_form  = '(' ('deftrait' | 'deftrait-') trait_head docstring? method_sig+ ')'
trait_head     = name                         (* simple trait *)
               | '(' name type_var ')'        (* higher-kinded trait *)
               | '(' name '[' type_var ']' ')' (* conventional trait, impl-fixed variable *)
method_sig     = '(' name docstring? '[' param* ']' ( type_expr | expr ) ')'
                 (* trailing type_expr => required; any other expr => default method
                    whose type is inferred (§7.1, §7.1.5). param* throughout. *)
param          = ':' type_expr symbol          (* typed parameter *)
               | symbol                        (* bare -- implementing type *)
type_expr      = 'self'                       (* implementing type *)
               | symbol                        (* named type or type var *)
               | '(' 'Fn' '[' type_expr* ']' type_expr ')'   (* function type *)
               | '(' name type_expr+ ')'       (* applied type *)
```

A trait declaration introduces a named interface with one or more method signatures. All methods use named parameters in brackets. A method signature has exactly **one** element after the parameter bracket: a **type expression** makes the method **required**; any other **expression** makes it a **default** method whose type is inferred from that body, optionally pinned by an ordinary `:Type` annotation on the body. There is no three-element `[params] ret_type body` form. [S115] The trait head (`name` in the grammar above) is a **binder** — a **bare (unqualified) uppercase symbol** (§5, *Declaration heads are binders*, and [§7.1](07-traits.md#71-trait-declaration)); a qualified **or dotted** head is a compile-time error (§5, *Binder positions*). [S113] [S115]

### 5.3.1 Simple Traits
<!-- coverage: [Tested+Neg tests/spec_07_traits::user_trait_simple, tests/spec_05_definitions::deftrait_impl_and_dispatch, tests/s127_impl_fixed::impl_fixed_display_pasteable, tests/repl_redefinition::s130_dt1_undetermined_default_is_refused_before_publication, tests/repl_redefinition::s130_dt1_annotations_repair_and_failed_clusters_publish_nothing, tests/repl_redefinition::s130_dt1_free_parts_and_unbroken_default_cycles_are_refused] -->

```clojure
(deftrait Display "Convert a value to its string representation"
  (show "Return string form of value" [x] String))

(deftrait Eq "Equality comparison"
  (= "Test equality" [a b] Bool))
```

- All methods use named parameters in brackets. Bare parameter names default to the implementing type.
- `self` (lowercase) in return type position refers to the implementing type.
- A required method ends with a return **type expression**; a default method ends with a **body expression** whose type is inferred (§7.1.5). Which one it is, is discriminated at resolution — the trailing element is a return type iff it resolves as a type expression. The declaration MUST determine each method's result under §7.1.5's declaration-time result rule; a default with an undetermined result is refused at `deftrait` with the repairing annotation named. [Tested+Neg tests/repl_redefinition::s130_dt1_undetermined_default_is_refused_before_publication, tests/repl_redefinition::s130_dt1_annotations_repair_and_failed_clusters_publish_nothing, tests/repl_redefinition::s130_dt1_free_parts_and_unbroken_default_cycles_are_refused]
- An optional docstring MAY appear on the trait itself and on each method.

**Conventional trait with an impl-fixed variable. [S127]**
`(deftrait (Lookup [a]) (contains? [:a needle stack] Bool))` uses the same
`self` rules: `stack` is the implementing type. The bracketed `a` is shared
across signatures and default templates and fixed by each impl. Other method
variables remain caller-chosen. The declaration, occurrence and conformance
rules are [§7.1](07-traits.md#71-trait-declaration) and
[§7.3.6](07-traits.md#736-inline-constraints-on-type-arguments).

### 5.3.2 Higher-Kinded Traits
<!-- coverage: [Tested+Neg tests/spec_07_traits::hkt_deftrait_declaration_with_type_constructor_parameter_succeeds, tests/spec_07_traits::deftrait_bare_return_convar_never_applied_rejected_neg, tests/spec_07_traits::deftrait_bare_arg_convar_never_applied_rejected_neg — one constructor parameter; a second parameter is refused: tests/spec_07_traits::s124_deftrait_second_parameter_located_parse_error_neg; the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_declaration_accepted] -->

When the trait head includes its single type constructor parameter, the trait operates on type constructors rather than concrete types.

```clojure
(deftrait (Functor f) "Mappable container"
  (fmap "Apply function to values inside container"
    [:(Fn [a] b) f :(f a) x] (f b)))
```

- The type parameter `f` represents a type constructor (e.g., `Option`, `List`).
- Method signatures MAY use the type parameter applied to type variables: `(f a)`.
- HKT method parameters do not use bare names for `self`; instead, all parameters have explicit type annotations.
- **Kind is determined by usage.** A parenthesized head `(deftrait (X a) …)` is the higher-kinded form **only if** its head variable is **applied** (`(a b)`) somewhere in the method signatures. A parenthesized head whose variable is never applied is **malformed**; a conventional (kind-`*`) trait uses `self`, with a bare head or a bracketed impl-fixed head `(deftrait (X [a]) …)`. [S127] See [§7.1](07-traits.md#71-trait-declaration) and [§7.2.1](07-traits.md#721-constructor-variables).

### 5.3.3 Trait Semantics
<!-- coverage: [Tested+Neg tests/spec_05_definitions::deftrait_impl_and_dispatch, tests/spec_07_traits::trait_method_no_impl_then_recovery, tests/spec_07_traits::deftrait_qualified_method_name_rejected_binder_neg, tests/dotted_binder_reject_0702::deftrait_dotted_method_name_rejected_binder_neg — a declared method dispatches to its implementation and is refused at a type with none; a qualified or dotted method name is refused] -->

- A trait declaration introduces method names into scope. These names cannot be used until at least one implementation is provided. Each method-signature name is a **binder** (§5, *Declaration heads are binders*) — a **bare (unqualified)** symbol; a qualified **or dotted** method name (`(deftrait Foo (fmt/show [x] Int))`, `(deftrait Foo (Foo.show [x] Int))`) is a compile-time error (§5, *Binder positions*). [S113] [S115]
- Method signatures declare the type contract. Implementations MUST conform to the declared signature.

### 5.3.4 Redefinition
<!-- coverage: [Uncovered S121 — kept at S127: trait re-declaration has no cell. The impl-fixed binder that S127 adds to the interface comparison has none either, and none is allocated while the implementation of S127-Q2 is carried (S127 evidence delta §13.6)] -->

A committed trait may be re-established under the same name only with an
equivalent interface, including the impl-fixed binder and its relationships
to method types, modulo alpha-renaming. [S127] Documentation updates are live,
and a same-interface default-body edit affects only future impl realizations. The precise interface
boundary and atomic-rejection rule are
[`repl/spec/18-redefinition.md` §18.6](../repl/spec/18-redefinition.md#186-trait-declaration-re-establishment).

## 5.4 Trait Implementation (`impl`)
<!-- coverage: [Tested+Neg tests/spec_07_traits::trait_impl_concrete_type, tests/spec_07_traits::qualified_impl_trait_reference_resolves_canonical_home_and_dispatches, tests/spec_07_traits::qualified_impl_trait_reference_neg_does_not_mint_written_qualifier_into_method_name, tests/spec_07_traits::qualified_hkt_impl_trait_reference_resolves_canonical_home_and_dispatches; the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_binding_inferred_and_dispatches, tests/s127_impl_fixed::impl_fixed_undetermined_or_conflicting_binding_neg, tests/s127_impl_fixed::impl_fixed_overlap_bindings_agree] -->

```ebnf
impl_form      = '(' 'impl' impl_head impl_target method_defn+ ')'
impl_head      = trait_ref                        (* conventional trait reference *)
               | '(' trait_ref con_var ')'        (* higher-kinded trait reference + echoed binder *)
trait_ref      = trait_name
               | module_path '/' trait_name       (* module-qualified reference *)
impl_target    = type_name                        (* conventional concrete:  Int *)
               | '(' type_name type_arg+ ')'      (* conventional applied:    (Option Int), (Option :Display a) *)
               | '(' trait_ref con_target ')'     (* HK trait-constructor pairing: (Functor Option) *)
type_arg       = type_name                        (* concrete type or type var *)
               | colon_prefix symbol              (* inline constraint: :Display a *)
method_defn    = '(' 'defn' name params body ')'  (* follows defn syntax *)
```

A trait implementation provides method bodies for a specific type. Slot 1
**references the declared trait**: the conventional form accepts either a bare
or module-qualified trait reference, and the higher-kinded form combines that
reference with the declaration's echoed constructor-variable binder. Thus
`Display` and `text.display/Display` are alternative references to the same
trait when they resolve to the same declaration; neither spelling binds a new
trait. Slot 2 **names the target**: a **type** for a conventional trait
(`(impl Display Int …)`, `(impl text.display/Display Int …)`,
`(impl Display (Option :Display a) …)`), a
**trait-constructor pairing** `(Trait Constructor)` for a higher-kinded trait
(`(impl (Functor f) (Functor Option) …)`). The authoritative grammar, examples,
and rationale live in [§7.3](07-traits.md#73-trait-implementation).

For a declaration `(deftrait (Lookup [a]) …)`, the conventional impl is
`(impl Lookup Target …)`: neither slot echoes `[a]`. Checking signatures and
bodies determines the shared binding; undetermined or conflicting bindings
refuse the impl, and overlapping impls must agree (§7.3.6). [S127]

This reference grammar does not apply to a `deftrait` declaration head. A
declaration head is the bare-only binder specified by §5.3; qualifying it
remains a compile-time error.

> **Kind-matching (settled).** The precise **impl-target kind-matching
> table** — exactly which targets are well-kinded for a given trait head, and
> which are rejected and with what diagnostic — is settled in
> [§7.3.5](07-traits.md#735-kind-checking-of-impl-targets): a conventional
> (kind-`*`) trait target MUST be a **type** (a bare/under-applied constructor
> is a kind-mismatch), and a higher-kinded trait target MUST be a bare
> constructor whose arity matches the con_var's usage-derived kind (a
> fully-applied type, a primitive, or a wrong-arity constructor is rejected).
> The `impl` *syntax* above (echo-the-head, slot-2 target shape) is likewise
> settled.

### 5.4.1 Concrete Implementation
<!-- coverage: [Tested tests/spec_07_traits::user_trait_simple, tests/spec_07_traits::trait_impl_on_enum_adt_with_match_over_all_constructors, tests/spec_07_traits::trait_multiple_impls] -->

```clojure
(impl Display Int
  (defn show [self] (int-to-string self)))

(impl Display Color
  (defn show [c]
    (match c
      [Red "Red"
       Green "Green"
       Blue "Blue"])))
```

### 5.4.2 Concrete ADT Instantiation
<!-- coverage: [Tested tests/spec_07_traits::polymorphic_impl_on_concrete_adt_instantiation] -->

```clojure
(impl Display (Option Int)
  (defn show [self]
    (match self
      [None "None"
       (Some x) (show x)])))
```

This implements Display for `(Option Int)` specifically. The `(show x)` call in the `Some` arm dispatches to the `Int` implementation.

### 5.4.3 Polymorphic Implementation
<!-- coverage: [S122 — partial. Registration and constant-body dispatch are Tested+Neg: tests/spec_07_traits::conventional_impl_poly_applied_target_accepts_and_dispatches, tests/spec_07_traits::constrained_applied_user_ctor_impl_target_unknown_trait_rejected_neg. The monomorphised method calling its constraint (`(show x)`) is Tested in every mode: tests/spec_07_traits::parametric_impl_instance_calls_same_impl_at_nested_type_all_modes, tests/spec_07_traits::parametric_impl_instance_calls_other_parametric_impl_all_modes (ACT-1034, resolved)] -->

```clojure
(impl Display (Option :Display a)
  (defn show [self]
    (match self
      [None "None"
       (Some x) (show x)])))
```

- `:Display a` constrains the type variable `a` to types that implement `Display`.
- The implementation methods become constrained polymorphic functions, monomorphised at each call site.
- `(show (Some 42))` generates a specialization `show$Option$Int`.

### 5.4.4 Higher-Kinded Implementation
<!-- coverage: [Tested+Neg tests/spec_07_traits::qualified_hkt_impl_trait_reference_resolves_canonical_home_and_dispatches, tests/spec_07_traits::hkt_impl_targets_bare_type_constructor_not_applied_form, tests/spec_07_traits::hkt_impl_on_user_well_kinded_adt_dispatches, tests/spec_07_traits::hkt_impl_pairing_head_qualified_bad_module_rejected_no_dispatch_neg, tests/spec_07_traits::hkt_impl_pairing_head_qualified_different_module_same_named_trait_rejected_not_registered_neg; Tested+Neg tests/spec_07_traits::hkt_impl_echo_renamed_convar_accepted, crates/cranelisp-typecheck/src/traits/impl_check/constructor_variable_tests.rs::hb1_another_spelling_is_the_same_implementation, crates/cranelisp-typecheck/src/traits/impl_check/constructor_variable_tests.rs::hb2_shape_trait_and_arity_are_still_required — another spelling of the constructor variable is accepted] -->

For HKT traits, the impl matches the declared head's **shape** in slot 1
while referencing the trait either bare or qualified, and
names a trait-constructor pairing `(Functor Option)` in slot 2 (the constructor
named in the pairing is bare, never an applied type — see
[§7.3.4](07-traits.md#734-higher-kinded-implementation)):

```clojure
(impl (Functor f) (Functor Option)
  (defn fmap [g x]
    (match x
      [None None
       (Some v) (Some (g v))])))
```

The same trait may be referenced as `(fmt/Functor f)` when its canonical home
is module `fmt`. The constructor-variable binder may have a different spelling
from the declaration; §7.3 governs matching up to bound-variable renaming.

### 5.4.5 Implementation Semantics
<!-- coverage: [Tested+Neg tests/impl_redefinition_dispatch.rs::reimpl_same_type_hot_reloads_dispatch, tests/impl_redefinition_dispatch.rs::reimpl_omitting_a_method_reverts_it_to_the_trait_default, tests/impl_redefinition_dispatch.rs::reimpl_default_then_override_then_default_cycles, tests/impl_redefinition_dispatch.rs::reimpl_neg_type_changing_body_rejected_and_prior_impl_keeps_dispatching; the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_binding_inferred_and_dispatches, tests/s127_impl_fixed::impl_fixed_undetermined_or_conflicting_binding_neg, tests/s127_impl_fixed::impl_fixed_reimpl_preserves_binding] [S125 — a generated implementation is not redefined by a later form (§9.6.1): allocated, T-Q5] [Tested+Neg tests/impl_redefinition_dispatch.rs::s127_duplicate_impl_pair_neg_run, tests/impl_redefinition_dispatch.rs::s127_duplicate_impl_pair_neg_repl, tests/impl_redefinition_dispatch.rs::s127_two_impls_of_distinct_pairs_in_one_cluster_control, tests/impl_redefinition_dispatch.rs::s127_duplicate_impl_later_turn_replacement_control — two `impl` forms for one pair in one cluster are refused as a duplicate, naming the trait and the type and located at the second; neither body dispatches; impls of distinct pairs and a later-turn replacement are accepted (green from S127 wave 4; S127 evidence delta §8.3, §19.19, §19.22)] -->

- `impl` has no private variant. All trait implementations are visible wherever both the trait and type are visible — i.e., wherever both are reachable through the current module's transitive import closure. See [§5.11.1](#5111-impl-visibility--transitive-import-closure) for the full visibility rule and worked example, and [§7.11.1](07-traits.md#7111-impl-visibility--transitive-import-closure) for resolution-side consequences.
- Method definitions within `impl` follow `defn` syntax but MUST NOT include docstrings (the docstring comes from the trait declaration).
- The method parameter count and types MUST conform to the trait's declared signature.
- Method bodies are type-checked against the instantiated trait signature.
  An override of a default is free of the default body's argument requirements
  but MUST preserve its independently fixed result type, even when the default
  cannot accept the target, under [§7.1.5](07-traits.md#715-default-method-implementations).
  For an impl-fixed trait variable, conformance determines the one shared
  binding under §7.3.6 while preserving caller-chosen method variables. [S127]
- A re-`impl` MUST preserve the committed impl-fixed binding as required by
  REPL §18.7; preserving only each method's source parameter spelling is
  insufficient. A changed binding requires a new interface/re-establishment,
  not ordinary body replacement. [S127]
- A compilation cluster MUST NOT contain two `impl` forms for the same
  `(trait, target-type)` pair. Such a duplicate refuses the whole cluster;
  neither form supersedes the other within that cluster.
- **Redefinition is whole-pair hot-reload.** [S115] Subject to the declaring-module
  rule in [§7.3](07-traits.md#73-trait-implementation), in a later turn,
  re-entering an `impl` for a `(trait, target-type)` pair replaces the previous
  implementation only after the complete candidate conforms to the immutable trait interface. Subsequent
  dispatch uses the new method bodies; an omitted default is materialized from
  the trait's current template. A failed candidate changes nothing, and an
  implementation MUST NOT confirm the form while continuing to dispatch to the
  first implementation. The complete atomic and introspection contract is
  [`repl/spec/18-redefinition.md` §18.7](../repl/spec/18-redefinition.md#187-impl-redefinition--re-entering-an-impl);
  source replacement is
  [`repl/spec/15-session-persistence.md` §15.6](../repl/spec/15-session-persistence.md#156-redefinition).

Definitions generated by a macro call are subject to the redefinition refusal
in [§9.6.1](09-macros.md#961-redefinition-of-macro-generated-definitions),
including where whole-pair hot reload would otherwise permit replacement.

## 5.5 Macro Definition (`defmacro` / `defmacro-`)
<!-- coverage: [Tested tests/spec_05_definitions::defmacro_registers_with_display] -->

```ebnf
defmacro_form  = '(' ('defmacro' | 'defmacro-') name docstring? macro_params body ')'
               | '(' ('defmacro' | 'defmacro-') name docstring? macro_clause+ ')'
macro_params   = '[' symbol* ('&' symbol)? ']'
macro_clause   = '(' macro_params body ')'
```

A macro definition introduces a compile-time transformation. The macro body is a Cranelisp function that receives its arguments as `Sexp` values and MUST return a `Sexp` value. Macros run during the macro expansion phase, before AST construction and type checking.

```clojure
(defmacro when "Conditional returning (Some body) when condition is true, else None" [cond body]
  `(if ~cond (Some ~body) None))

(defmacro my-add [& args]
  `(+ ~@args))
```

**Semantics:**

- The macro name is a **binder** (§5, *Declaration heads are binders*) — a **bare (unqualified)** symbol; a qualified **or dotted** head (`(defmacro fmt/when …)`, `(defmacro a.when …)`) is a compile-time error (§5, *Binder positions*). [S113] [S115]
- The macro body MUST have return type `Sexp`. A macro that returns a different type (e.g., `Int`) is a compile-time error.
- `&` before the last parameter captures remaining arguments as an `(SList Sexp)` value (variadic).
- Macro bodies are compiled with Cranelift and executed via JIT during expansion. They have access to the full language, including all functions and macros defined before them.
- Macros are expanded recursively: a macro may expand to forms containing other macro calls. An expansion limit (implementation-defined, at least 500 iterations) prevents infinite expansion.
- Quasiquote (`` ` ``), unquote (`~`), and unquote-splicing (`~@`) provide convenient syntax for constructing `Sexp` return values. See [Section 9: Macros](09-macros.md) for full expansion semantics.
- A `defmacro` MAY have multiple `([params] body)` clauses. Each clause is tried in order; the first whose parameter count and bracket-pattern constraints match the call site is selected. See [Section 9.2.6](09-macros.md#926-multi-clause-macros) for multi-clause macro semantics.
- A successful macro redefinition affects future expansions only. Existing
  expanded definitions keep their compiled expansion until typechecked again;
  reload and restart re-expand authored source with the then-current macro.
  See [`repl/spec/18-redefinition.md` §18.4](../repl/spec/18-redefinition.md#184-macro-redefinition).
- Macro visibility is immutable during live redefinition. Changing between
  `defmacro` and `defmacro-` is rejected atomically and requires
  persisted-source reload/restart or a new name.

### 5.5.1 Zero-Argument Macros (Bare-Symbol Expansion)

A macro with zero parameters expands when referenced as a bare symbol, without parentheses:

```clojure
(defmacro always-one [] (SexpInt 1))

always-one   ; -> 1 (no parens needed)
```

### 5.5.2 Multi-Form Expansion (`begin`)

A macro MAY return `(begin form1 form2 ...)` to splice multiple top-level forms into the enclosing scope. `begin` is handled by the macro expander. In batch (file) source code it is NOT valid as a user-authored top-level form (the file itself already provides the cluster scope per §5.13.1). At the REPL, `begin` IS valid as a user-authored cluster boundary -- see [§5.13.2](#5132-repl-input-boundary-and-begin-clusters).

```clojure
(defmacro def-pair [name a b]
  `(begin
    (defn ~(make-name1 name) [] ~a)
    (defn ~(make-name2 name) [] ~b)))
```

## 5.6 Constants (`const` / `const-`)
<!-- coverage: [S124 — library-only / mismatch; was Tested tests/spec_11_stdlib::macro_const_int, tests/spec_11_stdlib::macro_const_string, tests/exemplar.rs::batch_const_macro_in_main (evidence delta §14.14, row 26)] -->

This subsection is a non-normative library illustration (§9.10). The language
requires no macro with this name. Binder and diagnostic requirements apply to
the native forms emitted by expansion (§5, §9.3.5).

```ebnf
const_form = '(' ('const' | 'const-') name expr ')'
```

A constant definition creates an inline substitution. Every reference to the constant name is replaced with the value expression at compile time.

```clojure
(const PI 3.14)
(const ANSWER 42)
(const GREETING "hello")

(* PI 2.0)   ; expands to (* 3.14 2.0)
```

**Semantics:**

- `const` is a library macro, not a built-in special form. It expands to a zero-argument `defmacro` that returns the quoted value.
- The `name` is a **binder** (§5, *Declaration heads are binders*) — a **bare (unqualified)** symbol; a qualified **or dotted** head (`(const fmt/PI 3.14)`, `(const a.PI 3.14)`) is a compile-time error (§5, *Binder positions*). [S124 — partial / two bands; was S115 (evidence delta §14.14, row 27)] Because `const` expands to a `defmacro`, the binder rule bites on that expansion, but the diagnostic span MUST point at the written `const` head, not the synthesized form (§5, macro-surface note). [S124 — partial / two bands; was S113 (evidence delta §14.14, row 27)]
- The value expression MUST be a literal or a form that can be quoted as `Sexp`. It is not evaluated -- it is substituted syntactically.
- `const-` creates a module-private constant.

## 5.7 Named Values (`def` / `def-`)
<!-- coverage: [S124 — library-only; was Tested tests/spec_11_stdlib::macro_def_basic, tests/spec_11_stdlib::macro_def_expression (evidence delta §14.14, row 28)] -->

This subsection is a non-normative library illustration (§9.10). The language
requires no macro with this name. Binder and diagnostic requirements apply to
the native forms emitted by expansion (§5, §9.3.5).

```ebnf
def_form = '(' ('def' | 'def-') name expr ')'
```

A named value definition evaluates its expression once and binds the result to a name.

```clojure
(def ten (+ 5 5))
(def pi 3.14)

(show ten)   ; -> "10"
```

**Semantics:**

- `def` is a library macro, not a built-in special form. It expands to a `begin` containing a zero-argument function definition and a zero-argument macro that calls it.
- The `name` is a **binder** (§5, *Declaration heads are binders*) — a **bare (unqualified)** symbol; a qualified **or dotted** head (`(def fmt/x 1)`, `(def a.x 1)`) is a compile-time error (§5, *Binder positions*). [S124 — partial / two bands; was S115 (evidence delta §14.14, row 29)] Because `def` expands to a `defn`/`defmacro` pair, the binder rule bites on that expansion, but the diagnostic span MUST point at the written `def` head, not the synthesized form (§5, macro-surface note). [S124 — partial / two bands; was S113 (evidence delta §14.14, row 29)]
- The expression is evaluated once (as the body of a zero-argument function). References to the name expand to calls to that function.
- Unlike `const`, the value expression IS evaluated. This means `def` can bind computed values, not just literals.
- `def-` creates a module-private named value.

## 5.8 Module Declaration (`mod`)
<!-- coverage: [Tested tests/spec_08_modules::synthetic_primitives_module_available, tests/spec_08_modules::qualified_ref_to_missing_module_errors_neg, tests/spec_08_modules::module_cycle_detection_neg] -->

```ebnf
mod_form = '(' 'mod' module_name ')'
module_name = symbol
```

A module declaration introduces a submodule. It triggers module loading: if a source file with the corresponding name exists as a sibling of the current module's file, it is loaded; otherwise an empty file is created.

```clojure
(mod math)
(mod utils)
```

**Semantics:**

- `(mod name)` MUST contain exactly one module name argument.
- The module name MUST be a simple symbol (not qualified, not dotted).
- `mod` is processed during the module loading phase, before macro expansion and AST construction. It is NOT an AST node.
- `mod` does not switch into the child module. In a REPL, use `/mod name` to switch.
- `mod-` declares a private submodule. Access follows [§8.7.3](08-modules.md#873-private-name-semantics). See [Section 8.2.3](08-modules.md#823-private-submodule-declaration).

## 5.9 Import and Export
<!-- coverage: [Tested tests/spec_08_modules::import_specific_name_compiles_and_runs, tests/spec_08_modules::import_glob_brings_in_all_exports] -->

```ebnf
import_form = '(' 'import' import_body ')'
import_body = '[' import_spec+ ']'
import_spec = module_name '[' (name | '*')+ ']'

export_form = '(' 'export' export_body ')'
export_body = '[' export_spec+ ']'
export_spec = module_name '[' (name | '*')+ ']'
```

Imports bring names from other modules into the current scope. Exports re-export names from submodules through the current module.

```clojure
(import [math [sin cos] io [print read-line]])

(import [core.collections [*]])   ; import all public names

(export [math [sin] utils [*]])
```

**Semantics:**

- `import` and `export` are processed during the module loading phase, before macro expansion and AST construction. They are NOT AST nodes.
- `[*]` imports or exports all public names from the specified module.
- Imported names are available as bare (unqualified) symbols in the current module.
- Even without an explicit import, names from other modules can be referenced using qualified syntax: `math/sin`.
- All non-prelude modules receive an implicit `(import [prelude [*]])`. The prelude itself and the `primitives` module are exempt.
- The grammar above is a summary. The full grammar — including module aliases `(mod alias)`, symbol-rename pairs `(source local)`, member globs `Type.*`, and selective dotted members — is defined in [§8.3](08-modules.md#83-import) (import) and [§8.4](08-modules.md#84-export) (export). Renames and module aliases are symmetric across import and export.
- See [Section 8: Modules](08-modules.md) for full module resolution semantics.

## 5.10 Platform Declaration
<!-- coverage: [S10] -->

```ebnf
platform_form = '(' 'platform' platform_name ')'
platform_name = symbol
```

A platform declaration specifies which platform DLL provides IO primitives for the program. It is **only valid in the entry module**.

```clojure
(platform stdio)
```

**Semantics:**

- The platform name MUST be a **simple symbol** — not a string literal, and **not qualified, not dotted** (the same constraint `mod` places on a module name, §5.8). The name is a binder that composes the synthetic module path `platform.<name>` and the DLL search path, so a qualified or dotted spelling (`(platform foo/stdio)`, `(platform std.io)`) would mint a bogus module path and is a compile-time error, span at the platform name. This is the module-phase analogue of the general binder rule (§5, *Binder positions*): you name a platform to load, you do not define a name into another module. [S113]
- `platform` is only valid in the entry module. A `platform` form in any other module is a compile-time error.
- Non-entry modules that need platform functions MUST use `(import [platform.stdio [*]])` instead.
- `platform` is processed during the module loading phase, before macro expansion. It is NOT an AST node.
- See [Section 10: IO Model](10-io.md) for platform loading and IO semantics.

## 5.11 Visibility
<!-- coverage: [S130 — partial: the opaque type's name written outside its module is uncovered; its cell is allocated, red, and is not built in S130 (condition 97, cell G1; S130 evidence delta §6.20); otherwise S127 — partial: Tested tests/spec_05_definitions::private_defn_callable_in_module — a private function used in its own module; no cell for the other private forms; access by other modules is annotated at §8.7.3 (S126 evidence delta §35)] -->

All definitions are **public by default**. A `-` suffix on the definition keyword makes the definition private, except that `deftype-` leaves the type name publicly nameable while making its constructors and generated accessors private (§5.2). [S130 — cell allocated, red; not built in S130: condition 97, cell G1 (S130 evidence delta §6.20)]

| Public | Private | Definition |
|---|---|---|
| `defn` | `defn-` | Function |
| `deftype` | `deftype-` | Type; the private variant is opaque as defined in §5.2 [S130 — cell allocated, red; not built in S130: condition 97, cell G1 (S130 evidence delta §6.20)] |
| `deftrait` | `deftrait-` | Trait |
| `defmacro` | `defmacro-` | Macro |
| `const` | `const-` | Library constant macro (illustrative) |
| `def` | `def-` | Library named-value macro (illustrative) |
| `mod` | `mod-` | Submodule |

**Semantics:**

- Import, qualified-reference and export access to private names follow [§8.7.3](08-modules.md#873-private-name-semantics).
- `impl` has no private variant. Trait implementations are always visible wherever both the trait and the type are in scope. The phrase "in scope" means **reachable through the transitive import closure of the current module** — see §5.11.1 for the precise rule and worked example, and cross-references to [§7.11](07-traits.md#711-scope-and-visibility) (trait-side) and [§8.4.8](08-modules.md#848-implicit-impl-re-export) (module-side).
- `import`, `export`, and `platform` have no private variants.

### 5.11.1 Impl Visibility — Transitive Import Closure
<!-- coverage: [S130 — no cell: an impl on an opaque type answers from outside its module, probed (S130 evidence delta §3.23); was S66] -->

A trait implementation `(impl Trait Type ...)` declared in module L is visible in module N when **both** the trait `Trait` and the type `Type` are reachable from N through the transitive closure of N's `import` declarations. An implementation MUST NOT require N to directly import L for the impl to be visible; if L's impl is reachable through any chain of imports (or re-exports — see §8.4.8) that brings `Trait` and `Type` into N's scope, the impl is in scope at N.

This matches the "instances are global within the import closure" semantics found in Haskell-family type-class systems: users do not enumerate impls in import or export lists; impls follow the trait and type wherever those names go.

**Worked example.** Three modules:

```clojure
;; --- l.cl ---
(deftype Color Red Green Blue)
(deftrait Display (show [self] String))
(impl Display Color
  (defn show [c] (match c [Red "Red" Green "Green" Blue "Blue"])))

;; --- m.cl ---
(import [l [Color Display Red Green Blue]])
(export [l [Color Display Red Green Blue]])

;; --- n.cl ---
(import [m [Color Display Red Green Blue]])
;; n.cl does NOT import l directly.
(defn describe [c] (show c))   ; OK -- (impl Display Color) from L is visible to N
```

N reaches `Display` and `Color` through M's re-export of L's names. The `(impl Display Color)` declared in L is therefore visible at N's call to `show`, and the call resolves to L's `Color` impl — even though N never wrote `(import [l ...])`. This applies symmetrically whether N reaches the trait/type via explicit re-export (`(export [l [...]])`), via a glob re-export (`(export [l [*]])`), or via direct import of L from a module that itself imports L.

**Visibility is a property of the trait + type pair, not the impl form.** An impl becomes invisible from N only when at least one of `Trait` or `Type` is unreachable from N. In particular, a private trait (`deftrait-`, see §5.11) cannot reach beyond L's submodule subtree. The type name introduced by `deftype-` is publicly nameable (§5.2); constructor privacy alone does not make that type unreachable. The import-closure requirement above still applies. [S130 — no cell: an impl on an opaque type answers from outside its module, probed (S130 evidence delta §3.23); was S66]

**A trait *method* is a sufficient trait-side entry point (D2, user ruling
2026-07-19). [Tested+Neg tests/nullary_return_dispatch_method_only_import::method_import_single_of_two_dispatches, tests/nullary_return_dispatch_method_only_import::method_only_import_no_impl_diagnostic_names_owning_trait]** The "reach `Trait`" leg above is
satisfied by reaching **any of the trait's methods**: importing a method of
`Trait` directly (`(import [home [m]])`, without importing the `Trait` name)
brings `Trait`'s canonical home into N's import closure and suffices to
**dispatch** `m` — the trait name need not separately be in scope. This governs
dispatch only; **declaring** an impl still requires slot 1 to be a resolvable
trait reference (§7.3). A method-only import does not make the bare trait name
resolve, but the module-qualified trait reference is independently
self-sufficient under §8.5. See
[§7.11.2](07-traits.md#7112-method-import-dispatch--a-method-reference-suffices)
for the full ruling and its edge cells.

**Implementation note (non-normative).** The lookup mechanism — pre-computed per-module impl index, on-demand walk of `current_module.imports`, or another shape — is **implementation-defined**. The spec pins the visibility rule, not the algorithm.

## 5.12 Docstrings
<!-- coverage: [Tested tests/spec_05_definitions::docstring_does_not_affect_call] -->

Definitions MAY include an optional docstring -- a string literal placed between the name and the parameter list (or body).

| Form | Docstring position |
|---|---|
| `defn` | Between name and params: `(defn name "doc" [params] body)` |
| `deftype` | After type head: `(deftype Name "doc" ...)` |
| `deftrait` | After trait head: `(deftrait Name "doc" ...)` |
| Trait method | After method name: `(method "doc" [params] ret_or_body)` |
| Constructor | After constructor name: `(CtorName "doc" [:Type field])` |
| `defmacro` | Between name and params: `(defmacro name "doc" [params] body)` |

**Semantics:**

- Docstrings are stored in the compilation metadata and are available for introspection (e.g., via REPL `/doc` command).
- Docstrings have no effect on program semantics.
- `const`, `def`, `impl`, `mod`, `import`, `export`, and `platform` do not support docstrings.

The **module-level** analogue of a docstring is the *module preamble* (§8.16) — a **leading `;;` comment block** at the head of a module file (file-header docs) that documents the module as a whole. The lexis is deliberately asymmetric to a docstring: a `defn` docstring is a leading *string literal* (anchored by the binding form), whereas the module preamble is a *comment block*. A module has no binding form to carry a leading string literal unambiguously, and file-header comments are where module documentation naturally lives — so the module preamble uses comment lexis (§8.16.6 explains the asymmetry in full). Like a docstring it is metadata-only, and it is read via the `/doc <module>` family.

## 5.13 Definition Ordering
<!-- coverage: [Tested+Neg tests/process_form_dispatch::process_form_dispatch_begin_cluster_resolves_mutual_forward_ref, crates/cranelisp-typecheck/src/program/register/tests.rs::same_cluster_duplicate_direct_definition_is_rejected_during_registration] -->

All non-macro definitions registered together at file scope, or in one REPL
`begin`, form one **compilation cluster**. Within one cluster, a canonical
function name MUST be introduced by at most one `defn` or `defn-` form. A
second separate form for the same canonical name is an illegal redefinition
attempt: its binding head does not refer to the earlier definition, and the
form neither replaces nor augments that definition. The cluster is rejected
without committing either form. Multiple bodies or dispatch variants for one
function MUST instead be clauses of the single explicit
multi-signature form in §5.1.2. This rule does not alter redefinition across
compilation clusters: a later REPL input that redefines a definition committed
by a prior input remains governed by
[`repl/spec/18-redefinition.md` §18](../repl/spec/18-redefinition.md#18-redefinition-semantics--guarded-publication-and-stable-identities).
[Tested+Neg crates/cranelisp-typecheck/src/program/register/tests.rs::same_cluster_duplicate_direct_definition_is_rejected_during_registration] [Settled 2026-09-03 (user ruling)]

```clojure
;; Illegal in one file, and equally illegal inside one REPL `begin` cluster:
(defn qloop [x] x)
(defn qloop [x y] (qloop x))

;; The explicit multi-signature form is the legal spelling:
(defn qloop
  ([x] x)
  ([x y] (qloop x)))
```

### 5.13.1 Functions, Types, Traits, and Implementations
<!-- coverage: [Tested tests/spec_05_definitions::defns_mutual_forward_references, tests/spec_05_definitions::impl_body_uses_impl_declared_later_in_cluster, tests/spec_07_traits::s124_q7_d_box_first_repl, tests/spec_07_traits::s124_q7_d_opt_first_repl, tests/spec_05_definitions::s127_forward_type_signature_run, tests/spec_05_definitions::s127_forward_type_field_run, tests/spec_05_definitions::s127_forward_type_impl_target_run, tests/spec_05_definitions::s127_forward_type_impl_trait_run, tests/spec_05_definitions::s127_forward_type_mutual_run, tests/spec_09_macros::macro_expanded_begin_impl_before_deftype_dispatches, tests/spec_03_types::helper_after_users_generalised — function and implementation-body forward references; a written type or trait declared later in the cluster, in a signature, a field, an impl target, an impl's trait and a mutual pair (each with an `_earlier_control` twin); a helper written after its users is generalised before them (green from S127 wave 4; S127 evidence delta §8.1, §9.1, §12 condition 54)] -->

Non-macro definitions of functions, types, traits, and implementations in one
cluster MAY reference each other freely, including by forward reference. The
cluster registration, dependency-order checking and generalization, and
all-or-nothing publication are defined by [§3.5.2](03-types.md#352-two-pass-checking). A function may
therefore call another function defined later in the cluster, and a trait
implementation may reference types or functions not yet encountered at that
point in the source. Macros do not share this forward-reference rule: §9.12
processes them in source order, and a `defmacro` becomes available only after
its checkpoint succeeds.

```clojure
;; Forward reference: is-even calls is-odd before it is defined
(defn is-even [n]
  (if (= n 0) true (is-odd (- n 1))))

(defn is-odd [n]
  (if (= n 0) false (is-even (- n 1))))
```

### 5.13.2 REPL Input Boundary and `begin` Clusters
<!-- coverage: [S129 — partial: Tested+Neg tests/process_form_dispatch::process_form_dispatch_begin_cluster_resolves_mutual_forward_ref, tests/process_form_dispatch::process_form_dispatch_bare_forward_ref_errors_clearly — the cluster's forward reference and the bare forward reference's refusal. The per-form refusal of a module-load failure and the refusal of a module-phase declaration inside a `begin` are tested on their rows (green from S127 wave 3; S127 evidence delta §15.5). Retention of completed members after a failure other than a module load is partial on its row (S129 evidence delta §20.6)] -->

In the REPL, **each input is a single top-level form**. Forward references to definitions defined in subsequent REPL inputs are NOT supported -- non-`begin`-grouped forms are processed in source order, one per eval. A reference in a REPL input to a name that has not yet been defined is an error, with the same diagnostic shape as a reference to a non-existent identifier.

**Incomplete form at end of input.** The REPL accumulates input across continuation lines until delimiters balance, then submits the form. If input ends (EOF — Ctrl-D, or the end of piped input) while a top-level form is still incomplete (unbalanced delimiters), the implementation MUST produce a parse error; the incomplete buffer MUST NOT be silently discarded. This mirrors the rule that a complete form at the prompt is submitted and executed: an incomplete form cannot be submitted, so its arrival at EOF is an error. [Tested tests/repl_negative.rs::parse_error_unclosed_paren_neg]

Mutual recursion in the REPL is expressed via `(begin form₁ form₂ ... formN)`.
The non-macro definitions in that input form one **cluster** governed by
§3.5.2. It publishes atomically (all-or-nothing) only if every definition
succeeds. Within that cluster, §5.13.1's MAY-reference-freely rule applies
across its non-macro forms. This is the REPL analogue of the file-scope
two-pass behaviour. A `defmacro` is instead a source-ordered checkpoint
governed by §9.12.1.

If a member of a REPL `begin` fails, members that completed successfully before
it MUST stay in effect, whatever the failure kind, including a module-load
failure, a macro-expansion error, or any other per-member refusal. Members
after the failing member MUST NOT be processed. For a module-load failure,
[§8.5.4 edge 5](08-modules.md#854-auto-loading) also applies.
For example, in `(begin (defn h [] 1) (p.c/f))`, if the definition
succeeds and loading `p.c` for the later expression fails, `h` remains
available. This does not permit partial publication of a failed non-macro
definition cluster. [S129 — partial: for a module-load failure, Tested+Neg tests/s127_module_rules::begin_refusal_is_per_form, tests/s127_module_rules::begin_successful_definition_survives_later_refusal, tests/s127_module_rules::begin_refusal_control, tests/s127_module_rules::begin_four_members_expression_refused, tests/s127_module_rules::begin_four_members_definition_refused, tests/s127_module_rules::begin_annotation_load_refused_before_later_definition — a module-load failure inside a `begin` is refused per top-level form: a completed macro stays, a refused cluster publishes nothing, and a definition that succeeded before a refused expression stays callable; a type named only in an annotation is found before a later definition publishes (green from S127 wave 3; S127 evidence delta §15.5, §19.7). For a failure other than a module load: retention after a type error is read by the leg 3 session clause of tests/repl_persist::s129_mixed_begin_definitions_reach_the_backing_file, a known-defect cell that is red on its file clauses (condition 72); retention after a macro-expansion error, and that members after the failing member are not processed, have no cell (S129 evidence delta §20.6, §21.4)]

```clojure
;; REPL: forward reference within a single cluster -- OK
(begin
  (defn is-even [n] (if (= n 0) true (is-odd (- n 1))))
  (defn is-odd  [n] (if (= n 0) false (is-even (- n 1)))))

;; REPL: forward reference across separate inputs -- ERROR
(defn f [] (g 1))    ; ERROR: g is not defined
(defn g [x] x)       ; (defining g now does not retroactively repair f)
```

This forward-reference rule applies to non-macro top-level definitions: `defn`, `deftype`, `deftrait`, `impl`. **Macros are the exception** -- they follow the **defmacro-before-use** rule (§9.3.4) in both the REPL and batch: a macro MUST be defined before its first use in source order, and a use that appears textually before its `defmacro` is an ordinary reference (it passes through to the AST builder), not a macro call. A `defmacro` is part of the **compile-time layer** that runs *before* the cluster's non-macro forms are registered (the three-pass model, §9.12), so a forward reference to a macro is not resolvable as a macro even within a single cluster. Macro **expansion** may reference dependency-module definitions and same-module macros, never same-module non-macro definitions (§9.3.4). This is the same rule in the REPL and in batch — there is no REPL-vs-batch macro-availability divergence.

**Non-macro cluster atomicity**: If any non-macro definition in the cluster
fails, none of the non-macro definitions are published. A `defmacro` checkpoint
that completed earlier in source order remains committed; a failed `defmacro`
checkpoint publishes none of that macro attempt. On success, all non-macro
definitions publish together (§9.12.1).

**Module-phase declarations** (`mod`, `import`, `export`, `platform`) MUST NOT appear inside a `begin` cluster. They are processed in the module phase (see §5.13.3 and §2.1), before macro expansion and clusters. A `begin` form in user code that contains a module-phase declaration is a compile-time error. [Tested+Neg tests/spec_05_definitions::begin_module_phase_declaration_refused_neg, tests/spec_05_definitions::begin_module_phase_declaration_control — an `import`, `mod`, `export` or `platform` inside a `begin` is refused at the REPL and under `--run`, also when a later member's reference loads a module (the `_mod`, `_export`, `_platform` and `_run` siblings); a `begin` without one is accepted (green from S127 wave 3; S127 evidence delta §15.5, §15.11)]

**Batch (file-level) non-macro semantics**: §5.13.1's MAY-reference-freely rule continues to apply across the file scope for `defn`/`deftype`/`deftrait`/`impl`. The orchestrator treats a file's fully expanded top-level non-macro definitions as one cluster (registered and checked in Passes 2–3 of the three-pass model, §9.12). **Macros are the exception**: each `defmacro` is a source-ordered compilation checkpoint in the compile-time layer (Pass 1), outside the file's non-macro publication cluster. A macro is available only to forms that **follow** its successful checkpoint — the defmacro-before-use rule (§9.3.4), uniform across REPL and batch. A failure later in the file does not undo an earlier successful macro checkpoint (§9.12.1):

```clojure
;; Batch: defmacro precedes its use
(defmacro double [x] `(+ ~x ~x))
(defn f [x] (double x))

(defmacro triple [x] `(+ ~x ~x ~x))
(defn g [x] (triple x))
```

**Why explicit clustering?** This aligns Cranelisp with statically-typed REPL precedent. ML-family languages (OCaml, SML, F#) require explicit `let rec ... and ...` syntax for mutual recursion at any scope; Haskell-family languages (Haskell, Elm, PureScript) do automatic dependency analysis at module scope but treat each REPL input as a separate eval (with explicit grouping syntax such as `:{ ... :}` for multi-form input). Cranelisp matches Haskell-family at file scope (automatic via two-pass per §5.13.1) and ML-family at REPL scope (explicit `begin` cluster).

### 5.13.3 Module-Phase Declarations
<!-- coverage: [Tested tests/spec_08_modules::import_below_use_still_available_before_definitions, crates/cranelisp-frontend/src/module_extract/tests.rs::test_mixed_forms] -->

`mod`, `import`, `export`, and `platform` are extracted before any other processing. Their position in the source file relative to other definitions does not matter, though by convention they appear at the top.

## 5.14 Summary of Top-Level Forms
<!-- coverage: [S124 — rollup / no direct witness; the `deftype-` row is condition 97 (S130 evidence delta §6.20)] -->

| Form | Kind | Visibility | Phase |
|---|---|---|---|
| `defn` / `defn-` | Special form | Public / Private | AST building |
| `deftype` / `deftype-` | Special form | Public / Public type name with private constructors and generated accessors (§5.2) | AST building |
| `deftrait` / `deftrait-` | Special form | Public / Private | AST building |
| `impl` | Special form | Always public | AST building |
| `defmacro` / `defmacro-` | Special form | Public / Private | Macro expansion |
| `const` / `const-` | Optional library macro (illustrative) | Public / Private | Macro expansion |
| `def` / `def-` | Optional library macro (illustrative) | Public / Private | Macro expansion |
| `mod` / `mod-` | Module declaration | Public / Private | Module loading |
| `import` | Module declaration | N/A | Module loading |
| `export` | Module declaration | N/A | Module loading |
| `platform` | Platform declaration | N/A | Module loading |
