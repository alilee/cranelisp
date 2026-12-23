# Trait and Impl Head Parsing

Interior design for the `deftrait` and `impl` head shapes in
`crates/cranelisp-frontend/src/ast_builder.rs`. The parser builds the three
declared heads as the published `TraitHead`, refuses the impl-fixed shape at an
`impl`'s slot 1, and records the shape and spelling of what it accepts. Every
semantic judgment about a head is typecheck's.

- §1 the three head shapes; §2 what the parser does and does not do; §3 the one
  grammar and the two callers, with §3.1 the `self` exclusion at every
  type-variable binder; §4 the diagnostics; §5 the carriers; §6 the
  serialisers that re-emit the forms; §7 where the echo is checked; §8 the module
  tests and the acceptance cells.

**Status.** In source: the three heads, the diagnostics of §4, and the `self`
exclusion of §3.1. The impl-fixed head is the frontend's part of row IV-1
([public-API record](../arch/interfaces.md#the-impl-fixed-trait-variable-row-iv-1),
points 1–3).

Spec: [grammar
§2.2.3–§2.2.4](../../spec/02-grammar.md#223-deftrait----trait-declaration);
[trait declaration §7.1](../../spec/07-traits.md#71-trait-declaration) (the
three heads); §7.3 and §7.3.4 (slot 1 matches the declared head up to the
constructor variable's spelling, slot 2 names the target); §7.3.5 (kind
matching, a typecheck seam); §7.3.6 (an impl-fixed trait is implemented under
its bare name).

## 1. Head shapes

| Written head | Where legal | Built |
|---|---|---|
| bare `Display` | `deftrait` and `impl` slot 1 | `TraitHead::Plain`; `head_con_var: None` |
| `(Functor f)` | `deftrait` and `impl` slot 1 | `TraitHead::Constructor(f)`; `head_con_var: Some(f)` |
| `(Lookup [a])` | `deftrait` only | `TraitHead::ImplFixed(a)` |

- An impl of an impl-fixed trait writes the bare name in slot 1,
  `(impl Lookup IntBox …)` (spec §7.3.6). The `impl` grammar has no bracketed
  head (§2.2.4), and `TraitImpl::head_con_var` cannot hold one.
- The constructor variable and the bracketed variable are type variables, so
  neither may be `self` (§3.1).
- The bracket holds exactly one bare lowercase symbol. Multiple impl-fixed
  binders and a head mixing a constructor variable with a bracket are not
  specified (§7.1), so both are refused.

## 2. What the parser does, and the hard line

**Does:**

1. Accept the three shapes at `deftrait` and the first two at `impl` slot 1,
   recording the shape and the binder's written spelling.
2. Route the head trait name through `trait_ref_from_name` at `impl` slot 1, so
   a qualified echoed head splits per spec §8.5 rather than re-rooting under the
   current module.
3. Leave slot 2 on the existing target path. `(Functor Option)` parses to an
   applied type expression like any other.
4. Compute a method signature's `hkt_param_index` for a `Constructor` head only
   (§5).

**Does not** ([Principle 24](../arch/principles/24-resolve-once.md)):

- **No kind classification.** The parser reads no trait declaration and does not
  infer a kind from slot 2. Refusing the bracket at `impl` slot 1 is grammar,
  not classification: the refusal holds whatever the named trait declares.
- **No echo validation.** Whether slot 1's trait and shape match the
  declaration is checked at typecheck's §7.3.5 seam (§7). The constructor
  variable's spelling need not match. `(impl (Lookup a) …)`
  for an impl-fixed `Lookup` parses as a constructor echo and is refused there.
- **No slot-2 interpretation.** `(Functor Option)` as a pairing and
  `(Option a)` as an application are told apart by the declared kind at that
  seam.

## 3. One grammar, two callers

Spec §7.3 states that the slot-1 shape **is** the `deftrait` head shape. One
structural parser therefore serves both forms, so a head that `deftrait`
accepts cannot become unparseable as an echo
([Principle 07](../arch/principles/07-single-source-of-truth.md)).

- **The shared shape parser** enforces the three shapes, the uppercase trait
  name, and the binder rules for the binder in either position: a symbol,
  lowercase, bare under the shared binder reject
  ([binder-head reject](binder-head-reject.md) §3), and not `self` (§3.1). It
  returns the unsplit head
  name with a `TraitHead` and the binder's span. It reuses the published
  `TraitHead` rather than a local shape type: the published type already states
  exactly the three shapes, and a local copy would be one more classifier to keep
  in step.
- **The `deftrait` caller** keeps the name in its home module with no split,
  applies the trait-name binder reject, and stores the `TraitHead` on
  `TraitDecl::head`.
- **The `impl` caller** splits the name as a reference, maps `Plain` to no
  con_var and `Constructor(f)` to `head_con_var: Some(f)`, and refuses
  `ImplFixed` at the bracket's span (§4).

The shape is single-sourced; the name policy and the slot-1 refusal stay with
the caller each belongs to. The con_var and the bracketed binder are binders in
every form that admits them, so their rules live in the shared parser.

### 3.1 `self` is not a type variable

[Language §2.4.2](../../spec/02-grammar.md#242-type-variables) makes every
lowercase symbol a type variable except `self`, which names the implementing
type (§2.4.3). The occurrence side already holds the rule: `build_type_expr`
turns `self` into `TypeExpr::SelfType` before its type-variable arm
([AST builder](ast-builder.md#4-type-expressions) §4), so a written `self` is
never a `TypeVar`. The binder side refuses it, because a binder spelled `self`
would bind a variable no annotation can name:

| Binder | Refused in | What accepting it would do |
|---|---|---|
| con_var, `(deftrait (Y self) (ym [:(self a) v] primitives/Int))` | `constructor_variable` | `(self a)` builds an applied type headed `self`, which the method-signature builder would take as the receiver |
| impl echo, `(impl (Y self) T …)` | `constructor_variable`, through the shared parser | with the variable's spelling free (§7), it would match any constructor head |
| bracket, `(deftrait (X [self]) …)` | `impl_fixed_variable` | `:self` builds `SelfType`, so the variable could never be named |
| `deftype` parameter, `(deftype (Box self) Empty)` | `build_type_head` | an unused `self` parameter would be a silent phantom; used as `(B [:self v])`, it would not name the parameter |

**The design.** Every type-variable binder refuses `self` through one reject,
`reject_self_type_variable`: the shared head parser's con_var and bracket arms, and `build_type_head`'s
parameter map. The reject is a third sibling beside the reserved-name and
qualified-name rejects ([binder-head reject](binder-head-reject.md) §2), routed
at each site rather than copied into it
([Principle 07](../arch/principles/07-single-source-of-truth.md)), and enforced
where type-variable-ness is decided
([Principle 18](../arch/principles/18-enforce-invariants-structurally.md)).

- **Located at the binder**, position-neutral: `self` names the implementing
  type and cannot be a type variable; write another lowercase name, such as
  `a`. One string serves a con_var, a bracketed variable and a `deftype`
  parameter.
- **Runs after each site's symbol, case and bare checks.** `self` passes all
  three, so their diagnostics are unaffected. A qualified `m/self` reports the
  qualifier first.
- **Exact spelling.** `selfish`, `self2` and `myself` are type variables;
  `Self` is already refused by the case rule at these positions.
- **The impl echo is refused by the same parser**, so `(impl (Y self) T …)`
  gets the same message as a declaration that binds `self`. An `impl` may
  rename the constructor variable (§7), but only to another type variable, and
  `self` is not one.

**Rejected alternatives.**

- *Adding `self` to the reserved binder names.* That set guards value binders,
  and `self` is a legal, common value binder: `(defn show [self] …)` and
  `(show [self] String)` run throughout the standard library. The rule belongs
  to type-variable binders only.
- *Leaving it to typecheck.* The head would reach typecheck as
  `Constructor(self)`, which would then re-derive a lexical rule the frontend
  owns ([Principle 24](../arch/principles/24-resolve-once.md)). An unused
  `deftype` parameter reaches no typecheck path that would refuse it.

**Not binders.** A `defn` has no type-variable binder: its type variables are
introduced by occurrence in annotations, and a written `self` there is always
`SelfType`, which typecheck refuses outside a trait or impl signature. An
`impl`'s slot-2 target is a type expression, where `self` is a reference.
Neither position changes.

## 4. Malformed-head diagnostics

Every refusal is a located `parse_err` at the span of the offending element,
renders the form with `Sexp::format_flat` and never `{:?}`, and names the fix.
Messages say "trait head", so one string reads correctly for both callers.

| Written | Fault | Located at |
|---|---|---|
| `()` | empty head | the head |
| `((Functor f))` | trait name is not a bare symbol | the element |
| `(functor f)` | trait name must start with uppercase | the name |
| `(Functor)` | missing constructor variable or bracketed binder | the head |
| `(Functor f g)`, `(Lookup f [a])`, `(Lookup [a] f)`, `(Lookup [a] [b])` | too many elements: a head is `(Trait con_var)` or `(Trait [var])` | the head |
| `(Functor 3)` | constructor variable must be a symbol | the element |
| `(Functor F)`, `(Lookup [A])` | binder must start with lowercase | the binder |
| `(Functor m/f)`, `(Lookup [m/a])`, `(Lookup [a.b])` | binder must be bare | the binder (shared reject) |
| `(Functor self)`, `(Lookup [self])`, `(impl (Functor self) T …)` | `self` is the implementing type, not a type variable (§3.1) | the binder (shared reject) |
| `(Lookup [])` | empty bracket: write one variable, `(Lookup [a])` | the bracket |
| `(Lookup [a b])` | one impl-fixed variable only | the second element |
| `(Lookup [3])` | impl-fixed variable must be a symbol | the element |
| `(impl (Lookup [a]) T …)` | an impl names the trait bare: write `(impl Lookup T …)` | the bracket |

- **Head symbol before arity.** The shared parser checks that the first element
  is a bare uppercase symbol before it dispatches on length, so
  `((Functor f))` reports a non-symbol name and not a missing variable.
- **Arity before the second element's kind.** A three-element head reports its
  length whatever the elements are, so a mixed head gets one message.
- `(impl (Lookup [a]) primitives/Int …)` is cell
  `impl_fixed_declaration_accepted`'s first refused leg. The frontend refuses it,
  so typecheck's kind check never receives a bracketed slot 1.

## 5. The carriers

- **`TraitDecl::head: TraitHead`** replaces `type_params: Vec<Symbol>`. The
  list held at most one element and could not tell a constructor variable from
  an impl-fixed one
  ([Principle 20](../arch/principles/20-model-invariants-by-representation.md)).
- **`TraitImpl::head_con_var: Option<Symbol>`** is unchanged: `None` for a bare
  slot 1, the written con_var otherwise. A bracketed slot 1 never reaches it.
- **`hkt_param_index`.** Each method signature locates the parameter whose
  annotation applies the constructor variable, `:(f a) x`. The method-signature
  builder reads the head and searches only under `Constructor(f)`. Under
  `ImplFixed(a)` the index is `None`, so an annotation such as `:(a Int) x`
  cannot be mistaken for the higher-kinded receiver; typecheck judges it.

## 6. Sibling parse and re-emit sites

`parse_deftrait` and `parse_impl` are the sole parse sites for their forms. The
REPL pretty-printer and the session-persistence regenerator walk the `Sexp`
tree structurally and never match a head's internals, so the bracketed head is
ordinary nested syntax to them:

- `/sexp` and `/source` render it faithfully by construction;
- source regeneration re-emits the authored bytes, or the nested lists, and the
  result re-parses through the same parser.

Because these serialisers never learned the head grammar, they cannot fall out
of step with it. The sites that render from resolved entries rather than the
parsed tree, such as the REPL's display of a trait as `(Lookup [a])`, are the
binary's (row IV-1, "the other consumers").

## 7. Typecheck validates the echo

The parser records the written con_var in `head_con_var` and compares it with
nothing. Typecheck checks that slot 1 names the trait and has the declared
head's shape ([HKT design](../typecheck/hkt.md) §5.4 step 3; spec §7.3.5),
reading the declaration's `TraitHead` variant to classify the trait
([traits §3.3.1](../typecheck/traits.md#331-declaration)).

The con_var is a bound variable, so its spelling may differ from the
declaration's: `(impl (Functor g) (Functor Option) …)` implements a declared
`(Functor f)` (spec
[§5.4.4](../../spec/05-definitions.md#544-higher-kinded-implementation),
[§7.3.4](../../spec/07-traits.md#734-higher-kinded-implementation);
[HKT design §5.4.1](../typecheck/hkt.md#541-the-constructor-variable-may-be-spelled-differently)).
The parser already accepts in slot 1 every con_var that `deftrait` accepts, so
the rule needs no parser change. The guard
`tests/spec_07_traits.rs::hkt_impl_echo_renamed_convar_accepted` falsifies a
regression that refuses the renamed head.

## 8. Evidence

**Module tests**, in `crates/cranelisp-frontend/src/ast_builder/tests.rs`,
driven from source text through the reader and builder.

- `(deftrait (Lookup [a]) (contains? [:a n s] Bool))` builds
  `TraitHead::ImplFixed(a)`, with `hkt_param_index` `None`; the bare and
  constructor heads build `Plain` and `Constructor(f)`.
- Each `deftrait` row of §4 that involves a bracket is refused at the stated
  span: the empty bracket, a second symbol, an uppercase, qualified or dotted
  binder, a non-symbol, and both mixed orders.
- `(impl (Lookup [a]) T …)` is refused at the bracket; `(impl Lookup T …)`
  parses with `head_con_var: None`. The parity test
  `trait_head_grammar_parity_deftrait_and_impl_agree` holds the bracketed row as
  the one deliberate divergence of shape.
- Under `ImplFixed(a)`, a parameter annotated `:(a Int)` leaves
  `hkt_param_index` `None`; under `Constructor(f)`, `:(f a)` still sets it.
- **The `self` exclusion (§3.1).** `(deftrait (Y self) (ym [:(self a) v] Int))`
  is refused at the binder's span; the same declaration with `f` builds
  `Constructor(f)`. `(deftrait (X [self]) …)` is refused at the binder, beside `(X [a])` building `ImplFixed(a)`.
  `(deftype (Box self) Empty)` is refused at the parameter; `(Box a)` builds.
  The parity test holds `(Foo self)` and `(Foo [self])` as rows both callers
  refuse.
- **Fences for the `self` exclusion.** `(Foo selfish)` and
  `(deftype (Box self2) Empty)` build, so the predicate is exact spelling.
  `(deftrait Show (show [self] String))` and `(defn show [self] self)` build,
  so value binders keep `self`; `(deftrait Num (+ [a b] self))` still builds
  `SelfType` returns.

**Acceptance.** The ten cells of `tests/s127_impl_fixed.rs` each declare the
fixture's `(deftrait (Lookup [a]) …)`, which the parser accepts. The frontend's
own leg is the refused slot 1, `(impl (Lookup [a]) …)`, in
`impl_fixed_declaration_accepted`; the rest judge typecheck and the binary.

The `self` exclusion's end-to-end cells are
`tests/spec_07_traits.rs::trait_head_binder_self_neg` for the con_var, with `f`
as control, and `tests/spec_05_definitions.rs::deftype_parameter_self_neg` for
the `deftype` parameter, with `a` as control. The bracketed binder and the impl
echo are held by the module test `self_refused_at_every_type_variable_binder`.

## 9. Principles

- [Principle 07](../arch/principles/07-single-source-of-truth.md): one head
  grammar for `deftrait` and `impl`, and serialisers that cannot drift from it.
- [Principle 20](../arch/principles/20-model-invariants-by-representation.md):
  the head is one closed variant, not a list read by convention.
- [Principle 18](../arch/principles/18-enforce-invariants-structurally.md):
  `self` is refused where a type variable is bound, as `build_type_expr`
  already refuses to read it as one where a type variable occurs.
- [Principle 24](../arch/principles/24-resolve-once.md): the parser records
  shape and spelling; kind, echo and slot 2 are judged once, at typecheck.
- [Principle 05](../arch/principles/05-testability-is-structural.md):
  `parse_impl` and `parse_deftrait` stay pure functions of `&[Sexp]`,
  unit-testable with no session.
