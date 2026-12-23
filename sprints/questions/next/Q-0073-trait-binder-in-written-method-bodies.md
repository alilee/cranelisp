---
id: Q-0073
title: Should a written implementation body see the trait's type-variable name?
status: open
owner: spec
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree
record: "[Sprint 130 evidence, group C](../../../tests/plan/s130-evidence-delta.md#1347-7011-measured-alone-the-regressions-are-repaired-two-points-remain)"
blocks: classifying 104 generated programs, including 24 negative cases
---

# Should a written implementation body see the trait's type-variable name?

## Situation

A trait can declare a type variable that each implementation fixes once for
all its methods. Here `a` is that variable. The implementation fixes it to
`Int` through the annotation on `pin`:

```clojure
(deftrait (P [a])
  (pin [self :a y] a)
  (go [self] primitives/Int))
(impl P primitives/Int
  (defn pin [x :primitives/Int y] y)
  (defn go [x] (let [f (fn [:a z] z)] 11)))
```

The binder is explicitly in scope in the trait's signatures and default
bodies. A default is written inside the trait declaration; an implementation
body is written separately and does not repeat the binder.

## Complication

Does `:a` in `go` above mean the trait's fixed `Int`, or introduce a variable
belonging to `go`? Conformance determines the trait's binding, but the
specification does not expressly connect that binding's source name to
annotations inside separately written bodies.

The reported compilers refuse the unused local function as ambiguous. That
observation cannot choose the language rule. An unrelated, unpinned local
function can legitimately be ambiguous; one whose parameter is already `Int`
cannot be ambiguous for that reason.

## Alternatives

### A — bring the trait binder into written method bodies

Make the trait's declared name available in every implementation method body,
with the same binding used for conformance and inherited defaults.

```clojure
; In go above:
(let [f (fn [:a z] z)] 11)
; f has type (Fn [Int] Int); (go 0) answers 11.
(let [f (fn [:a z] z) ignored (f "s")] 11)
; Refused: f requires Int.
```

For a target `(Box t)` whose `pin` fixes the associated binding to `t`, the
same `:a` means `t`. It remains abstract while checking the implementation
and becomes concrete at a concrete call. An unused `f` then has no independent
unresolved variable; calling it with a String would improperly narrow `t`.

### B — keep the trait binder's source scope inside its declaration

Use ordinary function-local annotation names in separately written methods;
conformance relates their types to the trait signature without importing its
variable names.

```clojure
; In go above:
(let [f (fn [:a z] z)] 11)
; a is go's own unpinned variable: ambiguous when go is compiled.
(let [f (fn [:a z] z) ignored (f "s")] 11)
; a becomes String; (go 0) answers 11.
```

For `(Box t)`, `:t` names the target variable; `:a` in this body remains
independent of it. To write the intended fixed annotation, use `:Int` for the
concrete implementation or `:t` for the generic implementation. A method
parameter related to the trait's `a` by conformance still acquires that type,
whatever local variable spelling the author uses.

## Recommendation

B, recommended by `sprint`; `spec` leaves the choice to the user. An `impl` body is
written apart from the trait and does not show the name `a`, so `:a` in it is best
read as any function reads it: a name local to that body. A would also need a rule
for an `impl` whose own target variable is called `a`.

## Trade-offs

| | A | B |
|---|---|---|
| For users | The trait binder works in every method body; renaming it can affect separately authored annotations | Written bodies use their own names and target variables; moving a default body into an override may require annotation edits |
| Compiler work | Establish the trait binder's annotation scope for written methods and carry its determined binding into nested functions | Preserve local annotation scope while enforcing signature conformance |
| Risk | Name collisions with implementation-local variables need an explicit scope rule | A copied default can silently acquire a different annotation meaning |
| Sprint fit | Not sized; a new scope rule in the type checker | Yes: no change to the compiler; one clarifying sentence in the specification and corrected expectations for the 104 generated programs |

## Further detail

- **Spelling:** the brief's `(deftrait (P a) …)` is higher-kinded syntax in
  the current specification. Its conventional impl-fixed form is
  `(deftrait (P [a]) …)` with `(impl P Int …)`. The examples above use the
  latter; they assume no prelude types.
- **Explicit source scope:** [language §7.1](../../../spec/07-traits.md#71-trait-declaration)
  says the bracketed binder is in scope throughout the trait's signatures
  and default templates.
- **Shared conformance:** [language §7.3.6](../../../spec/07-traits.md#736-inline-constraints-on-type-arguments)
  requires one binding shared by explicit methods and inherited defaults,
  but also says the trait's `a` and the target's `t` are separate local
  binders, related by types rather than spelling.
- **Written bodies:** [language §5.4.5](../../../spec/05-definitions.md#545-implementation-semantics)
  checks them against the instantiated trait signature. That determines
  parameter/result types, but does not expressly establish annotation-name
  scope within the body.
- **Defaults:** [language §7.1.5](../../../spec/07-traits.md#715-default-method-implementations)
  uses the shared binding in a per-implementation template. The earlier
  reading in session 9e47c611 is supported by the explicit default-template
  scope; it does not settle this additional scope for written methods.
- **Ordinary functions:** [language §3.3.1](../../../spec/03-types.md#331-a-bare-type-variable-is-an-inference-variable-with-a-name)
  requires lexical co-reference, including nested functions. Thus
  `(defn g [:a y] (let [f (fn [:a z] z)] 11))` called as `(g 3)` makes
  `f` an Int identity even unused. Without the outer `:a`, an unused inner
  `a` has no such pinning relationship. A call `(f "s")` pins the independent
  variable, whereas in `g` it conflicts with `(g 3)`.
- **Generic targets:** [language §7.3.5](../../../spec/07-traits.md#735-kind-checking-of-impl-targets)
  holds target variables abstract in method bodies; a concrete call may
  instantiate them. Neither alternative permits a body to narrow `t`.
- **Ambiguity:** [language §3.11.1](../../../spec/03-types.md#3111-the-ambiguity-rule-is-scoped-to-codegen-reaching-value-positions)
  rejects unresolved codegen-reaching value types; lack of calls to a local
  function does not itself determine its annotated type.
- **Evidence:** the linked QA record reports the compiler refusals and the
  104 affected programs. This dispatch read specification and recorded
  evidence only; it ran no cargo or compiler probes.
- **If A is accepted:** specify priority when a target variable uses the
  same spelling as the trait binder; this is not silently chosen here.
- **Handoff:** `sprint` presents the question, then routes the ruling to
  `spec`, `qa`, and the owning design role. Until then group C stays
  unclassified. No normative prose or coverage annotations changed.

## Verdict

Open.
