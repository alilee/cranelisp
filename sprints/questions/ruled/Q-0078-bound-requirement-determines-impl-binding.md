---
id: Q-0078
title: May a bound required by an implementation's body determine its associated type?
status: ruled
owner: spec
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree
record: "[Binding determination design](../../../design/typecheck/traits.md#7011-what-a-binding-group-shares-stays-undecided-while-it-is-open)"
blocks: binding determination from required bounds in implementation bodies and their mutually recursive helpers
---

# May a bound required by an implementation's body determine its associated type?

## Situation

A trait can declare an associated type: a type that each implementation fixes
once for all its methods. Here `a` is that type, and `w1` accepts it as its
second argument. The helper `via` requires the same relationship but calls no
trait method.

```clojure
(deftrait (P [a]) (w1 [self :a y] primitives/Int))
(defn via [:(P b) s :b y] 5)
```

On 2026-12-07 the user adopted the associated-type proposal, verbatim:
"agreed - this resolve this to the spec and tests, but leave implementation."
The resulting rule requires checking an implementation's signatures and bodies
to determine one binding, and refuses an undetermined or conflicting binding.

## Complication

```clojure
(impl P primitives/Int
  (defn w1 [x y] (via x "s")))
```

The call requires `P` on `Int` to have associated type `String`. Nothing else
fixes `a`: the body ignores `y` and returns `5`. Does checking this requirement
determine `a`, or must the implementation determine it independently before
the requirement can be checked?

The same question arises through a mutually recursive helper. These forms
are checked together in one file or REPL `begin`:

```clojure
(impl P primitives/Int (defn w1 [x y] (h x y)))
(defn h [x y] (if true (via x "s") (w1 x y)))
```

The recorded build observations accept this recursive version but refuse the
direct version. That difference is unclassified; it cannot settle the rule.

## Alternatives

### A — let an implementation's requirements determine its binding

A bound required while checking the implementation's bodies, directly or
through their helpers, can determine its associated type at its own target.

```clojure
; With either implementation above:
(w1 3 "s") ;=> 5; a is String
(w1 3 4)   ; refused: the second argument must be String
```

Users may express the determining relationship through a bound without
calling a trait method. Moving that requirement into a helper, including one
in the same recursive group, preserves its effect. An unrelated caller does
not supply the implementation's missing binding.

### B — check requirements against an independently determined binding

A bound requirement alone cannot determine the associated type, directly or
through a helper in the same recursive group.

```clojure
; Both implementations above are refused: a is undetermined.
; Instead, make the binding explicit in the method signature:
(impl P primitives/Int
  (defn w1 [x :primitives/String y] (via x "s")))
(w1 3 "s") ;=> 5
(w1 3 4)   ; refused: the second argument must be String
```

Users must supply another determination, such as this annotation. The bound
then checks that determination rather than establishing it.

## Recommendation

Typecheck `design` and `sprint` recommend A because a method use and a bound express the
same associated-type equation. `spec` presents it as a proposal; neither the
current text nor the recorded ruling explicitly decides this direction of
inference.

## Trade-offs

| | A | B |
|---|---|---|
| For users | Bound-only uses infer the binding; helpers preserve that inference | An additional determination is needed; an annotation suffices |
| Compiler work | Retain determining requirements and apply them before refusing an undetermined binding | Keep requirement satisfaction separate from determination and refuse the recursive accepted cases |
| Risk | Must exclude determination solely by unrelated callers | Must distinguish requirements from other determining body constraints consistently |
| Sprint fit | Design proposes typecheck-local work with no public-API change; direct-call gaps still need sizing | Design must revise its accepted cases and assess scope |

Neither alternative specifies a cache schema or binary-format change. The
owning design role must confirm those effects and cost after the ruling.

## Further detail

- [Language §7.3.6](../../../spec/07-traits.md#736-inline-constraints-on-type-arguments): one binding determined during signature/body checking; undetermined and conflicting bindings refused. It does not define whether requirement satisfaction contributes a determination.
- [Language §3.9.2](../../../spec/03-types.md#392-trait-constraint-annotations) and [§3.4](../../../spec/03-types.md#34-type-schemes): an applied bound requires equality with the associated binding. They define the relation, without expressly choosing its inference direction while that implementation is open.
- [Language §7.4.1](../../../spec/07-traits.md#741-resolution-process) and [§7.8](../../../spec/07-traits.md#78-constrained-polymorphism-interaction): check requirements against the selected implementation and propagate their equations. Neither expressly establishes an otherwise undetermined implementation from such a requirement.
- [Language §3.5.2](../../../spec/03-types.md#352-two-pass-checking): explicit methods and inherited defaults participate in dependency-order checking; recursive functions are checked together with monomorphic references. This governs sharing and order, but does not decide whether a bound is a determining constraint. Neither alternative proposes a separate rule for helpers in the same group.
- [Recorded authority](../../../spec/appendix-d-open-questions.md#s127-q2-one-method-constraint-rule-for-ordinary-and-higher-kinded-traits): adopted proposal and normative homes. [Sprint 127 notes](../../archive/sprint-127.md#notes) preserve the 2026-12-07 ruling quoted above; no additional ruling on this inference direction was found in that record or the current sprint's rulings.
- The linked design's rule 7 and GS11 hold the reported observations, including a second recursive leg through a sibling method that does not mention the binding. They are implementation leads, not language authority. This reading ran no cargo or compiler probes.
- Next: `sprint` presents the question, then routes the ruling to `spec`, typecheck `design`, `qa` and `test`. Until then the direct and helper cases remain unclassified. No normative prose or coverage annotations changed.

## Verdict

Ruled 2026-12-17, verbatim: "Q78: A"

A bound that an implementation's bodies or their helpers require may determine its associated type.

Transcribed 2026-12-17: [Language §7.3.6](../../../spec/07-traits.md#736-inline-constraints-on-type-arguments), including helpers in the same recursive group and the exclusion of unrelated callers.

Retained until references outside `sprints/` move to these normative homes.
