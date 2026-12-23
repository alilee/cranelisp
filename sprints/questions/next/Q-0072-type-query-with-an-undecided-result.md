---
id: Q-0072
title: Let a type query show an undecided type without requiring an executable value?
status: open
owner: spec
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree; supplied binary probed 2026-12-17
record: "[Typecheck proposal, a call entered at the prompt](../../../design/typecheck/traits.md#709-an-ambiguous-body-is-refused-in-every-position)"
blocks: the proposed refusal of a type query whose result still contains a type variable
---

# Let a type query show an undecided type without requiring an executable value?

## Situation

`/type` promises to show an expression's type without evaluating it. An empty
vector has an element type that can remain undecided: `a` means that no
particular element type has been chosen.

```clojure
(defn e [x] [])
(defn id [x] x)
/type []              ; today: :(primitives/Vec a)
/type (e 3)           ; today: :(primitives/Vec primitives/Int)
/type (id [])         ; today: error: ambiguous type; add an annotation
```

Nothing in `e` relates its argument's type to the vector's element type.
Choosing `Int` for that element therefore contradicts the language's rule
against inventing a concrete type for an undecided variable.

## Complication

Evaluating `(e 3)` needs a concrete function instance, so an undecided result
must be refused as ambiguous. Bare `[]` has an explicit display-only exception.
The question is whether `/type` asks only for the inferred type, or also asks
whether the expression could be evaluated without further type information.

The existing promise of no evaluation does not explicitly choose between
these two checks. The proposed correction shares evaluation's ambiguity
check with `/type`, making both queried calls above errors.

## Alternatives

### A — show the inferred type without demanding an executable value

Allow an undecided type in a query when ordinary inference can determine it.

```clojure
/type (e 3)           ;=> :(primitives/Vec a)
/type (id [])         ;=> :(primitives/Vec a)
(e 3)                 ;=> error: ambiguous type; add an annotation
[]                    ;=> :(primitives/Vec a) []
```

Users can inspect the type before choosing an annotation. The query creates
no runtime value and grants no permission to execute the undecided expression.
Ordinary errors, such as an unknown name or incompatible argument types,
remain errors.

### B — require the queried expression to pass evaluation's ambiguity check

Refuse a query when evaluating that expression would require an undecided type.

```clojure
/type (e 3)           ;=> error: ambiguous type; add an annotation
/type (id [])         ;=> error: ambiguous type; add an annotation
/type :(primitives/Vec primitives/Int) (e 3)
                       ;=> :(primitives/Vec primitives/Int)
/type []              ;=> :(primitives/Vec a)
```

Users must pin the type before querying a call that would need a concrete
instance. Bare `[]` retains its display-only exception. Queries still do not
evaluate the expression or perform its effects.

Error wording in these alternatives is illustrative.

## Recommendation

`spec` recommends A because a type query can explain what remains undecided
without inventing a type or producing a runtime value. This is a proposed
policy, not a ruling established by the present text. `sprint` also recommends A.

## Trade-offs

| | A — inferred type | B — evaluation-valid type |
|---|---|---|
| For users | Can inspect a type before annotating it | Query and evaluation agree on ambiguity refusals |
| Compiler work | Typecheck and binary query handling must preserve undecided types without demanding executable instances | The proposed shared root check refuses the query; the exception for bare values remains |
| Risk | Query acceptance must not authorize execution of an undecided value | The query cannot explain the type the annotation is meant to pin |
| Fits this sprint | Yes: small by typecheck design's reading, not yet tried | Yes: one check in the binary |

Evaluated calls such as `(e 3)` are refused as ambiguous under either answer. That
correction adds one field between typecheck and the binary, already approved. A
uses the same field. If one untested case needs a second field, it returns to
`arch`. Neither changes the cache format.

## Further detail

- **Authority checked:** [REPL command inventory](../../../repl/spec/03-slash-commands.md#31-command-inventory)
  promises an expression's type without evaluation. [Language ambiguity rule](../../../spec/03-types.md#3111-the-ambiguity-rule-is-scoped-to-codegen-reaching-value-positions)
  is scoped to values that must reach code generation. Neither passage
  explicitly says whether a query checks that counterfactual requirement.
- **Earlier ruling checked:** [S124-Q10](../../../spec/appendix-d-open-questions.md#s124-q10-what-does-type-report-for-a-non-value-form),
  20 November 2026: “I think it should error - "definition form has no type"”.
  It concerns definitions, not either expression queried here.
- **Distinct open question:** [Q-0015](../last/Q-0015-annotated-polymorphic-name-at-the-prompt.md)
  concerns displaying an annotated general name at the prompt, not `/type`.
- **Measurement:** supplied `cranelisp-build2-final`, run with no cache,
  no color and no agent in separate directories beneath
  `/tmp/cranelisp-spec-s130-ambiguity`. All query transcripts above were
  observed; the concrete-annotation query also succeeds. No Cargo command
  was run. Scratch transcripts are retained for the coordinator.
- **Proposal and evidence:** typecheck design §7.0.9, “A call entered at the
  prompt”, proposes the shared check. [S130 evidence §13.43](../../../tests/plan/s130-evidence-delta.md#1343-do13-is-a-class-a-variable-the-group-shares-settled-too-early)
  accepts EX1 for EV1's evaluated calls; that does not settle `/type`.
- **After a ruling:** `sprint` routes transcription to `spec`, query behavior
  and sizing to typecheck/binary `design`, and evidence allocation to `qa`.

## Verdict

Open.
