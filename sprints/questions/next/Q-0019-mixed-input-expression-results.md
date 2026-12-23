---
id: Q-0019
title: Show only the last expression result from a successful mixed REPL input?
status: open
owner: spec
sprint: 130
raised: 2026-12-13
checkpoint: cacc2f7a plus Phase 2–3 working tree; ruling, specification and QA record checked 2026-12-13
record: "[QA delta §6.9](../../../tests/plan/s130-evidence-delta.md#69-condition-80-c-mixed-input-confirms-ruling-7); [REPL §1.3](../../../repl/spec/01-display-format.md#13-definition-results); active sprint language ruling 7"
blocks: expected output for mixed inputs with a trailing definition or multiple expressions; existing condition 80 clauses do not wait
---

# Show only the last expression result from a successful mixed REPL input?

## Situation

One input at the interactive prompt (REPL) can contain definitions and
expressions. A definition installs a name, such as `c`; an expression produces
a value, such as `7`.

On 13 December 2026 you answered "A" to confirming each installed definition
in source order before showing the input's expression result:

```clojure
(begin (defn c [] 3) 7)
;; Required: :(Fn [] primitives/Int) user/c ; defn
;;           :primitives/Int 7
```

That ordering is settled. This question only selects which expression results
appear when the input contains several, or ends with a definition.

## Complication

The requirement says "the input's expression result", without selecting one
in those cases. Today's two input shapes also disagree:

```clojure
7 (defn c [] 3)          ; confirms c, does not display 7
(begin 8 (defn f [] 1))  ; displays 8, does not confirm f
```

The existing definition-grouping rules do not select a display policy.

## Alternatives

### A — show the last expression's result

After all definition confirmations, show one result, even if a definition
appears after that expression in the input.

```clojure
(begin 7 (defn c [] 3))
;; => :(Fn [] primitives/Int) user/c ; defn
;;    :primitives/Int 7
(begin 7 (defn d [] 3) 8)
;; => :(Fn [] primitives/Int) user/d ; defn
;;    :primitives/Int 8
```

Writers get one expression-result line per successful mixed input; earlier
expression values are not shown. A multi-form line follows the same policy.

### B — show every expression's result

After all definition confirmations, show each expression result in source order.

```clojure
(begin 7 (defn c [] 3))
;; => :(Fn [] primitives/Int) user/c ; defn
;;    :primitives/Int 7
(begin 7 (defn d [] 3) 8)
;; => :(Fn [] primitives/Int) user/d ; defn
;;    :primitives/Int 7
;;    :primitives/Int 8
```

Writers see all expression values, including on a multi-form input line.
This can produce several result lines from a single submission.

Neither choice changes evaluation order. These examples use integers to
isolate result display; effect execution notices and effect output keep their
existing rules. Any conflict found in designing the selected policy returns
to `spec`.

## Recommendation

`spec` recommends A. It gives the existing singular "expression result" a
precise meaning and keeps one result line per successful mixed input.

## Trade-offs

| | A — last result | B — all results |
|---|---|---|
| For users | Compact; earlier values are omitted | All values visible; more output |
| Compiler work | Binary result selection and formatting | Binary collection, retention and formatting of multiple results |
| Risk | Must select the last expression even when a definition follows it | Must retain multiple values correctly and reconcile effect presentation |
| Fits this sprint | Fits mixed-input work, subject to binary design confirming the result carrier and QA cells | Requires binary design sizing and QA cells before fit is confirmed |

A identifies no additional shared-interface, binary-format or cache effect.
Those effects for B have not yet been sized by the owning design.

## Further detail

- **Checkpoint and evidence:** `cacc2f7a` plus Phase 2–3 working documents,
  checked 13 December 2026. Today's outputs are recorded in QA delta §6.9;
  no new probe was run.
- **Earlier ruling:** active sprint language ruling 7, "A", 13 December 2026;
  its transcription is REPL §1.3. Language §5.13.2 groups definitions but
  does not decide expression-result selection. REPL §1.2.1 governs IO output.
- **Blocked evidence:** only the trailing-definition and multiple-expression
  additions. Existing condition 80 clauses each have one trailing expression
  and do not wait on this choice.
- **After a ruling:** `sprint` routes result-carrier confirmation to binary
  design, semantic transcription to `spec`, and extra cells to QA.

## Verdict

Open.
