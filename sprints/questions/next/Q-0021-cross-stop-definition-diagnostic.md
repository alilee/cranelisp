---
id: Q-0021
title: Explain why an earlier definition is unavailable when a begin stops before its dependency?
status: open
owner: spec
sprint: 130
raised: 2026-12-13
checkpoint: cacc2f7a plus Phase 2–3 working tree; specification, ruling 8 and binary design checked 2026-12-13
record: "[Binary design §11.2](../../../design/int/s130-src-defects.md#112-one-stop-decided-before-any-non-macro-effect); [S130-Q6 ruling](../../../spec/appendix-d-open-questions.md#s130-q6-does-every-per-member-failure-stop-later-begin-members)"
blocks: diagnostic expectation for the cross-stop-reference cell in binary design §11.6
---

# Explain why an earlier definition is unavailable when a begin stops before its dependency?

## Situation

At the interactive prompt (REPL), `begin` groups several forms into one input.
A failed member prevents later members from taking effect. You confirmed that
rule on 13 December 2026: "yes".

Definitions in the input are checked together, allowing one function to refer
to another defined later. That group must succeed together: if it fails,
none of its non-macro definitions becomes available, even an independent one.

## Complication

Consider a fresh session:

```clojure
(begin (defn f [] (g)) (primitives/add-i64 true 1) (defn g [] 1))
(f)
```

`add-i64` adds integers, so giving it `true` is a type error. The later `g`
cannot take effect after that failure. Without `g`, the earlier `f` cannot
be valid either. The corrected behavior therefore leaves both names
undefined; it cannot retain an invalid `f` or install `g` to support it.

Today the compiler installs the entire definition group before checking the
expression, allowing `(f)` to return `1`. That is derived from source, not a
new execution probe. Correcting it is already required. The open decision is
whether the first input also explains why `f` is unavailable.

## Alternatives

The comments below describe required diagnostic content, not exact message
spelling. Both choices leave the next prompt usable and both names undefined.

### A — report the type error and explain the lost definition

Report the failed expression first, then the earlier definition's unresolved
reference.

```clojure
(begin (defn f [] (g)) (primitives/add-i64 true 1) (defn g [] 1))
;; error at add-i64: expected an integer, received true
;; error at f: g is unavailable because its definition is after the failure
(f)
;; error: undefined name f
```

Writers see why a definition placed before the error was not installed.

### B — report only the error that stops the input

Suppress the separate explanation of the earlier definition's refusal.

```clojure
(begin (defn f [] (g)) (primitives/add-i64 true 1) (defn g [] 1))
;; error at add-i64: expected an integer, received true
(f)
;; error: undefined name f
```

Writers get a shorter initial report but must work out why `f` is absent.

## Recommendation

`spec` recommends A, as proposed by binary design, so writers can understand
why a definition before the failure did not become available.

## Trade-offs

| | A — both diagnostics | B — stop error only |
|---|---|---|
| For users | Explains both the stop and its effect on f | Shorter output; f's absence is unexplained until investigated |
| Compiler work | Binary error collection and rendering already proposed | Binary suppresses the definition group's refusal after withholding it |
| Risk | Two diagnostics can appear to be separate root causes unless the dependency is explained | Missing definition can look like another unexplained failure |
| Fits this sprint | Yes, within the stop-rule correction; QA selects evidence | Requires design and QA alignment within that correction |

Neither choice identifies an additional shared-interface, binary-format or
cache change. The decision changes diagnostics, not which definitions survive.

## Further detail

- **Checkpoint:** `cacc2f7a` plus Phase 2–3 working documents, checked
  13 December 2026. `src/eval.rs`, `process_begin`, installs the whole
  definition group before checking expressions, matching design §11.1.
- **Authority checked:** language §5.13.2, stop and retention rules;
  §3.5.2, atomic non-macro definition group; REPL §5.1–§5.2, error display
  and recovery without this two-diagnostic choice.
- **Earlier ruling:** S130-Q6, active sprint language ruling 8, "yes",
  13 December 2026; the existing all-failure stop rule stands.
- **Proposal and blocked evidence:** binary design §11.2 proposes expression
  error first, then the retained group's refusal; §11.6's cross-stop-reference
  cell waits on diagnostic selection.
- **After a ruling:** `sprint` routes transcription to `spec`, diagnostic
  alignment to binary design, and evidence selection to QA.

## Verdict

Open.
