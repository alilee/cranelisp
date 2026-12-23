---
id: Q-0002
title: Accept a separate source-data value for a rest-parameter marker?
status: withdrawn
owner: spec
sprint: 130
raised: 2026-12-13
checkpoint: cacc2f7a plus Phase 2–3 working tree; sources checked 2026-12-13
record: "[Appendix D S130-Q4](../../../spec/appendix-d-open-questions.md#s130-q4-what-language-visible-value-represents-a-rest-marker); ACT-0972"
blocks: nothing in S130; `arch` recommends building B, if chosen, after S130
---

# Accept a separate source-data value for a rest-parameter marker?

## Situation

Macros read source as data. For example, a quoted parameter list becomes a
bracket value containing symbols. A *rest parameter* collects the remaining
arguments: `[x & rest]` names the first argument `x` and the remaining ones
`rest`. Both `& rest` and `&rest` are accepted spellings.

```clojure
'[x & rest] ;=> (SexpBracket [(SexpSym "x") (SexpSym "&rest")])
```

Here `SexpBracket` represents square brackets and `SexpSym` represents a
symbol. These are constructors: functions that build the source-data values
macros inspect. The marker is currently an ordinary symbol value whose text
starts with `&`; ampersand remains reserved in source, so it cannot occur in
an ordinary identifier.

## Complication

A macro examining a parameter must inspect the symbol's text to recognize
the marker. A separate value would let it recognize the marker directly.
In this schematic example, `starts-with?`, `drop-prefix`, `rest-param` and
`plain-param` are placeholder helpers, and `…` is an omitted body:

```clojure
(match p
  [(SexpSym name) (if (starts-with? name "&")
                    (rest-param (drop-prefix name))
                    (plain-param name))]
  [_ …])
```

The user previously approved keeping the symbol representation for now and
requested assessment of a separate representation. The record summarizes
that ruling; it does not supply a dated verbatim quotation.

## Alternatives

### A — keep representing the marker as a symbol

Both source spellings continue to produce one symbol containing the prefix.

```clojure
'[x &rest] ;=> (SexpBracket [(SexpSym "x") (SexpSym "&rest")])
```

Existing macros keep working; macros that distinguish parameters continue
checking symbol text. This is approved current behavior, not a defect.

### B — give the marker its own constructor

Both spellings produce one distinct rest-marker value. `SexpRest` is a
placeholder constructor name; a String payload is shown illustratively,
with its exact shape decided separately.

```clojure
'[x & rest] ;=> (SexpBracket [(SexpSym "x") (SexpRest "rest")])
(match p
  [(SexpRest name) (rest-param name)]
  [(SexpSym name) (plain-param name)]
  [_ …])
```

Macros distinguish markers by their constructor. Existing macros inspecting
`SexpSym "&rest"` must change, and macros covering every source-data case
need another arm. Ordinary macro declarations keep their spelling:

```clojure
(defmacro m [a & more] …) ; unchanged source syntax
```

## Recommendation

`spec` offers no language preference. `arch` recommends building B after
this sprint if it is chosen, because it overlaps the compiler surfaces
occupied by the current trait migration and fixes no defect.

## Trade-offs

| | A — symbol | B — separate constructor |
|---|---|---|
| For users | No macro migration | Direct matching; existing data-inspecting macros change |
| Compiler work | None | Shared source-data representation, runtime disposal, reading and parameter parsing, macro transport and display |
| Risk | Text carries the marker distinction | Every source-data consumer must preserve the new case |
| Fits this sprint | No build needed | Architecture recommends a later build |

B touches five crates and the compiler-seeded source-data type. It changes a
public case and requires a cache version change, but no platform binary-interface
change. The exact payload and treatment of manually built old markers remain
separate decisions. Choosing B does not authorize its implementation.

## Further detail

- Evidence opened: [language question and verified source list](../../../spec/appendix-d-open-questions.md#s130-q4-what-language-visible-value-represents-a-rest-marker),
  [original request and prior-ruling summary](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-0972-structural-rest-marker-reader-form.md),
  and [architecture assessment](../../s130-architecture-review.md#26-act-0972-the-rest-markers-representation).
- The architecture assessment identifies nine stdlib rest parameters whose
  source spelling is unaffected, and an annotation-node precedent spanning
  21 source files outside tests. A new marshal tag is appended rather than
  renumbering existing tags. Intrinsics release/balance, quote/quasiquote,
  splicing, expansion, formatting and persistence are all migration consumers.
- Checkpoint: `cacc2f7a` plus Phase 2–3 working tree, checked 13 December 2026.
  The action is ACT-0972. `sprint` routes the completed representation and
  compatibility contract to `arch` before implementation and to `qa` for evidence.

### Decisions that follow if accepted

- The constructor name, field name and carried value: for example, `(SexpRest "rest")` or `(SexpRest (SexpSym "rest"))`, with `SexpRest` a placeholder.
- Whether manually built old markers such as `(SexpSym "&rest")` still count as rest parameters or are refused.

## Verdict

Withdrawn 2026-12-22 by `sprint`, unanswered. No change is wanted: today's symbol form stays, as you decided before. Nobody has asked for the other. It can be raised again when a macro needs it.
