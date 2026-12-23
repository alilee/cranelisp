---
id: Q-0016
title: Show a collection operation's required trait at the head of its displayed type?
status: open
owner: spec
sprint: 130
raised: 2026-12-13
checkpoint: cacc2f7a plus Phase 2–3 working tree; QA probe record and sources checked 2026-12-13
record: "[S130 evidence delta §3.9](../../../tests/plan/s130-evidence-delta.md#39-a-bound-on-a-variable-that-is-not-itself-a-parameter-is-not-displayed); REPL §1.4"
blocks: one clause of `qa`'s display cell (condition 88); the rest of the cell does not wait
---

# Show a collection operation's required trait at the head of its displayed type?

## Situation

The interactive prompt (REPL) displays a function's type and the operations
its arguments must support. A trait describes such operations. `Functor`
below describes mapping a function over a collection:

```clojure
(deftrait (Functor f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))
(defn lift [g x] (fmap g x))
lift ;=> :(Fn [(Fn [a] b) (c a)] (c b)) user/lift ; defn
```

`(Fn [a] b)` means a function from element type `a` to element type `b`.
`f`, displayed as `c` in `lift`, stands for the collection's type constructor:
for example, `Opt` turns element type `a` into the complete type `(Opt a)`.
The requirement that this constructor implement `Functor` is a *trait bound*.
It is inferred from the call to `fmap`. On 16 December 2026, the user ruled,
verbatim: "yes, refuse both bare forms this sprint". A trait whose head
declares a parameter cannot be used bare as a written bound in any position.
For `(Functor f)`, neither `:Functor x` nor `:(Functor f) x` is a written
bound form today.

## Complication

`lift` already requires the collection constructor to implement `Functor`:
a call using a type without an implementation is refused with "no impl of
trait user/Functor". The display omits that requirement.

The display rule says requirements appear inline at the variable's first
occurrence. Here that occurrence is `c` at the head of `(c a)`, and the
language gives no spelling for a requirement in that position. For an
ordinary element variable the spelling is already clear:

```clojure
;; Opt of an element a that implements Disp:
;; (user/Opt :user/Disp a)
```

That ordinary-element display defect is being addressed separately.

## Alternatives

### A — show the requirement at the constructor's first occurrence

Display `Functor` immediately before the constructor variable.

```clojure
lift
;; => :(Fn [(Fn [a] b) (:user/Functor c a)] (c b)) user/lift ; defn
```

**Placeholder spelling:** `(:user/Functor c a)` is proposed output, not syntax
the user has chosen. It tells writers that `c` must implement `Functor`.
The line is not accepted as an annotation: the grammar has no bound in this
head position, and the bare `:Functor` bound is refused by the ruling above.
This alternative proposes display only. A future written form would need its
own ruling; accepting this alternative does not authorize this placeholder as
input.

### B — explicitly omit constructor requirements from display

Keep the current output and narrow the display promise to exclude these bounds.

```clojure
lift
;; => :(Fn [(Fn [a] b) (c a)] (c b)) user/lift ; defn
;; A call with no Functor implementation is still refused.
```

Writers see the collection shape but must learn its required operations from
something other than this type line.

## Recommendation

`spec` makes no recommendation. A exposes the enforced requirement but leaves
its input syntax unresolved; B deliberately accepts an incomplete display.

## Trade-offs

| | A — show at head | B — omit |
|---|---|---|
| For users | See the requirement; cannot reuse the whole line as an annotation | Continue seeing a type that omits a checked requirement |
| Compiler work | Binary display change already designed | Specification change only |
| Risk | Output resembles an annotation but this head form is not accepted | Type display conceals why a call can be refused |
| Fits this sprint | Display work fits; accepting the spelling as input is not sized | Yes; omit the constructor clause from display evidence |

Neither choice identifies an additional shared-interface, binary-format or
cache change beyond the planned trait migration. A future written form would need its own assessment and ruling.

## Further detail

- **Checkpoint and evidence:** `cacc2f7a` plus Phase 2–3 working documents,
  checked 13 December 2026. QA delta §3.9 records the displays and refused
  calls; no new probe was run.
- **Source and authority checked:** `src/display.rs`,
  `format_type_with_inline_constraints`; language §2.4, type grammar;
  REPL §1.4, first-occurrence placement; binary design §9.1, the proposed
  constructor-placement switch.
- **Ruling checked:** Sprint 130 “Bare requirement on a trait declared with
  a parameter is refused; Q-0005 follows”, 16 December 2026. The input refusal
  does not choose between A's display-only placeholder and B's omission.
- **Related work:** row IV-1 is the impl-fixed trait-variable migration.
  Q-0013's bounded-variable grammar alone does not permit a bound in an
  application's head. Q-0015 addresses standalone annotated-name display,
  a different issue.
- **Blocked evidence:** QA condition 88, cell V1, only its `lift` clause.
  The ordinary-variable case `(user/Opt :user/Disp a)` and the rest of the
  cell do not wait.
- **Handoff:** `sprint` must route the input-grammar/paste-back issue separately
  if A is chosen; this file does not settle it. Design must not treat the
  placeholder as accepted input syntax.

## Verdict

Open.
