---
id: Q-0015
title: Display an annotated name at the prompt when its type is still general?
status: open
owner: spec
sprint: 130
raised: 2026-12-13
checkpoint: cacc2f7a plus Phase 2–3 working tree; QA probe record and sources checked 2026-12-13
record: "[S130 evidence delta §3.8](../../../tests/plan/s130-evidence-delta.md#38-an-annotated-polymorphic-name-at-the-prompt); language §3.11.2, §3.11.4; REPL §1.4, §1.5.1"
blocks: nothing in S130; `qa` re-pointed the one test that depended on the answer
---

# Display an annotated name at the prompt when its type is still general?

## Situation

The interactive prompt (REPL) can show a value's general type without running
it. A *polymorphic* function works at different types: `id` returns its
argument, whether that is an integer or a string. In its displayed type,
`a` stands for whichever type a later call chooses.

```clojure
(defn id [x] x)
id                    ;=> :(Fn [a] a) user/id ; defn
(deftype (Opt a) Non (Som [:a v]))
Non                   ;=> :(user/Opt a) Opt.Non
```

`Non` is the empty alternative of `Opt`; it needs no element value, so its
element type can also remain general. A type annotation is the `:Type`
prefix, for example `:primitives/Int 5`.

## Complication

Entering the displayed type before the same name is refused today when `a`
has no particular type. Using that annotated function in a call works:

```clojure
:(Fn [a] a) id        ;=> error: ambiguous type; add a `:Type` annotation
:(user/Opt a) Non     ;=> error: ambiguous type
(:(Fn [a] a) id 5)    ;=> :primitives/Int 5
(defn ap [:(Fn [a] a) f x] (f x)) ; accepted parameter annotation
```

The language explicitly exempts a bare general value from the ambiguity
error. It does not say whether adding an annotation that still contains `a`
keeps that exemption. The display contract also promises types usable as
annotations, without settling this standalone prompt case.

## Alternatives

### A — display the annotated value's general type

Treat the annotated name like its bare form when it only needs display.

```clojure
:(Fn [a] a) id        ;=> :(Fn [a] a) user/id ; defn
:(user/Opt a) Non     ;=> :(user/Opt a) Opt.Non
```

Writers can reuse the displayed type with the name at the prompt. No concrete
type is invented and no general value is forced into executable code.

### B — keep the refusal

Require the annotation or a surrounding use to determine a concrete type.

```clojure
:(Fn [a] a) id        ;=> error: ambiguous type
id                    ;=> :(Fn [a] a) user/id ; defn
(:(Fn [a] a) id 5)    ;=> :primitives/Int 5
```

Writers omit the annotation for general display. The promise that displayed
types are accepted as annotations applies to parameters and values whose use
settles the type, rather than to this standalone annotated name.

## Recommendation

`spec` makes no recommendation. Either policy is testable, and no Sprint 130
test now depends on this choice.

## Trade-offs

| | A — display | B — keep refusal |
|---|---|---|
| For users | Displayed types can be reused with a general name at the prompt | Must remove the annotation or supply a concrete use |
| Compiler work | Binary display handling and typecheck ambiguity handling; not yet sized by design | Specification clarification only |
| Risk | Must preserve refusal of unresolved types where execution needs a concrete value | The error still asks for an annotation when one was already supplied |
| Fits this sprint | Not scheduled | Yes, as specification work |

A has no expected shared-interface, binary-format or cache effect, pending
design assessment. B changes none of those.

## Further detail

- **Checkpoint and evidence:** `cacc2f7a` plus Phase 2–3 working documents;
  QA delta §3.8 was checked on 13 December 2026. Examples report its recorded
  probes; no new probe was run.
- **Additional recorded cases:** annotated empty vectors, trait method names
  and a two-variable function are also refused while still general. Bare
  `[]` is displayed. A concrete annotation of `id` produces a closure.
- **Source checked:** `src/eval.rs`, `display_only_polymorphic_value`, admits
  symbols and empty brackets, excluding annotated forms.
- **Authority checked:** language §3.11.2 and §3.11.4, the ambiguity/display
  distinction; REPL §1.4 and §1.5.1, annotations and general-value display.
- **Evidence dependency removed:** QA re-pointed condition 55's
  `s127_impl_fixed::impl_fixed_display_pasteable`; neither its replacement
  nor other S130 work waits on this answer. Q-0013's annotation grammar is
  separate from whether an annotated general name displays.
- **Later ruling checked:** Sprint 130's 16 December 2026 bare-bound refusal
  and lone binding-variable display ruling do not settle this question.
  These `id` and `Opt` examples contain no trait bounds and need no change.
- **After a ruling:** `sprint` routes the semantic transcription to `spec`
  and any implementation/evidence work to design and QA.

## Verdict

Open.
