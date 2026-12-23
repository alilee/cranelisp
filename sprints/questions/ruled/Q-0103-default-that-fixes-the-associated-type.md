---
id: Q-0103
title: May a trait's default fix the trait's associated type, narrowing which implementations can inherit it?
status: withdrawn
owner: sprint
sprint: 130
raised: 2026-12-19
checkpoint: cacc2f7a plus Sprint 130 working tree (cranelisp-step12-b)
record: "[Language §7.3.6](../../../spec/07-traits.md); [traits design §7.0.11](../../../design/typecheck/traits.md); your Q-0068 rulings in sprints/archive/sprint-130.md"
blocks: two negative legs of step 12, which are marked as waiting; nothing in the build
---

# May a trait's default fix the trait's associated type, narrowing which implementations can inherit it?

## Situation

A trait can have an associated type, `a` in `(P [a])`, that each implementation fixes for
itself. A trait can also give a default body for a method. Every implementation that does not
write that method inherits the default.

On Q-0068 you said that a default may narrow which implementations can use it:

> "I think the Int scenario is just a special case of "defined for Display" - being "defined for
> Int". If you want to support your type, and it's not Int, then you have to write the impl."

Today a default can pin the *implementing type* in this way. Your Q-0068 A and Q-0080 rulings
built on that: an edit is refused if it leaves a loaded implementation unable to inherit its new
default.

## Complication

A default can also pin the *associated type*, not the implementing type:

```clojure
(deftrait (P [a])
  (w1 [self :a y] primitives/Int)
  (w2 [self] (w1 self "s")))     ; the default calls w1 with a String, so a = String here
```

Today the compiler refuses this **at the trait**, before any implementation is written, with:

```text
trait `test/P` is fixed to two types for one argument: a type chosen only by the caller
and primitives/String (spec §7.8)
```

The trait is checked once for all implementations, and inside it `a` is each implementation's
own choice. So a default that fixes `a` to `String` contradicts every implementation that chooses
otherwise. Step 12 did not change this; the refusal is older than this sprint.

By your Q-0068 reasoning, this default is simply "defined for implementations whose `a` is
String". An implementation with another `a` would have to write `w2` itself.

## Options

**A. Keep the refusal at the trait.**
- A default may pin the implementing type, but not the associated type.
- `spec` states that distinction in §7.3.6.
- The two step-12 legs keep asserting today's refusal.
- Nothing is built.
- Cost: the language treats two kinds of narrowing differently.

**B. Accept the default, and judge each implementation.**
- The default is accepted at the trait.
- An implementation that inherits it must have `a = String`. If it doesn't fix `a`, the
  inherited default fixes it to `String` (step 12's rule 8).
- If it fixes `a` to something else and does not write `w2`, it is refused *at the `impl`* with
  §7.8's text, the same shape as Q-0068 A's refusal for the implementing type.
- An implementation that writes its own `w2` is unaffected.
- This matches your Q-0068 reasoning.
- It needs design and build work: the trait-time check would have to leave `a` open in a default
  and hand the requirement to each inheriting implementation. `design` has not sized it. Today's
  refusal is a false refusal (grade C, older than S130), so it can be carried to Sprint 131 by
  name with its red cell, or built here if the size allows.

**Recommendation: B**, because it follows your Q-0068 principle. Its schedule is a separate
call: I would carry it to Sprint 131 unless `design` sizes it as small.

## Verdict

Withdrawn by `sprint`, 2026-12-22: the specification already decides it, and two
statements above are wrong.

- **Decided.** Language §7.1.5 makes a default "a per-impl template", judged for
  each `impl` that inherits it, and §7.3.6 says that every inherited default
  shares the `impl`'s binding. Your Q-0068 answer says the same of the
  implementing type. That is alternative B.
- **"Today the compiler refuses this" is only half true.** With an annotation,
  `(w2 [self] :Int (w1 self "s"))`, the newest build does all that B describes:
  an `impl` with no binding of its own takes `String`; one fixed to `Int` is
  refused at the `impl`; one that writes its own `w2` is accepted.
- **"The refusal is older than this sprint" is false.** The oldest saved build
  accepts the unannotated `deftrait`. Sprint 130 introduced the refusal.

So the unannotated refusal is a defect: a correct program is refused, and an
annotation avoids it. It needs a failing test. The two test legs that assert the
refusal are wrong and must be turned round.
