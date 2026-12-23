---
id: Q-0102
title: May an implementation's associated type be fixed only through an overloaded call's result?
status: withdrawn
owner: sprint
sprint: 130
raised: 2026-12-19
checkpoint: cacc2f7a plus Sprint 130 working tree (cranelisp-step11-a)
record: "[Language §7.3.6](../../../spec/07-traits.md); [traits design §7.0.11](../../../design/typecheck/traits.md)"
blocks: the close of cell GS20 (grade C); nothing in step 12's build
---

# May an implementation's associated type be fixed only through an overloaded call's result?

## Situation

A trait with an associated type `a` leaves `a` for each implementation to fix. Language §7.3.6
says an implementation fixes it from what its methods require. Step 12 of this sprint makes a
*required bound* count. If a method body passes its own target to a helper that requires
`(P b)`, that requirement fixes `a` to `b`:

```clojure
(deftrait (P [a]) (w1 [self :a y] primitives/Int))
(defn via [:(P b) s :b y] 5)             ; requires (P b) of s, with y : b
(impl P primitives/Int
  (defn w1 [x y] (via x "s")))           ; x is the target, so a = String
```

This works after step 12.

## Complication

Now the receiver passed to `via` comes from an overloaded function:

```clojure
(defn ov ([:primitives/Int x] x) ([:primitives/Bool x] 3))
(impl P primitives/Int
  (defn w1 [x y] (via (ov x) "s")))      ; (ov x) is Int only once ov's clause is chosen
```

Only once `ov`'s clause has been chosen is `(ov x)` known to be `Int`, the target, so that
`via`'s `(P String)` fixes `a = String`. The compiler chooses an overload's clause late, in its
final pass. That pass runs after the implementation's binding has been judged. So today, and
after step 12, this is refused as "does not determine the trait's variable `a`", in either
order of the forms.

- The refusal is never a false acceptance. Only the extra annotation is needed.
- An annotation on the method's parameter, `(defn w1 [x :primitives/String y] …)`, repairs it.
- The same refusal already applies to a method used on an overloaded call's result in that
  position.

§7.3.6 as written would accept it. So the compiler is stricter than the spec, which is grade
C. Cell `s130_gs20_overloaded_receiver` asserts acceptance and is red.

**The same limit, a second shape (added 2026-12-19).** The bound can arrive through a helper
that is itself multi-signature, where the call selects the clause whose signature carries the
requirement:

```clojure
(defn h ([:(P b) s :b y] 5) ([s] 0))     ; the two-argument clause requires (P b)
(impl P primitives/Int
  (defn w1 [x y] (h x "s")))             ; which clause (h x "s") takes is settled late
```

This is refused for the same reason and repaired the same way, by annotating the method's
parameter. Your ruling covers both shapes.

If the requirement sits inside a clause's *body*, as in `(defn h ([] (via 3 "s")) ([a b] b))`
called as `(h)`, it is accepted after step 12. The body is checked before the implementation,
just as a plain helper's is.

`design` considered judging every binding after the final pass, and rejected it. At that point,
a caller's requirement and a helper's would be discharged in the same step, with nothing to
tell them apart. An unrelated caller could then fix an implementation's type.

## Options

**A. The language states the limit.**
- `spec` adds to §7.3.6: a requirement fixes an implementation's associated type only if the
  receiver is known to be the target when the method body is checked. A receiver that only an
  overloaded call's clause choice reveals does not count, and an annotation repairs it.
- The cell flips to assert the refusal and the "annotate" repair.
- Nothing is built.
- This matches your Q-0082 and Q-0088 rulings: the trait should determine types unambiguously,
  by inference or annotation, and an overloaded call that could go either way is refused, with
  the annotation as the repair.

**B. Carry it, red, by name.**
- §7.3.6 stays as written, and the cell stays red as a known gap.
- A later sprint finds a way to let a clause choice inform the binding without letting unrelated
  callers in.
- Nothing is built now. The gap stays open against the spec.

**C. Build it now.**
- This would need a new mechanism that `design` has not found. The one considered was rejected
  for the reason above.
- Not recommended inside this sprint.

**Recommendation: A.**
- The refusal is safe, and the annotation repair is one the user already knows from Q-0088.
- It keeps "what fixes an associated type" to what can be read off the body without settling
  overloads.

## Verdict

Withdrawn by `sprint`, 2026-12-22: no decision is needed. Language §7.3.6
accepts both programs, and the compiler refuses them. That is a defect with a
failing test (`s130_gs20_overloaded_receiver`), so it is carried on that test.
Recommendation A was wrong: it would have written the order of the compiler's
passes into the language.
