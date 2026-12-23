---
id: Q-0100
title: Approve spec's wording for your Q-0088 answers?
status: open
owner: sprint
sprint: 130
raised: 2026-12-18
checkpoint: cacc2f7a plus Sprint 130 working tree; nothing written; drafted by `spec`
record: "[Q-0088](../ruled/Q-0088-consequences-of-two-rulings.md)"
blocks: `spec` writing language §7.1.5; the type checker's step 1 is built to the ruling meanwhile
---

# Approve spec's wording for your Q-0088 answers?

**To be drafted again** to the ruling on [Q-0106](../ruled/Q-0106-must-a-trait-default-state-its-result-type.md); do not answer this version.

## Situation

You answered Q-0088 items 1 to 6 and 8 to 10. `spec` drafted six changes to
language §7.1.5, given in full below, and checked the other items against the
text: items 3, 4, 8 and 9 already say what you confirmed.

## What the changes do

- **Changes 1, 3, 4:** your items 1 and 2. An overloaded call in a default whose
  clause depends on `self`'s type is refused as ambiguous, whatever the clauses
  return; arity or a known argument type is not ambiguous; the error names the
  method and the function; later per-`impl` checking cannot accept it instead.
- **Change 2:** an annotation repairs an undetermined *result*, and is not
  promised to repair an ambiguous call. If Q-0106 accepts a stated
  result type here, change 1 gains "unless the body is annotated".
- **Changes 5 and 6:** items 5 and 6 made explicit: one annotation repairs a
  loop of defaults; `(if true self 5)` is refused because the branches
  disagree, not by narrowing the trait to `Int`.

**Left out:** `spec` also drafted swapping exports and imports in REPL §15.4
rule 4, from the words "mods, imports, exports" in Q-0088's summary of your
Q-0074 answer. That summary was mine and was wrong: you withdrew Q-0074 on the
basis that the defined order (exports before imports) decides it. If you do
want imports before exports, say so and it becomes its own change.

## Recommendation

Approve all six, recommended by `sprint`.

## The six changes

1. **[spec/07-traits.md](../../../spec/07-traits.md), §7.1.5 — overloaded calls**

   **Old:**
   > For an overloaded call in such a default, the result is determined when every clause that can fit the arguments returns the same type; otherwise the `deftrait` MUST be refused.

   **New:**
   > An overloaded call in a default whose clause selection depends on `self`'s type MUST be refused at the `deftrait` as ambiguous, regardless of the clauses' result types. A call whose clause is fixed without `self`'s type, by arity or by arguments whose types the trait fixes, is not ambiguous on this ground. The error MUST name the default method and the overloaded function and explain that the trait cannot choose its clause. Repair the default by writing the method in each `impl` or by calling a method of the enclosing trait whose type the trait declares.

   **Semantic delta:** Refuse clause-selection ambiguity even when all candidate clauses return the same type; state the exceptions, diagnostic and repairs.

2. **[spec/07-traits.md](../../../spec/07-traits.md), §7.1.5 — diagnostic scope**

   **Old:**
   > The declaration-time refusal MUST identify the trait and default method, locate the undetermined result at the default body, explain what leaves its type undetermined, and indicate that a body type annotation, using a concrete type or a declared parameter of the trait, can determine the result.

   **New:**
   > A declaration-time refusal for an undetermined result MUST identify the trait and default method, locate the undetermined result at the default body, explain what leaves its type undetermined, and indicate that a body type annotation, using a concrete type or a declared parameter of the trait, can determine the result.

   **Semantic delta:** The annotation remedy applies to undetermined results; it does not promise to repair overload ambiguity.

3. **[spec/07-traits.md](../../../spec/07-traits.md), §7.1.5 — generic impl checking**

   **Old:**
   > An overloaded call that cannot select a clause at that type is refused at the impl; it is not deferred until a concrete instance is monomorphised (§7.3.3).

   **New:**
   > Subject to the declaration-time overload rule above for defaults, an overloaded call that cannot select a clause at that type is refused at the impl; it is not deferred until a concrete instance is monomorphised (§7.3.3).

   **Semantic delta:** Impl-time checking cannot postpone a default’s declaration-time ambiguity refusal.

4. **[spec/07-traits.md](../../../spec/07-traits.md), §7.1.5 — name resolution**

   **Old:**
   > Per-impl type constraints select among the trait module's candidates.

   **New:**
   > Per-impl type constraints select among the trait module's candidates, subject to the declaration-time overload rule above.

   **Semantic delta:** Per-impl selection does not authorize an overloaded default call that requires `self`’s type.

5. **[spec/07-traits.md](../../../spec/07-traits.md), §7.1.5 — item 5**

   **Old:**
   > Defaults that only call each other and have no independently determined result MUST be refused at the `deftrait`.

   **New:**
   > Defaults that only call each other and have no independently determined result MUST be refused at the `deftrait`; one body type annotation that determines the group's result repairs this. A default whose result remains undetermined because it calls a function that never returns MUST likewise be refused.

   **Semantic delta:** Explicitly cover the annotated-cycle repair and the undetermined result of a non-returning call, which the current text does not name.

6. **[spec/07-traits.md](../../../spec/07-traits.md), §7.1.5 — item 6**

   **Old:** No explicit rule for reconciling `self` and a concrete type across branches. §4.4 requires branch-type unification, but does not state this default-specific refusal or its diagnostic.

   **New, inserted after the declaration-time result cases:**
   > A default MUST NOT reconcile conflicting result types by narrowing `self` to one concrete implementing type. Thus `(deftrait T (t [self] (if true self 5)))` MUST be refused at the `deftrait`; the error MUST explain that the branches' types disagree.

   **Semantic delta:** Explicitly refuse the confirmed example rather than allowing unification to restrict the trait to `Int`.

## A case the wording does not yet name (added 2026-12-19)

While building the Q-0088 rule, the type checker found a case the six changes do not cover: a call written in pieces.

- `(same self 5)` is refused as ambiguous, where `(defn same [:a x :a y] y)`. This follows your Q-0082 and Q-0088 answers.
- Written in two steps, `(let [f (same self)] (f 5))`, it is now refused too, because a call has one verdict however its arguments are split.
- If a different function completes the call, as in `(app (same self) 5)` or `(app (same 5) self)` with `(defn app [f x] (f x))`, the design accepts it, because it is `app`'s call that is read. The first gives the implementing type and the second gives an `Int`.

This acceptance is sound. An implementation for another type inherits the body and is refused there, so no program gets a wrong result. Refusing it would need a much larger change to the type checker.

The design treats this as its own choice, not a language rule. If you meant §7.1.5 to refuse it too, say so here, and a seventh wording change will be drafted.

## Verdict

Open.
