---
id: Q-0077
title: Refuse a default edit that newly fixes a result incompatible with a loaded override?
status: withdrawn
owner: spec
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree
record: "[Live override conflict in the design](../../../design/typecheck/traits.md#36-a-method-conforms-to-the-type-its-default-fixes)"
blocks: admission of a default edit whose newly determined result conflicts with a loaded override
---

# Refuse a default edit that newly fixes a result incompatible with a loaded override?

## Situation

A trait body edit must preserve its interface. A default whose result is
already determined cannot change that result. The case here starts with a
default whose result is not determined until an implementation is selected.

For this example, `pick` is an overloaded helper with different result types:

```clojure
(defn pick
  ([:primitives/Int x] 1)
  ([:primitives/Bool x] "s"))
(deftrait Z (zz [self] (pick self)))
(impl Z primitives/Bool (defn zz [x] "override"))
```

The trait does not fix one receiver-independent result for `zz`; the written
override returns `String`.

## Complication

Now re-enter the trait:

```clojure
(deftrait Z (zz [self] 7))
```

The new default fixes `Int`. An override must preserve that result, so the
saved trait and existing `String` override cannot load together on restart.

On 2026-12-17 the user ruled, verbatim, "q68 a a70 b". The recorded edit rule
checks loaded inheritors and says an explicit override does not block the
edit. The recorded result rule requires overrides to keep independently fixed
results. Interface immutability clearly refuses changing one known result to
another; it does not explicitly say whether newly determining this previously
open result is itself an interface change. The rules do not settle how to
admit this edit without the restart conflict.

## Alternatives

### A — refuse the edit while the incompatible override remains loaded

An edit cannot newly impose a result that a loaded override fails to satisfy.

```clojure
(deftrait Z (zz [self] 7)) ; refused while the String override remains
(zz true) ;=> "override"; the prior trait and saved source remain
```

Users must revise the source and restart with conforming definitions, or use
a new trait name. An override can still bypass the default's argument needs.

### B — allow the edit; check the override when it is loaded again

A loaded override does not block newly determining the default's result.

```clojure
(deftrait Z (zz [self] 7)) ; accepted
(zz true) ;=> "override" in the existing session
; restart: refused at the saved String override, which must now return Int
```

Users can continue the live session but must repair the saved override before
restarting. This requires an explicit exception to the persistence promise.

## Recommendation

`spec` recommends A to keep accepted saved source loadable. The explicit
exemption for overrides means this admission rule needs a user decision;
`spec` does not silently add it. `sprint` also recommends A.

## Trade-offs

| | A | B |
|---|---|---|
| For users | Refusal preserves restartable source | Live work continues, but saved source needs repair |
| Compiler work | Compare newly fixed results with loaded overrides | Keep the inheritor-only check and specify the restart exception |
| Risk | Must distinguish result incompatibility from waived body requirements | Existing checked callers and saved source may disagree with the new promise |
| Fits this sprint | Yes: part of a check already scheduled, not sized apart | Not sized; needs an exception to the promise that a saved file loads |

## Further detail

- [REPL §18.6](../../../repl/spec/18-redefinition.md#186-trait-declaration-re-establishment): immutable interface, inheritor admission and the explicit override exemption.
- [Language §7.1.5](../../../spec/07-traits.md#715-default-method-implementations): overrides preserve independently fixed results; the new literal fixes `Int`.
- [REPL §15.4](../../../repl/spec/15-session-persistence.md#154-regeneration-integrity): round-trip promise and its existing template qualification, which addresses inherited bodies, not incompatible written overrides.
- [Recorded rulings](../../archive/sprint-130.md): Q-0068 A and Q-0070 B, 2026-12-17.
- The linked design proposes refusing live nonconformance. That is a lead, not authority to extend admission. This question concerns a direct trait edit; helper edits and other propagation paths need owner assessment after the ruling. No cargo or compiler probes ran.
- Next: `sprint` presents this question, then routes the ruling to `spec`, typecheck `design`, `qa` and `test`; persistence consequences also go to binary `design`.

## Verdict

Withdrawn 2026-12-17 by `sprint`. The user's ruling on Q-0082 refuses a trait
whose default leaves a method's result undetermined. The first `deftrait` of
this question is now such a trait, so a later edit can no longer determine a
result that was open.
