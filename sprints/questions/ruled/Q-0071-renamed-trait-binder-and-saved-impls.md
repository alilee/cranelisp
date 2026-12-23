---
id: Q-0071
title: Accept a renamed trait binder without changing saved implementations?
status: ruled
owner: spec
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree
record: "[Sprint 130 evidence, renamed higher-kinded binder](../../../tests/plan/s130-evidence-delta.md#1342-the-re-entry-matrix-first-run-a-regression-it-uncovered-the-empty-vector)"
blocks: choosing the correction for a renamed trait binder that leaves saved implementations unloadable
---

# Accept a renamed trait binder without changing saved implementations?

## Situation

A trait can take a type constructor, such as `Box`, rather than a complete
type. In its declaration, `f` is a bound variable standing for that constructor.
The specification permits renaming bound variables when the whole trait
interface keeps the same meaning. It also requires an implementation's first
head to repeat the declaration's constructor-variable spelling verbatim.

These are schematic forms: `…` stands for unchanged method declarations or
bodies, with bound occurrences renamed consistently in the new declaration.

```clojure
(deftrait (Fu f) …)
(impl (Fu f) (Fu Box) …)
; later, at the prompt:
(deftrait (Fu h) …)
```

The trait's methods and their types have not changed. Implementations can be
declared in other modules, not just beside the trait.

## Complication

The reported compiler accepts the rename and the method still answers, but
saves the new declaration beside the unchanged implementation:

```clojure
(deftrait (Fu h) …)
(impl (Fu f) (Fu Box) …)
; restart: impl head (Fu f) does not echo declared head (Fu h)
```

The next session refuses the file and locks. Saved source is required to load;
the existing rules do not choose between changing what counts as an echo,
rewriting saved implementations, or restricting the permitted rename.

## Alternatives

### A — accept matching heads up to bound-variable renaming

Allow an implementation's constructor variable to differ from the trait's
spelling when the heads are equivalent after renaming that bound variable.

```clojure
(deftrait (Fu h) …)
(impl (Fu f) (Fu Box) …)
; valid source; restart succeeds and the method still answers 4
```

The trait identity and head shape must still match. This applies to source
checking generally, so an implementation in another module needs no edit,
whether already loaded or loaded later. The accepted trait edit is saved as
entered; existing implementations retain their authored spelling.

### B — accept the rename and update saved implementation heads

Keep the verbatim echo rule and make an accepted rename update the affected
saved implementation heads to match.

```clojure
; after entering (deftrait (Fu h) …), saved source becomes:
(deftrait (Fu h) …)
(impl (Fu h) (Fu Box) …)
; restart succeeds and the method still answers 4
```

Loaded implementations in other modules must be updated too. This deliberately
permits the compiler to edit an authored entry the user did not re-enter.
An implementation in a file outside the session still needs a manual spelling
update when later loaded; this alternative does not scan arbitrary files.

### C — refuse the rename while a loaded implementation uses the old spelling

Restrict the rename permission when accepting it would invalidate a loaded
implementation's verbatim echo.

```clojure
(deftrait (Fu h) …)
; refused: an existing implementation echoes (Fu f)
; saved source still has (deftrait (Fu f) …) and (impl (Fu f) …)
; restart succeeds and the method still answers 4
```

The diagnostic above is illustrative. Implementations in other loaded modules
count. With none, the rename remains permitted. To rename with existing
implementations, the user edits the declaration and their heads together in
source and restarts; files outside the session remain the user's responsibility.

## Recommendation

`spec` recommends A: it preserves the explicit rename permission and saved
authorship without requiring edits to other modules. It changes the verbatim
echo requirement and therefore needs a user ruling. `sprint` also recommends A.

## Trade-offs

| | A — equivalent heads | B — rewrite heads | C — refuse rename |
|---|---|---|---|
| For users | Old implementation spellings remain valid | Loaded saved implementations change automatically; unloaded files need repair | Live rename may require a coordinated file edit and restart |
| Compiler work | Compare bound variables by meaning at implementation-head checking | Find affected loaded implementations and persist changed heads across modules | Check loaded implementations before accepting the trait replacement |
| Risk | Matching must still reject a different trait or head shape | Missed modules or incomplete writes can leave unloadable source | A missed loaded implementation can leave unloadable source |
| Sprint fit | Requires design and QA sizing | Requires cross-module persistence design and QA sizing | Requires admission-check design and QA sizing |

No alternative here specifies a public-API, cache-schema or binary-format
change. `arch` and `design` must assess those effects before implementation;
none of the three has been sized.

## Further detail

- **Rename permission:** [REPL §18.6](../../../repl/spec/18-redefinition.md#186-trait-declaration-re-establishment)
  says: “Renaming bound type variables is permitted when the complete interface remains alpha-equivalent.”
- **Verbatim echo:** [language §5.4.4](../../../spec/05-definitions.md#544-higher-kinded-implementation)
  requires the declared head's shape and constructor variable, expressly
  saying the binder echoes verbatim. [Language §7.3.4](../../../spec/07-traits.md#734-higher-kinded-implementation)
  repeats the shape-and-binder obligation. [Language §7.3](../../../spec/07-traits.md#73-trait-implementation)
  also expressly forbids renaming this binder. A would change all three passages.
- **Persistence:** [REPL §15.1, §15.4 and §15.6](../../../repl/spec/15-session-persistence.md)
  require loadable regenerated source, round-trip correctness and the latest
  owning authored entry. The template qualification concerns regenerated method
  bodies; it does not settle constructor-variable spelling. B needs an explicit
  exception permitting edits to affected authored implementation heads.
- **Other modules:** [language §7.3](../../../spec/07-traits.md#73-trait-implementation)
  permits implementations in other modules and reserves replacement to their
  declaring module. None of the alternatives changes implementation identity
  or its declaring module.
- **Evidence:** [Sprint 130 evidence delta §13.42, HK2](../../../tests/plan/s130-evidence-delta.md#1342-the-re-entry-matrix-first-run-a-regression-it-uncovered-the-empty-vector)
  reports reproduction on three binaries. The cell asserts that a new session
  loads and the method answers 4; it permits acceptance or atomic refusal and
  therefore does not choose among these alternatives. This dispatch read text
  only and ran no cargo or compiler probes.
- **Allocation and authority:** live question names, all-refs question-path
  history and the active sprint were checked; Q-0070 is the highest used
  number. No earlier user ruling found settles this spelling conflict.
- **Handoff:** `sprint` presents this question. After the ruling, `spec` records
  the exact changed obligations; `qa` reassesses HK2's adequacy and `design`
  determines the compiler correction. No normative prose is changed here.

## Verdict

Ruled 2026-12-17, verbatim: "Q71: A"

An `impl` head may spell the trait's constructor variable differently, when the heads are equal after renaming it.

Transcribed 2026-12-17: [Language §5.4.4](../../../spec/05-definitions.md#544-higher-kinded-implementation) and [§7.3–§7.3.5](../../../spec/07-traits.md#73-trait-implementation). REPL §18.6 already permits alpha-equivalent binder renaming and needs no change.

Retained until references outside `sprints/` move to these normative homes.
