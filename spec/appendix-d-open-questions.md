# Appendix D: Open Requirement Questions

Owner: `spec`. The user decides open normative questions; proposals are
non-normative.

## S130 ruling batch — dispositions

Framed on 2026-12-13 under [Sprint 130 scope item 1](../sprints/archive/sprint-130.md#settling-target)
and its [Phase 2 decisions D1–D5](../sprints/archive/sprint-130.md#user-decisions-on-review-7-2026-12-13-verbatim).
The ruled items below were transcribed on 2026-12-13 from [Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-the-s130-language-batch-2026-12-13-verbatim).
S130-Q2 was closed on 2026-12-14; S130-Q4 remains open; S130-Q3 has an open name/result
sub-question. Proposals remain non-normative.
Architectural costs are attributed to
[the architecture review §2](../sprints/s130-architecture-review.md#2-what-each-language-answer-would-mean).
This is the presentation order; existing question identifiers are retained.

| Order | Question | Record |
|---|---|---|
| 1 | ACT-0985: permitted; closed | [S127-Q2 decision 4](#decision-4-caller-chosen-method-variable-bounds) |
| 2 | ACT-1128: 1,024-callable-slot minimum; closed; reference table conforms | [S130-Q1](#s130-q1-what-module-capacity-is-promised-and-can-it-be-renewed) |
| 3 | ACT-1119: `deftype-` defines an opaque type; closed | [S130-Q2](#s130-q2-may-a-public-type-have-private-constructors) |
| 4 | ACT-1120: whole-string scalar ordering settled; name/result open | [S130-Q3](#s130-q3-which-scalar-ordering-primitive-if-any-is-offered) |
| 5 | ACT-1009: deferred; action stays open | [S125-Q11](#s125-q11-what-does-explicit-restoration-of-a-modules-last-known-good-state-restore) |
| 6 | ACT-0972: rest-marker representation | [S130-Q4](#s130-q4-what-language-visible-value-represents-a-rest-marker) |
| 7 | S129 L-7: source-order confirmations, then result; closed | [S130-Q5](#s130-q5-what-does-a-successful-mixed-repl-begin-echo) |
| 8 | S129 §5.13.2: all-failure stop rule confirmed; closed | [S130-Q6](#s130-q6-does-every-per-member-failure-stop-later-begin-members) |

`sprint` routes the transcribed obligations to `arch`, `design` and `qa` as
scheduled. The new [S130-Q7](#s130-q7-may-a-module-level-capacity-refusal-omit-a-position)
is open; no presentation exemption is adopted by its proposal.

The S123-Q1–Q11 user rulings of
2026-11-15 are recorded in their normative homes: runtime §12.4.3 and §12.7,
IO §10.10.1, modules §8.9.3, and REPL §0.5.6, §0.8, §14.9 and §16.
The decision source is [Sprint 123, Phase 3 user rulings](../sprints/archive/sprint-123.md#user-rulings-on-the-phase-3-decisions-2026-11-15).

S123-Q12 is retired: the [W3 user ruling, 2026-11-16](../sprints/archive/sprint-123.md#user-rulings-in-w3-2026-11-16)
removes the recreation consent requirement. The current rule is recorded in
[REPL §14.9](../repl/spec/14-file-watching.md#149-backing-file-appearance-and-deletion).

## S124-Q1: Representation claims after the value-flattening retirement

**Closed — user ruling, 2026-11-16**, recorded as “S124-Q1 ruled” in
[Sprint 124 Notes](../sprints/archive/sprint-124.md#user-rulings-on-the-phase-2-decisions-2026-11-16).
[REPL §1.5](../repl/spec/01-display-format.md#15-value-display) drops the claim
that a single-constructor, single-scalar-field ADT is stored flattened and keeps
its constructor-form, recursive, no-sentinel and no-crash display guarantees as
ordinary requirements. Language [§12.1.1](12-runtime.md#1211-scalar-types)
no longer describes flattening or stack placement as current backend
capabilities, following their retirement in S124 scope item 4.

## S124-Q2: May a macro rest parameter be a bracket pattern?

**Closed — user ruling, 2026-11-17**, candidate A, recorded as “S124-Q2 to Q6
ruled” in [Sprint 124 Notes](../sprints/archive/sprint-124.md#user-rulings-on-the-phase-2-decisions-2026-11-16).
[§9.2.1](09-macros.md#921-syntax) requires a symbol after the macro rest marker
and rejects `[& [a b]]`. Fixed bracket parameters and rest capture inside a
bracket pattern remain permitted.

## S124-Q3: Where within a defmacro must a return mismatch point?

**Closed — user ruling, 2026-11-17**, candidate A, recorded as “S124-Q2 to Q6
ruled” in [Sprint 124 Notes](../sprints/archive/sprint-124.md#user-rulings-on-the-phase-2-decisions-2026-11-16).
[§9.9.1](09-macros.md#991-return-type-mismatch) locates a return-type mismatch
at the offending clause body within the defining `defmacro` form.

## S124-Q4: Export mount and import alias sharing a spelling

**Closed — user ruling, 2026-11-17**, candidate B and the definite no-op
companion ruling, recorded as “S124-Q2 to Q6 ruled” in
[Sprint 124 Notes](../sprints/archive/sprint-124.md#user-rulings-on-the-phase-2-decisions-2026-11-16).
[§8.4.4](08-modules.md#844-module-mounting-on-export) and its
[§8.6.4](08-modules.md#864-module-scope-candidate-registration) reference
allow an import alias and export mount sharing a spelling to form one public
route when their canonical targets agree; different targets are rejected in
either declaration order. The unaliased empty export `(export [m []])` is
accepted as a no-op, loading nothing; the aliased mount-only form still mounts.

## S124-Q5: In-place function redefinition gains a later macro dependency

**Closed — user ruling, 2026-11-17**, candidate A with its ordering policy,
recorded as “S124-Q2 to Q6 ruled” in
[Sprint 124 Notes](../sprints/archive/sprint-124.md#user-rulings-on-the-phase-2-decisions-2026-11-16).
[REPL §15.4 rule 2](../repl/spec/15-session-persistence.md#154-regeneration-integrity)
moves a redefined function after a macro it newly depends on when the macro
follows the function's original position. The authorship-intent explanation
carries the same exception. Language
[§9.3.4](09-macros.md#934-macro-availability-and-definition-order)'s
source-ordered macro availability remains unchanged.

## S124-Q6: Must a save completed by /sh be reported before its next prompt?

**Closed — user ruling, 2026-11-17**, candidate A, recorded as “S124-Q2 to Q6
ruled” in [Sprint 124 Notes](../sprints/archive/sprint-124.md#user-rulings-on-the-phase-2-decisions-2026-11-16).
[REPL §14.2](../repl/spec/14-file-watching.md#142-eager-recompilation)
requires a watched save completed by a turn's own `/sh` to be rebuilt and its
result reported before that turn's next prompt, regardless of filesystem
notification delivery. Design owns how recognition is ensured.

## S124-Q7: Does impl re-entry at a different type count as polymorphic recursion?

**Closed — user re-ruling, 2026-11-17, B**, superseding the same-day A ruling.
[§3.10](03-types.md#310-rank-1-hindley-milner) treats a trait dispatch from an
implementation's body to that same implementation at another instantiation as
ordinary dispatch, whether direct, through a constrained helper function, or
through another implementation. The monomorphic-recursion rule for functions
is unchanged.

**Depth and reporting follow-up — user rulings, 2026-11-17.** §3.10 records
an instantiation depth limit of at least 64, with a type error for a chain
exceeding that limit. A growing re-entry is accepted when declared; the error
is reported when an instance is demanded, in the REPL on the turn that first
demands it.

## S124-Q8: What location must a “no main” refusal report?

**Closed — user ruling, 2026-11-17**, candidate B, recorded as “S124-Q8
ruled B” in [Sprint 124 Notes](../sprints/archive/sprint-124.md#user-rulings-on-the-phase-2-decisions-2026-11-16).
[REPL §5.5](../repl/spec/05-error-presentation.md#55-compiler-stage-diagnostics-name-user-facing-subjects)
requires a missing-`main` refusal in `--run` or `--link` to name the existing
entry file and the missing `main` without a form span, as an explicit exception
to its form-span rule. [REPL §5.1](../repl/spec/05-error-presentation.md#51-error-format)
references that exception to its source-location requirement. Refusals about
an existing `main` definition retain the form-span requirement.

## S124-Q9: Does a trait method named main define the program's main?

**Closed — user ruling, 2026-11-17, no (candidate A).**
[§10.6](10-io.md#106-entry-point) requires an ordinary function definition.
A trait method named `main` does not define the program's `main`, so the
“no `main`” refusal stands. The same reading retains refusal of the multi-arity
`(defn main ([] …) ([x] …))`, despite its zero-argument variant; the user was
told that consequence and requested no different treatment.

## S124-Q10: What does /type report for a non-value form?

**Closed — user ruling, 2026-11-20.** The user's message, verbatim:

> I think it should error - "definition form has no type"

[REPL §3.1](../repl/spec/03-slash-commands.md#31-command-inventory) records
the error requirement for a definition form, retaining no evaluation and no
session definition. The provisional keyword answer is removed.

“Definition form” is already identified by [language §5](05-definitions.md),
whose opening states its scope as the top-level definition forms;
[§5.14](05-definitions.md#514-summary-of-top-level-forms) summarizes them.
Which forms belong to that class is therefore not an open remainder of Q10.
The diagnostic phrase is treated as illustrative wording, not an exact-output
requirement: [REPL §5.1](../repl/spec/05-error-presentation.md#51-error-format)
requires a human-readable message but prescribes no exact wording for this
error, and the ruling is not presented as a display-format transcript.

## S124-Q11: Must multi-parameter collection traits be expressible now?

**Closed — user ruling, 2026-11-21.** The user's message, verbatim:

> this is a future direction, but we need to stabilise what we have so far
> before we expand. let's consolidate the documentation on no-multi for now,
> so it is consistent.

The ruling was recorded in [Sprint 124 Notes](../sprints/archive/sprint-124.md#notes).
It removed the present multi-parameter collection expressibility obligation
from [Appendix C §C.2.4](appendix-c-nfr.md#c24-collection-extensibility).

**Partly revised — user ruling on S127-Q2, 2026-12-07.**
[§7.1](07-traits.md#71-trait-declaration) now admits `(Trait [a])`, a limited
associated-type mechanism: one implementing type determines the impl-fixed
binding. Thus the earlier blanket exclusion of associated types and of a
conventional trait head variable no longer stands. Independent multi-type
dispatch remains excluded by [§7.12.1](07-traits.md#7121-current-restrictions)
and a future direction under [§7.12.2](07-traits.md#7122-future-extensions).
This revision does not adopt general multi-parameter collection traits.

## S124-Q12: Does unquote-splicing require a library-provided sconcat?

**Closed — user ruling, 2026-11-21**, recorded in
[Sprint 124 Notes](../sprints/archive/sprint-124.md#notes):

> agreed - all language features should be self-sustaining and there should
> be builtins or primitives for any required helpers.

[§9.7.0](09-macros.md#970-visibility) and
[§11.4](11-stdlib.md#114-writing-a-standard-library) remove the library
requirement for unquote-splicing and state that the compiler provides its
concatenation. The general principle is recorded in
[§8.8.3](08-modules.md#883-empty-prelude).
ACT-1095 is resolved. Its claim was verified by opening §11.4, §9.7.0,
`crates/cranelisp-frontend/src/quasiquote.rs` (`make_sconcat`),
`stdlib/core/syntax.cl`, and
[the stdlib plan §3.3](../stdlib/plan-stdlib.md#33-module-notes): the expander
emits `macros/sconcat`, while `core.syntax` defines no `sconcat`.

**Closed remainder — S124-Q12-R1, user ruling, 2026-11-22.** Put to
the user: `macros/sconcat` is a public primitive at the type it has today,
`(Fn [(SList Sexp) (SList Sexp)] (SList Sexp))`; §9.7.3 replaces its general
signature with that type, and a library may offer a general concatenation
under its own name. Answer, verbatim:

> agreed retain as public primitive

[§9.7.3](09-macros.md#973-sconcat) records the public primitive and type.
The coordinator withdrew the SHOULD/MUST question about §8.8.3; the user's
own wording there stands.

## S124-Q13: What are a trace root's name, parameters and children?

**Closed — user ruling, 2026-11-22.** Put to the user: a trace always
has a synthetic root, named `::trace::`, with no parameters and every recorded
call beneath it; the examples in §4.12.7 and §4.12.8 change. The follow-up was
“A confirmed, and `::trace::` as the root's name?” Answer, verbatim:

> 2 A

[§4.12.2](04-expressions.md#4122-semantics) and
[§4.12.4](04-expressions.md#4124-the-trace-adt) record the root and field
meaning; §4.12.7–§4.12.8 show that shape.

## S124-Q14: Can a project file be a child of a library-resolved parent?

**Closed — user ruling, 2026-11-21**, recorded as “User ruling on
S124-Q14” in [Sprint 124 Notes](../sprints/archive/sprint-124.md#notes). The user's
answer, verbatim:

> A - m/t.cl is not indexed, because it cannot be addressed from an FQ name.

The option put as A was: when `m` resolves to `lib/m.cl`, a project file
`{project_root}/m/t.cl` is not part of the program — it is not loaded, and
its presence alone is not an error.
[§8.11.2](08-modules.md#8112-module-resolution-search-order) records that
rule. [§8.2.5](08-modules.md#825-file-resolution)'s declared-child path
rule is unchanged. No normative remainder is identified.

## S124-Q15: When is an undefined name in a default method reported?

**Superseded — user ruling, 2026-11-22, reversed by the 2026-12-09
[S127-Q6 ruling](#s127-q6-when-must-an-undefined-name-in-a-default-body-be-reported).**
Put as A: an undefined name in
a default method body is reported when an `impl` inherits the default, not
at the `deftrait`. Answer, verbatim:

> 1 A

The former reporting point is superseded; the current rule is recorded in
[§7.1.5](07-traits.md#715-default-method-implementations). An overriding
impl still does not instantiate the default.

## S124-Q16: Core/library classification and stage-two specification revision

**Closed — classification confirmed and stage-two prose revised, 2026-11-22.**
The rule is stated normatively in [§8.8.3](08-modules.md#883-empty-prelude).
The user confirmed the classification and authorized the inventoried rewrite
in [Sprint 124 Notes](../sprints/archive/sprint-124.md#notes), “S124-Q16 classification
confirmed”: “confirm the spec rewrite”. Technical determinations came from
`arch`'s core/library boundary assessment; the specific user rulings below
override its earlier undecided points. This closes the specification revision,
not compiler migrations, evidence allocation or future capability delivery.

### Inventory

This is a non-normative inventory of `spec/`, `repl/spec.md` and `repl/spec/`
originating at the S124 stage-one checkpoint, with the confirmed classification below. Rows group related spellings with the same
dependency and decision; the section column identifies definitions and dependent
passages, including examples. The section and dependency columns preserve the stage-one
problem inventory; the classification column records its confirmed disposition.
References to module search paths or to introspection of whatever names happen
to be imported are not, by themselves, dependencies on particular library content.

**Library** means expressible by user/library code; its descriptions and
library-specific example results are non-normative. **Language** means
compiler provision independent of libraries. Section numbers refer to language
chapters unless prefixed REPL, A, B or C; see the [chapter map](index.md).
Examples use the [explicit scope convention](index.md#example-scope) and
[REPL environment convention](../repl/spec/index.md#example-environments).

| ID | Construct | Sections carrying or relying on it | Stage-one dependency | Confirmed classification |
|---|---|---|---|---|
| CL01 | `const`, `const-` | §2.2, §2.6; §5.1 binder rules, §5.6, §5.14; §9.2.2, §9.5, §9.10.1; REPL §11 | Prelude macro; `quote-sexp`; zero-argument `defmacro`; bare operators in examples | **Library** — optional macro, illustrated non-normatively in §5.6 and §9.10.1. |
| CL02 | `def`, `def-` | §2.2, §2.6; §5.1 binder rules, §5.7, §5.14; §9.2.2, §9.6, §9.10.2, §9.12; REPL §11 | Prelude macro; `make-def-name`, `quote-sexp`, Sexp constructors, `begin`, generated function/macro pair | **Library** — optional macro, illustrated non-normatively in §5.7 and §9.10.2. |
| CL03 | `derive`, `derive-Eq`, `derive-Ord`, `derive-Display` | §7.13.1–§7.13.5 | Prelude macro and per-trait helper macros; `Eq`, `Ord`, `Display` and their methods | **Library** — optional macro and helper macros; §7.13 is a non-normative illustration. |
| CL04 | `Num`, `Eq`, `Ord`, `Display`; arithmetic/comparison operators and `show` | §3.6–§3.7 examples; §7.1, §7.3, §7.6–§7.8, §7.13; §9.10; §12.9; B; REPL §1.1, §4.1, §17.19.2 | Library trait declarations and primitive-type impls according to §7.7, but the same subsection also calls them compiler-seeded infrastructure; bare operators and `show` throughout examples | **Library** — ordinary traits, implementations and methods; canonical compiler rendering is independent of `Display`. |
| CL05 | `Functor`, `fmap` | §3.7; §7.2, §7.7.5, §7.8; B introduction | User/library higher-kinded trait and collection implementations | **Library** — single-parameter HKT declaration and ADT implementations, including a thunk-based `Seq`. |
| CL06 | `pure` | §3.2.3; §10.1–§10.2, §10.3 examples, §10.5–§10.8; §12.4; B.12–B.13 | Public interface to opaque built-in IO; no language constructor | **Language** — user ruling, 2026-11-22: `primitives/pure` is the public function; the constructor is private. |
| CL07 | `bind` | §3.2.3; §9.10.5; §10.3–§10.5, §10.8, §10.12; §12.4; B introduction | Primitive IO composition in §10.3; the opaque-IO ruling removes §3.2.3's former library-definition claim | **Language** — `primitives/bind`; opaque IO composition cannot be implemented as a user ADT or by running a platform effect in user code. |
| CL08 | `do` | §5.1.1; §9.10.4; §10.4, §10.5.3; §12.4–§12.5; B | Prelude macro and `do-build`; §9.10.4 shows nested `let`, §10.4 shows nested `bind` | **Library** — §10.4 and §9.10.4 illustrate IO sequencing over `primitives/bind`; nested `let` sequences expressions without executing IO values. |
| CL09 | `bind!` sugar | §9.10.5; §10.5, §10.12; §12.4; B.4, B.13 | Prelude macro, `bind!-fold`, `bind` and `fn`; §10.12 additionally requires compiler analysis of its chains | **Library** — §10.5 explicitly says library macro, not language requirement. Core scheduling is independently specified under CL10. |
| CL10 | Automatic scheduling, resource ordering and launch rules expressed over `bind!` / `do` chains | §10.12.1–§10.12.10; §12.4.1, §12.4.3–§12.4.4, §12.5; C.3.2 | Language obligations name library sugar as the analysis/sequencing surface | **Language over core composition** — analyze expanded `primitives/bind` chains; no sugar recognition is required. |
| CL11 | `cond` | §9.10.8; B introduction | Prelude macro, `cond-fold`; nested `if` expansion | **Library** — the user's explicit example in the 2026-11-21 ruling. |
| CL12 | `case` | §9.10.9 | Prelude macro, `case-fold`, Sexp constructors; library equality `=` | **Library** — §9.10 identifies it as a prelude macro. |
| CL13 | `when`, `unless` | §9.10.12; B.6 | Prelude macros; `if` and `Option` constructors `Some` / `None` | **Library** — §9.10 identifies them as prelude macros. |
| CL14 | `->`, `->>` | §9.2.2, §9.10.6–§9.10.7; B.8 | Prelude macros; `thread-first-fold`, `thread-last-fold`; library functions in sample pipelines | **Library** — §9.10 identifies them as prelude macros. |
| CL15 | `list` | §9.10.3, §9.10.7; B introduction; REPL §3.7 | Prelude macro; `sfold`, `sreverse`; library `List`, `Cons`, `Nil` | **Library** — §9.10 identifies it as a prelude macro. |
| CL16 | `vec` macro (distinct from bracket literal) | §2.3.9; §9.10.10; B introduction | Prelude macro producing `SexpBracket` | **Library** — §2.3.9 explicitly excludes `vec` from core syntax and reserved names. |
| CL17 | `str` | §9.10.11; B introduction | Prelude macro, `str-fold`; `show` and `str-concat` | **Library** — §9.10 identifies it as a prelude macro. |
| CL18 | `sfold`, `sreverse`, `sempty?` | §9.7.0–§9.7.4, §9.10.3 | Optional `core.syntax` helper functions or local equivalents | **Library** — §9.7 explicitly designates optional library helpers. |
| CL19 | User-callable `macros/sconcat` | §9.7.3; Q12-R1 | Public primitive at `(Fn [(SList Sexp) (SList Sexp)] (SList Sexp))` | **Language** — Q12-R1 user ruling, 2026-11-22. A library may supply general concatenation under its own name. |
| CL20 | `slist` | §9.7.5, §9.10.3; B.6 | Convenience macro over compiler-seeded `SCons` / `SNil`; absent from §9.7.0's named helper list | **Library** — variadic macros can emit qualified `macros/SCons` / `macros/SNil`. |
| CL21 | Named macro-building helpers | §9.2.2, §9.10.2–§9.10.11 | `make-def-name`, `do-build`, `bind!-fold`, `thread-first-fold`, `thread-last-fold`, `cond-fold`, `case-fold`, `str-fold` are used but not defined there | **Library** — Sexp transformations in dependency modules or recursive macro clauses; no missing primitive. |
| CL22 | `List`, `Cons`, `Nil` | §3.2.2, §3.7 examples; §5–§7 examples; §9.10.3; §12.4.4, §12.9.3; B; REPL §1.5, §3.7, §9 | User-visible list ADT, prelude constructors and display examples | **Library** — §9.1.1 distinguishes the user/library `List` from compiler `SList`; §9.10.3 describes its library macro. |
| CL23 | `Seq`, `SeqCons`, `SeqNil` and lazy-tail behavior | §4.11; §7.7.5; §12.4.2; B introduction; REPL §1.5, §9 | Library thunk-based lazy sequence ADT, also named by runtime and display requirements | **Library** — §4.11 explicitly calls `Seq` a library-level construct. |
| CL24 | Collection/pipeline helpers `map`, `filter`, `reduce`, `inc`, `vec-map`, `vec-reduce`, `map-list`, `seq-map`, `filter-list`, `vec-filter`, `fold-list`, `count`, `get`, `conj`, `assoc`, `first`, `rest`, `second`, `head`, `to-list`, `take`, `lazy-take`, `lazy-drop`, `range-from`, `iterate`, `repeat` | B.5, B.8–B.9; §7.7.5, §7.12.2; §9.10.6–§9.10.7; §11.4a; A.3 | Library functions/trait methods, concrete-family wrappers and prospective naming reservations | **Library** — concrete-family helpers and single-parameter collection traits; general keyed-family `get` / `assoc` requiring a second trait parameter remain future. |
| CL25 | `Option`, `Some`, `None` | §3.2.2 examples; §7.13; §9.10.12; §10.12.8; §12.4.4, §12.7.3, §12.7.6; A.3; B; REPL §16 | Prelude/user ADT in examples, but checked primitives, timeout and test protocols require it; REPL §16.3 calls it a primitives bootstrap type | **Language** — REPL §16.3 explicitly retains primitive bootstrap `Option`. §3.2.2 distinguishes primitive provisioning from local example declarations. |
| CL26 | `Result`, `Ok`, `Err`; `Pair`, `first`, `second` | §3.2.5–§3.2.6; §12.7.7; A.2–A.3; B.3; REPL §16 | Compiler-seeded ADTs versus user definitions and bare field/constructor examples | **Language** — §3.2.5–§3.2.6 explicitly seed them in `primitives`; user examples must not be mistaken for required library definitions. |
| CL27 | Bare primitive names, including scalar types, `parse-int`, `str-concat`, Vec and arithmetic primitives | §2–§10 examples; §9.11.2; §12 examples; A; B; REPL examples | Prelude re-exports or explicit imports are needed for bare names, although qualified primitive paths are independent | **Language** — §3.1 and §8.9.1 explicitly provide qualified access without imports. This row records scope assumptions, not a new required primitive catalog. |
| CL28 | Quasiquote / unquote-splicing and concatenation | §9.4, §9.7.0; §11.4; Q12 | Compiler-seeded `macros` constructors and compiler-provided concatenation; prior library-helper dependency removed by Q12 | **Language** — Q12 and §9.7.0 explicitly require library-independent splicing. CL19 records the separately ruled public helper. |
| CL29 | `quote-sexp`, Sexp / SList constructors | §8.9.2; §9.1, §9.5, §9.11.1; B.6 | Compiler provision, but bare constructor and helper names in samples require imports; qualified expansion references are already specified | **Language** — §8.9.2 and §9.1 explicitly provide compiler-seeded macro data; §9.11.1 identifies the primitive. |
| CL30 | `trace-show-tree` | §4.12.8; §11.5 | `core.tracing` display helpers over the compiler-seeded `Trace` ADT | **Library** — §4.12.8 explicitly identifies this as a stdlib display function; §11.5 describes it. The trace form itself is language-provided. |
| CL31 | `timeout` | §10.12.8–§10.12.10; §12.4.4; C.3.2 | A documented stdlib derivation from `race`, `sleep` and `Option`, while §12.4.4 calls it part of the language IO model | **Library** — select between an effect mapped to `primitives/Some` and a timer mapped to `primitives/None`, using core IO operations. |
| CL32 | `race`, `select`, `sleep` | §10.12.8–§10.12.10; §12.4.4; C.3.2 | IO first-completion composition and timer support | **Library** for `race`, `(primitives/select [a b])`, by the user ruling of 2026-11-22; removal of today's built-in is carried. **Language** for `primitives/select` and `primitives/sleep`. |
| CL33 | `discover-here`, `format-test-run`, `failures-only`, `test-passed?` | A.3; REPL §16.3, §16.5 | Optional testing library sugar and presentation functions over compiler discovery | **Library** — REPL §16 expressly makes these conveniences optional. |
| CL34 | Library-based complete programs and transcripts | B.1–B.13; REPL §1, §3–§4, §8, §11, §17.19.2 | B explicitly assumes the reference prelude; other examples use bare operators, macros, `show`, constructors or fixed library module paths without establishing them locally | **Library illustrations** — no additional compiler-only dependency identified; reference-library programs are explicitly non-normative and import their environment. Runtime verification belongs to `qa` / `test`. |
| CL35 | Prelude contents in `/mod` turn environments | REPL §3.9; language §8.8.1–§8.8.3, §8.9.1 | Parity contract lists bare operators, `show` and `Int` as in-scope through the prelude | **Content-independent parity** — turns use the file's actual imports, including whatever an unsuppressed prelude supplies; no required prelude names. |
| CL36 | Alternative collections and prospective channels | C.2.2, C.2.4, C.4.4; §7.12.2; §11.4a | Prospective `Hash` / collection traits, `PersistentVec`, `PersistentMap`, `Deque`, channels and runtime extern support | **Mixed, with future status retained** — ADT collections and a `Hash` declaration are library-expressible; String/Float hashing needs additional primitives, channels need runtime/platform effects, and extern-backed types need their extern support. No new present facility is required. |
| CL37 | Clojure-named bit helpers `bit-shift-left`, `bit-shift-right`, `bit-test`, `bit-set`, `bit-clear` | A.3 bitwise integer operations | Non-normative reference describes standard-library wrappers over bit primitives | **Library** — wrappers over integer and bitwise primitives. |
| CL38 | `trace-show`, `trace-call-string` | §11.5; REPL §17.19.2 (`trace-show`) | Additional library formatting helpers described only by reference guidance or search examples | **Library** — formatting over `Trace` and string primitives. |

### Stage-two disposition and handoff

The confirmed rewrite separates optional library descriptions (§5.6–§5.7,
§7.7, §7.13, §9.7's library helpers, §9.10, §10.4–§10.5 and Appendix B)
from language obligations. Scheduling and cancellation are stated over core IO
composition (§10.12, §12.4–§12.5, C.3.2); REPL parity depends on actual imports
(REPL §3.9). Primitive and macro-data examples have explicit scope conventions;
local ADTs are distinguished from seeded ADTs. No normative question remains
from this inventory. C.2/C.4's future capability obligations are retained,
without asserting that absent hashing or channel facilities exist today.

`qa` must reassess the changed claims and invalidated coverage tags, including
claims moved to non-normative examples. `test` then follows affected backlinks;
this pass runs no programs and asserts no new coverage. Compiler consequences
and migrations remain with their owners through `sprint`; closure here neither
accepts a defect nor authorizes a further delivery phase.

### Closed rulings of 2026-11-22 affecting the inventory

The authority for these rulings and Q12-R1, Q13, Q15, Q17 and Q18 is
[Sprint 124 Notes](../sprints/archive/sprint-124.md#notes), from “User ruling on `race`”
through “S124-Q16 classification confirmed”. The latter confirms the resulting
classification and authorizes the stage-two rewrite.

**`race`.** Put to the user: classify `race` as library now, since it is
`(select [a b])`, and carry removal of the built-in as filed work outside
S124. Answer, verbatim:

> agreed carry

CL32 and [§10.12.8](10-io.md#10128-structured-control-combinators--race--select--timeout)
record the library classification; today's built-in provision and its carried
removal remain distinguished in CL32.

**Opaque `IO`.** Put as A: IO is an opaque built-in type; the language has
`(IO a)` and no constructors for it. Values are made by `pure`, `bind`,
`select`, `sleep` and platform operations and consumed only by the runtime;
user code cannot match on IO. Node kinds, layout and the disposer are
implementation detail and leave the specification. B was a sum type with
private constructors. Answer, verbatim:

> A

On the spelling of `pure`, the user's words were:

> the constructor is conceptually a module private thing. the public interface
> is the `pure` function

[§10.1](10-io.md#101-io-type) owns opacity and the public operations;
[§10.2](10-io.md#102-pure) owns `primitives/pure`. CL06 reflects the ruling.
Constructor definitions and runtime node details are removed from their
other specification carriers; this does not implement the compiler migration.

**Display markers.** Put to the user: an IO value nested inside a displayed
value shows as `#io`; `<closure>` becomes `#closure`. Both markers are
display-only and rejected by the reader. Answer, verbatim:

> #io and #closure confirmed.

[§12.9.1](12-runtime.md#1291-format-by-type) owns the canonical markers;
[REPL §1.2 and §1.5](../repl/spec/01-display-format.md#12-expression-results)
apply them to expression results and recursive display.


## S124-Q17: What result does a skipped trace form record?

**Closed — user ruling, 2026-11-22.** Put to the user: use
`::untraced::` as the name, and choose result A (the body's displayed value,
as for any root) or B (an empty result string). Answer, verbatim:

> 3 A

The user had asked, verbatim:

> is it `::untraced::`?

The coordinator reads “3 A” as adopting that name; this is recorded as the
coordinator's reading, stated back to the user, rather than an additional
verbatim naming answer. The name has one normative definition in
[§4.12.6](04-expressions.md#4126-concurrency), alongside the unrecorded
root's result rule.

## S124-Q18: May a trace form be entered inside a skipped form on the same thread?

**Closed — user ruling, 2026-11-22.** Put as A: a trace form entered
inside a skipped form on the same thread raises no error and is itself
skipped. Answer, verbatim:

> 4 A

**Reaffirmed — user ruling, 2026-12-01:** “keep S124-Q18”. This rule
stands alongside [S126-Q4](#s126-q4-what-does-a-trace-inside-an-actively-recording-trace-return):
a trace form entered inside an unrecorded form on the same thread is itself
unrecorded, even after the active trace has completed.
[§4.12.2](04-expressions.md#4122-semantics) and
[§4.12.5](04-expressions.md#4125-nested-trace) record this rule;
[§4.12.6](04-expressions.md#4126-concurrency) owns the unrecorded root's
shape and result.

## S124-Q19: May a pure function return an IO value?

**Closed — user ruling, 2026-11-26.** Put to the user: neither original
option A (replace the prohibition with “Pure functions MUST NOT perform
effects”) nor B (reserve “pure” for non-IO results) resolves the terminology
collision. In normative text, “pure” means only that calling a function
performs no effect; under §10.8 every Cranelisp function, including `print`,
is pure. Evaluation never performs an effect: only runtime execution of an
`IO` value does, so every operation describing an effect has an `IO` result.
Where the intended distinction is a result type containing no `IO`, state
that distinction explicitly; executing such a function's result cannot cause
an effect. `primitives/pure` retains its conventional lifting name, which
makes no separate claim about the function's purity. Answer, verbatim:

> agree with the ruling

Neither original option A nor B is adopted. The ruling distinguishes
functional purity, absence of `IO` in a result type, and the function named
`pure`. [§3.2.3](03-types.md#323-io-type) owns the terminology and evaluation
rule; [§10.1.2](10-io.md#1012-purity-guarantee) owns the non-IO-result
guarantee; [§10.2](10-io.md#102-pure) explains the lifting name;
[§10.7](10-io.md#107-effect-tracking) uses the result-type distinction;
[§10.8](10-io.md#108-deferred-execution-task--trampoline) owns runtime
execution. The approval is recorded in
[archived Sprint 125 phase approvals](../sprints/archive/sprint-125.md#phase-approvals).

## S125-Q1: Can a declared-child edge close a module dependency cycle?

**Closed — user ruling, 2026-11-26.** The user's words:

> I don't [think a] child mod is necessarily a cycle until something is imported from it.

[§8.10.1](08-modules.md#8101-dependency-graph) distinguishes containment
from dependency: `mod` alone is not an edge; importing from the child is.
[§8.3.8](08-modules.md#838-super-import) permits the child's import of
its parent unless actual dependencies close a cycle, which §8.10.2 refuses.
Thus `P` declaring `c`, `P.c` importing `z`, and `z` importing `P` is accepted
when `P` does not depend on `P.c`.

## S125-Q2: What do two impl forms for the same pair mean in one cluster?

**Closed — user ruling, 2026-11-26.** The user's answer:

> A

The selected option refuses two `impl` forms for the same
`(trait, target-type)` pair in one cluster; the whole cluster fails.
[§5.4.5](05-definitions.md#545-implementation-semantics) records that
refusal and retains whole-pair replacement on re-entry in a later turn.
`sprint` routes the ruling to `qa` and `design` on typecheck for the
[ACT-0985 item 1](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-0985-typecheck-forward-reference-and-hkt-intake.md#request)
handoff.

## S125-Q3: May an HKT method carry its constructor variable only in its result?

**Closed — user ruling, 2026-11-26.** The user's answer:

> A, maybe B later

[§7.2.2](07-traits.md#722-method-signatures) requires every HKT method to
have a parameter whose type applies the constructor variable; a result-only
occurrence is refused at the trait declaration.
[§3.7.6](03-types.md#376-dispatch) links this admission rule to selection
of the first constructor-bearing parameter. Result-directed dispatch (option B)
is a non-normative future direction in
[§7.12.2](07-traits.md#7122-future-extensions), not a current requirement.
This concerns trait methods, not `primitives/pure`. `sprint` routes the ruling
to `qa` and `design` on typecheck for
[ACT-0985 item 3](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-0985-typecheck-forward-reference-and-hkt-intake.md#request).

## S125-Q4: Which module's visibility governs a macro-introduced private macro call?

**Closed — user ruling, 2026-11-26.** The user's answer:

> A

[§9.3.4](09-macros.md#934-macro-availability-and-definition-order) applies
the caller's visibility to macro-introduced references. An expansion referring
to a private macro of its defining module is refused outside that module's
subtree; qualification conveys identity, not access. The existing prohibition
on same-module non-macro expansion references stands. `sprint` returns the
ruling to `design` on `src/` and `qa` for the
[binary design's open question](../design/int/s125-binary-clean.md#open-questions).

## S125-Q5: May regeneration write a surviving macro-generated sibling as expanded source?

**Closed — user ruling, 2026-11-26**, new option C. The user's answer:

> C - redefinition of a macro-generated name is blocked.

[§9.6.1](09-macros.md#961-redefinition-of-macro-generated-definitions)
refuses redefinition of a live macro-generated definition by a later form,
both in REPL turns and within a reloaded file. The user changes the generating
macro call instead; the R1 and R2 rulings below settle same-call re-entry and
reload that drops the call. Consequently the split-call regeneration case does
not arise.
[§5.4.5](05-definitions.md#545-implementation-semantics) makes hot reload
subject to this restriction;
[REPL §15.4 and §15.6](../repl/spec/15-session-persistence.md#154-regeneration-integrity)
and [§18](../repl/spec/18-redefinition.md#18-redefinition-semantics--guarded-publication-and-stable-identities)
qualify their general replacement rules accordingly. The existing template
re-expansion qualification remains distinct from same-call re-entry.

`sprint` returns the changed regeneration premise to `design` on `src/` and
`qa`, with the follow-up rulings below; it does not authorize either proposed
split representation in the [binary design §4.2](../design/int/s125-binary-clean.md#42-authored-order-1005).

## S125-Q5-R1: May re-entering the same macro call replace its generated definitions?

**Closed — user ruling, 2026-11-26.**

**Question.** May re-entering the same macro call replace the definitions
previously generated by that call, or must the user edit the original call
in the backing source and reload it?

The user's answer:

> yes

[§9.6.1](09-macros.md#961-redefinition-of-macro-generated-definitions)
permits re-entering the same macro call to replace its own generated
definitions. A different form, including a different macro call or a call to
another macro, remains a later form and cannot redefine a live generated name.

**Clarification — user ruling, 2026-11-26.** The user's words:

> we should strictly limit redefs for now. later we'll loosen it by recompiling dependent modules.

At the REPL, same-call re-entry means an identical call: the same macro with
the same arguments. A call to that macro with other arguments cannot replace
its live generated definitions. Changing a generated definition otherwise
requires editing the generating call in its file and reloading, as specified
in §9.6.1.

**Non-normative future direction.** The restriction is expected to loosen once
dependent modules are recompiled on redefinition. This records no requirement
for the future mechanism.

## S125-Q5-R2: May reload drop a macro call and define a previously generated name by hand?

**Closed — user ruling, 2026-11-26.**

**Question.** If a reloaded file no longer contains the macro call and now
defines a previously generated name by hand, is that refused?

The user's answer:

> accept

[§9.6.1](09-macros.md#961-redefinition-of-macro-generated-definitions)
accepts this case: the reloaded file replaces the module, so the hand-written
definition is not a redefinition of a live generated one.
[REPL §15.4 and §15.6](../repl/spec/15-session-persistence.md#154-regeneration-integrity)
and [§18](../repl/spec/18-redefinition.md#18-redefinition-semantics--guarded-publication-and-stable-identities)
refer to the same rule. `sprint` returns both follow-up rulings to `design` on
`src/` and `qa` for design and evidence planning.

## S125-Q6: Must a match contain a constructor-pattern arm?

**Closed — user ruling, 2026-11-26.** The user's answer:

> refuse

[§6.1](06-pattern-matching.md#61-match-expression-syntax) requires at
least one constructor-pattern arm in every `match`, for every scrutinee
type. Wildcard-only and variable-only matches are refused; §6.2.4 and
§6.5.2 no longer illustrate them as accepted.
[§10.1](10-io.md#101-io-type) links this general rule to the prohibition
on matching IO, without introducing an IO-specific typechecking rule.

The input was [QA's census §7](../tests/plan/s125-evidence-delta.md#7-census-match-forms-with-no-constructor-arm):
no example, stdlib or exemplar program is affected; approximately 92 test
programs are affected, subject to the census's stated parsing limits.
The requirement stands now. Implementation is for a later sprint, likely
S126; `sprint` owns recording that schedule and routing the corpus migration
and evidence allocation to `qa`, `test` and `design` on typecheck.

## S125-Q7: What is the unit of source persistence?

**Closed — user ruling, 2026-11-27.**

**Question.** Is the persistence unit the authored entry, identically for
file-loaded and REPL-entered source: a written definition owns itself, a macro
call owns everything its expansion defines, a top-level `begin` dissolves into
member entries, and a multi-module `import` contributes one entry per module
spec? Does regeneration write each entry once in authored order, replacing a
redefined entry in place, so the backing file records authored entries rather
than the exact grouping typed, while turn atomicity remains unchanged?

The user's answer:

> yes

[REPL §15.4](../repl/spec/15-session-persistence.md#154-regeneration-integrity)
records the entry model, ordering and normalization: a REPL turn follows the
existing file entries; a REPL-entered `begin` member's position is its place
in the `begin`. On the next save, those members and the module specs of a
multi-module `import` added in the session become separate forms. The later
user ruling, 2026-12-17, “Q67: A”, limits import splitting and structural
section ordering to forms added in the session; §15.4 rule 5 preserves the
other hand-written text. S125-Q8 below retains the
prohibition on hand-written top-level `begin` in file source. Files that are
only loaded are never rewritten. The file is “a faithful record of the authored entries, in the
order entered”.
[REPL §15.6](../repl/spec/15-session-persistence.md#156-redefinition) and
[§18](../repl/spec/18-redefinition.md#18-redefinition-semantics--guarded-publication-and-stable-identities)
apply replacement to the owning entry without changing checking or commit
atomicity. [Language §9.6.1](09-macros.md#961-redefinition-of-macro-generated-definitions)
already governs identical macro-call re-entry and editing the generating call
in its file; it needs no change.

`sprint` returns the changed obligations to `design` on `src/` and to `qa` for
evidence reassessment, including the former begin-written-once expectations.
Traceability annotations are left untouched for `qa` under this dispatch.

## S125-Q8: Does authored-entry persistence admit a hand-written begin in a file?

**Closed — user ruling, 2026-11-27.**

**Question.** Does S125-Q7's authored-entry persistence model remove
[language §9.6](09-macros.md#96-multi-form-expansion-begin)'s prohibition on a
hand-written top-level `begin` in batch (file) source, or admit one in a
REPL-backed file?

The user's answer:

> agree to keep the prohibition - that is consistent.

§9.6's prohibition stands: a hand-written top-level `begin` MUST NOT appear
in batch (file) source; an implementation SHOULD report an error.
[REPL §15.4](../repl/spec/15-session-persistence.md#154-regeneration-integrity)
limits authored-entry dissolution to a hand-written `begin` entered at the
REPL. A `begin` produced by macro expansion belongs to that macro call's entry.
Regeneration never writes a top-level `begin`, so regenerated files contain
none. REPL §18 refers to the same distinction.

## S125-Q9: May identical macro-call re-entry drop a previously generated definition?

**Closed — user ruling, 2026-11-27.**

**Question.** After a macro is redefined, may an identical re-entry of a macro
call at the REPL replace its previous expansion if the new expansion no longer
defines some name the previous expansion defined?

The user's answer:

> agree to refuse

[Language §9.6.1](09-macros.md#961-redefinition-of-macro-generated-definitions)
requires refusal, naming the definitions the new expansion would drop.
**Follow-up closed — user ruling, 2026-12-09, “1 B”.**
[§9.12.1](09-macros.md#9121-defmacro-compilation-checkpoints) governs macros
already in effect: they remain in effect on refusal. No other definitions from
the refused re-entry publish, and the backing file remains unchanged. The
refusal diagnostic names both the dropped definitions and the macros kept.
§9.6.1 records that exception. A re-entry defining the same or a larger set of
names is unaffected by this refusal rule.
[REPL §15.4 and §15.6](../repl/spec/15-session-persistence.md#154-regeneration-integrity)
and [§18](../repl/spec/18-redefinition.md#18-redefinition-semantics--guarded-publication-and-stable-identities)
refer to that rule.

**Non-normative future direction.** Loosening redefinition through recompiling
dependents may later allow a shrinking set of generated definitions. This
records no requirement for that future mechanism.

`sprint` returns both rulings to `design` on `src/` and to `qa` for design and
evidence reassessment. Traceability annotations are left untouched under this
dispatch.

## S125-Q10: What happens to an earlier import when a later turn declares a same-named child?

**Superseded — 2026-12-14 by [S130-Q11](#s130-q11-dotted-import-under-a-declared-child).**
The 2026-11-27 ruling was, verbatim: "(mod q) after (import [q]) should be an error ambiguous import."
Under D, the declaration creates no short alias and does not retarget the
import; that import is no reason to refuse the declaration.
Current authority: [§8.11.2.1](08-modules.md#81121-module-path-ambiguity).
`sprint` routes retirement of ACT-0995's refusal work to its owners.

## S125-Q10-R1: Root addressing and child-declaration lifetime after the ambiguous-import refusal

**Superseded — 2026-12-14 by [S130-Q11](#s130-q11-dotted-import-under-a-declared-child).**
The 2026-11-27 ruling was "1 agreed" to no root-addressing bypass and no
session or backing-file change on an ambiguous-import refusal. D removes
that refusal and its child-capture premise: the ordinary top-level path
already addresses root `q`, and the child is `M.q`. No new syntax is needed.
This disposition changes no other refusal's state-preservation guarantee.

## S125-Q11: What does explicit restoration of a module's last known good state restore?

**Deferred — user ruling, 2026-12-13:** "this is a low priority feature to defer for now"
([Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-the-s130-language-batch-2026-12-13-verbatim)). Previously deferred on 2026-11-27: "defer as long as there is an action."
Deferred to the existing
[ACT-1009](../sprints/actions/ACT-1009-repl-restore-last-known-good.md);
no normative change is made. The contract questions below remain for that
action before implementation.
The recorded user direction is “later we'll add a reset to last known good
repl function”; neither a command spelling nor its recovery contract is ruled.

**Problem.** [REPL §14.4–§14.6](../repl/spec/14-file-watching.md#144-error-blocking)
clears failed module definitions, preserves the failed saved edit, and locks
code turns until recompilation leaves no module failed. There is no automatic
last-known-good fallback. [§15.2](../repl/spec/15-session-persistence.md#152-session-restore)
restores current saved source at startup, and
[§18.8](../repl/spec/18-redefinition.md#188-persistence-and-reload) recompiles
current authored source rather than interactive history. Neither specifies the
proposed explicit operation; keeping old code alive internally is not a
user-visible restoration contract.

**Options and tradeoffs.** The ruling needs to identify the recoverable state
and the effect on saved work and dependents:

- **Restore the module's latest successfully compiled authored source in this
  session, then use ordinary reload and dependent rebuilding.** This bounds
  recovery to one module and keeps source and runtime aligned, but recovery
  may fail against changed dependencies. Decide what happens if this session
  has never compiled that module successfully, including after startup failure.
  **Architectural cost (§2.5):** binary only if the session already holds the
  required state; a prior published generation not retained by the lifecycle
  returns to `arch` for a types lifecycle operation.
- **Restore a last successfully compiling program checkpoint, including the
  affected dependency set.** This can recover a mutually compatible set of
  sources, but rolls back more work and needs a clear checkpoint boundary and
  availability policy, including whether checkpoints survive restart.
  **Architectural cost (§2.5):** wider snapshot/recovery work; the same
  retained-generation gate applies. The review gives no size for a whole-program
  or persistent checkpoint; `arch` assesses that contract if selected.
- **Restore runtime state while leaving the failed file in place.** This keeps
  the saved edit immediately available but deliberately separates source and
  runtime; it would require a user-approved exception to the current lock and
  no-fallback policy, plus a rule for subsequent saves and regeneration.
  **Architectural cost (§2.5):** binary recovery if held state suffices;
  otherwise the types lifecycle gate applies. Retained compiled owners alone
  do not establish that a restorable generation exists.

**S130 source verification.** Before reframing ACT-1009, opened all its
`refers_to` sources: REPL §14.4–§14.6 and §15.2–§15.6,
`src/repl/commands.rs` (`handle_mod` and failed-load handling), and
`src/session_v4/lifecycle.rs` (`install_fresh_generation`, `displace_table`,
`reset_module_session_state`). The specifications still restore current saved
source and preserve failed edits; the lifecycle retains compiled owners and a
rebuild reference, not a specified recovery operation. Reopened this entry
and architecture review §2.5. No recovery command spelling is selected.

For either source-restoring choice, should the operation preserve the failed
saved edit separately before replacing it, or explicitly discard it? Preserving
it permits recovery of the user's work but needs a discoverable destination;
discarding it is simpler but loses that edit. Unsaved editor buffers are a
separate concern: decide whether the command acts only on saved files and
reports that limit, or requires coordination with the editor.

Should restoring one module merely attempt the ordinary dependent rebuild,
leaving the session locked while any other module still fails, or is recovery
all-or-nothing across the chosen checkpoint? A failed restoration also needs a
defined outcome for the attempted files and the remaining lock.

**Handoff.** `sprint` retains ACT-1009 outside S130 as low-priority work.
A future ruling must settle these contract questions before normative edits.
`design` on `src/` then chooses snapshot representation and command realization,
and `qa` allocates recovery and edit-preservation evidence.
Current failed-reload behavior and `/reset` are unchanged; this question does
not authorize implementation or automatic file replacement.

**Verdict:** deferred by the quoted 2026-12-13 ruling; no normative change.
The recovery boundary, edit preservation, buffers, availability and failed
recovery remain unsettled for ACT-1009, outside S130.

## S125-Q12: What happens when a macro clause raises an otherwise unspecified hardware trap?

**Closed — user ruling, 2026-11-28, option A for compiler/runtime defects.**
Source: the user's conversation with `sprint` on 2026-11-28, supplied in the
Sprint 125 Phase 6b `spec` dispatch. This ruling goes beyond the original
question about otherwise unspecified hardware traps in macro clauses.

### User's words

> Our expected behaviour should be primitives are robust and won't crash (returns Option), or allows UB (ie. crash to OS) ... clear naming ('unchecked') for the second.

> For unchecked ... the programmer brought it upon themselves with the code selection.

> For now, we could offer no unchecked primitives — future requirement for when use-cases demand those last few cycles.

> There is no requirement for graceful crashes — only requirements to make crashing impossible or provide a compiler warning when calling functions that are not robust all the way down (some kind of tainted).

> We want to assign responsibility for graceful failure to the platform designer, and the pure language should assume it, not guard against it.

### Agreed ruling

1. Every primitive offered by the language is robust: it does not crash for
   an operation's failure, and reports failure through its type (for example,
   `Option`). No unchecked primitives are offered now. Primitives named
   `unchecked-…`, permitting undefined behavior including a crash to the
   operating system, are a **future requirement**, triggered by use cases
   demanding the last few cycles; selecting them places responsibility on
   the programmer.
2. A compiler warning for a function from which an unchecked primitive is
   reachable through its calls is a **future requirement together with those
   primitives**, not work to build now. Recursion alone does not trigger the
   warning. There is no general requirement for graceful crashes.
3. Runtime panics are removed as a language category. This supersedes the
   2026-11-15 ruling in [§12.7.2](12-runtime.md#1272-runtime-panics),
   “A runtime panic MUST report its message and terminate the process”.
   Today's `div-i64` with a zero divisor and `vec-get`/`vec-set` out of bounds
   become robust forms when the work is implemented. This record does not
   choose their replacement signatures.
4. On stack exhaustion or failed allocation, the implementation **SHOULD**
   emit a one-line diagnostic naming the cause, where the platform permits,
   at no cost to execution that does not fail. This is not a MUST. An
   operating-system out-of-memory kill, such as Linux overcommit followed by
   `SIGKILL`, cannot be diagnosed. Stack exhaustion is not a runtime panic,
   and recursion does not acquire the future unchecked-call warning.
5. Graceful failure in platform code is the platform designer's responsibility;
   the pure language assumes it and does not guard against platform failure.
   The dispatch-fault report currently described by
   [§12.7.6](12-runtime.md#1276-interaction-with-io-model) remains
   implementation behavior, not a language requirement.
6. A compiler or runtime defect may end the process on its signal, without a
   language reporting or recovery guarantee: **option A** of the original
   S125-Q12 question. This includes otherwise unspecified hardware traps in
   compiled macro clauses. S125-Q12 is closed; it is not an open recovery-policy
   question.

### Superseded text and next-sprint rewrite

The ruling is written into the requirement homes below in Sprint 126 Phase 3.
The interface and edge-case choices are closed in S126-Q1–S126-Q7 below,
with links to their normative homes. Coverage of changed
statements is invalidated for QA reassessment; this rewrite makes no
implementation-conformance claim.

| Home | Required reconciliation |
|---|---|
| [§12.7](12-runtime.md#127-error-model), including §12.7.1–§12.7.9 and their subsections | Replace the panic category, sources, arithmetic failure policy, mode/format/exit rules, platform obligations and detached-strand panic policy. Review the compile-time-error boundary (§12.7.1) for consistency. |
| [Appendix A.3](appendix-a-builtins.md#a3-primitive-functions-host-implemented) | Reconcile the primitive catalog, especially `div-i64`, `vec-get` and `vec-set`, with robust failure types; do not offer unchecked variants now. |
| [§9.9.4](09-macros.md#994-runtime-error-during-expansion), [§9.12](09-macros.md#912-bootstrapping-order) | Reconcile expansion-time “runtime error” and process-ending panic rules with the removal of panics and the defect signal policy. |
| [§4.12.5](04-expressions.md#4125-nested-trace) | Reconcile the nested-trace “runtime error”; this ruling does not choose its replacement behavior. |
| [§3.2.6](03-types.md#326-pair-type) | Remove the test-discovery explanation's panic-exit premise. |
| [§4.8.1](04-expressions.md#481-evaluation-order), [§6.5.3](06-pattern-matching.md#653-runtime-safety-net) | Reconcile failed-match panic language and the generated safety net with the removal of the panic category. |
| [§4.11](04-expressions.md#411-evaluation-order-summary), [§12.4.1](12-runtime.md#1241-strict-evaluation), [§12.4.3](12-runtime.md#1243-lenient-evaluation) | Remove the concurrent-panic reporting policy and its references. |
| [§12.4.4](12-runtime.md#1244-structured-control-combinators-and-cancellation), [§10.12.5](10-io.md#10125-runtime-mechanism), [§10.12.7–§10.12.10](10-io.md#10127-launch-and-continue-detached-effects) | Reconcile empty-`select` failure, detached-strand/process-exit rules, cancellation's panic terminology and server-pattern explanations. The replacement empty-`select` interface is not chosen here. |

The extended inventory also includes [REPL §5](../repl/spec/05-error-presentation.md),
[§10](../repl/spec/10-terminal-styling.md) and
[§16](../repl/spec/16-test-discovery.md). Non-specification consumers are routed
through `sprint` to their owners.

**Handoff.** S126-Q1–S126-Q7 are recorded below. `arch`/`design` complete
realization design and `qa` reallocates evidence; `test` follows the
invalidated claims. Unchecked primitives and their warning remain future
requirements, outside Sprint 126 implementation scope.

## S125 leads answered by existing text

These dispositions identify existing obligations; they introduce no ruling
or change to requirement prose or coverage annotations.

| Lead and verified provenance | Existing answer and governing text | Handoff through `sprint` |
|---|---|---|
| ACT-0985 item 2: an expanded `begin` places an `impl` before its type | Forward reference is permitted within the same non-macro cluster. [§9.6](09-macros.md#96-multi-form-expansion-begin) treats emitted forms as separate top-level forms; [§9.12](09-macros.md#912-bootstrapping-order) explicitly includes macro-generated definitions in registration before body checking. [§5.13.1–§5.13.2](05-definitions.md#5131-functions-types-traits-and-implementations) and [§8.10.4](08-modules.md#8104-definition-execution-order) apply the forward-reference rule to the fully expanded cluster. This does not admit a forward reference needed during macro execution. | `qa` reassesses the action's refusal expectation and cited negative test; `test` owns any test repair. No new normative question. |
| ACT-0985 item 4: a constraint on a non-`Self` trait-method variable | The original reading applies §3.3.2's rigidity to a caller-chosen variable after substituting `self`. [S127-Q2](#s127-q2-one-method-constraint-rule-for-ordinary-and-higher-kinded-traits) now distinguishes such variables from a declared impl-fixed binder (§7.3.6); determining the latter is not forbidden body narrowing. Decision 4 now permits a bound on the former under §3.3.2; §3.9.2 records the rule. | `sprint` routes the settled decision to `design`(typecheck); `qa` allocates acceptance/rigidity evidence. |
| Binary design: top-level `(primitives/pure (primitives/pure 1))` | [REPL §1.2.1](../repl/spec/01-display-format.md#121-io-expression-results) executes the outer action, then displays its returned payload under type `a`. Here that payload is `(primitives/IO primitives/Int)`, displayed as `#io` under [REPL §1.5](../repl/spec/01-display-format.md#15-value-display) and [§12.9.1](12-runtime.md#1291-format-by-type). The output is `Executing IO…` followed by `:(primitives/IO primitives/Int) #io`. It does not recursively execute the returned IO value. A result-owner refusal is an implementation/design mismatch, not an alternative display contract. | `design` on `src/` reconciles the reported result-owner restriction; `qa` allocates evidence. |
| Binary design: a private dependency index drops macros and consequently cannot index an importer until the dependency is loaded or cached | [REPL §17.19 R10](../repl/spec/17a-agent-language-awareness.md#1719-importable-symbol-search--search--pillar-3) forbids omission merely because a dependency is unloaded or compiling. The expansion allowance and [§17.19.5](../repl/spec/17a-agent-language-awareness.md#17195-robustness--searching-the-library-must-never-crash-the-repl) explicitly retain that limit. An import naming a macro is not itself execution of expansion; dropping that name privately does not authorize session-dependent omission of otherwise indexable ordinary definitions. Actual definitions whose indexing requires expansion remain within the allowance. | `design` on `src/` reconciles the private-index design with R10; complete semantic indexing still waits on ACT-0952, not on this question. |
| Backend design: unary `pure` has no partial application | [§10.2.3](10-io.md#1023-examples) agrees with [§4.6.3](04-expressions.md#463-auto-currying): fewer supplied arguments produce a residual closure, with no positive minimum on the supplied count. [§2.3.6](02-grammar.md#236-function-application) permits zero supplied arguments. For unary `pure`, `n = 1`, `k = 0`: `(primitives/pure)` is the zero-supplied-argument partial application; `(primitives/pure x)` is full application. A bare function value is a separate use. | `design` on backend/typecheck and `qa` reassess the no-partial-form premise against the general rule; a proposed exclusion of zero-argument currying would require a separate user-approved semantic change. |

## S126-Q1: What are the robust division and vector interfaces?

**Closed — user ruling, 2026-11-29:** “keep names, Option for div and set”; “(c) Option”. The user confirmed `sprint`’s reading that `vec-get` also returns `Option`.

[§12.7.2.1](12-runtime.md#12721-panic-sources) states the three fully qualified names, signatures and results: `div-i64` returns `(Option Int)`, `vec-get` returns `(Option a)`, and `vec-set` returns `(Option (Vec a))`. A successful result is `Some`; division failure or a bad index is `None`. Failed update does not return the original vector. [§12.3.3](12-runtime.md#1233-vec-copy-on-write) retains pure update semantics. [Appendix A.3](appendix-a-builtins.md#a3-primitive-functions-host-implemented) reflects the interfaces.

<a id="s126-q2-how-does-robust-division-handle-intmin--1-and-checked-quot"></a>

## S126-Q2: How does robust division handle Int.MIN / -1 and checked-quot?

**Closed — user ruling, 2026-11-29:** “yes”. [§12.7.3](12-runtime.md#1273-arithmetic-policy) records `None` for both `Int.MIN / -1` and a zero divisor, and retires `checked-quot`; `div-i64` is the sole integer-division primitive.

The companion primitive-disposition ruling is also recorded there: “we follow the machine instruction as defined behaviour unless it would fault. the extra check is something the caller can do if actually required.” The user confirmed “yes” to Cranelift-defined behavior (equivalently x86-64), rather than target-dependent host behavior.

## S126-Q3: What does an empty select do?

**Closed — user ruling, 2026-11-29:** “yes, A plus the deadlock diagnostic”. [§10.12.8](10-io.md#10128-structured-control-combinators--race--select--timeout) and [§12.4.4](12-runtime.md#1244-structured-control-combinators-and-cancellation) keep `Vec (IO a) -> IO a`; empty input never completes and remains cancellable by its enclosing context. [§12.7.5](12-runtime.md#1275-error-message-format) records the separate deadlock-diagnostic SHOULD when no runnable strand, pending IO or armed timer can make progress, with no cost to non-stalled execution.

## S126-Q4: What does a trace inside an actively recording trace return?

**Closed — user ruling, 2026-11-30:** “agreed”. [§4.12.5–§4.12.6](04-expressions.md#4125-nested-trace) record that the first trace to activate remains active until it completes. A trace form entered while it is active, lexically, dynamically or on another thread, evaluates its body normally and returns an unrecorded `::untraced::` trace carrying the formatted body value. The active trace’s coverage alone determines what is recorded.

The user's 2026-12-01 reaffirmation of [S124-Q18](#s124-q18-may-a-trace-form-be-entered-inside-a-skipped-form-on-the-same-thread) also applies: entry inside an unrecorded form on the same thread remains unrecorded even after the active trace has completed.

## S126-Q5: Does the generated match safety net remain?

**Closed — user ruling, 2026-11-30:** “take the simplification that the spec now affords” (option A). [§6.5.3](06-pattern-matching.md#653-runtime-safety-net) removes the generated-safety-net requirement and retains compile-time exhaustiveness.

## S126-Q6: What is the exhaustion diagnostic contract?

**Closed — user ruling, 2026-11-30:** “for processor exceptions, only do what's zero cost at runtime”; the user confirmed `sprint`’s reading with “agreed”. [§12.7.5](12-runtime.md#1275-error-message-format) keeps the diagnostic SHOULD within that bound: cause-only text on stderr, signal or non-zero ending without recovery, in whichever modes the zero-cost mechanism reaches. Exact wording and all-mode coverage are not required.

## S126-Q7: How do the test runners handle a child ending without a result?

**Closed — user ruling, 2026-11-30:** “simplify - we don't try to recover from exceptions even in test”; then “agree to keep restart in tests”. [REPL §16.2](../repl/spec/16-test-discovery.md#162-running-tests) records no in-process recovery, the existing `FAILED:` status/signal reasons, live child-stderr relay, and continuation in a fresh child without rerunning completed tests. The REPL parent stays alive. All three runners share the contract. [REPL §16.5](../repl/spec/16-test-discovery.md#165-programmatic-use) points to that runner policy without assigning it to `discover-tests`.

## S126-Q8: What are substring's index unit and UTF-8 boundary results?

**Closed — user ruling, 2026-12-01:** "The spec is not clear on what a String is. Is it a Unicode or Ascii string? Let's commit to unicode and move all the functions on string to respect unicode. An ascii string will be a (Vec u8) at some time in the future." The user selected the character unit with "scalar values". Authority: [Sprint 126, Phase 3 gate decisions](../sprints/archive/sprint-126.md).

[§3.1](03-types.md#31-primitive-types) defines `String` as Unicode text and requires every string primitive to count and index in Unicode scalar values without splitting one. [Appendix A.3](appendix-a-builtins.md#a3-primitive-functions-host-implemented) records that unit for `str-len`, `char-at` and `substring`; `substring` takes a start and length under [S126-Q9](#s126-q9-what-does-substring-return-when-the-clamped-start-exceeds-the-end), and `char-at` retains its empty-string result out of bounds. Matching primitives (`split`, `replace`, `contains?`, `starts-with?` and `ends-with?`) preserve whole scalar values under the same rule; a scalar inside a grapheme cluster is still a whole scalar value.

The future ASCII representation is direction, not a new type requirement. `sprint` routes implementation and design consequences to their owners, and the cleared coverage annotations to `qa` and `test` for reassessment.

## S126-Q9: What does substring return when the clamped start exceeds the end?

**Closed — reframed by the user's signature change, 2026-12-01:** "perhaps a better signature is (substring x from n) then the empty string is sane for both at and beyond the end"; "do that". Authority: [Sprint 126, Phase 3 gate decisions](../sprints/archive/sprint-126.md).

[Appendix A.3](appendix-a-builtins.md#a3-primitive-functions-host-implemented) records `(substring x from n)` with a length rather than an end index: scalar positions `[from, from + n)` intersected with the string, returning `""` for an empty intersection, including `n <= 0` or `from` at or past the end. This replaces the start/end question rather than selecting one of its former alternatives.

## S126-Q10: What does split return for an empty separator?

**Closed — user ruling, 2026-12-01:** "1. ["", "a", "", "b", ""] (python) so join+split is identity. 2. ["a" "e"]". Authority: [Sprint 126, Phase 3 gate decisions](../sprints/archive/sprint-126.md).

[Appendix A.3](appendix-a-builtins.md#a3-primitive-functions-host-implemented) records that a non-empty separator preserves every piece, including empty pieces at the ends and between adjacent separators, with `(join sep (split x sep)) = x`. An empty separator returns only the scalar values as one-scalar strings, so `(split "" "")` returns `[]`.

## S126-Q11: What does replace do with an empty from?

**Closed — user ruling, 2026-12-01:** '3. "a-e" (so (replace old new x) = (join new (split old x)))'. Authority: [Sprint 126, Phase 3 gate decisions](../sprints/archive/sprint-126.md).

In [Appendix A.3](appendix-a-builtins.md#a3-primitive-functions-host-implemented)'s existing argument order, the equation is `(replace x old new) = (join new (split x old))`: `split` takes the input then separator, `join` takes the separator then pieces, and `replace` takes the input, old and new strings. An empty `old` therefore inserts between scalar values only, with no insertion at either end; `(replace "" "" "-")` returns `""`.

## S126: Library tracing

**Closed — user ruling, 2026-11-30:** “let's go with (b)” (no delegated tracing). [§4.12](04-expressions.md#412-trace-expression) states the purpose: user trace forms produce data structures for library functions to format and present. A library’s own trace forms serve its tests and follow ordinary coverage. [§4.12.3](04-expressions.md#4123-what-is-traced) removes the special exclusion of calls inside caller-passed functions. The existing function-category rules, including generic specializations, remain.

The companion documentation instruction was “delete that tracing explanation deck, but make sure the tracing standing documentation is simple and accurate.” §4.12 carries the specification part; `arch` owns the architecture document.

## S126: Deadlock diagnostic

**Closed — user ruling, 2026-11-30:** “leave should language and defer to a future sprint”. [§12.7.5](12-runtime.md#1275-error-message-format) retains S126-Q3’s SHOULD. Implementation is carried by [ACT-1118](../sprints/actions/ACT-1118-runtime-deadlock-diagnostic.md); this is an implementation deferral, not removal of the requirement.

## S126: Failed allocation

**Closed — user ruling, 2026-11-30:** “If it returns 0 then result will be a segfault which is fine for now.” [§12.7.5](12-runtime.md#1275-error-message-format) permits signal termination after failed allocation without recovery, retaining the zero-cost diagnostic SHOULD. No graceful allocation-failure ending is required.

The authority for these S126 closures is [Sprint 126, Phase 3 gate decisions](../sprints/archive/sprint-126.md).

### S126 lead dispositions (non-normative)

- **Operator symbols (N6).** The user's 2026-12-02 follow-up ruling
  supersedes the earlier claim that operators are trait methods or that
  traits are the mechanism for operator overloading. Operator symbols are
  ordinary symbols; their use as trait methods, plain functions or other
  bindings is entirely a library or developer choice, not a language rule.
  [§1.4.2](01-lexical.md#142-operator-symbols) and
  [§7.5](07-traits.md#75-operators-as-trait-methods-library-choice) record this. The `+`, `-`, `*` and
  `Num` example in §7.5 illustrates one possible library choice. Authority:
  [Sprint 126, Phase 3 gate decisions](../sprints/archive/sprint-126.md).
- **Library arbitrary-precision integers.** The user's Phase 2 remark is not
  blocked by the absence of carry or high-half multiply primitives: a library
  can choose smaller limbs whose intermediate products fit in `Int` (for
  example, base 2^15 gives limb products below 2^30) and use comparisons and
  ordinary arithmetic. No new primitive is logically required
  merely to express unbounded multi-limb arithmetic. This does not promise a
  particular performance or library implementation. No additional normative
  question is opened; a requested performance contract or primitive extension
  would return to the user.


## S127-Q1: When should overlapping declarations be refused, and what may a module expose?

**Settled — user, fourth through sixth rounds, 2026-12-05–2026-12-06.**
ACT-1125's study is complete. Owner: `spec`; decision authority: the user.
This study absorbs ACT-0961's same-type-import question. The current normative
homes are §8.6.4–§8.6.5 and the related sections listed below; study options and
historical comparisons are non-normative.

The user chose “any overlap (I think I would want to broaden this once
programmes need it)” after being shown both the S121 accessor/trait-method
refusal and QA's zero corpus refusals for the unifiable variant. This replaces
the earlier identical-scheme B draft. The third- through sixth-round rulings are
verbatim in [Sprint 127 Notes](../sprints/archive/sprint-127.md#notes).

### Authority and source verification

Opened for this study: [modules §8.2–§8.8](08-modules.md),
[types §3.10](03-types.md#310-rank-1-hindley-milner),
[REPL §4.1.11](../repl/spec/04-self-documentation.md#4111-spellings-with-several-candidates),
[S121's semantic direction](../sprints/archive/sprint-121.md),
[S126's import-only, candidate-set and definition/export rulings](../sprints/archive/sprint-126.md),
and the [use-site selection design](../design/typecheck/use-site-candidate-selection.md).
These are ACT-1125's `refers_to` sources and ACT-0961's two `refers_to`
sources. At study entry, ACT-0961's central claim held: distinct terminals with the
same type could register and typed use selected only when unique. The
fourth-round ruling now replaces that registration permission. Introspection
remains a separate surface for QA to reassess; this ruling adds no new REPL
requirement. The retired filing's question and costs are retained in the study.

The [Phase 2 architecture review](https://github.com/alilee/cranelisp/blob/7f59af952124f45094b9024c5a3baae0de0f599e/sprints/s127-architecture-review.md#1-where-names-are-resolved-through-a-module)
and [QA evidence delta](../tests/plan/s127-evidence-delta.md#3-import-and-qualified-reference-two-rules)
report the import/qualified divergences discussed below. Their observations
are implementation evidence, not authority for deciding an open rule.
The [roadmap, item 3](https://github.com/alilee/cranelisp/blob/66561a42f1097842b7fa31a5e050a6185d46968c/sprints/ROADMAP.md#next-sprint--s127)
is the source of the user's condition 49 rulings; the
[Phase 3 scope](../sprints/archive/sprint-127.md#architecture-review-phase-2)
adds the four access cases. No compiler probe or test suite was run for this study.

### Rules entering this study and how they arose

- Before S121, the import rule rejected the same bare name from different
  source modules at registration (the history recorded in ACT-1125).
  [S121, 2026-09-02](../sprints/archive/sprint-121.md) replaced that premise:
  distinct canonical declarations may share a spelling; syntax and ordinary
  type constraints select at use, without global overload backtracking.
  The recorded driver was a field accessor and a trait method named `v`.
- [§8.6.2](08-modules.md#862-import-resolution) follows chains to terminal
  identity. Two paths to one terminal deduplicate; matching spelling or type
  does not merge distinct terminals. §8.6.4 treats named imports, globs,
  exports, local declarations, the prelude and derived members as peers.
  Lexical shadowing is a separate rule.
- [§8.6.5](08-modules.md#865-use-site-selection-and-ambiguity) filters by
  syntactic category first, then ordinary HM information for typed values and
  scrutinee information for patterns. Several surviving declarations mean
  ambiguity. A pre-type name such as a macro cannot wait for HM.
  [§3.10](03-types.md#310-rank-1-hindley-milner) forbids searching combinations
  of choices, even if such a search could find one global solution.
- Early refusal remains for module routes, which must select a path before
  declaration selection. The 2026-11-27 routing ruling is recorded in
  ACT-1125; §8.6.4 and §8.11.2.1 are its current homes.
- On 2026-12-04 the user kept candidate sets, citing ordinary `Int` and
  `Float` functions named `+`, and also prohibited a local definition beside
  an export of a different terminal under that spelling. The latter is an
  unconditional exception, including a private local definition, not a
  same-type test. Both rulings are recorded in the S126 archive.
- On 2026-12-05 the user allowed re-exporting a private name, required
  import/qualified parity, and denied direct access to private symbols merely
  by writing an FQ name. [§8.7.3](08-modules.md#873-private-name-semantics)
  records these settled obligations. They do not grant a previously
  inaccessible exporter access to the source.

### Case table at study entry (before the fourth-round ruling)

Here **registration** means once the module's declarations and import/export
closure are known, rather than whichever form happens to arrive first.
Seeing an overlapping spelling then is not proof that a future use is ambiguous.
**Never** means no ambiguity exists for that case after identity/category
filtering. Comparison codes refer to the sourced comparison below.

| Case | Current rule / earliest decisive point | Cost of earlier refusal | Comparison |
|---|---|---|---|
| Two `[*]` imports expose distinct `f` terminals | Overlap known at registration; ambiguity determined at a use | Rejects unused overlaps and uses types could select | R-glob, H-clash |
| Two named imports expose distinct `f` terminals | Same timing and peer status as globs | Rejects deliberate typed operator composition; rename or qualify instead | R-named, H-clash |
| Local definition beside an import | Registers peers; ordinary typed use decides | Refuses a module even if all references are canonical or type-selectable | R-named/R-glob differ by import shape; H-clash |
| Export beside a local definition of another terminal | Refused at compilation under the definition/export restriction, even if private or differently typed | Already refuses unused clashes and type-distinguishable declarations; removing it reopens the own/external qualified-name problem | R-named; H-export |
| Prelude name beside an explicit import, definition or derived member | Peers; ambiguity at use | An implicit dependency can prevent registration; opt-out, selective prelude, rename or qualification becomes necessary | H-prelude; R-glob is only an analogy |
| Derived accessor `Box.v` beside trait method `HasV.v` | Overlap at registration; typed use may select or stay ambiguous | An import-only restriction misses the original same-module driver; rejecting all such pairs forces renaming declarations or avoiding bare projections | Neither comparison supplies Cranelisp's rule |
| Two paths, including renamed re-export chains, to the same terminal | Never: deduplicate before selection | Treating paths as declarations rejects valid repeated access | R-glob, H-clash both deduplicate identity |
| Distinct values with identical unconstrained monomorphic types, e.g. both `Fn [Int] Int` | Pair known after signatures settle; a use retaining both cannot distinguish them by type | Rejects unused pairs and programs using only qualified names | H-clash; R-named ignores type |
| Distinct polymorphic schemes that can unify, e.g. `Fn [a] a` and `Fn [Int] Int` | May be ambiguous at an `Int` use but unique at another use; overlap is not universal ambiguity | Rejecting any unifiable pair removes useful polymorphic composition | H-clash does not use HM selection |
| Disjoint value types, e.g. `Fn [Int] Int` and `Fn [Float] Float` | A constrained call can select; an unconstrained first-class reference can still be ambiguous | Blanket registration refusal loses the user's operator example | H-clash requires name disambiguation |
| Macros and other pre-type names | Syntax may distinguish categories; if several remain at invocation/type-name use, qualify before inference | Refusal at registration also rejects unused names; delaying to HM cannot help | R-macro; H has no corresponding macro rule |
| Canonical module-qualified or dotted member form | Selects one declaration if visible; a re-exporting qualifier with several terminals or an ambiguous dotted parent still needs a canonical choice | Banning the bare overlap also rejects programs that already disambiguate every use | H-qualified; R-route |
| Conflicting module aliases, mounts or submodule routes | Structural route conflict at registration, without type selection | Delaying permits an unstable path walk; a declaration's type cannot select a module route | R-route; H-qualified permits some shared qualifiers |
| Private ancestor definition imported or qualified from its subtree | Allowed, but no automatic bare binding; outside direct access refused | Blanket privacy refusal loses the already ruled subtree access | R-private; H has no semantic module subtree |
| Child imports a name its ancestor only imported: `p` imports public `q/x`, `p.c` imports `[p [x]]` | Settled 2a: both routes refused; no special visibility of parent imports (§8.7.3). The successful import is a defect | Refusing both removes an incidental child route; allowing both requires an explicit exception to the import-only qualified rule | R-private permits descendant access to private bindings; H's dotted hierarchy is conventional |
| Outside module exports `[p.internal [leaf]]` where `p` declares `(mod- internal)` | Settled 2b: refused; export observes the import boundary (§8.2.3) | Refusing prevents outside publication through a private route; permitting grants an export-only route that imports cannot use | R-private/R-reexport; H has no private module route |
| Import from `p.internal` before `p` is loaded | Settled 2c and Q-B: parent source and child declaration required; parent compiled and failures reported (§8.1.1) | Refusal without establishing the parent may reject a public route; acceptance can bypass `mod-` by load order | R-private has no analogous load-history exception; H has no private module route |
| Qualified face of a re-exported private name: `p.c` exports `p/hid`, outside writes `p.c/hid` | Settled: if importable there, qualified access there is allowed; current qualified refusal is contrary to the ruling | Rechecking terminal privacy denies the authorized public exposure; direct `p/hid` remains private | R-reexport is an analogy with different item-visibility constraints |
| `[*]` export in a child that can see an ancestor's private `hid` | Current §8.4.2/§8.7.3 include public names only; broadening to visible private names is not settled by permission to re-export a named private symbol | Keeping public-only requires explicit publication; broadening can publish newly added private helpers unintentionally | R-glob imports accessible entities; this is not Cranelisp authority |

### Comparable languages (primary sources, checked 2026-12-05)

These comparisons identify tradeoffs; neither language determines Cranelisp policy.

- **R-named / R-glob:** Rust rejects duplicate named bindings in a namespace.
  Named items can shadow globs. Conflicting globs may coexist unused; their
  ambiguous use errors. Paths to the same item deduplicate.
  Sources: [use declarations](https://doc.rust-lang.org/reference/items/use-declarations.html),
  [name resolution](https://doc.rust-lang.org/reference/names/name-resolution.html).
- **R-macro / R-route:** Rust resolves imports and macro invocations during
  expansion and rejects unresolved ambiguities there; later type information
  cannot repair them. Its namespaces and shadowing differ from Cranelisp's.
  Source: [name resolution](https://doc.rust-lang.org/reference/names/name-resolution.html).
- **R-private / R-reexport:** Rust permits private-item access by descendants
  and public paths through re-exports of accessible items in private modules.
  This does not establish that a private function can be made public as
  Cranelisp now permits.
  Source: [visibility and privacy](https://doc.rust-lang.org/reference/visibility-and-privacy.html).
- **H-clash / H-prelude / H-qualified / H-export:** Haskell 2010 permits unused
  clashes, deduplicates the same entity reached along several paths and
  requires a used name to identify one entity. Its Prelude participates in
  clashes; hiding or qualification resolves them. Exports must identify their
  entities unambiguously. Imports establish qualified aliases; module-name
  dots do not define semantic parent/child access. It is a name-based
  comparison, not Cranelisp's HM candidate selection.
  Source: [Haskell 2010, Chapter 5](https://www.haskell.org/onlinereport/haskell2010/haskellch5.html).

### Options considered (superseded by the any-overlap ruling)

At study entry, all three options retained same-terminal deduplication, lexical shadowing,
structural route refusal, direct privacy, the settled named-private-re-export
ruling and the no-global-search boundary. None changes rules merely by being
listed here. The definition/export restriction remains unless separately reversed.

| Option | Registration rule | Benefit | Cost / consequence |
|---|---|---|---|
| A — retain candidate sets | Keep §8.6.4, including its definition/export exception; fail only an unresolved use | Preserves typed operators, derived members and unused overlaps | Same-type pairs can remain forever unusable bare; earliest error is their use |
| B — refuse identical typed peers | A plus refuse distinct same-spelled value candidates whose complete unconstrained schemes are identical up to type-variable renaming, after categories and terminal deduplication; apply across all origins | Moves the clear identical-type case earlier while keeping disjoint operator types | Refuses unused or fully qualified-only compositions; requires settled schemes, not a textual-name check; overlapping nonidentical schemes still need use-site resolution |
| C — one terminal per spelling and syntactic category | Refuse distinct terminals in the same category once the module closure is known, across imports, prelude, definitions, exports and derived members | Uniform early rule with no typed declaration-choice ambiguity | Removes type-selected bare operator composition and same-category member projections; renames/qualified-only imports or declaration changes are needed |

### Settled access and generalisation rulings

Authority: the verbatim 2026-12-05 ruling entries in
[Sprint 127 Notes](../sprints/archive/sprint-127.md#notes). This is also the mapping of each
normative edit to its approving ruling:

| Ruling | Normative home and semantic delta |
|---|---|
| 2a, “no special visibility of parent's imports”, reaffirmed as “a more consistent and coherent position” | §8.7.3: import bindings stay local; children import their own dependencies, and cannot use the parent's import as an import/export/qualified route |
| 2b, “you can export a symbol you can import”, followed by “defect” | §8.2.3: export observes the private-submodule boundary; an outside module cannot export through that private route |
| 2c, “you need that mod statement for the file to be read” | §8.1.1: dotted source modules need the parent's source and declaration; §8.5.4 distinguishes this from the referrer's lack of any import requirement |
| Q-B, “the parent module must be compiled” | §8.1.1: a child reference compiles the parent and reports parent failures |
| Q-D, “dependency order decided” | §3.5.2: generalize helpers before callers regardless of source order; retain §3.10's monomorphic recursion and atomic cluster publication. §5.13.1 points to dependency-order checking and generalization |

Every changed annotated requirement is invalidated in the same edit; new
obligations are marked uncovered. QA must reassess, including the unchanged
private-re-export allowance: publication through an accessible exporter remains
allowed; an outside export directly through the private submodule is refused.

**Settled — 2d, fourth round.** Privacy belongs to the defining module;
children can access its private definitions but gain no access to its imports.
A child may explicitly re-export what it can import, without a public-at-home
qualifier. A parent prevents outside access through the child with `mod-`.
Globs stay public-only. Normative home: §8.7.3, with §8.2.3's existing private
submodule boundary. Changed annotations are invalidated.

**Settled — Q-C, third round.** “Use reasonable limits” authorizes a finite
compilation nesting limit and a located refusal, including macro-expanded code
that the reader never sees. Normative home: appendix C §C.7. `arch` chooses the
number from measured stack headroom, accounting for quote lowering's roughly
three nested applications per quoted level and the reported corpus maximum
49. Those observations guide the implementation value; neither is a language
limit. The §3.10 instantiation limit remains a separate obligation.

**Superseded — indirect-parent REPL lock reading, sixth round, 2026-12-06.**
“yes - same as if p.c fails” was recorded as a lock for every REPL input that
loads a failing parent. The 2026-12-07
[S127-Q3 ruling](#s127-q3-repl-lock-after-an-on-demand-load-fails) supersedes
that reading for `import` and qualified-reference inputs and settles the save
route separately. Startup and `/mod` lock triggers remain in
[REPL §14.5](../repl/spec/14-file-watching.md#145-module-state-on-error).

### Any-overlap ruling and remaining questions

The fourth-round ruling authorizes §8.6.4's refusal at registration of distinct
value declarations sharing a module-scope spelling whose complete schemes
unify, after terminal deduplication and category separation, across all origins.
The refusal is independent of uses: another matching candidate or fully
qualified calls cannot rescue it. Distinct non-unifying types, such as concrete
`Int` and `Float` operators, remain candidates. The definition/export and module
route restrictions stand. No changes to lexical shadowing or pre-type category
selection were authorized.

This deliberately reverses the S121 `Box.v` / `HasV.v` driver described in the
archive's “SECOND EXECUTING-FALSIFIER REOPEN — 2026-09-01” and “USER-DIRECTED
SEMANTIC DIRECTION — 2026-09-02”. The user saw and accepted that consequence.
Constraint treatment must preserve that ruled example, rather than quietly
restore its old permission.

The fifth- and sixth-round rulings settle all three comparison questions:

| User ruling | Settled comparison |
|---|---|
| Constraints: “overlap” | Compare type structure with constraints disregarded; differing bounds do not make declarations disjoint. |
| Written signatures: “the written type is not important - the inferred type is everything, and we always had to wait until the dependency is typechecked.” | Compare inferred, generalised schemes after dependencies have been typechecked, not written pre-inference signatures. |
| Multi-signature: “yes” | Any one unifying pair of constituent signatures from the two declarations refuses registration. |

Normative home: §8.6.4, consumed by §8.6.5. The written-signature rule in
§5.1.2 concerns sibling clauses of one definition and was not revisited.
Registration compares the inferred, generalised declarations, not a provisional
registration scaffold or a caller's one instantiation. `arch`/`design` own where
those schemes become available.

### Normative diff map to approving rulings

| Authority | Sections changed and obligation |
|---|---|
| Fourth-round S127-Q1, “any overlap” | §8.6.4 refuses unifying value declarations across origins; §8.6.5 operates only after registration, and qualification cannot rescue refusal. §8.3.5/§8.3.10/§8.3.11, §8.6.1/§8.6.2, §8.8.1/§8.8.3 qualify their candidate permissions by that gate. §8.4.5 does so for renamed exports; §8.4.0–§8.4.4 already refer to the gate and need no independent rule. |
| Fourth-round S127-Q1, acknowledged S121 consequence | §5.2.6 and §7.3.1 replace accessor/method coexistence with refusal; §7.4.2a removes the contrary same-typed-method example; §7.11/§7.11.2 qualify method-import permission. §3.5.3's module-scope reference paragraph, §3.10, §6.2.1 and §9.3.6 make registration a prerequisite to use-site selection. |
| Fifth-/sixth-round S127-Q1 comparison rulings | §8.6.4 specifies inferred, generalised schemes after dependency typechecking, type structure with constraints disregarded, and refusal on any unifying constituent pair. §8.6.5 and §8.8.3 refer to that comparison. §5.1.2 is unchanged. |
| Fourth-round S127-Q1, “any overlap” | REPL §4.1.11 reports only candidates admitted by §8.6.4; removes the contrary coinciding-types obligation and example. The disjoint-type example preserves listing and use-site selection. No new introspection behavior is introduced. |
| Fourth-round 2d, “confirmed” | §8.7.3 states defining-module privacy, no public-at-home condition on explicit re-export, the parent's `mod-` control and public-only globs. |
| Third-round Q-C, “use reasonable limits” | Appendix C §C.7 requires a finite compilation nesting limit, covering expanded code, and a located compile-time refusal; the numerical value belongs to `arch`. |

Every changed annotated claim is invalidated in place, retaining its former
covering names for QA. Existing unchanged qualification, category, privacy and
operator rules retain their authority. The overlap rulings add no REPL
introspection requirement; the separate parent-failure route rulings are
recorded under S127-Q3 and belong in REPL §14.5.

### Measured census and evidence limits

Source: [QA evidence delta §7](../tests/plan/s127-evidence-delta.md#7-the-act-1125-census),
including the linked instrument, runner, classifier, planted controls and
[raw report](../tests/plan/s127-census/census-report.txt). QA measured an export of
`66561a42`; this spec pass ran no probes or tests.

Refused modules / pairs; B and C counts are additional to the condition-48
baseline, which is zero:

| Corpus | Files assessed | A | B (single unconstrained schemes) | B unassessed pairs | C |
|---|---:|---|---|---:|---|
| stdlib | 66 | 0 / 0 | 0 / 0 | 0 | 0 / 0 |
| examples, including its local library | 44 | 0 / 0 | 0 / 0 | 0 | 1 / 2 |
| exemplar | 10 | 0 / 0 | 0 / 0 | 0 | 1 / 2 |
| Combined | 120 | 0 / 0 | 0 / 0 | 0 | 2 / 4 |

All four pairs are derived members with disjoint types: `Some` and `Addr` in
the then-named `examples/35-ctor-disambiguation.cl` (historical path at `66561a42`; three dotted uses of each, no bare uses), <!-- doc-check: literal reason="Historical example path in the census of 66561a42, before the S127 redesign" -->
and `body` and `fd` in `exemplar/web.cl` (unused). C would remove lesson 35's
subject and require field renames in the exemplar. There is no typed bare
operator composition in this corpus. The 199 same-terminal duplicates are
accepting controls, never refused pairs (174 stdlib, 25 examples).

No measured route changes under any access answer: zero ancestor-import routes,
zero outside private-submodule routes, and none of the 27 private submodules
loaded without its parent. There are 16 glob imports of `primitives` or `macros`,
no glob exports, and no private additions under broader glob readings.

The instrument dumps resolved exposures and canonical identities after module
load, before execution, and normalizes quantified variables. Corpus runs use
their established library isolation; `serve.cl` fails as a standalone entry but
is assessed through its importer `main.cl`. No cross-run exposure inconsistency
was found. Planted cases discriminate B identical types, distinct typed
operators, prelude pairs, derived members, category differences, same-terminal
deduplication, definition/export conflicts and the access routes. An ambiguous
bare call is unassessed, not zero.

**Limit:** the measured identical and unifiable variants cover only single unconstrained complete schemes.
Constrained or grouped value pairs would be unassessed; none occurs in the
corpus. Thus the unifiable variant has zero measured corpus refusals, but this does not
validate any constrained/group unification classifier. QA must allocate
positive and negative examples for the now-confirmed clauses. The suite's
fixtures were excluded; their policy-driven expectation changes remain to be
assessed. The use log misses three direct candidate readers listed in QA §7.4,
so usage classifications have that limitation; QA also read the two unused pairs.

### Evidence handoff to QA and test

Source-inspected expectations made contrary by the ruling (no tests run):

- `tests/spec_05_definitions.rs::impl_method_named_like_field_accessor_registers_beside_accessor`
  requires the now-refused accessor/method pair to register and both qualified
  calls to return values.
- `tests/spec_05_definitions.rs::impl_method_named_like_field_accessor_bare_call_is_ambiguous_neg`
  requires successful registration followed by use-site ambiguity; it must
  instead distinguish registration refusal from that later diagnostic.
- `tests/qualified_self_reference_mc_x3.rs::s126_own_home_qualified_repl_selects_local`
  and `s126_own_home_qualified_run_selects_staged_local` require two `Int -> Int`
  functions named `f` to register despite canonical qualification.
- `tests/qualified_self_reference_mc_x3.rs::s126_own_home_neg_bare_call_stays_ambiguous`
  requires those same functions to coexist until the bare use.
- `tests/spec_08_name_shadowing.rs::def_over_import_repl_rejected`,
  `def_over_import_run_rejected`, `def_over_import_link_rejected`,
  `import_over_def_run_rejected`, `def_over_glob_import_run_rejected`, and
  `mode_parity_def_over_import_same_rejection_all_modes` require later
  use-site ambiguity for unifying local/import schemes. Registration refusal
  needs different assertions, despite their historical “rejected” names.

Reassess the remaining backlinks and local/prelude fixtures before changing them.
In particular, duplicate accessors of distinct nominal types (`Box.v`, `Cup.v`),
`distinct_terminal_overlap_collides`'s distinct nominal `Bar` constructors,
`glob_and_reexport_of_same_terminal_dedup`, and the `s124_1075_*` selected-value
fixtures are not automatically contrary: nominal types, terminal identity and
function arity can keep their schemes disjoint. Preserve these controls.
The fifth-/sixth-round details require QA to allocate cases for differing
constraints, inferred schemes narrowed by bodies, and one overlapping
constituent among otherwise disjoint multi-signature declarations. The
source-inspected contrary expectations above remain contrary under the settled
comparison; no tests were run. The direct-load control
`tests/repl_persist.rs::mod_load_failure_locks_session_until_its_save_compiles`
expects locking and release after repair, so it is consistent with the
`/mod` lock obligation, but does not exercise an indirectly loaded parent.
`qa` alone restores coverage annotations after `test`'s reassessment.

The S127-Q1 “any overlap” ruling also removes REPL §4.1.11's coinciding-types
obligation. Its former annotation named
`tests/repl_introspection::identically_typed_candidates_both_list_neg_no_ambiguity_at_lookup`.
The replacement example uses disjoint `Int -> Int` and `String -> String`
functions. The affected section summary, admitted-candidate listing row,
use-site-selection row and command-listing row are invalidated in place,
retaining their former covering sets. QA §11.1 already identifies the four
identically-typed introspection tests whose fixtures registration now refuses.
`qa` reassesses the admitted-set listings and the unconstrained first-class
ambiguity control; `test` updates fixtures and assertions under that allocation.

ACT-1125 completion evidence is now present in this established appendix:
source history, case table, alternatives, measured counts and the user's ruling.
Its action is deleted. All S127-Q1 comparison questions are settled; this is
not a claim of implementation readiness. `sprint` should next invoke `arch`
and the affected `design` surfaces for the settled comparison and the
S127-Q3 route rulings, then `qa` for evidence reassessment. S127-Q2 decision 4 was subsequently closed by the 2026-12-13 ruling below.

## S127-Q2: One method-constraint rule for ordinary and higher-kinded traits

**Closed — decisions 1–3 ruled 2026-12-07; decision 4 ruled 2026-12-13.** The user answered the
four-decision proposal, verbatim:

> agreed - this resolve this to the spec and tests, but leave implementation.

Authority and scope are recorded in
[Sprint 127 Notes](../sprints/archive/sprint-127.md#notes), entry “2026-12-07, user ruling on
S127-Q2”. Decisions 1–3 were adopted as proposed: distinct `(Functor f)` and
`(Lookup [a])` declaration heads, the inferred impl-fixed binding contract, and
uniform applied constraints with generic checking and pasteable display.
The 2026-07-21 “method-level only” rule is reversed for declared impl-fixed
variables; [S124-Q11](#s124-q11-must-multi-parameter-collection-traits-be-expressible-now)
is revised only to that extent. Implementation is carried to a later sprint;
specification and failing evidence are the present scope.

**Decision 3 revised, 2026-12-16.** Written bare bounds on traits with a
declared parameter are refused in every bound position; impl-fixed arguments
must be written explicitly. Inferred requirements remain. See
[S130-Q10](#s130-q10-applied-bound-on-an-impl-target-argument) for the ruling
and normative homes, and [S130-Q8](#s130-q8-display-of-a-bound-with-a-lone-binding-variable)
for the lone binding-variable display ruling.

### Normative homes

| Adopted decision | Authoritative home |
|---|---|
| 1. Declaration and variable roles | [§7.1](07-traits.md#71-trait-declaration), §7.1.1 and §7.1.4; grammar in [§2.2.3](02-grammar.md#223-deftrait----trait-declaration) and [§5.3](05-definitions.md#53-trait-declaration-deftrait--deftrait-); §5 binder inventory; limitations in §7.12.1–§7.12.2 |
| 2. Impl determination, shared binding, overlap agreement and replacement compatibility | [§7.3.6](07-traits.md#736-inline-constraints-on-type-arguments), §7.3–§7.3.5; [§5.4](05-definitions.md#54-trait-implementation-impl) and §5.4.5; §5.3.4 and §7.1.6; [REPL §18.6–§18.7](../repl/spec/18-redefinition.md#186-trait-declaration-re-establishment) |
| 3. Constraint meaning, inference, propagation, checking and display | [§3.3.2](03-types.md#332-a-constraint-is-a-checkable-claim-at-a-quantified-position), §3.4–§3.5.1, §3.9.2–§3.9.3; [§7.4](07-traits.md#74-method-resolution-static-dispatch), §7.8 and §7.10; [REPL §1.4](../repl/spec/01-display-format.md#14-type-display) |

### Decision 4: caller-chosen method-variable bounds

**Closed — user ruling, 2026-12-13:** "A" ([Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-the-s130-language-batch-2026-12-13-verbatim)).
A constraint on a caller-chosen non-`self` method variable is permitted under
§3.3.2's rigidity. The normative home is
[§3.9.2](03-types.md#392-trait-constraint-annotations); it distinguishes this
variable from an impl-fixed binder. Its coverage annotation is invalidated.
ACT-0985's question is settled; `sprint` routes closure of the action and
`qa`'s acceptance/rigidity evidence allocation.

**Problem and source verification.** Before reframing ACT-0985, opened all
four `refers_to` sources: language §3.3.2 and §3.9.2, typecheck inference
§4.3, and S127 evidence delta §8.6. The general constraint rule holds a
caller-chosen constrained variable abstract; the design describes that rule
for impl-method bodies, but the evidence records refusal of all four attempted
trait-method spellings before body checking. The adopted impl-fixed binding
does not settle this independent method variable. Also opened architecture
review §2.1 for the cost and sequencing below.

| Option | Language consequence | Architectural cost (§2.1) |
|---|---|---|
| A. Permit a constraint on a caller-chosen non-`self` method variable | A method can accept any caller-selected type satisfying its declared bound. Its default/impl body may use the bound's interface but may not narrow that variable to a concrete type; caller instantiation remains valid under §3.3.2. Existing constraint annotations would apply at this position | Typecheck interior; `TraitMethodSig.params` already carries the written parameters. Applied bounds use IV-1; no additional public-API row |
| B. Refuse constraints at that position | An explicit restriction of the general annotation rule is needed. Bare method variables and the settled impl-fixed rule remain distinct; refusal must identify the offending declaration rather than an empty module or internal placeholder | Typecheck interior, plus frontend if the refusal is syntactic; no additional row beyond IV-1 |

**Verdict:** A. `arch` and `design`(typecheck) include bound readers in IV-1;
`qa` allocates acceptance and body-rigidity evidence, including valid caller
instantiation. The observed refusal is a wrong reject under the ruling.

**Recommended next invocation:** `sprint` routes these settled obligations to
`arch`, `design`(typecheck) and `qa` within Phase 3.

## S127-Q3: REPL lock after an on-demand load fails

**Closed — user rulings, 2026-12-07 and 2026-12-08.** Authority:
[Sprint 127 Notes](../sprints/archive/sprint-127.md#notes), entry “user rulings on the
Phase 3 checkpoint”, “user rulings on the two `design` (int) returns”,
“user ruling on establishing an absent `user`” and “user rulings on the
appendix D follow-ups”.
Sources opened before disposition: language
[§8.5.4 edge 5](08-modules.md#854-auto-loading),
[REPL §14.2](../repl/spec/14-file-watching.md#142-eager-recompilation),
[§14.5](../repl/spec/14-file-watching.md#145-module-state-on-error),
[§18](../repl/spec/18-redefinition.md), and the sprint ruling entries. The
follow-up also opens language [§5.13.2](05-definitions.md#5132-repl-input-boundary-and-begin-clusters)
and §8.13.1, REPL §0.5 and §3.9, and
[the int design §7](../design/int/s127-module-load-drive.md#7-returns-and-handoffs).

| Choice | Verbatim ruling | Normative home and outcome |
|---|---|---|
| Q3, option B | “repl should act as if the import/reference didn't happen and be able to continue.” | Language §8.5.4 edge 5; REPL §14.5 refers to it. Failure in the requested module or an indirectly loaded parent refuses only that input. The session continues as if the input had not happened; the input does not itself lock it. |
| Save route, S-B | “report and continue” | REPL §14.5: a parent first loaded by a save's rebuild that fails is reported; the failed rebuild's definitions are unavailable, and unrelated turns remain permitted. This failure does not itself lock the session. |
| Retired active module, R-A | “change to entry with warning message” | REPL §14.2: removal of the active module's declaration switches the active module to the entry module with a warning; the next prompt and turn use the entry module. |
| Dotted entry retired by a save | “another option is to go to user (with a diagnostic message).” | REPL §14.2: when the retired active module is itself the dotted entry, switch to `user` with a diagnostic. |
| Establishing an absent `user` | “(i)” | REPL §14.2: this fallback creates an empty `user` when none is loaded or file-backed; only this event creates it. |
| `begin` refusal scope | “take the easy option” | Language §8.5.4 edge 5: refusal applies per top-level form inside `begin`; forms that completed successfully before the refused form stay in effect. Language §5.13.2 and REPL §14.5 refer to this scope. |

The Q3 ruling supersedes the 2026-12-06 reading of “same as if p.c fails” as
a lock on `import` and qualified-reference routes. Startup and `/mod` lock
obligations remain; the parent-failure trigger in §14.5 now names `/mod`
explicitly. The save ruling is an explicit exception to the broad save lock
rule. Section 18 contains no conflicting lock trigger and needs no edit.

### Normative diff map and evidence handoff

- Q3 option B authorizes §8.5.4 edge 5 and §14.5's route distinction.
- S-B authorizes §14.5's save exception and step 3 qualification, §14.4's
  exception, and §14.2 step 4's qualification of its dependent-lock statement.
- R-A with a warning authorizes §14.2's active-module retirement paragraph.
- The dotted-entry follow-up authorizes §14.2's `user` destination and
  diagnostic when the active dotted entry is retired.
- The absent-`user` ruling “(i)” authorizes §14.2's empty-module creation
  only at that fallback event; §3.9 cross-references it without changing
  `/mod`'s existing-module requirement.
- The `begin` follow-up authorizes §8.5.4 edge 5's per-form refusal and
  retention of earlier successful forms, including a definition before a later
  refused expression, with references from §5.13.2 and
  REPL §14.5.

### Closed follow-up: establishing an absent `user`

The user's 2026-12-07 ruling “(i)” settles the fallback's availability in
[REPL §14.2](../repl/spec/14-file-watching.md#142-eager-recompilation).
It does not establish `user` at dotted-entry startup or authorize `/mod`
to create it. The two further fallback rulings are recorded below.

Changed coverage claims are invalidated in place, preserving former covering
names. `qa` must reassess condition 52 and the save/retirement cells; `test`
needs accepted subsequent turns after requested-module and parent failures
on both input routes, the save-route exception, and the entry-module switch
with warning. The follow-ups require reassessment of the dotted-entry switch
to `user` with a diagnostic and retention of earlier successful forms in a
`begin`, plus creation of an empty `user` only at the fallback event when
none is loaded or file-backed. The fallback paragraph remains uncovered;
`qa` must allocate evidence for this settled follow-up and `test` implements
it. This pass ran no tests and makes no coverage judgment.

### Closed follow-ups: fallback load failure and bare `/mod`

**User rulings, 2026-12-08:** “1. A”, “2. A”, recorded in
[Sprint 127 Notes](../sprints/archive/sprint-127.md#notes), entry “user rulings on the
appendix D follow-ups”. Sources opened before disposition:
[REPL §3.9](../repl/spec/03-slash-commands.md#39-mod--namespace-switch-and-turn-environment-parity),
[§14.2](../repl/spec/14-file-watching.md#142-eager-recompilation),
[§14.5](../repl/spec/14-file-watching.md#145-module-state-on-error),
[evidence delta §15.4–§15.5](../tests/plan/s127-evidence-delta.md#154-a-save-that-retires-the-active-module),
[load drive §2.5](../design/int/s127-module-load-drive.md#25-a-child-whose-declaration-a-save-removes),
and the sprint ruling entry.

| Choice | Normative home and outcome |
|---|---|
| 1. A — fallback load failure | REPL §14.5 requires a file-backed `user` that fails to compile at the dotted-entry fallback to be handled as a failed `/mod` load: report the failure naming its file, lock the session and leave `user` current so a fixing save can release the lock. Section 14.2 refers to that rule and qualifies the next code turn by the lock. |
| 2. A — bare `/mod` after retirement | REPL §3.9 retains the original entry target. When that dotted entry has been retired, bare `/mod` applies the unknown-module rule: report the entry's name as unavailable and leave the current module unchanged. |

These two rulings authorize the respective normative changes above. The
changed §3.9 annotation preserves its former covering tests as uncovered;
§14.2's affected fallback annotation is invalidated, and the new §14.5
fallback-load obligation is uncovered. `qa` reassesses the fallback-failure
cell against normative authority and allocates the bare-command cell; `test`
implements the allocated evidence. `sprint` routes the rulings to
`design` (int) for alignment. Neither follow-up has an open normative question.

## S127-Q4: Registration-refusal diagnostic content

**Closed — user ruling, 2026-12-07.** The user answered “yes” to the proposed
content requirement, recorded in
[Sprint 127 Notes](../sprints/archive/sprint-127.md#notes), entry “user rulings on the
Phase 3 checkpoint”. Sources opened before disposition:
[§8.6.4](08-modules.md#864-module-scope-candidate-registration),
[§8.6.5](08-modules.md#865-use-site-selection-and-ambiguity), and the sprint
ruling entry.

Normative home: §8.6.4 now requires an overlap-registration refusal diagnostic
to name the contested module-scope spelling and both distinct canonical
declarations whose schemes overlap, and explain that their overlap prevents
registration. Exact wording remains implementation-defined. This is separate
from §8.6.5's unchanged use-site ambiguity diagnostic.

The new obligation is marked uncovered. `qa` must allocate diagnostic-content
evidence for condition 51; `test` implements those assertions. No prior
annotation claims coverage of this new diagnostic requirement.

**Recommended next invocation:** `sprint` routes the settled route and warning
obligations to `design`(int), and the diagnostic obligation to the affected
`design` surface; invoke `qa` for evidence reassessment and allocation, then
`test` for the allocated evidence. S127-Q3 and S127-Q4 have no open normative
question.

## S127-Q5: In which module do an inherited default body's names resolve?

**Closed — user ruling, 2026-12-09:** “4 A” selects **Option A — trait
module**. [§7.1.5](07-traits.md#715-default-method-implementations) records
that an inherited default body's module-scope references resolve in the trait's
declaring module, using that module's imports and aliases.
[§8.6.1](08-modules.md#861-resolution-layers) defers to that rule for the
inherited body's module scope. Per-impl typing and local-binding priority
remain unchanged. The deferred undefined-name reporting point retained by this
ruling is superseded by [S127-Q6](#s127-q6-when-must-an-undefined-name-in-a-default-body-be-reported).

**Recommended next invocation:** `sprint` routes evidence reassessment to `qa`;
the coverage annotation band is unchanged pending that reassessment.


## S127-Q6: When must an undefined name in a default body be reported?

**Closed — user ruling, 2026-12-09**, on ACT-1129. Answer, verbatim:

> 1129: (ii)

The option put as (ii) was:

> An undefined name in a default method body is an error at the declaration, reported once the trait's module (or REPL turn) completes, so later definitions in the same file still count. The missing import produces "undefined name `Int`" where it was written; typos in always-overridden defaults are caught; a default cannot use a helper defined in a later REPL turn (define the helper first).

This reopens and reverses [S124-Q15](#s124-q15-when-is-an-undefined-name-in-a-default-method-reported).
[§7.1.5](07-traits.md#715-default-method-implementations) records the new
reporting point and retains per-impl typing. [§7.1](07-traits.md#71-trait-declaration)'s
trailing-element discrimination is unchanged: a type expression if it resolves
as a type, otherwise a default body. S127-Q5's trait-module resolution means
an impl elsewhere cannot supply a name missing from the declaring module.

**Source verification and closure.** Opened §7.1, §7.1.5 and
[S127 evidence delta §19.22](../tests/plan/s127-evidence-delta.md#1922-after-wave-4-part-b-four-attributions-and-one-test-delta)
against ACT-1129's claim before disposition. The deferred reporting rule was
present; this ruling replaces it. ACT-1129 is closed and its action file is
deleted.

**Recommended next invocation:** `sprint` routes the changed reporting
obligation to `qa` for evidence reassessment and `test` for evidence, then to
the owning design and implementation roles. The coverage annotation band is
unchanged under the dispatch constraint; it still describes the superseded
reporting rule and requires QA reconciliation.

## S128-Q1: Should the platform ABI state an ADT representation?

**Closed — user ruling, 2026-12-11**, at the Phase 3 → 4 checkpoint,
“decisions approved - move forwards”, recorded in
[Sprint 128 Notes](../sprints/archive/sprint-128.md#notes). This replaces the earlier
same-day “Q1 - B” ruling; no normative ADT boundary encoding is adopted.

The language specification does not aim at platform compatibility between
implementations. The calling convention and per-type encodings, including ADT
and `Float`, belong to this implementation's
[platform contract](../design/arch/platform-interface.md).
[§10.10.1](10-io.md#10101-calling-convention) removes the C/`i64` requirements
and per-type encodings; [§10.10.4](10-io.md#10104-implementation-defined-details)
points to that contract. [§12.1](12-runtime.md#121-value-representation)'s
representation freedom and no-stable-ABI statement remain unchanged.

## S128-Q2: Does a post-zero release violate the callback prohibition?

**Closed — user ruling, 2026-12-11**, at the Phase 3 → 4 checkpoint,
“decisions approved - move forwards”, recorded in
[Sprint 128 Notes](../sprints/archive/sprint-128.md#notes).

[§10.10.1](10-io.md#10101-calling-convention) removes the sentence prohibiting
closure-invocation or reference-count callback entries. The existing transitive
function-containment rule remains: no function value crosses the boundary.
Allocation/free/release callbacks belong to the implementation's
[platform contract](../design/arch/platform-interface.md), referenced from
[§10.10.4](10-io.md#10104-implementation-defined-details).
[§10.10.3](10-io.md#10103-ownership) replaces the allocation-callback requirement
with the approved ownership responsibility:

> A platform function receives ownership of its arguments and gives ownership
> of its result. When the platform gives up a value it owns, the implementation
> reclaims that value and everything it holds; how the platform hands it back
> is implementation-defined (§10.10.4).

The unconditional IO-return rule in §10.10.2 remains unchanged. Changed
requirements in §10.10, §10.10.1, §10.10.3 and §10.10.4 have their coverage
annotations invalidated at S128; only `qa` restores them after reassessment.

**Consistency handoff to `sprint`.** Sources opened: §10.10, §12.1,
[§12.8](12-runtime.md#128-platform-abi), and the sprint's recorded ruling.
The Sprint 128 Phase 5 Wave 0 follow-up applies this ruling to §12.8's
duplicate C-call, `i64` parameter/result and allocation-callback requirements.
§12.8 now points to §10.10's ownership requirements and the platform contract;
its discovery and unconditional IO-return requirements remain unchanged.
Its coverage annotation is invalidated at S128. Route the changed claim to
`qa` for evidence reassessment and `test` for affected backlinks, and platform
contract alignment to `arch` through `sprint`.

## S129-D1: Nullary constructors outside the inline range

**Closed — user ruling, 2026-12-12:** “D1 - agreed update the spec”, approving
[D1](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/s129-architecture-review.md#d1-a-type-with-both-kinds-whose-field-less-tags-do-not-fit)
and the review's [§2 representation contract](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/s129-architecture-review.md#2-the-representation)
at the [Phase 2 → 3 checkpoint](../sprints/archive/sprint-129.md#phase-approvals).
The normative allocation rule is [§C.6.2](appendix-c-nfr.md#c62-allocation-pressure).
[§4.2.1](04-expressions.md#421-constructor-references),
[§5.2.3](05-definitions.md#523-enum-all-nullary) and the descriptive reference
layout in [§12.1.4](12-runtime.md#1214-algebraic-data-types) carry the corresponding
qualification. Their invalidated coverage annotations return through `sprint`
to `qa` for reassessment and `test` for evidence changes.

## S130-Q1: What module capacity is promised, and can it be renewed?

**Closed — final capacity decisions, 2026-12-13, verbatim:**

> define the requirement as 1024 callable so it is including the factor

On row TS-1 (retired slots not persisted):

> build now

On the in-session residual:

> agreed - no tracking/recompiling yet

Authority: [Sprint 130 capacity decisions](../sprints/archive/sprint-130.md#user-decisions-on-the-capacity-floor-2026-12-13-verbatim).
These refine the earlier 1,024-callable-symbol ruling. The normative home is
[Appendix C §C.8](appendix-c-nfr.md#c8-implementation-limits); §C.8.1 records
reference conformance, the accepted residual and TS-1's scheduled correction.

**Source verification.** Opened [architecture review §2.2](../sprints/s130-architecture-review.md#22-act-1128-the-module-definition-cap),
including its counting table, retirement paths and TS-1 measurements, and the
verbatim decisions in the active sprint. The floor includes the multiplicative
factor: arities, macro clauses, generated callables and instances each count
as their own slot. The fixed 1,024-slot table therefore conforms; it does not
promise 1,024 written definitions. The final ruling supersedes the earlier
pending-conformance disposition.

`qa` reassesses the uncovered §C.8 obligations and TS-1 evidence. The
capacity-diagnostic carrier remains row MC-1; its position-free presentation
question is [Q-0004](../sprints/questions/next/Q-0004-unlocated-capacity-refusal.md).
ACT-1128's separate generated-chain performance work remains with `dev` on
`src/`.

## S130-Q2: May a public type have private constructors?

**Closed — user ruling, 2026-12-14:** "Q1 C - no need for opaque presentation".
Authority and probe evidence: [Sprint 130, Q-0001](../sprints/archive/sprint-130.md#user-rulings-on-open-questions).
The selected C was offered by `sprint` in conversation; it is not the earlier
Appendix D alternative C (public deconstruction).

User's framing, verbatim: "Q1: what is the meaning of a private type that is returned? does this make an opaque type? (deftype- Grid [:Int cell]) (defn make-grid [x] (Grid x)) (defn get-grid [g] (cell g))"

**Normative homes:** [§5.2](05-definitions.md#52-type-definition-deftype--deftype-)
defines `deftype-` opacity and ordinary display;
[§5.2.6](05-definitions.md#526-generated-accessors) qualifies accessor
availability; [§5.11](05-definitions.md#511-visibility) and
[§8.7.2–§8.7.3](08-modules.md#872-private-definitions) distinguish the type
name from private constructors, generated readers and constructor patterns.
All constructors follow the same privacy rule; no new syntax or per-case
selection is introduced. Subtree access and the existing private-name
re-export rules are unchanged. The ruling requires no separate choice of
syntax, field-reader visibility or outside constructor-pattern access.

**Source verification and handoffs.** Opened the original request
[ACT-1119](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-1119-export-a-type-without-its-constructor.md),
its `refers_to` sources (§5.2, §5.11 and `exemplar/grid.cl`), and
[architecture review §2.3](../sprints/s130-architecture-review.md#23-act-1119-a-type-exported-without-its-constructor).
The public generic `Grid` declaration and validation-at-use workaround explain
the request; the earlier whole-type-privacy premise is superseded by this
ruling. `arch` must size this exact contract rather than the former proposal
for new constructor-visibility syntax. `qa` must reassess type-name access,
private value/pattern/accessor uses, ordinary display and import-closure
consequences, including negative directions. Changed coverage is marked
uncovered; scheduling belongs to `qa`. The build is not added to S130.

**Propagation verification (2026-12-14).** Re-read §5.2 and §8.7.2–§8.7.3
before aligning §2.2.2, §7.11.1, §5.14, Appendix A's `deftype` reference and
§8.4.0 with this ruling. The type name remains publicly nameable; constructor
and generated-accessor privacy does not by itself hide the type's impls.
Affected coverage claims are invalidated for `qa` to reassess. The coordinator
already carries the `docs` reassessment of `user/guide/modules.md` in its wave.

**Document check (2026-12-14, propagation follow-up).** Ran
`python3 .agents/tools/check_documents.py --root . --config standing-documents.toml`:
538 documents, 7 unsuppressed findings at 14 locations, exit 1. All findings
belong to `qa` in `tests/plan/s130-evidence-delta.md`: deleted-question
references to Q-0053 (3 locations), Q-0054 (3), Q-0056 (3), and four withdrawn
binary-design anchors (5 locations). Route these repairs to `qa`; no finding
names a file changed by this dispatch.

**Glob reading (2026-12-14, Phase 3).** Opened §5.2, §8.3.2 and
§8.7.2–§8.7.3 and the Q-0001 ruling in the sprint plan. The ruling makes
the type name public; §8.3.2 imports all public names. Consequently
`(import [m [*]])` imports an opaque type's name for type positions, without
importing its private constructor or generated accessors. A product type's
shared type/constructor spelling does not change that distinction (§5.2).
No further user decision is open. Repaired §8.3.2's blanket description of
`-` forms as private under the quoted Q-0001 ruling; the public-only glob
rule itself is unchanged. The repaired sentence is marked uncovered for
`qa` to reassess the glob leg of G1 through `sprint`.

## S130-Q3: Which scalar-ordering primitive, if any, is offered?

**Capability closed; name/result open — user ruling, 2026-12-13:**
"A - we need future spec sections for string and numeric primitive types."
Authority: [Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-the-s130-language-batch-2026-12-13-verbatim). Whole-string scalar ordering is normative in
[§3.1](03-types.md#31-primitive-types), with new coverage left uncovered.
The future type sections belong to ACT-1146 and are outside this transcription.

**Problem and source verification.** Before framing
[ACT-1120](../sprints/actions/ACT-1120-scalar-ordering-primitive-for-ord-string.md),
opened both `refers_to` sources: stdlib plan §6.3 and Appendix A §A.3's string
primitive table. The plan requests an ordering or code-point primitive; the
table offers equality and scalar indexing but neither operation. Opened
language §3.1's Unicode-scalar string model and architecture review §2.4.
The requirement question is primitive capability; `Ord String` itself remains
library work, and Appendix A is a non-normative reference.

| Option | Language/library consequence | Architectural cost (§2.4) |
|---|---|---|
| A. Offer whole-string lexicographic ordering by Unicode scalar value | The first differing scalar decides order; a proper prefix precedes the longer string. This is numeric scalar order, without locale collation or normalization. The library can build `Ord String` directly | One primitives declaration and body beside `str-eq`; UTF-8 byte comparison implements this order, so no decoding entry is needed. No baselined Rust item; fixture seed and Appendix A follow. Cache step because slot assignments can move |
| B. Expose a scalar's numeric code point | The library can compose lexicographic ordering and other scalar algorithms. The ruling must specify the input (one-scalar string or string/index), result and empty/out-of-range/multiple-scalar behavior; no `Char` type is presumed | A primitive entry has the same declaration/cache implications, but §2.4 costs A only. Code-point extraction and the chosen result contract need assessment by `arch` |
| C. Offer neither now | No new primitive; the requested library implementation remains blocked on this missing capability | No architecture change; retain the action with a reason if deferred |

**Verdict:** A for the capability. No primitive row is written in Appendix A
until the following sub-question is ruled; ACT-1120 remains open for that
contract.

### S130-Q3a: What name and result contract does string ordering use?

**Open — proposal for the user, 2026-12-13.**

**Proposed contract:** `primitives/str-compare`, type
`(Fn [primitives/String primitives/String] primitives/Int)`, returns a negative
integer when the first string precedes the second, zero when they are equal,
and a positive integer when it follows. Only the sign is guaranteed; callers
must not depend on a particular nonzero magnitude. Empty strings and proper
prefixes follow the settled lexicographic rule. Equal means the same scalar
sequence; there is no normalization or locale collation.

The `compare` name and sign contract follow
[Clojure's `compare`](https://clojure.github.io/clojure/clojure.core-api.html#clojure.core/compare);
the `str-` prefix follows the existing string primitive family (`str-eq`,
`str-concat`). The scalar ordering is the ruled Cranelisp contract, not an
adoption of Clojure's underlying string comparison implementation.

| Choice | Tradeoff |
|---|---|
| A. `str-compare` with the sign-only `Int` contract above (proposed) | Supplies all three outcomes in one call and follows Clojure's comparison convention |
| B. `str-compare` returning exactly `-1`, `0`, or `1` | Gives canonical results, but adds a magnitude guarantee beyond Clojure's sign convention |
| C. `str-lt?`, `(Fn [String String] Bool)` | A direct predicate; clients need equality or a second comparison to distinguish all three outcomes |

**Question for the user:** adopt A, B, or C, or name a different exact contract?
After the ruling, `spec` writes the Appendix A row; `sprint` routes the exact
contract to `arch` and `qa`, and the `Ord String` consequence to `dev` on
`stdlib/`.

## S130-Q4: What language-visible value represents a rest marker?

**Open — ACT-0972, 2026-12-13.**

**Problem and source verification.** Before framing
[ACT-0972](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-0972-structural-rest-marker-reader-form.md),
opened all five `refers_to` sources: lexical §1.4.8, macros §9.1.2 and §9.2.2,
`crates/cranelisp-types/src/sexp.rs`, frontend `reader.rs::read_ampersand` and
`defmacro.rs::parse_param_sequence`. Both spellings (`&rest`, `& rest`) produce
one symbol, `SexpSym("&rest")`, including quoted data and macro arguments;
parameter parsing strips the prefix. No dedicated rest case exists in the
reader's `Sexp`. Ampersand remains reserved, not an ordinary identifier
character. Opened architecture review §2.6 for migration cost.

| Option | Language consequence | Architectural cost (§2.6) |
|---|---|---|
| A. Keep the current symbol encoding | Existing macros that inspect `SexpSym` keep working; the marker is recognized by its payload spelling. Both source spellings stay equivalent | No migration; this is current approved behavior, not a defect |
| B. Give the marker a dedicated structural `Sexp` constructor carrying its parameter name | Macros can distinguish a rest marker by shape. The ruling must choose constructor name, payload type and field label; a String name or a symbol-valued `Sexp` payload are candidates, not adopted schemas. Quote/quasiquote, splice transport, macro matching, display and persistence must preserve the one-marker form | Types case and appended marshal tag; seeded `Sexp` constructor; intrinsics release/balance arms; frontend reader/quasiquote/parameter parsing; binary marshal/expand/format/pretty-print; cache step, no platform ABI step. Five crates; annotation precedent occurs in 21 source files outside tests |

B breaks macros inspecting `(SexpSym "&rest")` and exhaustive `Sexp` matches;
ordinary rest-parameter declarations keep their spelling. If B is selected,
also decide whether old *constructed* symbol values still count as markers or
are refused, so compatibility does not remain implicit. §2.6 costs the structural
migration, not an additional compatibility mechanism.

**Verdict:** open. The question does not reopen the two source spellings or
ampersand reservation. D4 leaves build scope for the Phase 3 → 4 checkpoint;
`arch` recommends building outside S130. A representation ruling alone does
not authorize that build. `sprint` routes the exact schema and compatibility
answer to `arch` before implementation and to `qa` for consumer evidence.

## S130-Q5: What does a successful mixed REPL begin echo?

**Closed — user ruling, 2026-12-13:** "A" ([Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-the-s130-language-batch-2026-12-13-verbatim)).
[REPL §1.3](../repl/spec/01-display-format.md#13-definition-results) now
requires confirmations of each installed definition in source order, followed
by the input's expression result. The order left open in the proposal is now stated explicitly: source-order
confirmations before the result.
The section's coverage annotation is invalidated.

**Problem and source verification.** Opened S129 evidence delta §21.4 and its
§19.9 L-7 control table: `(begin (defn a [] 1))` echoes the definition, while
`(begin (defn a [] 1) 5)` shows only the expression value. The definition is
installed in both. Opened REPL §1.3's definition confirmation and §15.1/§15.4's
persistence rules. They do not explicitly settle mixed-input echo policy;
persistence is separately required and is already L-7's defect. This question
is limited to a successful input, not error-path feedback or persistence.

| Option | User-visible consequence | Architectural cost (review §1.1) |
|---|---|---|
| A. Echo each installed definition as well as the input's expression result | The mixed example confirms `a` using §1.3 and shows `5` using the expression format. More output, with confirmation of every definition; the ruling must specify ordering, for example definition confirmations in source order before the input result | Binary/REPL only, no crate-boundary change; the review gives no finer estimate for carrying both outcomes |
| B. Show only the expression result when a successful input mixes definitions and expressions | Retains the observed output; definition-only input still confirms definitions. The mixed-input exception to §1.3 becomes explicit, and clients use introspection to see what was installed | Binary/REPL only, no crate-boundary change; no new output carrier required by this choice |

**Verdict:** A. `sprint` routes the display obligation to `design`(int)'s
L-7 work and to `qa` for evidence reassessment. Persistence and failure-path
feedback are unchanged by this ruling.

## S130-Q6: Does every per-member failure stop later begin members?

**Closed — user ruling, 2026-12-13:** "yes" ([Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-the-s130-language-batch-2026-12-13-verbatim)).
The existing [language §5.13.2](05-definitions.md#5132-repl-input-boundary-and-begin-clusters)
all-failure stop rule stands. No normative prose or coverage annotation
changes; `qa` allocates evidence for its existing second clause.

**Problem and source verification.** Opened S129 evidence delta §21.4 and
§20.6, and language §5.13.2. The current rule already says that members after
a failing member MUST NOT be processed, whatever the failure kind. The
non-module-load case has no cell; that is an evidence gap, not normative
silence. Earlier completed members remain effective, and a failed non-macro
definition cluster still publishes nothing. The separate macro-error retention
residual is not expanded into this question.

For a type error in an expression member, consider
`(begin (defn before [] 1) (primitives/add-i64 true 1)
(defmacro after [] (macros/SexpInt 2)))`. The question is whether the later
macro may become available, not whether the earlier definition survives.
An expression separates the earlier definition from the failure; a failed
member *inside* an atomic definition cluster is a different publication case.

| Option | Language consequence | Architectural cost (review §1.1) |
|---|---|---|
| A. Retain the current all-failure stop rule | A type, expansion or other reported per-member failure prevents later members from being processed, just as a module-load failure does. No normative change; `qa` allocates evidence of the existing second clause | Binary/REPL only; no crate-boundary change. The review gives no implementation estimate or claim that the gap is a proven defect |
| B. Narrow the rule to module-load failures and continue after other recoverable per-member refusals | Later members may take effect despite an earlier error. This reverses the present second clause for the chosen failures; the user must name which reported failures permit continuation and how later diagnostics/results are presented. It cannot promise continuation after a process-ending fault | Same boundary scope; revised control flow/feedback requires `src/` design assessment, not sized by the review |

**Verdict:** A confirmed by "yes". No narrowing of the rule is adopted.
`sprint` routes the evidence gap to `qa`; failed-cluster publication and
earlier-member retention keep their existing contracts.

**Q-0022 retired — decided by existing text, 2026-12-13.** Opened language
[§5.13.2](05-definitions.md#5132-repl-input-boundary-and-begin-clusters)
and binary design [§11.2, Loads](../design/int/s130-src-defects.md#112-one-stop-decided-before-any-non-macro-effect)
and [§11.8](../design/int/s130-src-defects.md#118-no-load-survives-from-after-the-stop).
The stop rule leaves no module loaded solely by members after the stop:
in `(begin (primitives/add-i64 true 1) (extra/value))`, `extra` remains
unloaded if only the later member required it. Retaining that load would
require an exception the existing rule does not grant. No new ruling,
normative edit or coverage change is needed. `sprint` routes the design and
evidence-plan references to their owners; `qa` allocates evidence against
the existing rule.

## S130-Q7: May a module-level capacity refusal omit a position?

**Open — `design`(int) presentation question, 2026-12-13.**

**Problem and source verification.** Opened
[`design`(int)'s S130 band §5](../design/int/s130-src-defects.md#5-the-module-capacity-diagnostic),
including §5.3's locator and §5.4's rendering, row MC-1 in architecture review
§3.8, and [REPL §5.1 item 2](../repl/spec/05-error-presentation.md#51-error-format).
The proposed locator uses the failing callable's key or the attempt's sole
authored form when available. Otherwise it leaves a capacity refusal at module
level with no position; generated keys in a multi-form file and exhaustion at
publication can reach this case. §5.1 currently exempts only a file-level
missing-`main` refusal from its position requirement. The design does not
authorize a second exemption.

| Option | Observable consequence and tradeoff |
|---|---|
| A. Add an exemption for an unlocated module-level capacity refusal beside missing `main` in §5.1 item 2 | The refusal identifies the module, category and capacity without inventing a position. Some capacity refusals have no source position; `qa` allocates both located and position-free cases |
| B. Keep §5.1 unchanged | Every capacity refusal must be located. `sprint` returns the unresolved cases to `arch` and `design`(int) for a carrier/location solution and its cost; the present design cannot claim conformance for them |

**Question for the user:** does an unlocated module-level capacity refusal
join §5.1 item 2's position-free exemption beside missing `main` (A), or must
it be located (B)? No exemption or change to existing annotations is made
pending the ruling. `sprint` obtains the answer and routes it to `spec`,
`arch`, `design`(int) and `qa` within the current phase.

## S130-Q8: Display of a bound with a lone binding variable

**Closed — A, user ruling, 2026-12-16.** The REPL prints the binding
variable even when it occurs nowhere else: `:(user/Lookup a) b`, not bare
`:user/Lookup b`. This follows from the user's bare-bound ruling below,
verbatim: "yes, refuse both bare forms this sprint". Authority:
[Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions),
entry “Bare requirement on a trait declared with a parameter is refused;
Q-0005 follows”. The normative home is
[REPL §1.4](../repl/spec/01-display-format.md#14-type-display).

Sources opened before transcription: that sprint entry, the ruled Q-0005,
language §3.9.2 and §7.8, and REPL §1.4. The example now writes
`(defn g [:(Lookup a) s] true)` and displays
`:(Fn [:(user/Lookup a) b] primitives/Bool) user/g`.
Affected coverage is invalidated; `qa` reassesses the lone-variable and
no-bare-bound directions, and `test` updates evidence. The question file is
retired after transcription. Q-0015's standalone annotated-name decision and
Q-0016's constructor-variable display decision remain open.

## S130-Q9: A bound type variable inside a type expression

**Closed — user ruling, 2026-12-13**, verbatim: "Q13 A", recorded in
[Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions).
Alternative A permits trait bounds on type variables inside type expressions,
including function types, with the bound rules of the surrounding position.
The normative homes are [§2.4](02-grammar.md#24-type-expressions),
[§3.9.4](03-types.md#394-bounds-inside-type-expressions) and
[REPL §1.4](../repl/spec/01-display-format.md#14-type-display).
Concrete bound subjects are not admitted, and nested bounds do not introduce
rank-2 polymorphism. The resolved question file is retired to Git history.

## S130-Q10: Applied bound on an impl target argument

**Closed — A, user rulings, 2026-12-16.** Authority:
[Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions),
entries “Q-0014” and “Bare requirement on a trait declared with a parameter
is refused; Q-0005 follows”. The user ruled, verbatim:

> Q14: A is right. the example syntax in B is wrong though: second (allowed) example should be `impl Ready (Wrap :(Lookup a) t)` :Lookup is not valid.

After `sprint` presented the reversal of S127-Q2's bare `:Lookup` rule and
the same question for `(Functor f)`, the user confirmed, verbatim:

> yes, refuse both bare forms this sprint

An applied bound is allowed on an `impl` target's type argument. A trait
whose head declares a parameter cannot be used bare as a bound in any
position. For an impl-fixed parameter, write `:(Lookup a) s` or
`:(Lookup Int) s`. For a constructor parameter, the requirement is inferred;
there is no written bound form today (`:(Functor f) x` remains refused).
A refusal explains what the writer can write, without prescribing exact
wording. Parameterless bounds such as `:Display x` and `impl` heads are
unchanged, including `(impl Lookup IntBox …)`.

Normative homes: [§3.9.2](03-types.md#392-trait-constraint-annotations),
[§7.3.6](07-traits.md#736-inline-constraints-on-type-arguments) and
[§7.8](07-traits.md#78-constrained-polymorphism-interaction).
This reverses only S127-Q2's permission to omit the impl-fixed argument in a
written bound; unannotated method use still infers and propagates the relation.

Sources opened before transcription: both sprint entries, ruled Q-0014 and
Q-0005, language §3.9.2, §7.3.6 and §7.8, REPL §1.4 and open Q-0015/Q-0016.
Affected coverage is invalidated. `sprint` routes implementation to the bound
readers' owners, `qa` reassesses all bound positions and `test` updates the
old bare-bound fixtures and discriminating refusal evidence. The question
file is retired after transcription. Constructor-variable display and any
future written spelling remain Q-0016's unresolved subject.

**Generic-wrapper reconciliation (2026-12-16).** The approved rule leaves a
`Functor` requirement unwritten because it is inferred; the working definition
put to the user was `(defn lift [g x] (fmap g x))`. This authorizes the
generic-wrapper support now stated in §7.8 and linked from §3.7.6, replacing
§7.8.3's contrary `map-inc` limitation. Both wrappers may be called at
different implementing constructors in one program; a concrete call must
satisfy the inferred requirement. The lack of a written bound form and the
first-class limitation remain. These normative changes map to the same
2026-12-16 bare-bound ruling, not to implementation behavior alone.
Affected coverage is invalidated; through `sprint`, `qa` reassesses the
constructor-requirement claims and `test` supplies positive evidence at two
implementing constructors and refusal evidence for a missing implementation.
Q-0016's display question remains open.

The withdrawn, `arch`-owned Q-0012, which retained bare `Lookup` bounds, has
been retired by its owner.

## S130-Q11: Dotted import under a declared child

**Closed — replacement user ruling, 2026-12-14:** "D".
Authority: [Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions).
The user's preceding context, verbatim:

> I'm re-thinking and maybe we just go to child module name shadows project modules, which shadow library modules. whichever way, there is a chance that some interaction between the repl and the filesystem could frustrate name clarity and module consistency. what's the simple answer here?

`sprint` recommended alternative D: no implicit child shorthand; a declaration
establishes the child and its visibility but installs no short alias. Every
written module path in imports, exports, qualified references and module-name
REPL commands starts at the top level, subject to explicitly declared aliases.
A child is reached by its full path or an alias the writer declares explicitly.
`super` remains the explicit relative reference to the parent. No new syntax.
The user answered "D" to that recommendation.

**Superseded:** "Q51 C" and its 13 December clarification ("q52 - this the
wrong interpretation of illegal. the (mod q) conflicts with root q and is
therefore ambiguous and illegal."), including both the initial use-site
ambiguity transcription and the subsequent conflicting-declaration refusal.
The 27 November refusal of `(mod q)` after `(import [q])` and the no-bypass
rule in S125-Q10 / S125-Q10-R1 are also superseded. A same-named top-level
module, loaded or merely resolvable, no longer makes a child declaration
illegal. The earlier child-wins rule is superseded too.

Normative homes: language [§8.2.1](08-modules.md#821-public-submodule-declaration),
[§8.3.8](08-modules.md#838-super-import),
[§8.5.4](08-modules.md#854-auto-loading),
[§8.6.6](08-modules.md#866-qualified-name-resolution-order),
[§8.11.2–§8.11.2.1](08-modules.md#8112-module-resolution-search-order);
REPL [§3.5](../repl/spec/03-slash-commands.md#35-exports-module-public-api),
[§3.9](../repl/spec/03-slash-commands.md#39-mod--namespace-switch-and-turn-environment-parity),
[§15.4](../repl/spec/15-session-persistence.md#154-regeneration-integrity),
[§17.5.1](../repl/spec/17-embedded-agent.md#1751-reading-a-module-preamble-doc)
and [§18](../repl/spec/18-redefinition.md#18-redefinition-semantics--guarded-publication-and-stable-identities).

**Question dispositions.** Opened Q-0050 and Q-0053 and their cited normative
homes before disposition. Both are moot under D and their files are deleted:
no import is retargeted by a later declaration, and no child-declaration
collision check needs a policy on fileless modules. Q-0056's stdlib renames
are moot too: `num.num` and `core.io` remain legal; `arch` owns its deletion
(the file was already absent when inspected in this dispatch). Q-0052's
mount-prefix question remains moot: no implicit second prefix exists.
Q-0055's macro example is disposed in S130-Q12 below.
Q-0054, on a superseded compile's notification, is independent of D and is
closed in the follow-up below.

**Earlier pending points.** One-versus-two collision diagnostics no longer
applies: there is no collision refusal to report. The earlier `M.platform`
example is superseded by [Q-0065](#q-0065-platform-is-an-illegal-source-module-name):
that source-module name is illegal. The existing REPL
[§14.5](../repl/spec/14-file-watching.md#145-module-state-on-error) lock
triggers do not include a failed `/doc` or `/exports` on-demand load; its
`/mod` and save/startup rules are unchanged. D settles path interpretation,
not a new lock trigger. No extra lock requirement is transcribed.

**Parent-reference and prelude readings (2026-12-14, Phase 3).** Opened
§8.3.8, §8.6.6 step 3, §8.8.1, §8.11.2.1, the D ruling in the sprint
plan, the evidence delta's §10 and architecture interfaces row MP-1d.
§8.11.2.1 expressly applies the parent reference of §8.3.8 to qualified
references and module-name REPL commands; §8.6.6 also delegates to that
expansion. The top-level MUST-error rule therefore governs `super/f` and
`/mod super` as well as imports. A top-level `super.cl` cannot supply the
missing parent for those spellings. This does not decide whether a file
of that name may exist or be reached through a different spelling.
No normative repair or new user question is needed for this reading.
Through `sprint`, return the recorded residual to `arch` and its grading
and evidence allocation to `qa`; this reading does not approve a design.

The last sentence of §8.8.1 retained the superseded child-wins rule.
Repaired it under the quoted D ruling: declaring a child `prelude` supplies
no short alias and cannot itself redirect the written path `prelude`.
The declaration still does not suppress the implicit import. Explicit alias
rules remain §8.11.2.1's; the repair introduces no special prelude exception.
The repaired sentence is marked uncovered for `qa` to reassess through
`sprint`. No further user decision is open.

**Three-reading document check.** Checked at `cacc2f7a` plus the Phase 3
working tree, 2026-12-14. Ran
`python3 .agents/tools/check_documents.py --root . --config standing-documents.toml`:
539 documents, zero findings, zero unverified references, exit 0.
The scoped whitespace check also passed. Only §8.3.2 and §8.8.1 prose and
these Appendix D records were changed by this dispatch; no design or test
file was edited and no commit was made.

### Q-0054 follow-up: Superseded compilation attempts

**Closed — user ruling, 2026-12-14:** "A, queue model".
Authority and verbatim user model: [Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions),
entry Q-0054. Opened that entry, the question's Verdict and REPL §14.2–§14.3
before transcription and question deletion.

Normative homes: REPL [§14.2](../repl/spec/14-file-watching.md#142-eager-recompilation)
and [§14.3](../repl/spec/14-file-watching.md#143-notification-format).
An unstarted superseded attempt is discarded; a started one finishes without
publishing, before its replacement starts. Its result and diagnostics are not
reported. Queue handling and removal of mid-pass cancellation points belong
to binary `design`, rather than the REPL notification contract. The question
file is deleted under its lifecycle; the sprint plan preserves the verdict.

**Handoff.** `sprint` routes the changed §14.2–§14.3 obligations to `qa` for
coverage reassessment and `test` for evidence. The affected §14.3 coverage claim
is invalidated; existing claims on unchanged formatting and failure cases do
not establish superseded-attempt suppression. Binary `design` is concurrently
revising its one-in-flight mechanism. `qa` must replace the three deleted-question
links in its S130 evidence delta (lines 872, 1965 and 2002 at transcription) with
the normative homes above; this dispatch does not edit `tests/`.

**Document check (2026-12-14).** Ran
`python3 .agents/tools/check_documents.py --root . --config standing-documents.toml`:
exit 1; 539 documents, 7 unsuppressed findings at 14 locations; no findings
in the changed specification files. All findings are in QA's S130 evidence
delta and return to `sprint` for `qa`: missing Q-0053, Q-0054 and Q-0056
question targets (lines 753/1644/1999, 872/1965/2002 and 768/1692/2000,
respectively), and stale binary-design anchors for §6.9.1 (1522/1562),
§6.9.3 (1011), §6.9.4 (1631) and §6.9.5 (1650). These remain unresolved;
the dispatch excludes edits to the evidence plan and design.

### Implicit-child-shorthand census (2026-12-14)

Read-only source census: searched `mod`/`mod-`, import/export paths, qualified
references and module commands throughout `stdlib/`, `examples/`, `exemplar/`,
`user/`, `repl/` and `tests/`; opened the candidate programs and their callers.
Counts below name source locations to repair, not expanded runtime/mode cells
or repeated assertion strings. No builds or tests were run. Full paths,
explicit aliases, `super`, peer imports and child file paths are not shorthand.
This replaces the declaration-collision census: declarations need no renames.

| Surface | Count and files | Owner handoff |
|---|---|---|
| stdlib | **4 export paths in 2 files**: `stdlib/core.cl` exports `syntax`, `io`, `trace`; `stdlib/seq.cl` exports `lazy` | `dev` stdlib: use `core.syntax`, `core.io`, `core.tracing`, `seq.lazy` |
| examples | **0** shorthand uses; the module lessons already use `main.math`, `main.shapes`, `main.traits` and `super` | `training`: no source rewrite identified |
| exemplar | **0** shorthand uses; no child declarations | `dev` exemplar: no direct rewrite; stdlib repairs affect its dependencies |
| user docs | **2 passages in 1 file**, `user/guide/modules.md`: the implicit `helpers/answer` permission and the root/child collision warning | `docs`: full `app.helpers/answer` or explicit alias; replace obsolete refusal/no-bypass advice |
| REPL docs | **0** shorthand uses outside the normative spec; the archived `ring4p.demo` already names `user.host.internal` | `test`: no demo rewrite identified; normative spec sections above are transcribed here |
| tests | **21 function/helper locations in 7 files**, detailed below | `qa` reassesses intent and allocation; `test` repairs source and dependent assertion/provenance text |

Test source locations:

| File | Locations requiring full child paths, explicit aliases, or revised child-wins expectations |
|---|---|
| `tests/spec_08_modules.rs` (**11**) | `inline_mod_extracts_backing_file_and_rewrites_parent`, `inline_mod_extraction_is_idempotent_on_rerun`: `child/helper` → `app.child/helper` (also the persisted-source assertion); `project_root_shadows_stdlib`: `helper/val` → `main.helper/val`; `qualified_name_to_undeclared_registered_child_resolves_to_root_module`: its declared-child pattern/value controls must explicitly name `a.q` to keep exercising the child; `import_and_export_of_undeclared_file_backed_child_resolve_to_root_module`: four declared-child legs must name `a.q`, including the source of explicit alias `qq`; `bare_mod_decl_resolves_nested_child_for_entry_main` and `bare_mod_decl_neg_does_not_resolve_sibling_file`: `child/answer` → `main.child/answer`; `import_mod_target_qualified_and_bare_equiv`: replace automatic `child/val` with a declared alias or test its refusal; `bare_relative_submodule_reexport_resolves`: export `shell.child`; `s124_child_project` and `s124_declared_child_project_module_override_control`: import `m.t`, not `t` |
| `tests/spec_07_traits.rs` (**5**) | `qualified_impl_trait_reference_resolves_canonical_home_and_dispatches`, `qualified_impl_trait_reference_neg_does_not_mint_written_qualifier_into_method_name`: import/reference `user.tlib` or explicitly alias it (the second also has `/info tlib/Show`); `qualified_hkt_impl_trait_reference_resolves_canonical_home_and_dispatches`, `hkt_impl_pairing_head_qualified_resolves_to_slot1_trait_accepts_and_dispatches`: `fmt` → `user.fmt` or explicit alias; `hkt_impl_pairing_head_qualified_different_module_same_named_trait_rejected_not_registered_neg`: `other/Functor` → `user.other/Functor`, including the diagnostic expectation, so rejection still discriminates trait identity |
| `tests/repl_introspection.rs` (**1**) | `info_type_impls_include_local_and_imported_traits_in_canonical_order`: import and impl reference `user.foreign` or explicit alias |
| `tests/examples.rs` (**1**) | `multi_file_nested_directory_example_runs_with_documented_exit`: `math/square`, `util/double` → `main.math/square`, `main.util/double` |
| `tests/cache.rs` (**1**) | `cache_compiler_self_and_child_qualified_references_restore_warm`: `util/two` → `a.util/two` |
| `tests/search.rs` (**1**) | `s124_child_index_session`: import `m.t`, not `t`; its shared callers retain the library-child/project-file discrimination |
| `tests/repl_lifecycle.rs` (**1**) | `dual_name_session`'s `/mod y` stays top-level under D even when `user.y` is declared. `mod_bare_name_resolves_declared_submodule_over_root_module` must change that expectation or explicitly target `/mod user.y`; its no-declaration twin already expects root `y` |

**Handoff.** `sprint` should next route D to `arch`/affected `design` surfaces,
then `qa` and `test`, plus the stdlib/docs owners above. QA owns the band:
it is deliberately untouched under this dispatch, including obsolete collision
and shorthand claims inside annotations. Reassess every normative home listed
above, the former condition-76/96 refusal cells, cached and later-root cases,
command targets and alias controls; an existing trace is not evidence for D.

## S130-Q12: Which module resolves a qualified path introduced by a macro?

**Closed as moot — reaffirmed 2026-12-14 under D.** The user ruled
Q-0055 "A" on 13 December alongside the clarification of Q51 C. Its
macro example asked which of root `q` and an implicit child shorthand `q`
would resolve the generated qualifier. Under D, the child declaration is
legal but creates no implicit alias: the written `q` starts at the top level.
The competing child reading is absent. This records no broader macro-hygiene
or qualified-name identity change. The earlier explanation based on an
illegal declaration is superseded; `sprint` routes this disposition to
`arch`/`design` and `qa` for the former C12 allocation.

## S130 display lead answered by existing text

REPL §1.4's example `:(Fn [:num.num/Num a :a] a)` conflicts with that
section's rule that type variables are bare lowercase names. Language §2.4
also defines `type_var` as a lowercase symbol, with no `:a` type production.
The consistent spelling is `:(Fn [:num.num/Num a a] a)`. No new language
choice is needed. The example is left unchanged pending the user's exact
edit approval under the spec memory's normative edit gate; `sprint` receives
that handoff.


## Q-0057: Binding context of macro-template names

**Closed — user ruling, 2026-12-14, verbatim:** "Q57. B".
User framing, verbatim: "I think the question here turns on whether, in principle, macros generate symbols for compilation, or whether they assemble named closures."
Authority: [Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions),
entry Q-0057, and the question's Verdict, opened before transcription and
question deletion at `cacc2f7a` plus the Phase 3 working tree.

B selects binding where the macro is defined: names the macro author writes
as template references keep that context, including free bare symbols,
qualified symbols, explicit aliases and `super`. A caller's same-spelled
binding or alias cannot redirect them; absence in the defining context does
not permit caller fallback. Caller arguments and deliberately introduced
bindings/declarations keep caller context; references bound by an introduced
binding follow that binding. `x#` keeps its existing freshness rule.
This replaces the general "unhygienic by default" rule, while preserving
caller visibility and the existing dependency/definition-order restrictions.

Normative homes:
[§9.8](09-macros.md#98-hygiene) owns the binding-context rule and exceptions;
[§9.4.2](09-macros.md#942-quasiquote-semantics) applies it to template symbols
and argument insertion;
[§9.3.4](09-macros.md#934-macro-availability-and-definition-order) and
[§9.3.6](09-macros.md#936-qualified-macro-references) apply it to expansion
references and macro re-expansion;
[§8.3.8](08-modules.md#838-super-import),
[§8.6.6](08-modules.md#866-qualified-name-resolution-order) and
[§8.11.2.1](08-modules.md#81121-module-path-ambiguity) defer to that context
for parent and alias resolution;
[§8.12.3](08-modules.md#8123-macro-hygiene) applies the rule to importing
modules, and [§9.14](09-macros.md#914-limitations) limits its capture warning
to deliberately introduced bindings and caller-supplied forms.
Every changed obligation in this
transcription derives from Q-0057 B as stated in its Verdict; no further
normative sub-choice was needed. The ruled question file is deleted under
its lifecycle. This closes the question, not implementation or coverage.

**Handoffs through `sprint`.** `arch` and binary `design` assess the full
principle, including bare-symbol caller preference, qualified aliases,
`super`, argument preservation, introduced bindings and re-expansion, and
any API/cache compatibility effects. `qa` reassesses the invalidated claims;
`test` allocates distinguishing same-spelled caller locals/definitions/imports,
conflicting and absent caller aliases, different parents, missing defining
names, caller arguments through `~`/`~@`, deliberate capture, gensym and
visibility controls across modes. This edit makes no claim that those cells
already exist or pass.

`docs` should reassess [the macro guide](../user/guide/macros.md#introduce-temporary-names-carefully):
its broad ordinary-template-name capture advice needs the distinction between
free references and introduced bindings. `training` should reassess
[the macro lesson](../examples/27-macros.cl), including its deliberate
`doubled` binding and argument/gensym examples; deliberate capture remains
permitted. These files were opened read-only and are not changed here.
The follow-up transcription aligns §8.12.3 and §9.14 with the same ruling and
invalidates their coverage. A search of `spec/` and `repl/spec/` found no other
passage asserting the superseded general caller-context rule. No design or
test file is edited by this transcription.


## Q-0059: Impl target variables remain abstract in method bodies

**Closed — user ruling, 2026-12-15, verbatim:** "Q59 - I'm not happy with this example: (impl Show (Opt a) (defn show [o] (match o [(Som v) v Non 0]))) ;; Accepted: the body may infer a as Int. this claims to be an implementation of Show for (Opt a) but it only works for (Opt Int). I think that should be an error."

Authority: [Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions),
entry Q-0059, and the question's Verdict, both opened before transcription at
`cacc2f7a` plus the Phase 5 working tree. The reading recorded by `sprint` and
stated to the user holds impl target variables abstract in method bodies,
whether bare or constrained; a body that forces one to a particular type is
refused. The parameter rule in §3.3 row 2 is unchanged.

Normative homes: [§3.3](03-types.md#33-type-variables) identifies the impl
target as a quantified position; §3.3.1–§3.3.2 distinguish target variables
from the existing parameter rules; [§7.3.5](07-traits.md#735-kind-checking-of-impl-targets)
owns the target-variable body-checking obligation. Every normative change in
this transcription maps to the Q-0059 ruling and its recorded reading.
Affected coverage is invalidated, preserving previous covering sets.
The ruled question file is deleted under its lifecycle; this closes the
question, not implementation or evidence.

**Handoffs through `sprint`.** Typecheck `design` incorporates the rule into
the current correction. `qa` reassesses the invalidated claims and allocates
bare and constrained target refusal checks and valid polymorphic/call-site
controls; `test` supplies the evidence. No design or test file is edited here.
A read-only search of `user/` and `examples/`, including the parametric impls
in the trait guide and ADT-traits lesson, found no passage teaching that an
impl body may narrow its target variable. Their constrained examples delegate
to the payload's trait operation rather than forcing its type.


## Q-0058: Display of scoped macro-template references

**Closed — user ruling, 2026-12-15, verbatim:** "Q58 C".
User framing, verbatim: "Q58: can the FQ name be shown since it is bound?"
Authority: [Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions),
entry Q-0058, and the question's Verdict, both opened before transcription
and deletion at `cacc2f7a` plus the Phase 5 working tree.

C displays a scoped template reference as the fully qualified name it resolves
to in its defining module. Where no single name is available yet, including
several candidates awaiting argument types or an unloaded defining module,
it displays the spelling preceded by `; read in module <module>`, naming that
occurrence's reading module. The rule applies to `/expand` and every displayed
expanded form. Saved source keeps its authored spelling; the cache is unaffected.

Normative home: [REPL §11.1](../repl/spec/11-macro-introspection.md#111-expand-command).
[§9.13](09-macros.md#913-repl-integration) links to that display contract and
aligns its example. §9.8 governs binding, not display, and is unchanged.
Every changed display obligation and example maps to Q-0058 C; affected
coverage is marked uncovered with prior covering sets retained. The question
file is deleted under its lifecycle; implementation and evidence remain open.

**Handoffs through `sprint`.** Binary `design` sizes the display work in the
Wave 3e stamping step; `arch` reviews any formatter interface delta. `qa`
reassesses the invalidated coverage and allocates resolved-name and fallback
checks; `test` implements them, including distinct occurrences' reading modules
and controls for authored source and ordinary symbol/signature displays.
No design or test file is edited here.

## Q-0018: Declared trait head on the primary REPL line

**Closed — user ruling, 2026-12-15, verbatim:** "Q18: A".
User framing, verbatim: "Q18: how does that compare to how a defn with trait constraint is presented?"
Authority: [Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions),
entry Q-0018, and the question's Verdict and alternative A, opened before
transcription and deletion at `cacc2f7a` plus the Phase 5 working tree.

A places the declared head after `; deftrait` on the primary line, exactly
`:user/Lookup ; deftrait (Lookup [a])` or
`:user/Functor ; deftrait (Functor f)`. A docstring's first line follows
the head with ` - `. The same format applies to definition confirmation,
bare-name entry and shared symbol inspection. Plain traits keep their
existing output; the head stays outside the type annotation and the related
symbol sections remain unchanged. The optional fully-qualified-head tweak
was not selected.

Normative home: [REPL §4.1.4](../repl/spec/04-self-documentation.md#414-traits-deftrait).
[§1.1](../repl/spec/01-display-format.md#11-universal-output-format),
§1.3, §1.4 and [§3.8](../repl/spec/03-slash-commands.md#38-sig-output--same-primary-line-as-bare-lookup)
refer to that format. Every changed obligation maps to Q-0018 A; affected
coverage is marked uncovered with previous covering sets retained.
The question file is deleted under its lifecycle; this records the requirement,
not implementation or evidence acceptance.

**Handoffs through `sprint`.** `qa` reassesses the invalidated claims and
`test` supplies exact-display evidence across the three surfaces, including
docstring placement, the two binder forms and unchanged plain traits.
`docs` updates the two samples opened read-only in
[trait/impl diagnostics](../user/errors/trait-impl-diagnostics.md): the blocks
starting at lines 307 and 327 currently show `:user/Functor ; deftrait` at
lines 309 and 329, omitting `(Functor f)`. No design, test or user file is
edited here.


## Q-0060: Trace display module name

**Closed — user ruling, 2026-12-15, verbatim:** "Q60: core.tracing".
Authority: [Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions),
entry Q-0060, and the question's Verdict and alternative A, opened before
transcription and deletion at `cacc2f7a` plus the Phase 5 working tree.

The reference standard-library display module is renamed `core.tracing`.
The language rule stands: module names and module aliases are binders
([§5 binder positions](05-definitions.md) and
[§8.3.4](08-modules.md#834-alias-import)), so
[§2.9](02-grammar.md#29-reserved-words) refuses reserved words there.
There is no module-name exception for `trace`. The language's `trace` form
and compiler-seeded `Trace` ADT are unchanged. The optional-library references
in §3.2.4, §4.12.8, §11.5 and Appendix D use the renamed module.
The module-name and alias refusal coverage is marked uncovered; no language
requirement is changed by this rename.

**Handoffs through `sprint`.** `dev` on `stdlib/` renames the display module
and its self-test module alongside frontend enforcement; `qa` reassesses
module-name and alias evidence and `test` supplies the missing checks.
`docs` updates [the tracing guide](../user/guide/tracing.md): the prose at
line 54 and imports at lines 59 and 75 still use the retired module path.

## Q-0061: Import-alias targets before export-mount targets

**Closed — user ruling, 2026-12-15, verbatim:** "Q61: A".
Authority: [Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions),
entry Q-0061, and the question's Verdict and alternative A, opened before
transcription and deletion at `cacc2f7a` plus the Phase 5 working tree.

Imports, then mounts is the language rule: a module resolves import-alias
targets in written order, then export-mount targets in written order. A target
reads only through earlier routes in that sequence, never itself or a later
route, regardless of source interleaving between the two kinds.

Normative home: [§8.11.2.1](08-modules.md#81121-module-path-ambiguity).
The new obligation and examples map to Q-0061 A and are marked uncovered;
the previous section coverage description is retained. Opened binary
[design §6.9.7](../design/int/int.md#697-the-c6-hang-two-keys-for-one-import),
“The route order”: its imports-then-mounts order agrees with the ruling.
This is document comparison, not execution evidence.

**Handoffs through `sprint`.** `qa` allocates evidence for order within each
kind, both directions across kinds, and exclusion of self and later routes;
`test` reassesses existing claims and supplies missing checks. Binary `design`
updates §6.9.7's pending-question wording to cite this ruling. Neither
implementation nor evidence acceptance is asserted here.


## Q-0062: REPL numeric span unit

**Closed — user ruling, 2026-12-15, verbatim:** "Q62: B".
Authority: [Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions),
entry Q-0062, and the question's Verdict and alternative B, opened before
transcription and deletion at `cacc2f7a` plus the Phase 5 working tree.

Normative home: [REPL §5.1](../repl/spec/05-error-presentation.md#51-error-format).
Numeric spans count Unicode scalar values, zero-based with an exclusive end;
file/line/column remains an alternative. The changed location obligation maps
to Q-0062 B and is marked uncovered with its former covering set retained.
The display-format section names no span unit and needs no change.

**Handoffs through `sprint`.** Binary `design` sizes source-aware conversion
for REPL presentation; this ruling does not change internal byte spans.
`qa` reassesses the invalidated location claim and allocates non-ASCII evidence;
`test` reassesses its existing claims and supplies the missing checks, including
the zero-based start, exclusive end and scalar-value unit. No implementation
or evidence acceptance is asserted here.

## Q-0063: Pending I/O deadlines — withdrawn as a language question

**Withdrawn — user, 2026-12-16, verbatim:** "Q63: why is this a language feature? wouldn't the program write a race or the platform provide a timeout if bailing out of the io was a requirement?"
Authority: [Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions),
entry “Q-0063 withdrawn”, and the question's Verdict, both opened before
transcription and deletion.

No new language rule is introduced. A deadline on pending I/O belongs to the
program (for example, `race` against a timer) or to a platform operation.
Existing composition is described in [§10.12.8–§10.12.10](10-io.md#10128-structured-control-combinators--race--select--timeout);
the separate [§12.7.5 deadlock condition](12-runtime.md#1275-error-message-format)
requires no runnable strand, no pending I/O and no armed timer. The language
and REPL specifications state no default I/O timeout or server mode; no
normative prose or coverage annotation changes are needed.

**Handoff through `sprint`.** Removal of the runtime's default no-progress
timeout is separate implementation work authorized for S130 (user, verbatim:
"yes do this sprint."). Its delivery, evidence and any implementation guidance
belong to the runtime and user-facing owners; this disposition does not assert
that removal is complete.



## Q-0064: Missing entry file keeps the placeholder position

**Closed provisionally — user ruling, 2026-12-16, verbatim:** "Q64: B for now."
Authority opened before transcription: [Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions),
entry Q-0064, and the question's Verdict and alternative B. The ruling is
provisional by its own words, “for now”; it may be raised again.

Normative home: [REPL §5.5](../repl/spec/05-error-presentation.md#55-compiler-stage-diagnostics-name-user-facing-subjects),
referenced by [§5.1](../repl/spec/05-error-presentation.md#51-error-format)
and [§0.5.5](../repl/spec/00-cli-invocation.md#055-error-handling).
A missing entry file retains line 1, column 1 and the empty numeric span
`0..0` under `--run`, `--link` and `--test`. Both the missing-file diagnostic
and the second “the test run stopped…” line under `--test` retain these
placeholders. They name the expected file's start rather than an existing
source form. The refusal, missing-file naming and unsuccessful exit remain
unchanged. Every normative delta maps to Q-0064 B; the new position obligation
is marked uncovered, and invalidated section/location annotations retain
their former covering sets. The question file is deleted after transcription.

**Handoffs through `sprint`.** `qa` reassesses the location claims and allocates
evidence for the placeholders in all three batch modes, including both
`--test` lines; `test` supplies that evidence. No behavior change is requested
and no evidence acceptance is asserted. The independent capacity-refusal
position question (Q-0004) remains open.


## Q-0065: `platform` is an illegal source-module name

**Closed — user ruling, 2026-12-16, verbatim:** "platform is an illegal name for a module".
The full verdict records "Q65: platform is an illegal name for a module".
Authority opened before transcription: [Sprint 130 user rulings](../sprints/archive/sprint-130.md#user-rulings-on-open-questions),
entry Q-0065, and Q-0065's Verdict. The question file is deleted under its
lifecycle after transcription; its alternatives were not selected.

Normative home: [§8.1.2](08-modules.md#812-no-inline-module-declaration),
with references in [§5 binder positions](05-definitions.md),
[§2.9](02-grammar.md#29-reserved-words),
[§8.9.3](08-modules.md#893-platform-modules),
[§8.11](08-modules.md#811-search-paths) and
[REPL §15.2](../repl/spec/15-session-persistence.md#152-session-restore).
Every changed obligation maps to Q-0065 and the dispatched transcription
scope. Coverage for the new name refusal and its changed claims is marked
uncovered; previous covering sets are retained where invalidated.

The exact source-module component `platform` is prohibited, including when
file-derived, top-level, the entry, or a declared child. Refusal occurs when
requested or selected as the entry, not merely because an unused file exists.
The latter follows the existing loading/reachability rules in §8.1.1 and
§8.11.2. The diagnostic identifies the illegal source-module name. Names
such as `platform_x` and `platform-x` remain legal. Native `(platform x)`
still registers synthetic `platform.x`; no source parent named `platform`
is legal, so an ordinary source `platform.x` cannot compete with it.
REPL save/startup failures use the existing §14.5/§15.2.3 rules, including
the save-route exception; no new lock trigger is introduced.

**Reconciliation.** The 2026-11-15 ruling in §8.9.3 protects accepted names
from restrictions introduced to avoid internal encoding collisions. It still
requires distinct internal identities for distinct accepted names. It does
not override this later prohibition. The earlier spec reading that a
file-derived `platform` conformed, including the question's assertion that
`platform/x.cl` could be a valid source module, is superseded. The ruling is
specific to `platform`: it does not decide whether other reserved words are
illegal when derived from files. Their existing binder restrictions remain;
no blanket file-name ban is transcribed.

**Handoffs through `sprint`.** `arch` and binary/frontend `design` reconcile
identity and loading designs; `qa` reassesses the invalidated claims and
allocates entry, top-level and child refusal, both load orders, unused-file
and legal-prefix controls, and REPL save/startup evidence; `test` supplies
that evidence. Other reserved words' file-derived status remains undecided
by this ruling and is returned to the coordinator if it needs a decision.
No implementation or evidence acceptance is asserted here.

## Q-0091 and Q-0096: Generated names

**Closed — user ruling, 2026-12-22,
verbatim:** "D", one answer to both questions. `x#` is legal only in a template
directly in a macro's body, and gives one name for each `x#` of each written
template in each macro call. No form of symbol text is reserved for generated
names.

[Tested+Neg tests/spec_09_macros::s130_hy1_generated_name_outside_a_macro_body_is_refused, tests/spec_09_macros::s130_hy1_recursive_macro_keeps_each_accumulator, tests/spec_09_macros::s130_hy2_built_symbols_keep_their_text — each of the three statements; the cells of every rule are at [§9.8.1](09-macros.md#981-auto-gensym)]
