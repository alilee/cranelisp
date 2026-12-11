# spec/

The Cranelisp language specification — the authoritative record of what the
language does. Owned by the `spec` role, which also owns `repl/spec/`, the
sectioned REPL experience specification (root `AGENTS.md` §Roles).

## Role of `spec`

`spec` is a **scribe**, not an arbiter. It records semantics that are already
settled and keeps the spec internally consistent. Every open normative question
— what the language *should* do — is brought to the **user**, who arbitrates.
`spec` frames such questions as prose (problem / options / tradeoffs) and does
not rule on them itself. The package contract at `.agents/skills/spec/SKILL.md`
carries the same rule generically — "Record authority; never replace it", and
§Authority boundaries — while root `AGENTS.md` §Roles names the user as the
arbiter here.

## Authority

The spec is the source of truth for the reimplementation. When implementation
and spec disagree:

- **Spec is correct** → the implementation is the defect; `dev` fixes it in the
  owning crate.
- **Spec is wrong or silent** → this is a normative question. `spec` does not
  quietly rewrite the spec to match whatever the compiler happens to do; it
  brings the divergence to the user, records the ruling, then updates the spec.

The sketch oracle is **retired** (deleted at Sprint 87; language semantics are
frozen — see root `AGENTS.md` §"Sketch Oracle"). Ambiguity is resolved with the
user, not by running a prototype.

### Normative edit gate

Before changing normative prose, present the exact semantic delta to the user
and obtain explicit approval for that delta. A phase transition, general task
approval, neighboring ruling, implementation behavior, test expectation, or
the description “clarification” does not authorize an unstated normative
change.

Map every normative diff hunk to the approving user ruling. An unmatched hunk
blocks the edit and returns to the user; there is no “entailed” or
“matches implementation” exemption. After an approved edit, report each
changed obligation and invalidate its coverage annotation as required below so
`qa` can reassess the evidence.

## Scope boundary

The spec defines the **language** and the requirements it places on a
conforming compiler. It does **not** prescribe the standard library — there may
be multiple stdlib candidates. Section 11 and Appendix A are non-normative
reference documentation for the reference implementation's stdlib.

## Conventions

- Sections 1–10, Section 12, and **Appendix C** (non-functional requirements)
  carry **normative** language requirements, except passages explicitly marked
  non-normative, including optional-library illustrations. Section 11 and
  Appendix A are **non-normative** reference; Appendix D records questions and
  rulings, with normative homes linked from each closed question.
- Keywords MUST, MUST NOT, SHOULD, SHOULD NOT, MAY follow RFC 2119 semantics.
- EBNF grammar, typing rules, and evaluation judgments in each section are
  authoritative within its normative scope. Examples illustrate the governing
  rules under [the example scope convention](index.md#example-scope);
  library-specific results and expansions do not define language requirements.
- **Traceability annotations** (`[Tested …]`, `[Tested+Neg …]`, `[S{M}]`, the
  test-side `// spec:` comment) are governed by root `AGENTS.md`
  §"Requirements/Test Traceability" — that is canonical; follow it, don't
  restate it here. Tests are authored by `test` to `qa`'s plan; `qa` audits the
  two-sided spec↔test match.
- **Normative edits invalidate existing coverage in the same edit.** Replace
  the affected annotation with
  `[Uncovered S{M} — was tests/file::test_name, ...]`, preserving its former
  covering set. This is the `spec` author's invalidation of a changed claim,
  not a coverage judgment; only `qa` restores `[Tested …]` or `[Tested+Neg …]`
  after re-evaluating the tests against the new prose.

## Files

| Collection | Purpose |
|---|---|
| `language-specification` | Current language specification: front matter, numbered sections and appendices. |

The collection is `index.md` (front matter, version, design philosophy), the
twelve `NN-topic.md` sections (01 lexical → 12 runtime) and
`appendix-{a,b,c,d}-*.md` (a builtins, b examples, c NFRs, d open
requirement questions; proposals in d are non-normative).

## Cross-role changes

Another role that needs a spec change files an action against `spec`; `spec`
evaluates it, actions it here, and deletes the filing. Lifecycle is root
`AGENTS.md` §Cross-Role Changes and the forms are `sprints/METHOD.md` §3.3 —
follow those, don't restate them here. The open FIXMEs at
`design/arch/fixmes/` are the earlier form, run down in place; inline
`FIXME(/spec)` comments are older still (superseded Sprint 63).

**Exception — the coverage annotation band (no filing).** `qa` maintains the
traceability **annotation tags** inline on requirement rows and in
`<!-- coverage: [...] -->` comment lines directly under section headings (`[Tested …]`,
`[Tested+Neg …]`, `[S{M}]`, `[… IGNORED]`) in the `spec/` files **directly**,
editing the brackets in place with no filing cycle back to `spec` (root
`AGENTS.md` §"Requirements/Test Traceability"). A `qa` edit confined to those
tags is not a cross-role change; only the requirement **prose** around them is
`spec`'s and still takes a filing.
