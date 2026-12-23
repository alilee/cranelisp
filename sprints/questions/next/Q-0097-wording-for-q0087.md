---
id: Q-0097
title: Approve the specification wording for Q-0087, and two details it leaves open?
status: open
owner: sprint
sprint: 130
raised: 2026-12-18
checkpoint: cacc2f7a plus Sprint 130 working tree; wording drafted by `spec`, not written
record: "[Q-0087's ruling](../ruled/Q-0087-rules-for-an-inline-module-entered-again.md)"
blocks: the specification text for Q-0087; the build of the typed inline module follows the ruling and does not wait for it
---

# Approve the specification wording for Q-0087, and two details it leaves open?

## Situation

Your ruling on Q-0087: a typed or file-read `(mod jj …)` acts exactly as if
`jj.cl` were replaced with its forms and saved. `spec` has drafted the seven
text changes this needs, below. Nothing is written until you approve.

## Complication

The ruling leaves two details open.

## Alternatives

### A — what text goes into `jj.cl`

- **A1, the body as written**, comments and spacing included.
- **A2, formatted** as source text, as §8.2.2 allows today; comments in the
  body may be lost.

### B — two bodies for one module in one file

```text
p.cl:  (mod jj (defn c [] 3))
       (mod jj (defn c [] 4))
```

- **B1, nothing is written**: the duplicate is refused, and `p.cl` and `jj.cl`
  are left as they were.
- **B2, the files may already have changed** when the duplicate is reported.

## What the newest build does

Run by `sprint` on 2026-12-22: it already does A1 and B1.

- A typed body with a comment and odd spacing is in `jj.cl` byte for byte.
- The file with two bodies is refused: "duplicate definition: 'user.jj' has two
  inline `mod` bodies; no file is written". `jj.cl` was not made.

The wording below said "formatted" and was silent about the duplicate. It is
corrected to state A1 and B1.

## Recommendation

A1 and B1, recommended by `sprint`. A1 keeps what you wrote. B1 because there
is no single body to write, and an error in your own file should not move
your text.

## Trade-offs

| | A1 | A2 | B1 | B2 |
|---|---|---|---|---|
| For users | Comments kept | Comments may be lost | Files untouched | Files changed by a refused file |
| Compiler work | None: built | Change what is built | None: built | Change what is built |
| Fits this sprint | Yes | Yes | Yes | Yes |

## Further detail: the seven changes

Each is the exact old text and the exact new text, with its change of meaning.

## 1. Inline extraction and replacement

Location: `spec/08-modules.md` §8.2.2.

Old:

```text
Declares `test` as a submodule and provides its body inline. On first compilation, the implementation MUST:

1. Create the submodule backing file (`{parent_dir}/{stem}/{name}.cl`) containing the inline body, formatted as source text. Create the directory if needed.
2. Rewrite the parent file, replacing `(mod name form1 form2 ...)` with `(mod name)`.
3. Proceed with standard file-based module loading for the new submodule file.

After extraction, the submodule is indistinguishable from one created manually. The inline form is a **one-time creation syntax** — subsequent compilations use the extracted file. Re-entering the inline form overwrites the extracted file.

In the REPL, an inline `(mod name ...)` writes the backing file and loads the submodule via the standard file-based path.
```

New:

```text
Declares `test` as a submodule and provides its body inline. When an inline `mod` or `mod-` form is read from a file or entered at the REPL, the implementation MUST:

1. Write the inline body exactly as written, including its comments and spacing, to the submodule backing file (`{parent_dir}/{stem}/{name}.cl`), replacing any existing contents. Create the directory if needed.
2. Replace the inline declaration with `(mod name)` or `(mod- name)`, respectively, in the parent file, or in the parent's persisted source for REPL input.
3. Proceed with standard file-based module loading for the submodule file.

Extraction is not conditional on the submodule compiling successfully: the extracted body and the parent's bodyless declaration remain in their files if compilation fails. An existing submodule file is overwritten even if its changes have not been loaded or its contents differ only in comments.

In the REPL, entering an inline declaration has the same effect as replacing the submodule's backing file with the inline body and saving it. Recompilation and its consequences follow [REPL §14.2](../repl/spec/14-file-watching.md#142-eager-recompilation), including failure handling (§14.5), structural type changes (§14.8), and subsequent backing-file appearance or deletion (§14.9).

Two inline declarations for the same submodule in one file are a duplicate-definition error (§5.13), rather than successive replacements. The error MUST be reported before any extraction from that file, so no file is written.
```

Meaning: Extraction applies on every inline entry, overwrites the whole child file before compilation success is known, preserves declaration privacy, and routes REPL replacement through the existing save rules; duplicate bodies in a file are errors.

Authority: Q-0087 opening statement and responses 1–6; Q-0086 B. Existing `mod-` syntax and privacy remain unchanged. The body is kept as written under A1, and nothing is written for a duplicate under B1; both sentences change if you choose A2 or B2.

### 2. Incremental-turn scope

Location: `repl/spec/14-file-watching.md` §14.2.

Old:

```text
An incremental REPL turn does not rebuild its module: it adds to, or replaces
within, the module's current namespace (§15.6, §18).
```

New:

```text
An incremental REPL turn does not rebuild its module: it adds to, or replaces
within, the module's current namespace (§15.6, §18). An inline submodule
declaration instead replaces the submodule's backing file and follows this
section's save path (language §8.2.2).
```

Meaning: Distinguishes incremental edits from an inline declaration that initiates a file replacement and rebuild.

Authority: Q-0087 opening statement; sprint’s recorded save-path reading.

### 3. Hand-written text during regeneration

Location: `repl/spec/15-session-persistence.md` §15.4 rule 5.

Old:

```text
A save MUST change only the form added, changed or removed; all other hand-written text MUST remain byte-identical, including comments, whitespace, formatting and the order of existing forms.
```

New:

```text
Except for inline submodule extraction and backing-file replacement (language §8.2.2), a save MUST change only the form added, changed or removed; all other hand-written text MUST remain byte-identical, including comments, whitespace, formatting and the order of existing forms.
```

Meaning: Whole-child-file replacement does not preserve the displaced child file’s comments or other hand-written text; ordinary saves retain their existing protection.

Authority: Q-0087 response 4; Q-0086 B.

### 4. Extraction when loading a file

Location: `repl/spec/15-session-persistence.md` §15.4.

Old:

```text
Files that are only loaded MUST NOT
be rewritten.
```

New:

```text
Files that are only loaded MUST NOT
be rewritten except for inline submodule extraction under language §8.2.2.
```

Meaning: Allows the parent rewrite and child-file replacement required when loading a file containing an inline body.

Authority: Q-0087 response 6; Q-0086 B; language §8.2.2’s existing extraction requirement.

### 5. Persistence versus module-file replacement

Location: `repl/spec/15-session-persistence.md` §15.6.

Old:

```text
A rejected redefinition MUST NOT change the regenerated source.
```

New:

```text
A rejected redefinition MUST NOT change the regenerated source. An inline
submodule declaration is a backing-file replacement governed by language
§8.2.2 and §14.2, not an in-place redefinition under this section.
```

Meaning: A failing inline replacement keeps the newly written child source instead of invoking the rejected-redefinition guarantee.

Authority: Q-0087 opening statement and response 2; sprint’s recorded save-path reading.

### 6. Visibility through saved-source reload

Location: `repl/spec/15-session-persistence.md` §15.6.

Old:

```text
The visibility
may instead change when externally changed persisted source is loaded at reload
or restart; introducing a new canonical name is the live-session alternative.
```

New:

```text
The visibility
may instead change when changed persisted source is loaded at reload
or restart; introducing a new canonical name is the live-session alternative.
```

Meaning: Saved-source reload includes a child file replaced by an inline declaration, as well as an external edit; live callable redefinition remains unchanged.

Authority: Q-0087 opening statement: exactly the effect of replacing the module file; existing §18.1 already permits persisted-source reload.

### 7. Scope of guarded redefinition

Location: `repl/spec/18-redefinition.md` §18 opening, governing §18.1 as well.

Old:

```text
The compiler MUST fully check a proposed replacement before changing live
state.
```

New:

```text
An inline submodule declaration replaces the submodule's backing file under
language §8.2.2 and follows §14.2's save path, including §14.5 on failure;
it is not a live redefinition governed by this section.

For a live redefinition, the compiler MUST fully check a proposed replacement
before changing live state.
```

Meaning: Excludes whole-module file replacement from §18’s atomic-rejection and callable caller-blocking rules, including §18.1.

Authority: Q-0087 opening statement and responses 1–2; sprint’s recorded save-path reading.

### Existing save rules retained

- REPL §14.2 steps 2–4 already define rebuilding from the saved source, removing omitted definitions, and cascading to dependents, including qualified callers. Hunk 2 provides the connection; these steps need no replacement wording.
- REPL §14.5 already defines failed-module state, the session lock, the save-route exception, and lock release. It also refuses code turns while locked. No new permission to enter an inline replacement while locked is drafted.
- REPL §14.8 already defines structural nominal-type changes requiring restart. Inline replacement uses the same rule; it does not acquire a type-layout exception.
- REPL §14.9 already defines what happens when a backing file appears, is missing, or cannot be opened. Replacing the child file explicitly is distinct from regenerating retained session state; no general relaxation of §14.9’s byte-retention rules is drafted.
- REPL §18.1’s callable-type and caller-blocking rules remain unchanged for live callable redefinition. Hunk 7 scopes the section so definitions rebuilt from the replaced module file use the save route.


## Verdict

Open.
