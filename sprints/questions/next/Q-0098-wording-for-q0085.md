---
id: Q-0098
title: Approve spec's wording for your Q-0085 ruling (C)?
status: open
owner: sprint
sprint: 130
raised: 2026-12-18
checkpoint: cacc2f7a plus Sprint 130 working tree; nothing written; drafted by `spec`
record: "[Q-0085](../ruled/Q-0085-templates-that-name-the-modules-own-functions.md)"
blocks: `spec` writing the text; the prompt's refusal (section 34) is built against it
---

# Approve spec's wording for your Q-0085 ruling (C)?

## Situation

You ruled Q-0085 "C": the June 2026 rule stands. `spec` searched the language
and REPL specifications and drafted fifteen changes, given in full below. The
normative edit gate requires your approval of the exact text before `spec`
writes it.

## What the changes do

- **The ban is stated once, by what it covers:** code that *runs while a macro
  expands* may use functions of modules typechecked before the macro's module,
  and macros, its own module's included. It may not use its own module's
  functions, constructors, field accessors or trait methods, in a file or at
  the prompt, even when an earlier prompt input compiled them (changes 3, 5,
  11, 15).
- **Code a macro produces is free:** generated calls may name any function of
  the module, under the ordinary order rules. Today's §9.3.4 forbids even that,
  though the compiler allows it; Q-0085 said "only the text is wrong" (changes
  1, 4, 5, 7, 12, 14).
- **Where the refusal happens:** at the `defmacro`, naming the macro and the
  function it may not use, not at a later call (changes 8, 11).
- **Contradictions removed:** §5.5 ("all functions and macros defined before
  them"), §9.12's claim that pass order alone enforces the ban (false at the
  prompt), and the old two-pass model in §11.3 (changes 1, 9, 13).
- **Wording only:** `def` (change 2), §9.12.1 and §18.4's caller edges (10, 15).

The exact error text is left open, as elsewhere in the specification.

## What the newest build does

Run by `sprint` on 2026-12-22, and it agrees with the text:

- With `(defn h [] 1)` entered first, a macro that calls `(h)` while it expands
  is refused at its `defmacro`: "macro `m`: undefined variable: h — macro
  expansion may not reference same-module non-macro definitions".
- A macro that *produces* `(h)` is accepted, at the prompt and in a file.

**One known gap:** the text lets a macro's body use an earlier macro of its
module (change 4). The specification already says so, and the compiler refuses
it. That is a recorded defect with a failing test, not a change made here.

## Recommendation

Approve all fifteen, recommended by `sprint`. They state your ruling and the
generated-code rule Q-0085 put beside it, and add no mechanism.

## The fifteen changes

1. **[spec/05-definitions.md §5.5](../../../spec/05-definitions.md)**

   **Old:**
   > Macro bodies are compiled with Cranelift and executed via JIT during expansion. They have access to the full language, including all functions and macros defined before them.

   **New:**
   > Macro bodies are compiled with Cranelift and executed via JIT during expansion. Their expansion-time references are restricted by §9.3.4: functions must belong to modules typechecked before the macro’s defining module; macros must already be available, including earlier macros of its own module. Code a macro produces may call same-module functions under the ordinary definition-order rules.

   **Semantic delta:** Removes permission to execute earlier same-module functions and explicitly preserves calls in generated code.

2. **[spec/05-definitions.md §5.7](../../../spec/05-definitions.md)**

   **Old:**
   > `def` is a library macro, not a built-in special form. It expands to a `begin` containing a zero-argument function definition and a zero-argument macro that calls it.

   **New:**
   > `def` is a library macro, not a built-in special form. It expands to a `begin` containing a zero-argument function definition and a zero-argument macro that produces a call to that function.

   **Semantic delta:** Clarifies that the generated macro emits the backing-function call rather than executing it during expansion.

3. **[spec/05-definitions.md §5.13.2](../../../spec/05-definitions.md)** — replace these two sentences only.

   **Old:**
   > Macro **expansion** may reference dependency-module definitions and same-module macros, never same-module non-macro definitions (§9.3.4). This is the same rule in the REPL and in batch — there is no REPL-vs-batch macro-availability divergence.

   **New:**
   > References evaluated while executing a macro body may name dependency-module definitions and available macros, including earlier same-module macros, but MUST NOT name same-module non-macro definitions (§9.3.4). This restriction applies equally in files and at the prompt, even when an earlier REPL input compiled the non-macro definition. Code produced by a macro follows the ordinary non-macro definition-order rules, including forward references within a compilation cluster.

   **Semantic delta:** Limits the ban to expansion-time execution and closes the earlier-prompt-definition exception.

4. **[spec/09-macros.md §9.2.5](../../../spec/09-macros.md)** — replace the expansion-time calls bullet.

   **Old:**
   > Calls, *at expansion time*, to functions defined in **dependency modules** (modules typechecked before the macro's defining module) and to **macros** defined earlier in the same module. A macro body MUST NOT call a same-module non-macro function at expansion time — same-module `defn`/`def`/`const` definitions are processed after macro expansion (§9.12) and do not exist when the macro expands; such a helper MUST live in a dependency module (see §8.10.3, §8.12.2, §9.3.4)

   **New:**
   > Calls, at expansion time, to functions in dependency modules and use of available macros, including earlier macros of the same module, subject to §9.3.4. The restriction concerns execution of the macro body, not calls in code it produces.

   **Semantic delta:** Removes the misleading classification of `def` and `const` as non-macro definitions and defers the precise restriction to its owning section.

5. **[spec/09-macros.md §9.3.4](../../../spec/09-macros.md)** — replace the paragraph beginning “A macro template’s free references”.

   **Old:**
   > **A macro template's free references may name only:** (a) definitions in modules that are **dependencies** of the macro's defining module — i.e. modules typechecked before it (the compiler typechecks-and-compiles such a dependency just-in-time when an expansion first needs it; per §8.5.4 lazy loading); and (b) **macros**, including macros defined earlier in the same module (macros are the compile-time layer and depend only on prior modules). **Such template references MUST NOT name a same-module non-macro definition** (a `defn`, `def`, `const`, `deftype` constructor, or trait method defined in the same module). Such definitions are processed *after* macro expansion (see the three-pass model, §9.12) and do not exist when the macro expands; a macro that needs a helper MUST place that helper in a dependency module, or inline the logic into the macro body.

   **New:**
   > **References evaluated while executing a macro body may name only:** (a) definitions in dependency modules — modules typechecked before the macro’s defining module, with required dependencies typechecked and compiled on demand under §8.5.4; and (b) available macros, including macros defined earlier in the same module. Such execution MUST NOT reference a same-module non-macro definition, including a function, constructor, field accessor or trait method. This applies regardless of source order and even when an earlier REPL input compiled that definition. A required helper must live in a dependency module or have its logic inlined into the macro body.
   >
   > **Code a macro produces may reference same-module non-macro definitions.** Its function calls follow the ordinary definition-order rules (§5.13), including forward references within the same compilation cluster. References evaluated by unquote or unquote-splicing while constructing that code remain subject to the expansion-time restriction above. Macro uses remain subject to defmacro-before-use; binding context and visibility remain governed by §9.8 and this section.

   **Semantic delta:** Makes expansion-time execution the boundary of the ban; permits generated calls without weakening macro availability, hygiene or access checks.

6. **[spec/09-macros.md §9.3.4](../../../spec/09-macros.md)** — consequential terminology repair.

   **Old:**
   > the template-reference restriction above does not move an argument's references into the macro's dependency scope.

   **New:**
   > the expansion-time restriction above does not move an argument’s references into the macro’s dependency scope.

   **Semantic delta:** Stops describing the execution restriction as a restriction on all template references.

7. **[spec/09-macros.md §9.8](../../../spec/09-macros.md)**

   **Old:**
   > Template binding identity does not convey private access or relax macro availability: §9.3.4 still governs both.

   **New:**
   > Template binding identity does not convey private access or relax macro availability: §9.3.4 still governs both. Binding a generated reference to a same-module function does not execute that function during expansion; §9.3.4 distinguishes expansion-time execution from calls in generated code.

   **Semantic delta:** Makes defining-context binding compatible with generated references to the defining module’s functions.

8. **[spec/09-macros.md §9.9.3](../../../spec/09-macros.md)** — insert after the opening paragraph.

   **Old:** No corresponding refusal paragraph.

   **New:**
   > A macro body that violates §9.3.4’s same-module non-macro restriction MUST be refused at its `defmacro` compilation checkpoint, in a file or at the prompt. The diagnostic MUST identify the macro and the unavailable same-module definition and explain that the definition cannot be used during macro expansion. This is a compile-time refusal of the macro definition, not a runtime failure of a later invocation. REPL error presentation follows REPL §5.

   **Semantic delta:** Specifies when and where refusal occurs and what it explains, using the existing checkpoint and diagnostic framework.

   Illustrative message, **without prescribing exact punctuation or a new category**:
   ```text
   … at <defmacro location>: macro user/m cannot use user/h during macro expansion: h is a non-macro definition of the same module
   ```

9. **[spec/09-macros.md §9.12](../../../spec/09-macros.md)**

   **Old:**
   > Because Pass 1 runs before Passes 2–3, the module's own non-macro definitions do not yet exist when a macro expands — this is **why** a macro's expansion cannot reference a same-module non-macro definition (§9.3.4): the restriction is a structural consequence of the pass order, not a separate rule the compiler must police.

   **New:**
   > Pass 1 precedes registration and checking of the module’s non-macro definitions in Passes 2–3. A macro body therefore MUST NOT use those definitions during expansion (§9.3.4), including when an earlier REPL input compiled them. Code the macro produces is processed in the later passes and may reference them under §5.13. This three-pass order also applies when compiling source after a cache miss.

   **Semantic delta:** Preserves the three-pass order, removes the false claim that pass order alone enforces the REPL ban, and separates generated code.

10. **[spec/09-macros.md §9.12.1](../../../spec/09-macros.md)**

    **Old:**
    > Macro invocations create no stable runtime caller edge; ordinary calls and value uses inside the macro clause body remain ordinary stored `callees`.

    **New:**
    > Macro invocations create no stable runtime caller edge; ordinary calls and value uses inside the macro clause body that are permitted by §9.3.4 remain ordinary stored `callees`.

    **Semantic delta:** Caller-edge recording does not authorize forbidden same-module dependencies.

11. **[spec/09-macros.md §9.13](../../../spec/09-macros.md)** — append to the first bullet.

    **Old:**
    > A successful `defmacro` checkpoint at the REPL compiles and registers the macro immediately. All subsequent input is expanded through the updated macro environment. A later failure in the same input does not remove that macro; a failed checkpoint leaves no partial macro attempt (§9.12.1).

    **New:**
    > A successful `defmacro` checkpoint at the REPL compiles and registers the macro immediately. All subsequent input is expanded through the updated macro environment. A later failure in the same input does not remove that macro; a failed checkpoint leaves no partial macro attempt (§9.12.1). A macro body that uses a same-module non-macro definition during expansion is refused at this checkpoint under §9.3.4 and §9.9.3, even if an earlier input compiled that definition.

    **Semantic delta:** Makes the prompt’s acceptance boundary explicit at definition time.

12. **[spec/09-macros.md §9.14, item 2](../../../spec/09-macros.md)**

    **Old:**
    > **Define-before-use for macros (both REPL and batch)**: A macro must be defined before it is used in source order. A macro's expansion may reference dependency-module definitions and same-module macros, but not same-module non-macro definitions (see §9.3.4, §9.12).

    **New:**
    > **Define-before-use for macros (both REPL and batch)**: A macro must be defined before it is used in source order. While executing its body, it may use dependency-module definitions and available macros, including earlier same-module macros, but not same-module non-macro definitions. Code it produces follows the ordinary definition-order rules (§9.3.4, §9.12).

    **Semantic delta:** Removes the summary’s blanket prohibition on generated references.

13. **[spec/11-stdlib.md §11.3](../../../spec/11-stdlib.md)** — non-normative; replace the section body.

    **Old:**
    > A standard library that provides macros must be compiled with care because macro definitions and the types they operate on form a circular dependency. The two-pass bootstrapping order resolves this:
    >
    > 1. **Pass 1 — Type registration**: All `deftype` forms in the module are scanned and registered in the type checker. This makes constructors and auto-generated field accessors available to macro bodies compiled in Pass 2.
    >
    > 2. **Pass 2 — Sequential compilation**: Forms are processed in source order:
    >    - `deftype` forms are skipped (already registered).
    >    - `defmacro` forms are compiled (with expansion of any earlier macros in their bodies) and immediately registered in the macro environment. Each macro is available to all subsequent forms in the same file.
    >    - All other forms are macro-expanded, built into AST, type-checked, and compiled.
    >
    > This ordering means a `defmacro` form can reference:
    > - Any type or constructor from the same file (registered in Pass 1).
    > - Any function or macro defined earlier in the same file.
    >
    > Forward references to macros are not supported — a macro must appear before the code that uses it.

    **New:**
    > Library modules follow the three-pass bootstrapping order in §9.12. A helper function or constructor used while a macro executes must belong to a dependency module typechecked before the macro’s module; placing it earlier in the same file does not make it available. Earlier same-module macros are available after their successful checkpoints. Code a macro produces may call same-module functions under the ordinary definition-order rules (§9.3.4, §5.13).

    **Semantic delta:** Removes the contradictory same-file type-registration and sequential-function-compilation model.

14. **[spec/appendix-d-open-questions.md, S125-Q4](../../../spec/appendix-d-open-questions.md)** — explanatory record, leaving the quoted verdict untouched.

    **Old:**
    > The existing prohibition on same-module non-macro expansion references stands.

    **New:**
    > The existing prohibition on same-module non-macro references evaluated while executing a macro body stands (§9.3.4); it does not prohibit calls in code the macro produces.

    **Semantic delta:** Prevents the ruling summary from perpetuating the broader, incorrect ban.

15. **[repl/spec/18-redefinition.md §18.4](../../../repl/spec/18-redefinition.md)**

    **Old:**
    > Calls and first-class value uses **inside a macro clause body** are ordinary stored `callees`. They participate in §18.2 when an ordinary callable they use is proposed with a new language type. Only the source-level invocation of the macro disappears at expansion and creates no durable macro-use edge.

    **New:**
    > Calls and first-class value uses **inside a macro clause body**, where permitted by language §9.3.4, are ordinary stored `callees`. They participate in §18.2 when an ordinary callable they use is proposed with a new language type. This does not permit expansion-time use of a same-module non-macro definition, even one compiled by an earlier prompt input; the proposed `defmacro` is refused at its checkpoint under language §9.9.3. Only the source-level invocation of the macro disappears at expansion and creates no durable macro-use edge.

    **Semantic delta:** Keeps dependency tracking while explicitly excluding the prompt’s forbidden same-module helper case.

## Verdict

Open.
