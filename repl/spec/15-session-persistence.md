> [REPL specification index](index.md)

## 15. REPL Session Persistence
<!-- coverage: [Tested+Neg tests/repl_watch::s130_wf1_definition, tests/repl_watch::s130_wf1_definitions, tests/repl_watch::s130_wf1_declaration, tests/repl_watch::s130_wf1_declarations, tests/repl_watch::s130_wf1_both, tests/repl_watch::s130_wf1_other_module, tests/repl_watch::s130_wf1_good_save_control, tests/repl_watch::s130_wf2_retries_each_turn_and_saves_every_pending_definition, tests/repl_watch::s130_rl1_file_authority_control — the subsections as annotated] -->

### 15.1 Source Regeneration
<!-- coverage: [Tested tests/repl_persist::s124_save_after_user_parametric_product_construction, tests/repl_persist::s124_save_after_seeded_pair_construction, tests/repl_persist::s124_save_after_function_body_pair_construction, tests/repl_persist::s124_save_after_named_parametric_constructor_control, tests/repl_persist::s124_save_after_seeded_some_control — after a value of a parametric product type, a parametric type with named constructors or a seeded type is constructed, a later definition is saved without a warning and a cold restart evaluates it; Tested+Neg tests/repl_watch::s130_wf1_definition, tests/repl_watch::s130_wf1_definitions, tests/repl_watch::s130_wf1_declaration, tests/repl_watch::s130_wf1_declarations, tests/repl_watch::s130_wf1_both, tests/repl_watch::s130_wf1_other_module, tests/repl_watch::s130_wf1_good_save_control, tests/repl_watch::s130_wf2_retries_each_turn_and_saves_every_pending_definition] [Tested tests/repl_persist::persist_user_cl_is_created_with_definition_after_session] [Tested+Neg tests/repl_persist::persist_import_omitted_by_save_is_not_in_scope_or_rewritten, tests/repl_persist::persist_import_kept_by_save_stays_in_scope_and_is_written_once_control — after a reload whose saved source omits an `import`, regeneration does not write it back; a kept import is written once] -->

The REPL MUST persist interactive definitions to disk by maintaining a backing `.cl` file for the entry module (e.g. `user.cl`). When the user enters a definition that compiles successfully:

1. The definition MUST be compiled and installed in the session. [R4 S52]
2. The entry module's backing `.cl` file MUST be **regenerated** atomically from the module's current state. The regeneration is performed by the REPL after eval — it is not part of the compilation or `.o` caching pipeline. [R4 S52] [Tested tests/repl_persist::watch_idle_readable_save_survives_the_next_definition, tests/repl_persist::watch_startup_save_is_loaded_and_later_definitions_reach_the_file, src/session_v4/persistence_tests.rs::regeneration_keeps_an_unseen_save — the module's current state includes a save the session has not yet loaded: a save at an idle prompt or during startup is reloaded before the definition is written, and regeneration refuses to write over a readable recorded file whose state on disk differs] [Tested+Neg tests/repl_persist::persist_save_creating_backing_file_survives_definition, tests/repl_persist::persist_appearing_bad_backing_file_locks_without_overwrite — a backing file that exists but was never recorded, such as a `user.cl` created after a session started without one, is loaded before the next definition is written, and one that can be read but fails to compile is never overwritten; an unopenable file follows §14.9]

If writing the backing file fails, the accepted definitions and declarations
MUST remain accepted in the session and the turn's ordinary output MUST still
be displayed. The same turn MUST also display a save error on stdout before
the next prompt, including in non-TTY output. The error MUST name the file
and the reason for failure, identify the accepted definitions or declarations
that are not saved, and say that, until saved, a reload from an existing
backing file or a restart loses them. It follows §5's conversation-flow error presentation and §10's
error styling and non-TTY suppression rules. The save error follows the
turn's ordinary output on a separate line. [Tested+Neg tests/repl_watch::s130_wf1_definition, tests/repl_watch::s130_wf1_definitions, tests/repl_watch::s130_wf1_declaration, tests/repl_watch::s130_wf1_declarations, tests/repl_watch::s130_wf1_both, tests/repl_watch::s130_wf1_other_module, tests/repl_watch::s130_wf1_good_save_control, tests/repl_persist::s130_save::wf2_every_modules_failed_save_is_reported]

The unstyled error format is:

```text
Error: failed to save <path>: <reason>; <unsaved>; until saved, a reload from an existing backing file or a restart loses <pronoun>.
```

`<path>` and `<reason>` stand for the actual file path and write-failure
reason. For one accepted definition, `<unsaved>` is `the definition is not
saved`; for one accepted structural declaration, such as an `import`, an
`export` or a `mod`, it is `the declaration is not saved`. `<pronoun>` is `it`.
For several accepted forms affected by the failed write, use `the definitions
are not saved`, `the declarations are not saved`, or `the definitions and
declarations are not saved`, according to their kinds, with `<pronoun>` equal
to `them`. The error covers every such accepted form, including those accepted
before a later form in the turn fails. [Tested+Neg tests/repl_watch::s130_wf1_definition, tests/repl_watch::s130_wf1_definitions, tests/repl_watch::s130_wf1_declaration, tests/repl_watch::s130_wf1_declarations, tests/repl_watch::s130_wf1_both, tests/repl_watch::s130_wf1_other_module, tests/repl_watch::s130_wf1_good_save_control, tests/repl_persist::s130_part_p::s130_part_p_late_st1_two_and_three_save_errors_do_not_panic, src/session_v4/save_error_tests.rs::a_begin_that_stops_owes_the_save_of_what_it_installed — each wording; the forms before a later failure by unit]

The REPL MUST retry a failed write after each prompt turn until it succeeds,
including an expression or a turn refused while locked. The retry MUST occur
before any reload caused by another module's save. Each failed attempt MUST
display the save error above. [Tested+Neg tests/repl_watch::s130_wf2_retries_each_turn_and_saves_every_pending_definition, tests/repl_watch::s130_wf2_locked_turn_retries_pending_write, src/session_v4/patched_save_tests.rs::every_turn_tries_what_is_owed]

This is a file-write error, not a refusal of the accepted forms. A reload,
including dependent recompilation triggered by another module's save, chooses
its source under §14.2; a dependent with no backing file retains its session
text. A successful retry saves the accepted forms before the reload reads the file;
if the retry still fails, an existing backing file still governs the reload.
A restart restores only saved source (§15.2). [Tested+Neg tests/repl_watch::s130_xm2_definition_failed_save_no_file, tests/repl_watch::s130_xm2_compatible_edit_keeps_failed_save_definition, tests/repl_watch::s130_rl1_file_authority_control, tests/s130_save_recovery::v1_program_intermediate_save_survives_dependency_failure — a failed save beside a reload, with and without a file]

After a successful write, the regenerated source file MUST be valid,
parseable Cranelisp source — loading it through the normal module graph
pipeline MUST reproduce the same session state, subject to §15.4's template
qualification. [Tested tests/repl_persist::s130_save::sv8_twenty_mixed_turns_have_one_repeatable_saved_text, tests/spec_08_modules::s130_imports::s130_im2_definition_after_refusal_and_restart, tests/repl_persist::s130_reload::s130_rl3_inline_mod_with_file_saves_and_restarts — sampled turns; no cell states the rule over every form]

For a trait-default edit, §18.6's loaded-inheritor admission check applies
before acceptance and persistence; retaining old live method bodies does not
exempt the edit from that check.

Regeneration is subject to §14.9: a readable `user.cl` that appears
mid-session is loaded first; replacement of a missing or unopenable backing
file follows that section's retained-state rule, limits for removed imports
and library files, and recovery rules for modules that never compiled. [Tested tests/repl_persist::persist_appearing_backing_file_loads_before_definition, tests/repl_persist::w4_deleted_file_keeps_definitions_and_recreates_without_asking — the §14.9 rows; Tested+Neg tests/repl_watch::s130_rl5_live_missing_or_unopenable_file_replaced_after_expression, src/session_v4/patched_save_tests.rs::a_file_no_longer_used_stays_deleted — the rule's §14.9 rows]

While the session is locked, readable saved files MUST NOT be regenerated,
except for retries of failed writes. The replacement of missing or unopenable
files from retained session state still occurs under §14.9. [Tested tests/repl_persist::persist_structural_reload_failure_keeps_saved_edit_until_restart, tests/repl_persist::persist_compatible_save_after_structural_reload_failure_releases_the_file, tests/repl_persist::persist_type_error_reload_locks_file_until_a_save_compiles, tests/repl_persist::persist_parse_error_reload_lock_survives_restart_until_a_save_compiles, tests/repl_persist::watch_cascade_failed_importer_locked_until_import_is_fixed, tests/repl_persist::watch_qualified_caller_fails_on_removed_callee_until_it_is_restored, tests/repl_persist::watch_qualified_type_dependent_locked_until_its_module_compiles, tests/repl_persist::persist_mod_definition_keeps_dependency_source_failed_at_startup — §14.8, type-error, parse-error, dependency and dependent-failure causes, and a dependency still failing at restart: the failed module's file, or the entry's, stays as saved after a refused definition; Tested tests/repl_watch::s130_wf2_locked_turn_retries_pending_write, tests/repl_persist::s130_save::rl5_row11b_deleted_waiting_parent_returns_with_declaration — the retry and the replacement while locked] [Tested tests/repl_persist::session_lock_refuses_every_code_turn_outside_the_failed_module, tests/repl_persist::persist_startup_load_failure_locks_session_until_a_save_compiles, tests/repl_persist::watch_unreadable_save_locks_session_and_keeps_its_bytes_until_a_readable_save, tests/repl_persist::watch_idle_unreadable_save_locks_before_the_next_definition_overwrites_it, tests/cli_missing_entry.rs::repl_unreadable_entry_file_locks_session_and_keeps_its_bytes — `user.cl` stays byte-identical while a module it does not depend on fails, while the entry fails at startup, and while it holds unreadable bytes saved mid-session, saved at an idle prompt or present at startup]

A definition entered in the session that fails to compile MUST NOT be written. Its refusal does not prevent a pending retry or a missing or unopenable file's replacement after that turn (§14.9). After a successful write, the backing file reflects the last successfully compiled state; a failed write follows the save-error rule above. [Tested+Neg tests/repl_persist::persist_typecheck_rejected_redefinition_not_written_by_later_regeneration, tests/repl_persist::persist_commit_gate_rejected_redefinition_not_written_by_later_regeneration, tests/repl_persist::persist_failed_import_not_written_to_backing_neg, tests/repl_persist::persist_expression_only_session_leaves_hand_authored_user_cl_untouched — a definition rejected at typecheck or at the commit gate and a failed `import` are not written by a later regeneration, which keeps the prior definition; an expression-only session leaves the file untouched; Tested tests/repl_watch::s130_wf2_retries_each_turn_and_saves_every_pending_definition — the pending retry]

### 15.2 Session Restore
<!-- coverage: [Tested+Neg tests/s130_platform_refusals::pn1_reserved_platform_entry_import_and_nested_child_are_refused, tests/s130_platform_refusals::pn1_reserved_platform_import_save_locks_and_repair_recovers_in_user, tests/repl_persist::retrait_survives_a_restart — the restore rules as annotated] [Tested tests/repl_persist::persist_defn_survives_restart_via_user_cl] [Tested+Neg tests/generated_definition_persistence::s125_ps3_inline_no_ghost_restore, tests/generated_definition_persistence::s125_ps3_inline_module_no_ghost_restore, tests/generated_definition_persistence::s125_ps3_write_failure_no_ghost_restore, tests/repl_persist::s124_refused_save_cached_restart_survives_call_and_next_turn, tests/repl_persist::s124_refused_save_cold_restart_refuses_unsaved_function_control, tests/repl_persist::s124_refused_save_external_edit_restores_only_retained_function_control — a restart restores what the backing file holds and nothing else: after a refused or failed save, a cached restart of the entry or of a module restored on a cache hit, and a cold restart, leave the unsaved definition undefined; after an external edit only the retained definition is restored; the turn after the refused call still evaluates] -->

On REPL startup, the entry module's backing `.cl` file MUST be loaded through the normal module graph pipeline (with cache hit for fast restore). Definitions successfully saved from the previous session MUST survive restart — the user resumes from the saved source. A definition whose save failed is not restored (§15.1). [Tested tests/repl_persist::s130_reload::s130_rl3_inline_mod_with_file_saves_and_restarts, tests/repl_persist::retrait_survives_a_restart, tests/repl_persist::s130_save::sv6_failed_write_keeps_bytes_and_next_save_retries_both — a restart from the saved source; a definition whose save failed and is never retried has no restart leg [S131]]

If the backing file does not exist (first session, or user deleted it), the REPL MUST start with an empty module. [R4 S52]

The source-module name restriction in language
[§8.1.2](../../spec/08-modules.md#812-no-inline-module-declaration) applies at
startup and when saved source is compiled. Selecting `platform.cl` as the
entry, or requesting a source module with a component named `platform` from
saved source, is refused; the diagnostic identifies the illegal source-module
name. Startup failure follows §15.2.3; a failed save follows §14.5, including
its save-route exception. An unused file's presence does not itself trigger
these failures. [Tested+Neg tests/s130_platform_refusals::pn1_reserved_platform_entry_import_and_nested_child_are_refused, tests/s130_platform_refusals::pn1_reserved_platform_import_save_locks_and_repair_recovers_in_user, src/session_v4/reserved_module_tests.rs::an_entry_named_platform_opens_no_session, tests/s130_platform_refusals::pn1_legal_prefixes_and_loaded_platform_remain_usable]

#### 15.2.1 Persistence Authority — Restoration Governs, Redefinition Wins
<!-- coverage: [Tested+Neg tests/repl_watch::s130_rl1_file_authority_control, tests/repl_watch::s130_rl2_file_authority_control, tests/repl_watch::s130_xm2_definition_failed_save_no_file, tests/repl_watch::s130_xm2_compatible_edit_keeps_failed_save_definition] -->

The backing `.cl` file establishes the definitions the session starts with
and the definitions rebuilt on reload (§14.2). Between reloads, accepted
session input governs. The authority model is precise: [Tested+Neg tests/repl_watch::s130_rl1_file_authority_control, tests/repl_watch::s130_rl2_file_authority_control, tests/repl_watch::s130_xm2_definition_failed_save_no_file, tests/repl_watch::s130_xm2_compatible_edit_keeps_failed_save_definition — the reload clause; the start clause by the restarts of §15.2]

1. **Restoration.** On startup the backing file's definitions are loaded and become the session's initial state (§15.2). A directory holding a persisted `user.cl` (+ `.cranelisp-cache`) therefore **resumes the prior session**, not a fresh program. [S113]
2. **Redefinition wins.** Any definition entered in the session **replaces** a restored definition of the same name (§15.6) — just-entered source governs until a reload or restart. On reload, including a cascade from another module, failed writes are retried first under §15.1; an existing backing file then governs under §14.2. A definition still unsaved after the retry is lost or an unsaved replacement reverts to its saved version. Missing or unopenable files are replaced under §14.9; otherwise a dependent with no backing file is recompiled from its retained session text (§14.2 step 4). [Tested+Neg tests/repl_watch::s130_rl1_file_authority_control, tests/repl_watch::s130_rl2_file_authority_control, tests/repl_watch::s130_xm2_definition_failed_save_no_file, tests/repl_watch::s130_xm2_compatible_edit_keeps_failed_save_definition, tests/repl_watch::s130_rl5_live_missing_or_unopenable_file_replaced_after_expression]
3. **Input is session input, not a fresh program.** Both interactive typing and **piped stdin** (`cranelisp < script.cl` run in a directory with a persisted `user.cl`) are evaluated **against the restored definitions**. A script that references a name it does not itself (re)define resolves that name to the **previous session's** binding — the input augments a resumed session, it does not start a clean one. This is the correct behaviour, but it is a **sharp edge** for anyone applying the `--run` mental model (a self-contained program) to a piped REPL session: the same script piped into an empty directory versus a directory carrying prior state can produce different results. Fresh-program semantics are `cranelisp --run script.cl` (§0.2) or a REPL launched in an **empty** working directory. [S113]

#### 15.2.2 Startup Restore Notice
<!-- coverage: [S113] -->

Because a resumed session is not visually distinct from a fresh one, the self-documenting-REPL principle requires the session to **say** it resumed prior state. When startup restores a **non-empty** backing file, the REPL SHOULD emit a single R6-metadata line before the first prompt, naming how much state was restored and from where: [S113]

```
; resumed 7 definitions from user.cl
user>
```

- The count is the number of restored **definitions** (the §15.7 persisted forms), not transient expressions. The count MUST be **singular-aware** — `1 definition`, `N definitions`. [S113]
- The notice MUST be **suppressed when the backing file is absent or empty** — a first session in an empty directory MUST reach the prompt with no extra output, preserving the first-session experience (§6.2) and keeping fresh-directory session transcripts byte-identical. [S113]
- When the entry module fails to compile at startup (§15.2.3), nothing is restored and the notice is not printed. [Tested+Neg src/session_v4/persistence_tests.rs::startup_restore_notice_is_emitted_only_when_the_entry_compiled — unit; an entry failing at startup yields no notice, and a compiling control counts its two definitions. The notice is TTY-only (below), so the piped e2e harness cannot observe it]
- The notice is startup-only chrome (§10.3 metadata role), never persisted and never part of a value/definition response. [S113]

**Rendering.** The restore notice is an R6 dim-metadata line (§10.3), grouped
with the other startup notices, such as the search-index notice and the
`Cranelisp.toml` create notice (§0.5.7). It is **not** part of the startup
banner (§6.2), so the banner stays byte-stable across fresh and resumed
sessions. [S114]

**TTY gate.** The restore notice is interactive chrome for a human at the
prompt, like terminal styling (§10.1) and the line editor (§10.8). It is
emitted **only when stdout/stdin is a TTY**; a **non-TTY session (piped stdin,
harness, batch) MUST NOT emit it**, so restore-mode and fresh-mode
non-interactive transcripts stay byte-identical (§10.5). [S114]

**Count.** The count MUST be the number of definitions that actually restored:
a definition that failed to restore at startup (§15.2.3) is not counted, even
though its source remains in the backing file. [S113/S114]

#### 15.2.3 Startup Load Failure
<!-- coverage: [Tested+Neg tests/repl_persist::persist_startup_load_failure_locks_session_until_a_save_compiles, tests/repl_persist::persist_parse_error_reload_lock_survives_restart_until_a_save_compiles, src/session_v4/patched_save_tests.rs::a_waiting_entry_whose_file_is_gone_opens_empty — the rules as annotated] -->

If a module's saved source fails to compile at startup, whether the entry
module's backing `.cl` file (§15.1) or a file the session loads, the REPL MUST
report the load error and still reach a prompt. The module then stands failed,
and the session is locked (§14.5) until no module stands failed under that
section and §14.9. Section 14.9 governs recovery if its file is later missing
or cannot be opened. There is no repair at the prompt: definitions are refused like every
other code turn, the failing file stays on disk as saved, and the remedy is to
save a version that compiles. [Tested+Neg tests/repl_persist::persist_startup_load_failure_locks_session_until_a_save_compiles, tests/repl_persist::persist_reset_does_not_release_startup_lock, tests/repl_persist::persist_mod_definition_keeps_dependency_source_failed_at_startup, tests/repl_persist::startup_with_ill_typed_project_prelude_names_only_the_prelude — an entry failing at startup reaches a prompt and refuses a call, a same-name definition and an other-name definition, naming `user.cl` and the save remedy, with the file unchanged, until a compiling save; `/reset` does not release the lock; a dependency or prelude failing at startup locks the entry, and its file stays as saved; Tested+Neg tests/s130_save_recovery::v2_deleted_dependency_still_imported, src/session_v4/patched_save_tests.rs::a_waiting_entry_whose_file_is_gone_opens_empty — the file that is later missing] [Tested tests/repl_persist::persist_parse_error_reload_lock_survives_restart_until_a_save_compiles — a parse-failing entry at restart: the error is reported, `(g)` is refused, a definition is rejected, the file is unchanged, and a compiling save releases the lock] [Tested tests/repl_persist::persist_dependency_change_locks_startup_degraded_entry_until_its_save_compiles — an entry failing at startup stays locked when its dependency's save rebuilds it and it fails again: a definition is refused, the file is unchanged, and a compiling save of the entry releases it]

A failure caused by a watched file changing during a session is specified in §14.4–§14.6.

### 15.3 Unified Development Model
<!-- coverage: [Tested tests/repl_persist::persist_external_edit_changing_defn_body_reloads_control] [Tested tests/repl_persist::persist_structural_reload_failure_keeps_saved_edit_until_restart — a structural edit takes effect at restart] -->

This design unifies interactive and file-based development:
- Interactive definitions are source files that happen to be managed by the REPL.
- File watching (§14) applies uniformly — external edits to the backing file MUST be picked up by the watcher and recompiled. An edit that changes the structure of a live nominal type takes effect at restart, not by reload (§14.8).
- The object cache (§14.7) accelerates both imported modules and the user's own work.

### 15.4 Regeneration Integrity
<!-- coverage: [S125 — partial: rules 1, 2 and 4 are banded at each rule; rule 3 has no cell; rule 6 is partial. The authored-entry model: Tested+Neg tests/repl_persist::s125_w7_r1_begin_macro_member_survives_redefinition_and_restarts, tests/repl_persist::s125_w7_r3_begin_member_redefinition_keeps_order, tests/repl_persist::persist_repl_begin_spanning_sections_written_once, tests/repl_persist::s124_1005_a_begin, tests/repl_persist::s125_w7_r5_macro_call_replaces_written_definition_once_and_restarts, tests/repl_persist::s125_w7_r5_macro_before_written_definition_saved_once_and_restarts, tests/repl_persist::s125_w7_r5_macro_call_without_written_definition_control — a REPL `begin` is saved as its members and never as a `begin`; a macro call is saved once and owns what it generates, also when it takes over a written definition; cold and cached restarts hold. Legacy-file `begin` preservation on an unrelated save: Tested tests/repl_persist::s130_save::sv4_file_forms_are_neither_split_nor_dissolved, tests/repl_persist::persist_file_loaded_begin_spanning_sections_written_once. The later `(mod q)` paragraph: see language §8.11.2.1's band. Named residuals: a definition entered into a cache-restored module before its first regeneration, and a continuation resumed inside an expansion (S125 evidence delta §26.3)] -->

The unit of persistence is the **authored entry**, applied identically to
file-loaded and REPL-entered source. Every live definition MUST have exactly
one owning entry:

- A written definition or structural form (for example, `defn`, `deftype`,
  `impl`, or `import`) owns itself. A successful redefinition replaces that
  entry in place (§15.6).
- A macro call owns everything its expansion defines, as one unit. Its products
  MUST NOT be redefined individually. Language
  [§9.6.1](../../spec/09-macros.md#961-redefinition-of-macro-generated-definitions)
  governs identical re-entry (including refusal when a redefined macro would
  drop a previously generated name), editing the call in its file, and reload
  that drops the call and defines a formerly generated name by hand.

A hand-written top-level `begin` entered at the REPL is not an entry: it
dissolves into its members, each a written form or macro-call entry as above.
If a member fails, earlier members that completed successfully MUST stay in
effect, whatever the failure kind, including a module-load failure, a
macro-expansion error, or any other per-member refusal; later members MUST NOT
be processed (language
[§5.13.2](../../spec/05-definitions.md#5132-repl-input-boundary-and-begin-clusters)).
Persistence of retained definitions is governed by [§15.1](#151-source-regeneration).
A hand-written top-level `begin` MUST NOT appear in batch (file) source
(language [§9.6](../../spec/09-macros.md#96-multi-form-expansion-begin)). A `begin`
produced by macro expansion belongs to that macro call's entry. Regeneration
MUST NOT introduce a top-level `begin`. A top-level `begin` already in the
backing file MUST remain byte-identical on an unrelated save, under rule 5
and the 2026-12-17 ruling below.

A multi-module `import` added in the session contributes one entry per module
spec, in its written order. A multi-module `import` already in the backing
file MUST remain as written on an unrelated save. This dissolution concerns
persistence only; it does not change turn checking or all-or-nothing commit.
The existing compilation-cluster and macro-checkpoint rules remain governed by language
[§5.13.2](../../spec/05-definitions.md#5132-repl-input-boundary-and-begin-clusters)
and [§9.12.1](../../spec/09-macros.md#9121-defmacro-compilation-checkpoints).

A child declaration installs no implicit short alias. A later `(mod q)`
after an import of top-level `q` or `q.r` does not retarget that import and
MUST NOT be refused on that account. The child is addressed by its full path
or an explicitly declared alias, in both the session and its saved source.
Language [§8.11.2.1](../../spec/08-modules.md#81121-module-path-ambiguity)
governs module paths. [Tested+Neg tests/repl_persist::s130_child_declared_at_the_prompt_changes_no_path]

The regenerated source file MUST satisfy the following invariants:

1. **Round-trip correctness:** Each authored entry MUST be written exactly once. Loading the regenerated file through the compiler MUST produce the same types, values, and module exports as the interactive session. [Tested tests/repl_persist::persist_bug0220_cache_restored_userfns_survive_repl_edit_regen, tests/repl_persist::persist_cache_restored_declarations_survive_repl_edit_regen, tests/repl_persist::persist_file_loaded_declarations_survive_repl_edit_regen] [Tested tests/repl_persist::persist_reloaded_docstring_edit_of_repl_entered_type_survives_regeneration, tests/repl_persist::persist_reloaded_docstring_edit_of_file_loaded_type_survives_regeneration — after a docstring-only declaration reload]
2. **Authorship ordering:** Entries MUST appear in authored order, subject to rule 4 — file-loaded entries in source order; a REPL turn follows everything already in the file, and a `begin` member takes its position within the `begin`. A redefined entry MUST keep its original position, except that a redefined function MUST move after a macro it newly depends on when that macro follows its original position. Macro availability remains source-ordered (language §9.3.4). Ordinary function forward references do not require dependency ordering; this macro-before-use exception qualifies authorship ordering. [Tested+Neg tests/repl_persist::s124_1005_b_names, tests/repl_persist::s124_1005_b_kinds, tests/repl_persist::s124_1005_b_redefine, tests/repl_persist::s125_w7_r3_begin_member_redefinition_keeps_order, tests/repl_persist::s124_1005_d_macro_dependency_fence, tests/generated_definition_persistence::s125_ps2_append_authored_order, tests/generated_definition_persistence::s125_ps2_macro_dependency_authored_order — REPL turns are saved in entered order across names and kinds; a redefined entry and a redefined `begin` member keep their positions; a function redefined to use a later macro moves after it and a cold restart evaluates it; a turn follows the entries a file already holds. A macro redefined to use a later macro keeps its position]
3. **Symbol qualification preservation:** Each regenerated entry MUST preserve the user's original qualification style. If the user wrote a fully-qualified reference (`core.option/Some`), it MUST remain fully-qualified. If the user wrote a bare name (`Some`) that was resolved via an import, it MUST remain bare. The regenerator MUST NOT rewrite bare names to qualified or vice versa. [Uncovered S122 — no cell]
4. **Session-added structural sections:** For structural forms added in the session only, structural sections MUST appear at the top in this fixed order: (a) platforms — `(declare-platform ...)` forms; (b) submodules — `(mod ...)` declarations; (c) exports — `(export ...)` forms; (d) imports — `(import ...)` forms. An import or export added in the session MUST go with its section at the top even when the backing file has imports below definitions. If that position would change what it, or an import already in the file, refers to, rule 1 requires it to go after the last import instead. Within each session-added section, entries appear in authorship order, with one `import` entry per module spec. New definition entries go at the end of the file. These section-ordering and import-splitting rules MUST NOT reorder or split forms already in the backing file. [S125 — partial: Tested+Neg tests/repl_persist::s124_1005_c_structural_order, tests/repl_persist::s125_w7_r4_import_turns_keep_order_and_forms, tests/repl_persist::s125_w7_r4_platform_turns_keep_order — `mod` before `export` before `import`; imports and platforms in entered order, neither merged nor sorted; one `import` form per module spec; save, restart and save again give a byte-identical file. No cell asserts that platforms precede `mod` or that definitions follow the four sections; Tested src/session_v4/patched_save_tests.rs::a_structural_form_below_definitions_keeps_every_alias, tests/repl_persist::s130_save::sv4_file_forms_are_neither_split_nor_dissolved — imports below a definition, and the rule 1 exception, by unit]
5. **Hand-written text:** A save MUST change only the form added, changed or removed; all other hand-written text MUST remain byte-identical, including comments, whitespace, formatting and the order of existing forms. New definitions MUST go at the end. A comment inside a definition is replaced along with it when that definition is redefined. A comment outside every definition in the file MUST NOT be deleted. A comment typed at the prompt outside a definition MUST NOT be saved: each line is its own entry, with no definition to keep the comment with. [R4 S52]
6. **Cache independence:** Rules 1–4 MUST hold whether the module's current definitions were compiled from source or restored from the object cache (§14.7). [Uncovered S122 — partial: rule 1 holds on both legs, restored by tests/repl_persist::persist_bug0220_cache_restored_userfns_survive_repl_edit_regen and tests/repl_persist::persist_cache_restored_declarations_survive_repl_edit_regen, compiled from source by tests/repl_persist::persist_file_loaded_declarations_survive_repl_edit_regen; rule 2 holds for a turn appended to a cache-restored entry, tests/generated_definition_persistence::s125_ps2_cache_authored_order; no test observes rule 3 or rule 4 on the restored leg; rule 1 for a `/mod` turn in a cache-restored module holding a top-level macro call: tests/repl_persist::persist_mod_turn_on_cache_restored_macro_expanded_module, fresh control tests/repl_persist::persist_mod_turn_on_fresh_macro_expanded_module_control]

Rules 2, 4 and 5 and in-place redefinition preserve the authored entries and the surrounding hand-written text. Rule 4 applies only to forms added in the session. Ordinary function forward references do not require reordering; rule 2's macro-before-use exception preserves source-ordered macro availability. [Tested tests/repl_persist::s130_save::sv4_file_forms_are_neither_split_nor_dissolved, tests/repl_persist::persist_repl_begin_spanning_sections_written_once, tests/repl_persist::persist_file_loaded_begin_spanning_sections_written_once, tests/repl_persist::s130_save::sg1_macro_checkpoint_takeover_one_worker]

The members of a hand-written top-level `begin` entered at the REPL and the
module specs of a multi-module `import` added in the session MUST therefore
be written as separate forms on the next save. This does not authorize
splitting an import already in the file. Files that are only loaded MUST NOT
be rewritten.

**User ruling, 2026-12-17: “Q67: A”.** Rule 5 applies to every save,
including a definition entered at the prompt and an agent edit (§17.15.2).
For example, given this backing file:

```clojure
;; My module.

;; Doubles a number. Keep this note.
(defn twice [x]
  (primitives/add-i64 x x)) ; trailing note

;; final note
```

Entering `(defn three [] 3)` at the prompt MUST leave the existing text
verbatim and append the new definition:

```clojure
;; My module.

;; Doubles a number. Keep this note.
(defn twice [x]
  (primitives/add-i64 x x)) ; trailing note

;; final note

(defn three [] 3)
```

**Template qualification to round-trip correctness. [S121]** Rule 1 reproduces
the current authored source, types, exports, and ordinary values. It does not
preserve historical generated code that is absent from that source:

- persisted authored macro calls are re-expanded using the macro definition
  current at reload or restart; and
- an authored `impl` that omits a default method re-materializes that method
  using the trait default body current at reload or restart.

Accordingly, an already-compiled expansion or generated default realization
may retain its earlier body in the live session after a future-only template
redefinition, then acquire the latest body when source is recompiled. This is
the only qualification introduced here; it does not permit rewriting authored
source or changing an existing live realization without its specified
typecheck/re-`impl` boundary (§18.4, §18.6).

For trait defaults, this qualification does not permit accepting an edit that
a loaded inheriting impl could not inherit. Section 18.6 governs admission;
impls in files outside the session are checked when loaded.

### 15.5 File Watching Integration
<!-- coverage: [R4 S52] -->

The file watcher (§14) MUST ignore writes triggered by the REPL's own source regeneration. Self-triggered writes MUST NOT cause a recompilation cycle. External edits to the backing file (e.g. from a text editor) MUST be detected and recompiled normally. [R4 S52]

### 15.6 Redefinition
<!-- coverage: [Tested tests/repl_lifecycle::redefinition_replaces_value] [Tested+Neg tests/repl_persist::persist_typecheck_rejected_redefinition_not_written_by_later_regeneration, tests/repl_persist::persist_commit_gate_rejected_redefinition_not_written_by_later_regeneration] [Tested+Neg tests/repl_persist::s124_1005_a_macro, tests/repl_persist::s125_w7_r2_generated_macro_turn_redefinition_refused, tests/repl_persist::s125_w7_r2_generated_macro_file_redefinition_refused — a generated definition is not redefined by a later form, and the saved file keeps the macro call and gains no written copy; the rule and the shrinking re-entry refusal are banded at language §9.6.1] -->

When the user successfully redefines a name that already exists in the session,
the regenerated source file MUST contain only the latest owning authored
entry (§15.4) — the previous entry MUST be replaced in place, not duplicated.
A rejected redefinition MUST NOT change the regenerated source. [R4 S52] [S121]

Macro-generated definitions are subject to language §9.6.1's refusal of
redefinition by a later form, including after restoration. That section also
governs permitted identical-call re-entry, refusal when a redefined macro's
new expansion would drop a previously generated name, and reload that drops
the call and defines the name by hand. A permitted replacement of a macro call
replaces its owning entry as one unit; regeneration MUST NOT write its products
individually.

Impl replacement is subject to the declaring-module rule in
[language §7.3](../../spec/07-traits.md#73-trait-implementation); that section
also governs coherence when saved implementations meet on reload or restart.

The declaration-class rules, atomic rejection behavior, and template
reconstruction qualifications are specified in §18. [S121]

A live redefinition cannot change an existing callable or macro declaration's
visibility. Such a rejected attempt does not change this file. The visibility
may instead change when externally changed persisted source is loaded at reload
or restart; introducing a new canonical name is the live-session alternative.

### 15.7 Backing-File Content — Definitions and Structural Forms Only
<!-- coverage: [S106] -->

The forms added to the backing `.cl` file from session input MUST be
**definitions and structural forms only**. This restriction does not authorize stripping
hand-written text already in the file (§15.4 rule 5).
Transient, **non-defining top-level expression evaluations are session-only and MUST NOT be
persisted** to the backing source file. [S106]

The boundary is precise:

- **Persisted (module content):** definitions — `defn`, `deftype`, `deftrait`, `impl`, `defmacro`
  — and structural forms — `mod`, `import`, `export`, `declare-platform` (the §15.4 rule-4
  structural sections). These are the module the user is building. [S106]
- **NOT persisted (transient session output):** bare top-level **expression** evaluations
  (e.g. `(+ 1 2)`, `(print "hello")`). A REPL top-level expression is recorded internally as a
  synthetic `__expr`-named entry so it can be evaluated and displayed; that entry is **session
  state, not module content**, and MUST be excluded from source regeneration. Persisting it would
  re-materialise the expression as module content on the next load — re-running it or leaving dead
  code — polluting the module the user is building. [S106]

Excluding expressions loses no behaviour: top-level expressions are a REPL-interactive-only
construct (`spec/02-grammar.md` §2.1, `spec/08-modules.md` §8.16.6), and batch mode runs `main`,
so no module-initialisation semantics evaluate them. [S106]
