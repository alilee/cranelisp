# Module-alias scoped lookup — the referring-module contract

**Status: current contract, implemented.** `arch` ruled it at S121 Phase 3; it
is realized in `cranelisp-types`, `cranelisp-typecheck` and the binary.
Alias-only import registration (spec §8.3.6), the last functional gap, was
repaired in `bc675d86`.

**S130.** The walk reads `super` and may answer no module (§2.2). The
user's ruling "D" retired the submodule short name
([boundary types, row MP-1](interfaces.md#module-path-ambiguity-row-mp-1)):
a child declaration installs no alias, and no writer in source writes one
(§3).

This document states how module aliases are keyed, written and looked up across
crates. Exact signatures and caller obligations are the rustdoc of
`cranelisp_types::module_alias_key`, `cranelisp_types::substitute_module_alias`
and `cranelisp_types::ModuleAliases`.
[BC 7](bounded-contexts.md#7-cross-crate-types-cratescranelisp-types) and
[interfaces](interfaces.md#resolution) summarize it.

## 1. The spec-derived model

Spec §8.6.6 (worked example §8.4.4) resolves a `module_path` **segment by
segment**:

- The leading segment resolves against the **referring module's own alias
  table**.
- Each subsequent segment is looked up in the resolved-so-far module's alias
  table. Only **public** entries (§8.4.4 export mounts) are traversable from
  outside.
- §8.6.6's closing rule fixes the visibility split.

Aliases are declarations owned by a module, not entries in a global namespace.
The contract below states that model as keyed reads.

## 2. The contract

### 2.1 Storage — one key shape, one mint

- Every alias entry is stored under `<owner>.<name>`, where `owner` is the
  **declaring** module. This covers import aliases (§8.3.4, §8.3.6) and
  export mounts (§8.4.4). A child declaration (§8.2.5) installs no entry: a
  written path to a child starts at the top level.
- `cranelisp_types::module_alias_key` is the one key mint. An empty owner yields
  the bare alias.
- `ModuleAliases` is the session-level map. It is derived state: the same
  writers rebuild it at restore from the persisted table fields that record
  the declarations: `imports` and `exports`. The map is **not serialized**, so aliases
  themselves have no cache-schema contact.
- A `ModuleAliases` newtype with a private interior was declined (Principle 6).
  It is the named successor if a writer ever appears outside the writer
  families in §3.

### 2.2 Lookup — a scoped segment walk of keyed probes

`substitute_module_alias(module_aliases, referring_module, module_path)` applies
§8.6.6 as keyed reads, with no iteration over the map. It answers
`Option<ModuleFullPath>`.

**`super` is read first, and through no alias** (§8.3.8, §8.11.2.1).
`ModuleReference::read` is the one reader of that spelling, as a whole path
only. In a module with a parent the walk answers the parent, even beside an
alias named like the parent's leading segment. In a top-level module it
answers `None`: the path names no module, and a top-level `super.cl` does
not supply one. A caller given `None` has no path in hand, so it looks up,
loads and reports no module named `super`; `resolve` reports
`ResolveError::NoParentModule`, which is not the load-and-retry signal.

Any other path is walked:

1. **Leading segment, referring scope.** Probe
   `module_alias_key(referring_module, first_segment)`. This makes `u/helper`
   resolve after `(import [(main.util u) []])`, from the declaring module and
   only from it.
2. **Segment walk.** After any substitution, and for each further dot segment,
   probe `module_alias_key(resolved_prefix, next_segment)`. On a hit,
   substitute the entry's target for the matched prefix and continue. This is
   the §8.4.4 mount walk (`A.str/split` → `core.string/split`) and gives
   §8.6.6's multi-hop "walks the alias chain" by construction. The shared
   `CHAIN_FOLLOW_DEPTH_LIMIT` bounds the walk: an alias cycle refuses rather
   than spins.
3. **One visibility rule.** The leading probe admits any visibility: a
   module sees its own import aliases. Every later probe admits
   `Visibility::Public` only (export mounts), whoever reads, the owning module
   included. A written path starts at the top level (§8.11.2.1), so a
   module's own import alias `a` has no claim on its full path `m.a`, which
   names its child `a`: the alias's key and the child's path are one text.
   Until 2026-12-17 a later probe whose owner was the referring module
   admitted a private entry, and `m.a/c` written in `m` read the alias's
   target (cell AL3,
   `tests/helpers/s130_inline_alias.rs::s130_al3_alias_cannot_capture_inner_component_of_full_path`).
4. **No match → unchanged.** The path falls through to ordinary module
   resolution, so an *undeclared* alias stays the located
   `module '<x>' … not found` error. A blanket accept-before-slash is never
   admissible.

Precedence follows the spec:

- An import alias or mount declared by the referring module shadows a
  same-named real module, because §8.6.6 substitutes aliases before module
  lookup.
- Duplicate-alias, duplicate-mount and mount-vs-submodule collisions are
  declaration-time §8.6.4-family errors owned by the definition seam: the
  binary's writer for that alias family (§3), which alone sees every
  declaration across forms and REPL turns. At most
  one entry per key therefore reaches the lookup, and the lookup carries no
  ambiguity arm. A re-run declaration upserts its own key as ordinary session
  redefinition.
- Whether the import-alias writer enforces the duplicate-alias error is
  unverified; the writer is a plain insert. `qa` holds this as lead R-A2
  ([review leads](../../tests/plan/s122-evidence-delta.md#review-leads--candidates-not-defects)).

### 2.3 Identity ownership

- `cranelisp-types` owns the map type, the key format (the mint) and the walk.
- Writers own only *which* aliases exist. The binary declares them (imports,
  export mounts and their restore); nothing else inserts.
- Consumers own only the referring module they pass.
- No caller re-derives the key format or re-walks segments (Principle 24
  corollary — the resolution product travels; Principle 7 — one mint).

## 3. Writers and consumers

Writers verified against source on 2026-12-17 (the uncommitted S130 tree);
consumers on 2026-09-25. Neither writer installs a `mod` declaration's
short name: a child is reached by its full path or by an alias its parent
declares (row MP-1).

| Site | Kind | Notes |
|---|---|---|
| `src/imports.rs::ModuleRoutes::check_import_alias`, `CheckedRoute::write` | writer — import aliases | The check returns a `CheckedRoute` and the route's `write` is the one writer; only the check makes a route, so no alias is written unchecked. The fresh route (`install_imports`) and the restore route (`install_declared_aliases`) both call it. Writes `Private` entries; an alias the module also mounts to the same module stays the mount's `Public` entry, and the check returns nothing to write. Keys through `module_alias_key`. |
| `src/imports.rs::ModuleRoutes::check_export_mount`, `CheckedRoute::write` | writer — export mounts (§5.1) | The same check and writer for a mount; the fresh route (`install_exports`) and the restore route both call it. Writes `Public` entries. Keys through `module_alias_key`. |
| `src/imports.rs::install_declared_aliases` | restore route of both writers | Resolves each import and export spec through `SpecResolver`, and calls the two checks above and writes what they return; a `mod` declaration writes no entry. |
| `crates/cranelisp-types/src/resolve.rs::substitute_module_alias` | consumer (types-internal) | The one walk; the scope's qualified lookups call it with the query's current module. Twelve callers across types, typecheck and the binary were counted at `cacc2f7a` ([S130 review §3.10](../../sprints/s130-architecture-review.md#310-row-mp-1-module-path-ambiguity)); each handles `None` in its own step. |
| `crates/cranelisp-typecheck/src/checker.rs::normalize_self_qualified` | consumer | Passes the checker's current module. |
| `src/process_form/macro_resolution.rs::recognize` | consumer — FQ-autoload boundary | Passes the module whose form is being processed. |
| `src/repl/mod.rs::resolve_symbol_arg` | consumer | Passes the session's current module. |

## 4. Evidence

`qa` owns allocation and adequacy. The alias-only correction's adequacy record
is [alias-only import registration](../../tests/plan/s122-evidence-delta.md#alias-only-import-registration-fixme-0798--correction-adequacy-2026-09-25).

- **Export mounts.** The walk is pinned in the types tier below. The writer's
  refusals and the shared-key rule (§5.1) are pinned in `src/imports/tests.rs`
  (`mount_installs_one_public_route_on_both_routes`,
  `mount_alias_equal_to_a_declared_child_refuses`,
  `second_mount_to_a_different_module_refuses`,
  `import_alias_and_mount_to_one_module_leave_one_public_entry`,
  `import_alias_and_mount_to_different_modules_refuse_in_either_order`). A
  qualified reference through a mount whose declaring module is not yet loaded
  is an open defect, ACT-1079, carried by its failing cells
  (`tests/spec_08_modules.rs::s124_1079_a_subject_run` and its siblings;
  [register](../../tests/plan/s124-evidence-delta.md#1415-defects-carried-by-failing-tests)).
- **Types unit tier** (`crates/cranelisp-types/src/resolve/tests.rs`):
  - `module_alias_key_is_owner_scoped`;
  - `scoped_alias_exact_and_undeclared_passthrough`;
  - `two_referrers_cannot_borrow_each_others_local_alias`;
  - `public_submodule_mount_walks_by_resolved_prefix`;
  - `private_submodule_mount_is_not_traversed_downstream`;
  - `referring_module_may_traverse_its_private_full_path_mount`;
  - `alias_walk_refuses_more_than_the_shared_depth_limit`;
  - `qualified_resolution_uses_referring_module_alias`;
  - `referring_alias_precedes_same_spelled_real_module`;
  - `a_written_module_path_reads_as_the_parent_a_path_or_no_module`;
  - `the_walk_reads_super_as_the_parent_under_an_alias_named_like_the_parent`;
  - `the_walk_answers_no_module_for_super_in_a_top_level_module`;
  - `a_super_qualifier_resolves_in_a_child_and_is_refused_in_a_top_level_module`;
  - `a_parentless_super_macro_head_is_a_hard_error`.
- **Binary unit tier** (`src/process_form/tests.rs`):
  `alias_only_import_registers_alias_without_loading` and
  `null_import_registers_no_alias_and_loads_nothing`.
- **Solution tier:**
  - `tests/spec_08_modules.rs::alias_only_import_alias_resolves_qualified_call`;
  - `tests/spec_08_modules.rs::undeclared_alias_qualifier_is_not_resolved_neg`;
  - `tests/spec_08_modules.rs::null_import_does_not_load_its_module`;
  - `tests/cache.rs::cache_alias_only_import_target_reached_by_qualified_call_restores_and_matches_uncached_run`
    (restore parity);
  - `tests/dotted_binder_reject_0702.rs::dotted_module_alias_form_in_import_stays_legal_green`.
- **Allocated elsewhere:** the type-annotation position (`:u/T`) belongs to the
  fresh FQ type-only loading group
  ([evidence delta](../../tests/plan/s122-evidence-delta.md#fresh-fq-type-only-loading--evidence-delta-2026-09-25)).
- **Not observed at solution level**, per a 2026-09-25 search of `tests/`, and
  `qa`'s to allocate or accept:
  - two referring modules binding one alias name to different targets (unit
    tier only);
  - a bare submodule short-name reference (`(mod util)` then `util/x`),
    fresh and warm. Ruling "D" makes this a refusal; its cells are in the
    [S130 evidence delta](../../tests/plan/s130-evidence-delta.md).

## 5. Writer families

The `module_alias_key` rustdoc repair this section once held is done: the
rustdoc states the mint (read 2026-12-15).

### 5.1 Export mounts

- §2.1 stores a §8.4.4 export mount as a public alias entry and §2.2 walks
  it. The carrier is `ExportSpec::alias`
  ([import and export entries](interfaces.md#import-and-export-entries)).
- **Writer.** The binary installs one `Public` entry per aliased export under
  `module_alias_key(<exporting module>, <alias>)`, targeting the exported
  module. It is the third writer family in §3, in two routes: fresh, when the
  export form is processed, and restore, from the persisted `exports` field.
  Both routes call one function, as the import-alias routes do.
- **Lookup has no mount-specific rule.** Mounts add no probe, visibility rule
  or precedence.
- **Declaration-time errors stay at the definition seam, which is the
  binary's mount writer.** A duplicate mount and a mount that collides with a
  submodule short name are §8.6.4-family errors raised by that one function,
  on both routes, so the walk still meets at most one entry per key (§2.2).
  The frontend raises neither, even within one form: it sees one form and no
  table, and a second check there would be a partial copy of the rule.
- **An import alias and a mount of one spelling share a key** (user ruling
  S124-Q4, 2026-11-17; spec §8.4.4 and §8.6.4).
  - Different targets: the second declaration is refused, in either order, by
    whichever of the two writers meets the occupied key.
  - Equal canonical targets: the pair is one route, and the key holds one
    `Public` entry in either order. The mount writer raises an existing
    private entry to public; the import-alias writer leaves an existing
    public entry as it is.
  - An export with an empty name list and no alias installs nothing and is
    not an error.
- `design`(int) owns the writer's interior; `design`(frontend) owns the
  parser.

## 6. Falsifiers

- **One mint.** A `module_aliases.insert`, or an alias-key construction,
  outside the writer families of §3 or not produced by `module_alias_key` is a
  `review` reject; the check is one grep.
- **No ambiguity arm needed.** A lookup that observes two declarations
  competing for one key would falsify the declaration-seam premise. The cure
  lands at the §8.6.4 definition seam, never in the walk.

## 7. Rejected alternatives

- **Key bare, globally** (store `u` unscoped so lookup matches). One flat
  namespace causes silent cross-module collisions and widens the submodule
  wrong-accept instead of closing it.
- **Retain the global longest-prefix walk as a fallback leg.** Two lookup
  mechanisms for one question is the mirror class (Principle 24). It preserves
  both wrong-accepts and makes the scoped leg untestable in isolation.
- **A parallel scoped map beside the bare map.** A Principle 7 violation: the
  split is representational (`<owner>.` prefix), not a second store.
- **Per-`SymbolTable` alias fields instead of the session map.** This is
  closest to the spec's mental model. However, paths that hold
  `&ModuleAliases` without table access consult the map (the FQ-autoload
  boundary, before loading). The declarations already persist on the table as
  `imports` and `submodules`, so moving the derived map adds a serialization
  surface for no new capability.
