# `cranelisp-typecheck` — master design

Owner: `design` narrow-deployed to typecheck. Readers: `design` and `dev` working
this crate, and `arch` checking cross-crate coherence.

This is the crate's single statement of design intent. Every other document in
`design/typecheck/` is a subordinate elaboration of one subject (§10); where a
subordinate and this document disagree, this document wins, and the source wins
over both until the disagreement is repaired.

It designs against, in authority order:

1. [Bounded contexts §2](../arch/bounded-contexts.md#2-typecheck-cratescranelisp-typecheck)
   — what the crate owns and its cross-context invariants 1–10.
2. The published surface — `crates/cranelisp-typecheck/public-api.txt` (the
   checked baseline) and the crate-root rustdoc in `src/lib.rs` (per-item
   contracts).
3. The architectural [principles](../arch/principles.md) and the cross-crate
   rulings that source cites as "Decision N"; the
   [decision label index](../arch/decisions/README.md) resolves each label to its
   current home.

Git history carries how the crate reached this shape; this document states only
the current design and the rationale whose loss would invite a plausible mistake.

---

## 1. Bounded context — what we own

> "Untyped AST becomes typed AST plus populated symbol tables. Typecheck infers
> types, resolves traits, classifies polymorphism, and analyses match
> exhaustiveness." — BC §2

In scope:

- Hindley-Milner inference over every `Expr`, `Pattern` and `MatchArm` variant.
- Trait declarations, impl registration and method resolution, including
  higher-kinded traits, constrained polymorphism and monomorphisation.
- ADT typing: constructor schemes, exhaustiveness, type-parameter instantiation
  and accessor synthesis.
- Per-symbol callee extraction onto each callable's `callees` (the call graph
  typecheck produces for redefinition and emission order).
- Interprocedural ownership inference over the monomorphised call graph
  (`ownership-inference.md`, governed by `design/arch/ownership-inference.md`).
- Dependency-gap signalling: a cross-module dependency that is not yet
  typechecked is returned as `CheckError::Gap(ResolutionGap::…)` for `int` to
  satisfy, never waited on (Principle 3 — the crate sits below the scheduler).

Out of scope: AST construction and macro expansion (frontend); code emission and
RC discipline (backend); scheduling, sessions, module loading and the synthetic
`primitives`/`macros` mount (`int`); runtime helpers (primitives/intrinsics);
shared boundary types (`cranelisp-types`, owned by `arch`).

The crate has no cadence and no shared session state. `int` invokes it
synchronously, one cluster at a time.

---

## 2. Public surface

The canonical surface is `public-api.txt` plus the `lib.rs` rustdoc; this section
is a map, not a second contract.

- `check_forms` — the cluster-atomic entry (Decision 44): checks one cluster's
  `ParsedEntry` list against `SymbolTableAccess` (staging over live), the other
  modules' `SymbolTables`, `ModuleAliases` and `PreludeFallback`, returning
  `Result<CheckResult, CheckError>`.
- `instantiate_demands` — the redefinition seed: re-requests typed `MonoDemand`s
  through the same monomorphisation worklist after a redefinition
  (`monomorphisation.md` §3.8). It is not a second instantiation engine.
- `check_type_expr` — standalone `TypeExpr → Type` resolution for annotation and
  platform-signature contexts. It refuses a bound type variable,
  naming the trait: a `Type` holds no bound
  ([traits §3.3.4](traits.md#334-bounds-with-a-binding-inference-and-settlement)).
- `signature_matches_exact` / `signature_matches_partial` — the importable-symbol
  search predicates (`signature-match.md`).
- Scaffolding exposed for tests and direct drivers: `CheckState`,
  `TypeCheckEnv`, `PreludeFallback`, `advance_next_id_past_table` and
  `SymbolTableAccess` with its constructors. Production `int` uses the entry
  functions only. The table guards `SymbolTableRead` and `SymbolTableMut`, and
  the `current_symbol_table[_mut]` accessors on `TypeCheckEnv` and
  `SymbolTableAccess`, are crate-private (row TE-1, approved by `arch` for
  S127; no consumer outside the crate reads them).
- Crate-owned result types: `CheckResult`, `CheckError` (`Gap` or located
  `TypeError`), `DispatchGap`, `UnresolvedDispatchSite`.
- `check_exposure_overlap`, the overlap comparison the binary's installer asks
  before it writes import or export exposures
  ([§5.3](#53-overlap-at-registration-row-ov-1); row OV-1, exact signature
  approved by `arch` 2026-12-07). The installer calls it from
  `src/imports.rs`.
- The symbol-table-ensure trace hook for `int`'s scheduler tracing.

A `public-api.txt` change is an inter-crate public-API change: `arch` reviews it
before implementation and escalates to the user only as the root `AGENTS.md`
§Roles "Inter-crate public-API gate" directs. The baseline is regenerated at the
phase checkpoint (`design/arch/AGENTS.md` §"Baseline-diff discipline").

---

## 3. Internal architecture

### 3.1 Module map

| Unit | Responsibility |
|---|---|
| `form.rs` | The public entry functions (§2). |
| `program/` | The cluster pipeline (§5): `register` (Pass 1, including `register/multi_sig`), `order` (Pass 2's binding groups in dependency order), `body` (Pass 2), `finalize` (post-passes, harvest windows, ambiguity, publication), `mono_collect` (call-site demand collection), `callees` (the callee harvest), `support` (the concrete codegen-view builder), and the `#[cfg(test)]` `test_driver` and `test_support`. `mod program` is private and nothing in it is `pub`; a helper shared between its submodules is `pub(super)`, and `pub(crate)` only when a caller outside `program/` exists. |
| `traits/` | `registry` (trait declarations), `impl_check` (impl registration, HKT impl methods, method minting), `dispatch` (method resolution, dispatch-argument selection and impl lookup at the trait's home), `monomorphise` (the instance engine, `monomorphisation.md` §3.9), `type_resolve` (impl-target, declaration-identity, occurrence and constructor-variable predicates; the trait and HKT signature wrappers over `resolve` are `TypeCheckEnv` methods in `checker.rs`). `mod traits` is private and nothing in it is re-exported publicly; a helper shared between its submodules is `pub(super)`, and `pub(crate)` only when a caller outside `traits/` exists. |
| `ownership/` | The ownership-inference pass: `classify`, `transfer`, `fixpoint`, `confinement`, `uniqueness`, `publish`, `sites`, `trace` (`design/typecheck/ownership-inference.md` §1.3). |
| `checker.rs` | `TypeCheckEnv`, `CheckState`, cross-module lookup and the scope-resolution seam (§3.3). |
| `infer.rs` | Algorithm W per expression variant, with `infer_var` as the reference-resolution chokepoint. |
| `candidate_selection.rs` | Use-site selection among same-spelling canonical candidates (`use-site-candidate-selection.md`). |
| `adt.rs` | ADT registration, exhaustiveness and accessor synthesis. |
| `resolve.rs` | The one `TypeExpr → Type` resolver behind `TypeExprCtx` (`type-expr-resolver-convergence.md`). |
| `unify.rs` | Unification with rigid constraint variables, occurs check and type-error rendering (see [type names in errors](#83-type-names-in-error-messages)). |
| `cluster.rs` | `SymbolTableAccess`, the staging-versus-live choke point (see [staging dispatch](#64-staging-versus-live-dispatch)). |
| `scheme.rs`, `scope.rs`, `result.rs`, `signature_match.rs`, `trace.rs` | Generalise/instantiate, the lexical scope stack, the result types, the search predicates and the trace hook. |
| `builtins.rs` | Test-only synthetic world (`#[cfg(test)]`); production mounts are `int`'s. |

Module tests sit beside their production unit; `crates/cranelisp-typecheck/AGENTS.md`
§"Testing" names the homes.

### 3.2 Maintainability watch

`checker.rs` is the largest production module and collects lookup helpers that
have no narrower home. Split it along a responsibility seam when a change would
otherwise add a new concern to it; do not split it by size alone (Principle 6).
Open audit points live in the action and filing registers; historical
assessments remain in Git.

### 3.3 Cross-module lookups

Short-name resolution is current-module-only, with per-symbol chain-follow
through `Import`/`Reexport` entries — never a universe scan (Principle 17;
`crates/cranelisp-typecheck/AGENTS.md` §"Name resolution").
`resolve_terminal_entry_and_home` is the navigation primitive, staging-aware
through `probe_module_entry_owned`. Every bare-name reference resolves through the
one scope seam: `TypeCheckEnv::scope_resolve` / `scope_resolve_in` for a single
terminal, or `scope_resolve_candidates` when the use site selects among
same-spelling canonical candidates (`use-site-candidate-selection.md`).
Registration rejects nothing for sharing a spelling with an import, export,
prelude binding or derived member (`spec/08-modules.md` §8.6.4); the prelude participates only as
the fallback those seams apply.

**A reader that already holds a type's identity reads it by key.** An
`FQTypeName` names its home module and the type's own key there, so its
`TypeDefInfo` is the binding at that key, projected through `type_def_view_of`
(staging-aware, no scope, no candidate set). Constructor instantiation and
match exhaustiveness are such readers: they start from the scrutinee's type or
the resolved constructor's origin. Re-resolving the type's bare spelling
through the scope seam re-derives a settled identity ([Principle 24](../arch/principles/24-resolve-once.md))
and fails whenever §8.6.4 lets another declaration share the spelling, such as
another type's constructor. A miss at the key is a located error, never a
retry by spelling. The keyed read records no lookup dependency, exactly as the
bare route it replaces (§3.4).

Assurance: asserted with a named falsifier. A production caller passing an
`FQTypeName`'s halves to `lookup_type_def_in_module` or another scope reader
would refute conformance. The ACT-1002 review census found none. Retiring the
remaining spelling-reader production use would permit restricting that
reader to tests and making this boundary structural.

A centralised lookup index is not planned: it would be a bookkeeping change with
no measured performance need.

### 3.4 Qualified lookup dependencies

Status: **implemented against the user-approved API and committed, with the
int consumer, at `56e4d2e1` (2026-09-26); full suite green.** The fact, its carriers and its consumers are
`arch`'s [qualified lookup dependencies](../arch/interfaces.md#qualified-lookup-dependencies).
This section is typecheck's producer.

Typecheck records, for the module it checks, every other module whose table
answered a qualified reference. It reads that module from
`Resolved.lookup_module` and never re-derives it (Principle 24). It does not
filter compiler-owned modules and loads nothing; exclusion and use are `int`'s
([dependency record](../int/int.md#76-dependency-record-and-validity)).

- **One recording seam.** The scope seam (§3.3) records `lookup_module` from
  every successful result it returns, whether a single terminal or a candidate
  set, and whatever the root module. Recording belongs to the one private
  scope-construction step, not to its wrappers or their callers, so a new
  wrapper cannot resolve without recording. That step accepts only answer
  shapes that expose their answering modules through one private trait, so a
  new answer shape cannot bypass recording either.
- **Outcomes.**
  - *Success* is recorded, including a probe whose caller discards it: a type
    attempt that found a trait, a pre-check or a diagnostic render. A
    discarded answer still shaped the result, and an extra member costs at
    most a cache miss. Gap recording
    (§7.3.1) differs deliberately: there a discarded failure would become a
    load request.
  - *Failure* records nothing, because the carrier names only a table that
    answered. The absent module of `QualifiedModuleUnknown` is a gap, not an
    edge.
  - *Self-qualified, alias-to-self and bare* references carry no
    `lookup_module`. Bare references reach other modules through declared
    edges.
- **Sink and rollback.**
  - Each entry call collects its modules apart from the staging table. Each
    entry that runs with staging — `check_forms`, `instantiate_demands` and
    `check_type_expr` in cluster mode — writes them into the cluster's staging
    table through `record_lookup_dependency` once, on success. No production
    caller runs `check_type_expr` in cluster mode today; it writes for
    consistency, so no entry collects and then discards on success. Writing
    during resolution would need a mutable staging borrow while a caller may
    hold a shared one (§7.5).
  - A type error or gap discards the collection with the call. `int`'s retry
    reruns from the top and records afresh, so nothing unsettled reaches
    staging (Principle 26) and no rollback is needed beyond §7.4.
  - Without staging (the `Live` access mode, which platform signatures and REPL
    search use through `check_type_expr`) there is no sink, so nothing is
    recorded. Typecheck never writes the set to a live table.
  - The entry call owns the collector, and the environment's private staging
    carrier borrows it. Every seam wrapper reaches the environment, including
    the root-taking wrappers that have no `CheckState`, and a collector exists
    only with staging. The seam is read-only, so the collector is
    interior-mutable. The construction step inserts and releases the borrow
    before returning, so no borrow spans a resolution.
  - The carrier holds the collector by reference, under its existing
    single-threaded `Send`/`Sync` precondition. An owned interior-mutable field
    on `TypeCheckEnv` would remove its public `Sync` and `Freeze`, which is a
    public-API change; the reference leaves this crate's `public-api.txt`
    unchanged.

**Route census** (source read at `56e4d2e1`; the pattern and stacked-bound rows
are the §3.5 routes):

| Reference kind | Route | Recorded by |
|---|---|---|
| Value, value-position constructor, qualified dotted member `m/T.x` | `lookup`: the full spelling first (an explicit alias's target, or the module as written from the top level), then the §3.5 walk over that same one module (§3.6), which supplies the gap. Reference recording resolves the full spelling by the first probe's chain. Every probe goes through the seam | Seam |
| Type positions: annotations, `deftype` fields, aliases, trait and HKT signatures, HKT impl signatures | The type-expression resolver, through the candidate seam | Seam |
| Impl target head | The type lookups, qualifier kept (§7.3.1) | Seam |
| Trait: impl trait slot, pairing head, constraint slot, type-or-trait step R (§7.3.2) | `resolve_trait_as_written` and the impl trait resolver | Seam |
| Trait in a stacked bound, `:Eq :m/Tr a` | `resolve_trait_as_written` as written, the step R resolution (§3.5) | Seam |
| Qualified pattern constructor `m/C` or `m/T.C` | The qualified walk alone (§3.5) | Seam |
| Bare dotted member `T.x`, value or pattern | Head resolved bare; member read by key in the parent type's or trait's home | Nothing: the home is reached through the closure |
| Keyed reads at a resolved home: impl discovery, trait declarations, method-to-trait, ownership facts, the reach of a monomorphisation re-check to its generic body | Not spelled references | Nothing: the home is reached through the closure |
| Qualified spelling inside a cross-module monomorphisation re-check ([monomorphisation](monomorphisation.md#37-cross-module-body-recheck-scoping)) | The seam, relative to the defining module, in the checked module's staging environment | Seam, as a dependency of the module being checked; only that module's own path is excluded. Conservative: an extra member costs at most a cache miss |
| Macro heads | `int`'s recogniser | `int` |

**Grades.**

- *A qualified spelling resolved through the seam is recorded*:
  **structural** within the crate, for every wrapper and answer shape.
  Falsifier: a second `ResolutionScope` construction in the crate (today there
  is one).
- *Every qualified reference kind is recorded*: **measured** for the census
  families by the census cell below; **asserted with a named falsifier**
  beyond them. Falsifier: a qualified spelling that reaches a table without
  the seam, such as a new rooted route. No caller records a module itself; the
  seam is the only recording point.
- *An unrecorded miss cannot change a cached answer*: **asserted with a named
  falsifier.** A qualified spelling reads one module, its written module after
  alias substitution ([§3.6](#36-one-reading-of-a-qualified-module)), and that
  module's absence is the form's gap. A declared child installs no alias
  (§3.8), so `q` reads top-level `q` in every position, value or pattern,
  unless an explicit alias rewrites it. No registered child, declared or
  not, is consulted for `q`. Falsifier:
  a cached module resolves `q/x` to one module while a fresh compile of the
  same sources resolves it to another.

**Evidence** (`crates/cranelisp-typecheck/src/form/tests.rs`):

- `lookup_dependency_census_records_answering_module`: one row per census
  family through the seam; one alias row per distinct path by which a spelled
  qualifier reaches the seam — value, type resolution, step R, the stacked
  bound and patterns; and the value and pattern "undeclared child" rows, which
  seed a registered `<current>.q` the module never declared and require
  exactly `q` recorded (§3.6). A declared child is in the same position
  under ruling "D": with no alias, `q` reaches top-level `q`.
- Negative cells: `lookup_dependency_census_bare_and_self_qualified_record_nothing`,
  `lookup_dependency_rejected_cluster_writes_nothing_neg` and
  `lookup_dependency_live_mode_records_nothing`.

### 3.5 Qualified stacked bounds and constructor patterns

Status: **implemented and committed at `56e4d2e1` (2026-09-26).** This corrects the confirmed
defects LB-1, LB-2 and LP-1 to LP-3
([S122 evidence delta](../../tests/plan/s122-evidence-delta.md#source-read-lookup-leads--classification-2026-09-26)).
Each route resolved a qualified spelling without the qualified path. Each now
takes the route its annotation twin already takes, or value position's
qualified walk, so existing semantics decide. The public surface does not change.

**Stacked trait bound** (`[:Ts :m/Tr x]`, spec §3.9.2):

- Every trait in the stack resolves as written through `resolve_trait_as_written`, the
  §7.3.2 step R resolution. It applies alias substitution (§9.8) and the
  existence, visibility and kind checks, and returns the canonical home. No
  arm takes the spelled qualifier as the home, so bare and qualified members
  take the same step.
- Step R and the stack share one crate-private step, which returns its
  failure. Step R drops that failure, because the type failure decides that
  route. A stack has no other reading, so its failure is the form's failure
  and goes through the one projection (§7.3.1):
  - an absent module records `Type(module/Tr)`, and `int` loads and retries
    (§7.3.2 "The gap requests a load");
  - a present module without the trait, a private trait, or a non-trait is a
    located error with no gap.
- The trait identity is the declaration's own: the resolved terminal's
  canonical module paired with its declaration's name (§7.3.2).
- Unchanged:
  - how a constraint is used after registration
    ([inference](inference.md), rigid seeding);
  - enforcement of a declared bound that the body does not use. That is
    DB-1, designed separately in
    [declared bounds at settlement](#921-declared-bounds-are-discharged-at-settlement).
    This correction does not depend on it: LB-1 pins the scheme's canonical
    identity.

**Qualified constructor pattern** (`(m/C x)` or `(m/T.C x)`, spec §6.2.1):

- Spec §8.6.5 gives constructors the same rule in value and pattern
  positions. The pattern route's qualified arm does not resolve the bare name
  inside the spelled module, where that module's private names and
  non-re-exported imports would be visible. It uses the qualified walk that
  `lookup` uses:
  - the one written module from the one source (§3.6);
  - that module resolved through the scope seam as the composed
    `module/name`, with alias substitution, the public-only filter and no
    prelude retry;
  - that module's gap when it yields no winning terminal.
- **One walk.** `lookup`'s qualified block is the crate-private
  `resolve_qualified_walk`. Its callers pass what counts as a winning
  terminal: one with a scheme for a value, and a constructor for a pattern.
  The rooted helper stays for its other callers, which are not qualified
  references.
- **A refusal is not a miss.** A private name, or a name reached through a
  private submodule (spec §8.2.3, §8.7.3; row AC-1), is the walk's `Err`. It
  requests no load and writes no gap; value and pattern positions report the
  resolver's message located at the reference. Only a member-absent verdict
  becomes a gap or a miss.
- **The walk is not value position's only qualified step.** Before the walk,
  `lookup` resolves the full spelling through the seam. When that probe
  fails, the walk probes the same module and supplies its gap; the pattern
  route calls the walk alone. Both read the one written module after alias
  substitution, so the two positions agree for every spelling (§3.6).
- **Pattern outcomes.**
  - A constructor terminal is instantiated and recorded in `pattern_ctors`
    as before.
  - With no winning candidate, the pattern fails with its located "unknown
    constructor in pattern" error. At that point a qualified name writes the
    walk's gap, or no gap, as the pending gap, as `infer_var` always writes
    for the value twin; bare and dotted names leave it untouched. The
    qualified arm has no scrutinee-directed fallback, so the miss is always
    the form's failure and this is the §7.3.1 recording point. `int` then loads, retries or reports exactly as it does for the
    value twin. For example, LP-3's unloaded module is loaded, and LP-2's
    private constructor reports what `(shapes/Hid 8)` reports.
  - The auto-curry arity guard reads the same resolution for a callee that
    has already been typed as a value. It drops the gap, because it is a
    probe.
- The dotted and bare arms are unchanged. No constructor gate precedes them:
  `IO`'s constructors are absent, not internal ([IO typing §1](io-types.md#1-constructors-and-opacity)).
- Quasiquote templates lower to `macros/SCons` and `macros/SNil` in both
  positions (`crates/cranelisp-frontend/src/synth.rs`). A pattern template
  therefore resolves as its value-position template does, including through
  an import alias spelled `macros` (review A-4, a `qa` candidate hygiene
  lead).

**Lookup dependencies.** Both routes reach tables only through the seam, so
§3.4 records them there; neither records a module itself.

**Grades.**

- *The pattern route and value position's qualified fallback share the
  walk's module, seam and gap choice*: **structural**, because both call one
  step. Falsifier: a second qualified candidate source in the crate.
- *A qualified constructor resolves the same way in pattern and value
  position*: follows from §3.6's structural grade and is not separately
  graded. R1-V and `qualified_value_and_pattern_name_one_module` (§3.6)
  measure it.
- *No qualified trait or pattern spelling reaches a table outside the seam*:
  **asserted with a named falsifier**, the §3.4 census.

**Evidence.**

- E2E (`tests/spec_08_modules.rs`):
  - `fq_stacked_bound_trait_through_alias_resolves_in_aliased_module`;
  - `fq_stacked_bound_trait_to_missing_module_rejected_neg`;
  - `fq_ctor_pattern_through_alias_resolves_in_aliased_module`;
  - `fq_ctor_pattern_private_constructor_rejected_neg`;
  - `fq_ctor_pattern_as_only_reference_loads_its_module`.

  The quasiquote suites and `tests/spec_06_pattern_matching.rs` guard the
  unchanged routes.
- Unit cells beside the §7.3 cells in
  `crates/cranelisp-typecheck/src/form/tests.rs`:

  | Cell | Setup and reference | Expected |
  |---|---|---|
  | `stacked_bound_through_alias_constrains_target_home` | Seeded `b` declares `Tr`; alias `bb` names `b`; `[:T1 :bb/Tr x]` | Accepted; the parameter's constraints include `b/Tr` |
  | `stacked_bound_absent_module_is_type_gap` | `[:T1 :nosuch/Tr x]`, no `nosuch` | `Gap(Type(nosuch/Tr))` |
  | `stacked_bound_present_module_without_trait_is_type_error_neg` | Seeded `b` without `Tr`; `[:T1 :b/Tr x]` | Located error, no gap |
  | `stacked_bound_bare_members_unchanged` | Control: bare `[:T1 :T2 x]` | Unchanged |
  | `qualified_ctor_pattern_through_alias_resolves_in_target` | Seeded `b` with public `C`; alias `bb`; pattern `(bb/C v)` | Accepted; `pattern_ctors` records `b`'s constructor |
  | `qualified_ctor_pattern_private_constructor_matches_value_twin_neg` | `b` declares `C` private; pattern `(b/C v)` from another module | Not accepted; the same `CheckError` as the value twin `(b/C 1)` |
  | `qualified_ctor_pattern_absent_module_is_value_twin_gap` | Pattern `(b/C v)`, no `b` | The gap the value twin `(b/C 1)` returns |
  | `qualified_ctor_pattern_ignores_undeclared_child_module` | Registered but undeclared child `<current>.q` (no alias) and absolute `q`, both with `C`; pattern `(q/C v)` | Resolves to absolute `q` (§3.6) |
  | `qualified_non_constructor_pattern_is_located_error_neg` | Control: `b/f` is a function; pattern `(b/f v)` | Located "unknown constructor in pattern", no gap |
  | `qualified_macros_scons_pattern_resolves` | Control: seeded `macros` with `SCons`; pattern `(macros/SCons h t)` | Accepted |

- The §3.4 census cells cover the stacked-bound and pattern families.

### 3.6 One reading of a qualified module

Status: **implemented 2026-09-26; uncommitted.** It corrects the confirmed
defect R1-V
([classification](../../tests/plan/s122-evidence-delta.md#producer-review-r-1-and-a-4--classification-2026-09-26)).

**Requirement.**

- Spec §8.6.6 step 3 resolves a written module path from the top level,
  subject to an explicit alias (steps 1 and 2) or `super`.
- §8.5.4 edge 2 resolves a qualified name's module path as absolute.
- §8.11.2.1: a child declaration installs no implicit short alias, so a
  child is reached by its full path or by an alias its writer declares
  (§3.8).

**Design.**

- A qualifier has one reading. Written inside `cur`, `q` names top-level
  `q` unless an explicit alias rewrites it; the child `cur.q` is reached as
  `cur.q` or through an alias its writer declares. A declared child installs
  no alias entry (§3.8).
- A synthesised `<current>.q` candidate would be a non-conforming reading for
  any child, declared or not, so none exists.
- A qualified `module/name` names exactly one module: the written module path
  after alias substitution (§9.8). The one candidate source,
  `checker.rs::qualified_candidate_module`, yields that module and no child.
- The walk (§3.5) is the one qualified step for value position's fallback and
  for patterns: it probes that module, projects the winner and otherwise
  returns that module's gap. No child-versus-absolute gap precedence exists.
- Reference recording (`record_reference_target`) resolves the full spelling
  through `def_resolved`, the same seam chain value position's first probe
  uses. Value position's scheme and its recorded target therefore come from
  one resolution (Principle 24).

**Consequences.**

- Value and pattern positions agree for every spelling.
- An undeclared registered child is never consulted, so what else is loaded
  cannot change an answer, and a cached answer cannot rest on an unrecorded
  miss (§3.4).
- Quasiquote `macros/…` spellings are redirected only through an alias
  (A-4 narrows).
- Aliases, mount aliases, the scope seam, lookup-dependency recording and
  gaps are unchanged. An own-module qualifier is not this section's subject:
  it takes one of §3.7's outcomes, and never produces a candidate module of
  its own.

**Grade.** *A qualified spelling denotes one module, in every position*:
**structural**, because the crate has one candidate source and it yields one
module. Falsifier: a second qualified candidate source in the crate.

**Outside this crate.** How import and export positions resolve a module
name is `int`'s
([int §6.9](../int/int.md#69-bare-module-names-in-import-and-export));
its evidence and status belong to that surface.

**Evidence.**

- E2E: R1-V (`tests/spec_08_modules.rs::qualified_name_to_undeclared_registered_child_resolves_to_root_module`),
  GREEN on all six legs. Its declared-child legs assert the withdrawn
  child-wins reading until `test` re-points them to ruling "D" (spec
  §8.11.2.1's coverage note).
- Unit cells:
  - `crates/cranelisp-typecheck/src/form/tests.rs`:
    - `qualified_value_and_pattern_name_one_module`: with an undeclared
      registered child and absolute `q`, the value's scheme, its recorded
      callee and the pattern all name `q`; with an explicit alias
      `q → <current>.q` installed, all three name the child;
    - `qualified_name_does_not_fall_back_to_undeclared_child_neg`: a member
      only the undeclared child exports is `q`'s member gap, in value and
      pattern position, and records nothing;
    - `qualified_ctor_pattern_ignores_undeclared_child_module` (§3.5 table);
    - the §3.4 census's "undeclared child" rows.
  - `crates/cranelisp-typecheck/src/program/register/tests.rs::qualified_candidate_module_is_the_written_module`.
  - `crates/cranelisp-typecheck/src/checker/tests.rs::qualified_lookup_loaded_module_missing_member_has_no_phantom_child_gap`.
- The census, value-twin, pattern and negative cells were RED before the
  change. Detection proof: restoring a child-first probe in the walk failed
  all four; reverted.

### 3.7 Own-module qualified names

Status: **implemented (S126; own-module dotted members S127).** Own-module
qualified names are canonical under the user's ruling
(`sprints/archive/sprint-126.md` §"Phase 3 gate decisions"). `arch` approved
the outcome shape; no public API changes.

**Requirement.**

- Spec §8.6.1 sends a qualified name past the local environment and module
  scope to the named module. Written inside module `cur`, `cur/f` therefore
  always names `cur`'s own declaration of `f`.
- A `let`, `fn` or `match` binder named `f` never captures `cur/f`.
- §8.6.5 rule 1: `cur/f` selects `cur`'s `f` whatever else `cur` imports
  under that spelling (condition 47). A bare `f` keeps every candidate and
  stays ambiguous; qualification adds no shadowing.

**Design.** `checker.rs::normalize_self_qualified` is the one decision point.
`infer_var` and `infer_apply`'s callee both call it before any lookup. It
returns the crate-private `ValueSpelling`. A spelling that is not own-module
qualified, after §8.6.6 alias substitution (§9.8), is `Written` and is checked
as written. An own-module spelling takes one of three arms, each stating the
only reads it permits:

| Arm | When | What it reads |
|---|---|---|
| `Recursion` | The member is the enclosing definition's own name, and its binding is the recursion binding `check_defn_body` installed (`is_recursion_self_ref`), not a deeper binder of the same name | The recursion binding under the bare name, so the self-call carve-out in `record_reference_target`, the overload gate and, through the carrier, the backend's self-call predicate see one self-reference (S113 FIXME 0655) |
| `SameUnitFamily` | The member is an overload family checked in this unit: in `overloads` with no `overload_homes` entry | The bare-keyed family drain queue only; never the environment. A rehydrated imported family carries a home and is `Qualified` |
| `Qualified` | Every other own-module spelling, including one whose member a binder shadows and a dotted member `cur/T.m` | The one qualified chain (§3.5) |

- **The environment is read only by `Written` and `Recursion`.**
  `ValueSpelling::is_local` answers false for the other two arms, so every
  downstream read that asks whether a binder answers the spelling receives one
  answer. Binder capture of `cur/f` has no route to be written.
- **Qualified.** `cranelisp-types`' qualified resolution answers a
  current-module qualifier through the caller's staged-plus-live view, keeping
  the candidates whose terminal home is the current module. It selects by
  home, not storage key, so an exposure such as `cur/Some` still resolves.
  Typecheck adds no filter of its own.
- **Untouched spellings.** A cross-module or submodule-child qualifier and the
  Principle-16 literal names (bare `/`, `foo/`, `/bar`) are `Written`.
- **No load gap for the current module.** `resolve_qualified` raises
  `SymbolTypechecked` for a member missing from another module (§7.3). The
  current module is never a load target, so its qualified miss is a plain
  `undefined variable`, the same diagnostic as the bare spelling's.
- **Rehydration.** `maybe_rehydrate_imported_overload_base` returns early for
  a terminal whose home is the current module. An own-module spelling that
  reaches only an import has a foreign home and is rehydrated as `m/f` is.
- **Lookup dependencies.** An own-module answer carries no `lookup_module`
  (§3.4), so nothing new is recorded and no cache-key change follows.

**Self-references.** A self-call records the definition's storage identity as
`VarRef::Global` and adds no `callees` edge, whichever arm it takes:

- An unshadowed `cur/f` inside `f` is `Recursion`. The carve-out in
  `record_reference_target` records `VarRef::Global` for the recursion
  binding and writes nothing to `callees`.
- A shadowed `cur/f` is `Qualified`. In `(defn f … (let [f …] (cur/f …)))`,
  and in `(defn f [f] (cur/f …))` where the parameter suppresses the recursion
  binding, the qualified chain reaches `f`'s own staged registration and
  `record_reference_target` records `VarRef::Global`. `check_defn_body` sets
  `BodyFrame.definition` to the enclosing definition's identity whether or not
  a parameter takes its name. A resolved identity equal to it is a
  self-reference, so no `user_fn_refs` entry is written and `callees` gains no
  self-edge.

**The binder check.** `refuse_qualified_local_verdict` runs after reference
recording in `infer_var`. A reference written with a module qualifier whose
recorded verdict is `VarRef::Local` is a located internal error at that
reference. No conforming arm reaches it. It measures the rule across the
crate: it catches a future site that answers a qualified spelling from the
environment, which the outcome type alone cannot forbid elsewhere.

Considered and rejected:

- Collapsing every own-module spelling to the bare name, as S113 did: the bare
  name's candidate set includes imports, which is condition 47.
- Collapsing an environment-bound member to its bare name, the S126 three-arm
  rule: it lets a binder capture `cur/f`, contrary to §8.6.1.

**Own-module dotted members** (S127, ACT-1123's inside face; condition 50).
Spec §8.5.2 derives a dotted member from whatever its parent resolves to, so
the parent of `cur/T.m` is what `cur/T` resolves to through the one qualified
rule. `arch` approved that rule as row AC-1's rule 5 in the own-module arm of
`cranelisp-types`' qualified resolution
([the access rule](../arch/interfaces.md#the-access-rule-row-ac-1)). The split
of a qualified dotted spelling into parent and member lives in types alone;
typecheck keeps none.

- **The resolver answers it.** The own-module arm reads the caller's staged
  view in its order: the candidates whose home is the current module, else its
  exports, never an import. When that view holds nothing under `T.m`, the arm
  resolves `T` in the same order and answers `h/T.m` where `h` holds it. That
  is types' interior; typecheck reads the answer as it reads any qualified
  one.
- **Typecheck has no parent step for it.** `normalize_self_qualified` gives
  `cur/T.m` the `Qualified` arm, so it takes the one qualified chain (§3.5) as
  `cur/f` does. `DottedMember::parse` serves bare dotted spellings only, whose
  parent is counted in bare scope
  ([dotted members §3.1](dotted-ctor-registration.md#31-shared-core--checkerrsdotted_member_identity)).
- **Value and pattern agree.** A foreign `m/T.m`, an own-module `cur/T.m` and
  a qualified constructor pattern all pass the spelling whole to the qualified
  walk (`checker.rs::resolve_qualified_walk`, §3.5), so `(cur/T.MkT 4)`,
  `(cur/Tr.tm 4)` and the pattern `(cur/T.MkT v)` are answered by one rule.
  Inside a module `x` that re-exports `p`'s `T` and `Tr`, `x/T.MkT` and
  `x/Tr.tm` reach `p`'s members; when `x` only imports them they are
  `undefined variable`.
- **Condition 47 holds by the arm's order.** A local `T` is found before an
  export and an import is never read, so a local `T` still wins over an
  imported one.
- **No new lookup dependency in typecheck.** An own-module answer carries no
  `lookup_module` (§3.4). A terminal reached through an export was recorded
  against its home when the installer wrote the export (row AC-1).
- **Returns to `arch` if** a qualified dotted spelling needs a parent step in
  typecheck, in value or pattern position.

**Open edges.**

- Type and impl-target positions have their own self-qualified collapse in the
  type-expression resolver (§7.3.1); this section governs value and call
  positions. The collapse strips a qualifier written as the current module
  without §8.6.5 rule 1's own-home selection, so a bare candidate an import
  supplies can answer it. Removing it, so the own-module arm of types'
  qualified resolution answers type position too, would change which
  programs type position accepts. The trigger is a failing cell in which `cur/T` reaches an imported `T`.

**Grade.** *An own-module spelling in value or call position never resolves to
a binder other than the recursion binding*: **structural** within
`normalize_self_qualified`, whose outcome has no arm that reads a binder, and
**measured** across the crate by the binder check. Its detection proof is in
the change-set:

- the permanent cell `qualified_reference_with_local_verdict_is_refused` plants
  a `VarRef::Local` verdict under a qualified spelling and expects the located
  error, and stays silent for the bare spelling and for a `VarRef::Global`
  verdict;
- `dev` planted the superseded environment collapse: the seven module binder
  cells and the four e2e shadow cells went red with the located error, and with
  the plant removed they were silent (S126 dispatch log).

*An own-module spelling is decided at one point*: asserted with a named
falsifier, a second site in this crate that strips a current-module qualifier.
The decision is one reading of the walk, which the dependency order also
asks (§5.5). The type-expression collapse above is a known second site: it
compares the written qualifier, so an alias that names the current module
does not reach it, and it also requires the walk to answer the current
module (§3.9).

**Evidence.**

- Unit cells:
  - `crates/cranelisp-typecheck/src/checker/tests.rs::qualified_reference_with_local_verdict_is_refused`
    for the binder check;
  - `crates/cranelisp-typecheck/src/program/register/tests.rs::normalize_self_qualified_collapses_only_bare_equivalent_spellings`
    pins each arm, the rehydrated-family exclusion and the untouched spellings;
  - `crates/cranelisp-typecheck/src/program/body/tests.rs`, binders:
    `self_qualified_ref_let_binder_does_not_capture_sec_8_6_1`,
    `self_qualified_ref_match_arm_binder_does_not_capture_sec_8_6_1`,
    `own_module_qualified_parameter_binder_does_not_capture`,
    `own_module_qualified_fn_and_let_binders_outside_own_body_do_not_capture`,
    `own_module_qualified_family_under_same_named_binder_selects_arm`;
  - self-references, each `VarRef::Global` with no `callees` self-edge:
    `own_module_qualified_binders_inside_own_body_do_not_capture`,
    `own_module_qualified_unshadowed_self_call_records_target`,
    `own_module_qualified_name_of_parameter_named_like_definition`;
  - selection: `own_module_qualified_call_selects_local_over_import` (local
    type, carrier and `callees` edge; bare stays ambiguous),
    `own_module_qualified_same_program_call_records_carrier_and_edge`,
    `own_module_qualified_multi_arity_call_selects_arm`,
    `own_module_qualified_call_refuses_argument_fitting_only_import`,
    `own_module_dotted_member_selects_local_parent` and
    `own_module_dotted_member_through_reexported_parent` (a re-exported
    parent answers, an imported one is `undefined variable`);
  - the no-gap miss: `own_module_qualified_miss_is_undefined_without_gap`,
    `own_module_alias_qualified_miss_is_undefined_without_gap`, with
    `foreign_module_qualified_miss_still_yields_gap` as the control.
- E2E, `tests/qualified_self_reference_mc_x3.rs`:
  - the `s126_own_home_*` call cells and
    `qualified_absent_own_member_uniform_diagnostic_neg` for the no-gap miss;
  - `s126_own_home_dotted_*` for own-module dotted members, through the
    qualified chain;
  - `s126_own_home_*_shadow_*` for binder capture, with renamed-binder
    controls.

### 3.8 A colliding module path (row MP-1)

Status: **current design; typecheck has no change for it.** The rule is spec
[§8.11.2.1](../../spec/08-modules.md#81121-module-path-ambiguity), under the
user's ruling "D" (2026-12-14), which replaces "Q51 C". A declaration
`(mod q)` or `(mod- q)` in `M` establishes the child `M.q` and installs no
implicit short alias `q`, and every written module path starts at the top
level unless an explicit alias or `super` rewrites it (§8.6.6 step 3).
`arch`'s [row MP-1](../arch/interfaces.md#module-path-ambiguity-row-mp-1)
has the binary stop writing a declared child's entry into the alias map.
`substitute_module_alias`, `ModuleAliasEntry` and `ResolveError` keep their
shapes, and no public line changes.

**What typecheck meets.**

- **No child alias entry.** Every entry typecheck reads through
  `substitute_module_alias` is an import alias or a public mount (§9.8).
- **A full path starts at the top level.** Inside `M`, `M.q.r/h` names the
  child's subtree and `q.r/h` names top-level `q.r`. The two spellings are
  different paths, so no spelling has two readings and nothing reaches
  typecheck to refuse. Typecheck's one candidate source already yields only
  the written module after alias substitution and never synthesises a child
  (§3.6).
- **The type-expression collapse** (§3.7, §7.3.1) cannot meet a child
  reading: with no child alias, a qualifier written as the current module's
  name can only be that module. §3.7's separate edge, that the collapse lacks
  own-home selection, is unaffected.

**Considered and rejected.** Two earlier designs were withdrawn before
source, both on earlier readings of the rule:

- a use-site refusal inside typecheck, with a contest carried in the alias
  map and a fallible walk;
- typecheck relying on the binary refusing a child declaration that a
  top-level module also names.

Under "D" a child and a top-level module never share a spelling, so typecheck
has nothing to refuse or rely on.

**Grade.** *A qualified path never reaches a child through an implicit
alias.* Within typecheck this is **structural**: the crate's one candidate
source never synthesises a child, so a child reading can only arrive through
an alias entry (§3.6). At the crate's boundary it is **asserted with a named
falsifier**: an alias-map entry that typecheck reads, keyed by a declared
child's bare name, that no import alias or mount declared. A cell that
observes it would show `q/x`, written inside a module that declares
`(mod q)` with no alias, resolving to `M.q`. The binary writes the alias map,
and `qa`'s condition 96 holds the evidence
([S130 evidence delta §6.19](../../tests/plan/s130-evidence-delta.md#619-condition-96-c-module-path-collision-refused-and-condition-76-extended)).
Typecheck holds no cell of its own for it.

### 3.9 A parent reference with no parent (row MP-1d)

Status: **in source (S130).** Spec §8.3.8 and §8.6.6 step 3
admit `super` as a qualifier: inside `a.b`, `super/f` names `a/f`. In a
top-level module `super/f` is an error, and a top-level `super.cl` does not
supply the missing parent. `arch`'s
[row MP-1d](../arch/interfaces.md#super-in-a-qualified-reference-row-mp-1d)
is the fallible walk: `substitute_module_alias` answers
`Option<ModuleFullPath>`, `None` for `super` in a top-level module, and
`cranelisp-types`' qualified resolution answers that case with
`ResolveError::NoParentModule`. Typecheck's public surface does not change.

**What typecheck owes.** A `None` carries no path, so typecheck cannot look
up or load a module named `super`. Its obligation is that the refusal reaches
the user as the reference's located error in every position. It is never
relabelled as "undefined" or "unknown", never dropped as a miss, and never
lifted to a gap.

**The two walk readers.**

| Reader | On `None` |
|---|---|
| The own-module decision, `normalize_self_qualified` (§3.7) | `Written`, with the spelling unchanged. The spelling then goes through resolution, which refuses it |
| The member-absent gap in `resolve_qualified` (§7.3) | No gap. The arm is unreachable in practice, because the scope resolve just walked the same path from the same module and refused first; the `Option` keeps it total with no `unwrap` |

With a parent, both readers are unchanged: `super/f` inside `a.b` is
`Written`, and a member-absent gap names `a`, never `super`.

**Every projection passes the refusal through.** `NoParentModule` stands
beside the walk's other refusals, a private name and a private submodule, wherever a
projection lists them:

- `resolve_qualified`'s hard-error arm serves value position's fallback and
  the qualified constructor pattern (§3.5). Without it the variant falls to
  the `#[non_exhaustive]` catch-all, and the pattern reads "unknown
  constructor in pattern".
- `project_not_found` serves `resolve_type`, `type_head_identity`,
  `resolve_trait_as_written`, `resolve_constructor` and, through `resolve_trait_as_written`, the
  §3.5 stacked bound and §7.3.2 step R. Without it the catch-all relabels the
  refusal as an unknown type, trait or constructor.
- `traits/impl_check.rs::resolve_impl_trait_ref` would otherwise read it as
  "unknown trait".

These paths pass the refusal through without naming it:
`classify_free_value` (its `Refused` arm), the type-expression resolver
(`?`), and `TypePositionFailure::into_form_error`, which records a gap only
for `QualifiedModuleUnknown`.

**Location.** Value position already locates a refusal at the `Var`'s span
(`infer.rs::located`, in `infer_var` and `classify_free_value`), and the type
and trait resolvers pass a real span to the scope resolve.
`resolve_qualified` resolves with `Span::SYNTHETIC`, so a refusal that
reaches `check_constructor_pattern` through `resolve_constructor_entry`
carries no location. `check_constructor_pattern` therefore locates the
refusal at the pattern's span, as value position does at the `Var`. This
covers the private-name refusal too: a private constructor in a qualified
pattern is reported at the pattern, not at the enclosing definition.

**The type-expression collapse asks the walk.** The collapse in
`resolve_type_expr_ctx` (§3.7) compares the written qualifier with the
current module. In a top-level module named `super`, `:super/T` would
therefore read as bare `T` and be accepted, although the walk refuses it.
The collapse is taken only when the written qualifier is the current module
**and** the walk answers the current module. The written-module condition
leaves unchanged the behaviour for an alias that names the current module (§3.7's
open edge). Whether a module may be named `super` at all is `spec`'s open
lead on the row; the guard is correct either way.

**Readers that do not report the refusal.**

- The dependency order reads the walk (§5.5), so a `None` adds no edge.
- The default-body name check (`traits/default_names.rs`) reports only
  undefined names and gaps. It skips a refusal, which inference reports when
  the default body is checked for an implementation, as it does a private
  name.
- `body_order`, `free_value_terminals`, reference recording and the pattern
  candidate count are probes that discard a resolve failure. In each form a
  reporting reader of the same spelling refuses it.

**Grades.**

- *Typecheck never looks up or loads `super`.* **Structural**: `None`
  carries no path, and no typecheck reader has a written-spelling route to
  a table except the collapse, which the walk now gates.
- *The refusal is a located error in every typecheck position.* **Measured**
  by the module rows below, one for each position. A position they do not
  list is **asserted with a named falsifier**: a cell in that position that
  reads "undefined" or "unknown". The residual is that a
  `#[non_exhaustive]` catch-all still defaults a future `ResolveError`
  variant to not-found.
- *The refusal is never a gap.* **Asserted with a named falsifier**: a cell
  in which it arrives as `CheckError::Gap`. No reader turns `None` into a
  gap, and `into_form_error` gaps only `QualifiedModuleUnknown`.

**Module rows, in source.** The fixture has a top-level
module `t`, the current module, and a child `a.b` whose parent `a` holds a
value `f`, a constructor `C` of a type `T`, and a trait `Tr`. The control
checks the same text inside `a.b`. The walk's own rows are in
`cranelisp-types`.

| Row | Home | Observes |
|---|---|---|
| P1 | `program/register/tests.rs` | `normalize_self_qualified` gives `Written("super/f")` in `t` and in `a.b` |
| P2 | `checker/tests.rs` | `resolve_qualified` for `super` from `t` is `Err(NoParentModule)`, not a gap and not `Ok((None, None))`. From `a.b`, with `a` absent from the tables, the gap names `a` |
| P3 | `form/tests.rs` | `(super/f)` and the callee `(super/f 1)` in `t` each give a `CheckError::TypeError` with the variant's message, located at the `Var`'s span, not a `Gap`. In `a.b` both resolve to `a/f`, which is recorded as `VarRef::Global` |
| P4 | `form/tests.rs` | A pattern `(super/C v)` in `t` gives the refusal located at the pattern's span, not "unknown constructor". A private constructor's refusal in a qualified pattern is located there too. In `a.b` the pattern resolves to `a`'s `C` |
| P5 | `form/tests.rs` | The annotation `:super/T`, the stacked bound `:super/Tr` and `(impl super/Tr …)` in `t` each give the refusal's text, not "unknown type" or "unknown trait". Each resolves in `a.b` |
| P6 | `form/tests.rs` | In a top-level module named `super` with a staged `T`, `:super/T` is refused. In `t`, `:t/T` still resolves the in-cluster staged `T` |
| P7 | `checker/tests.rs` | `project_not_found` returns `NoParentModule` unchanged |

Detection proofs:

- With the variant removed from the hard-error arm, P4 reads "unknown
  constructor".
- With it removed from `project_not_found`, P5 reads "unknown type" and
  P7 fails.
- With the pattern's relocation removed, P4's location check fails.
- With the collapse ungated, P6 accepts.

### 3.10 A reference read at a named module (row MH-1)

Status: **in source (S130)**, with one residual at the deferred dispatch
pass, below. Names a macro's author writes in a template bind where the macro
is defined ([spec §9.8](../../spec/09-macros.md#98-hygiene)). `arch`'s
[row MH-1](../arch/interfaces.md#a-macro-templates-references-row-mh-1) puts
`ReferenceScope { Enclosing, Module(m) }` on `Expr::Var`, `SymbolRef`,
`TypeRef` and `TraitRef`. The binary writes `Module` when it reads a macro
clause's result back (`src/marshal.rs::take_clause_result`); typecheck only
reads it, and its public surface does not change.

**The rule typecheck implements.** For a reference whose scope is
`Module(m)`:

- no local binding binds it;
- it is resolved as written at `m`'s top level, with `m` as the referring
  module: a bare name, an alias-led path and `super` alike;
- access to the answer is judged from the module whose source is being
  checked (spec §9.3.4), by `exposed_terminals` at the answer's home;
- a miss is the resolver's error at the reference, and the current module is
  not tried;
- a module to load is the one the walk answers from `m`.

`Enclosing` is read at the module being checked, as an ordinary reference.

**The readers.** Every name read from a reference node passes through the
scope seam, and nothing after resolution reads a variable's name against the
current module again. A resolution wrapper that takes only a `CheckState`
resolves at `state.current_module`, so a reader that hands it a raw name is a
second reader. The readers, and what each reads:

| Reader | Where | Reads |
|---|---|---|
| The own-module decision and binder test | `normalize_self_qualified`, `ValueSpelling::is_local` | The spelling with its scope. A scoped spelling is never local |
| Free-value classification, lookup and reference recording | `classify_free_value`, `classify_scoped_value`, `record_reference_target` | The `ValueSpelling`, resolved at its referring module |
| The overload gate and family key | `overload_key`, `is_overload_family` | The `ValueSpelling`; a scoped one by its family's canonical key |
| Call-position trait dispatch | `infer_apply`, through `try_resolve_callee_trait_method` | The callee's recorded carrier; with none, the spelling, unless it is scoped |
| The auto-curry constructor probe | `infer_apply`, through `callee_constructor_probe` | As call-position dispatch |
| Deferred and value-position trait calls | `try_resolve_trait_method_from_carrier` | The carrier; with none, the spelling at the current module (residual, below) |
| Constructor patterns | `check_constructor_pattern`, `classify_pattern_constructor`, `scrutinee_constructor` | The pattern's `SymbolRef` at its scope |
| Type and trait references | `resolve_type_expr_ctx`, `resolve_trait_as_written`, `resolve_impl_trait_ref` | The `TypeRef` or `TraitRef` at its scope |
| The dependency order and the default-body check | `program/order.rs::free_references`, `traits/default_names.rs` | The spelling with its scope; no binder captures a scoped one. The order's member reading is §5.5's |
| Monomorphisation's self-call split | `traits/monomorphise.rs::collect_self_apply_calls`, `collect_apply_var_calls` | The callee's carrier, through `program/support.rs::callee_identity` |
| The function-value rewrite | `program/support.rs::rename_var_at_span` | Nothing: it writes a current-module storage name and sets the scope to `Enclosing` |
| Ownership inference | `ownership/` | `MonoExpr::Var`'s verdict; the view has no name ([row MH-1b](../arch/interfaces.md#a-resolved-variable-has-no-second-name-row-mh-1b)) |
| The ambiguity diagnostic | `program/finalize/ambiguity.rs` | The spelling of an `Enclosing` `Var`, to name an unpinned binder; text only |

**As-built narrower than designed** (2026-12-16). The deferred pass's `None`
arm in `try_resolve_trait_method_from_carrier` reads the spelling at the
current module, not through the `Var`'s scope. A successfully typed `Var`
always has a carrier (the `Apply` and `Var` totality of
[AST annotation §2.1](ast-annotation.md#21-recording-the-resolution-verdicts)),
so no checked program is expected to reach the arm; only unit seams that skip
inference do. *Asserted with a named falsifier:* a scoped `Var` that reaches
the arm with no carrier. Close it by refusing a scoped `Var` there, as
`try_resolve_callee_trait_method` does, or by deleting the arm once a census
shows it dead.

**Design.**

- **One reading per reference.** A scoped reference is the
  `ValueSpelling::Scoped` arm, and `normalize_self_qualified` takes the scope
  with the name. A
  `Module(m)` spelling is never `Recursion` and never local, and its
  own-module test is §5.5's reading with `m` as the referring module: it is
  own-module when the walk from `m` answers the current module. The resolution
  wrappers a reader reaches resolve at the spelling's referring module.
  A type or trait reference's scope is read the same way, from the
  `TypeRef` or `TraitRef`; a pattern's from its `SymbolRef`.
- **The scope seam.** Resolution at `m` goes through `with_scope` with `m`,
  through `scope_resolve_at` and `scope_resolve_candidates_at`, staging-aware
  when `m` is the cluster's module. There is no second construction of a
  `ResolutionScope`, so lookup-dependency recording (§3.4) holds: an answer read
  at `m` is recorded against the module that answered.
- **Access.** When the referring module is not the module being checked,
  each answer is judged by `exposed_terminals` from the module being checked,
  at the answer's home. That module is `state.current_module`: under a
  resolution-scope switch for a cross-module recheck or an inherited default
  body, it is the home the body was written in, which is where a template
  reference in it was compiled. A refused answer is the walk's
  `PrivateInaccessible`, located at the reference. Among several candidates,
  the refused ones are dropped before types' filter. This sits in the
  wrappers, once (`checker.rs::admit_from_module`), not in each reader.
- **Misses and gaps.** A bare miss at `m` is the resolver's error. `m` is
  loaded, since its macro ran, so no gap is raised for it. For a qualified
  scoped reference, the gap arm of `resolve_qualified` (§7.3) walks from
  the referring module, so the gap names the module `m`'s reading reaches.
  `super` is read against `m` (§3.9).
- **After resolution, the carrier.** Everything after `infer_var` reads the
  recorded `VarRef`: call-position and deferred dispatch dispatch from the
  callee's `VarRef::Global` (`try_resolve_selected_trait_method`), and
  monomorphisation tells a self-call by the callee's carrier equalling the
  enclosing definition's identity, not by spelling.
- **Ownership reads the verdict** (row MH-1b; below).
- **The dependency order.** `free_references` does not let a binder capture
  a `Module(m)` reference, and the U1 member reading uses its scope. The
  default-body check reads the same.
- **The binder check** (§3.7) also refuses a `Module(m)` reference whose
  recorded verdict is `VarRef::Local`.
- **The ambiguity diagnostic** names a binder only for an `Enclosing` `Var`.

**Ownership after row MH-1b.** The walkers read `MonoExpr::Var`'s
`resolution`:

| Reader | Reads |
|---|---|
| `classify.rs`, the callee of an unresolved-at-node call | `Global(fq)`: the terminal kind of `fq`. `Local`: a closure-valued binding, Decision 24. A `Var` callee is `Summarised` by its `FQSymbol` |
| `transfer.rs`, `walk_var` | `Local`: the binder map. `Global(fq)`: a value use of `fq`, never a param use |
| `transfer.rs`, `collect_free` (the capture set) | Only a `Local` verdict that no inner binder binds is a capture; a global is never one |
| `uniqueness.rs`, consuming-use count and fresh-root test | Only a `Local` verdict counts against a tracked or fresh binding |
| `confinement.rs`, the two argument tests | Only a `Local` verdict can be a parameter of the walked body |

- **Global identity.** `terminal_kind` and `summary_of` take an `FQSymbol`.
  A cluster member is `fq` in the current module whose symbol is a member;
  any other `fq` is read from its own module's entry. Nothing re-resolves a
  spelling at the current module, so a global answers the same in every
  walker. `value_uses` is a set of `FQSymbol`s.
- **Calls from a resolution product.** A `Summarised` key
  taken from `resolved_call` (a trait instance's mangled name, a builtin) is
  not a variable's spelling and never meets a binder map. It is
  `CalleeKey::Resolved`, beside `CalleeKey::Global` for a variable's verdict.
- **Binder maps are keyed by the verdict's binder spelling.** A walker
  consults a binder map only for a `Local` verdict, so a global can no longer
  take a binder's facts. Shadowing among locals stays with each walker's
  lexical scoping. Considered and declined: keying by the
  binder and its binding form's span, which would also close a walker whose
  scoping disagrees with typecheck's for two locals of one spelling. It needs
  the binding form's span at every binder the view carries, and row MH-1
  does not change shadowing among locals.

**Safety register.** The ownership walkers fall under
[R1](../arch/safety-invariants.md) (ownership-summary truth: a global given
a binder's facts, or a binder given a global's summary, can elide an
operation the value needs), R8 (RC balance) and R10 (resolve-once: no
consumer re-derives an identity typecheck recorded). They also fall under
its row for a variable's identity after typecheck, which is its verdict.
Call-position dispatch and the self-call split fall under R10: a re-derived callee can select another implementation, or drop a
demand that a keyed read then misses. The dependency order falls under no
register row; a wrong order refuses or generalises differently, and is a
language-conformance fault.

**Grades.**

- *After typecheck, a global is never read as a binder.* **Structural**:
  `MonoExpr::Var` has no name, and a binder map is reached only from a
  `Local` verdict. Residual, **asserted with a named falsifier**: a walker
  whose lexical scoping disagrees with typecheck's binder identity for two
  locals of one spelling. Row MH-1 does not change that exposure.
- *A scoped reference is resolved at its module, in every typecheck
  position.* **Structural** for the readers that take a `ValueSpelling` or
  a reference type carrying the scope. **Measured** by rows S1–S9. The
  residual is the deferred pass's `None` arm, above.
- *Before the view, nothing after resolution reads a variable's name
  again.* **Asserted with a named falsifier**, held by rows S3, S9 and S10:
  a reader that passes an `Expr::Var`'s or a reference type's `name` to a
  resolver or a binder map. The name fields are public, so the crate cannot
  forbid the read.
- *Access is judged from the module being checked.* **Structural** within
  the wrappers. Measured by S4.

**Module rows, in source.** Typecheck rows S1–S10 and S12 are built by hand
with scoped nodes. The current module is `c`. The template's module `m`
defines `f`, a private `g`, a type `T` with constructor `C`, a trait `Tr`
with method `tm` and an implementation, an overload family `ov`, and
`seven`. `c` defines its own `f`, `T`, `C` and `seven`, and binds `f` locally
where a row says so. Each row has an `Enclosing` control. Ownership rows W1–W5 build `MonoExpr` nodes with verdicts, in
which a global `m/f` and a local binder `f` share a spelling.

| Row | Home | Observes |
|---|---|---|
| S1 | `form/tests.rs` | A `Module(m)` `f` under a caller binder `f` resolves to `m/f`, records `VarRef::Global(m/f)`, and adds `m/f` to `callees` |
| S2 | `form/tests.rs` | The callee `(f 1)` and `(ov 1)`, scoped, select `m`'s definition and family; an under-applied scoped `C` is refused as a constructor of `m`'s `T` |
| S3 | `form/tests.rs` | A scoped `tm` dispatches to `m`'s `Tr` in call position, deferred, and as a value, while `c` has a value named `tm` |
| S4 | `form/tests.rs` | A scoped `g` is refused as private from `c`, located at the `Var`; a public one is accepted. Under a recheck switch to `m`, `g` is accepted |
| S5 | `form/tests.rs` | A scoped `nope` is undefined at the `Var`, although `c` defines `nope`; no gap |
| S6 | `checker/tests.rs` | A scoped `q/h`, where `m` aliases `q` to an unloaded `n`, gaps on `n`. A scoped `super/h` with `m` = `a.b` reads `a` |
| S7 | `form/tests.rs` | A scoped pattern `(C v)` resolves `m`'s `C` |
| S8 | `form/tests.rs` | A scoped `TypeRef` `T`, and a scoped `TraitRef` `Tr` in a stacked bound and an impl's trait slot, resolve `m`'s |
| S9 | `program/order/tests.rs`, `form/tests.rs` | A scoped `f` under a caller binder `f` is a free reference for the order and the default-body check; a scoped `seven` inside `c`'s `seven` adds no edge |
| S10 | `program/mono_collect/tests.rs` | A scoped `seven` called inside `c`'s `seven` is not a self-call, and demands `m/seven` |
| S12 | `checker/tests.rs` | A planted `VarRef::Local` under a scoped reference is the binder check's located error |
| W1 | `ownership/classify` tests | A `Global(m/f)` callee is `Summarised` by `m/f`; a `Local` callee `f` is Decision 24 |
| W2 | `ownership/transfer` tests | A `Global(m/f)` value use beside a parameter `f` is a value use of `m/f` and widens no parameter; the capture set of a lambda using it holds no `f` |
| W3 | `ownership/uniqueness` tests | A `Global(m/f)` use beside a tracked fresh binding `f` adds no consuming use, so the binding stays a unique root |
| W4 | `ownership/confinement` tests | A `Global(m/f)` argument beside a parameter `f` sets no spark operation on the parameter |
| W5 | `ownership/fixpoint` tests | `terminal_kind` and `summary_of` answer `c/seven` (a cluster member) and `m/seven` differently |

Detection proofs: with each pre-view reader restored to the spelling, its row
fails (S3 for dispatch, S9 for the order, S10 for the self-call); with the
wrappers' access step removed, S4's refusal leg accepts. For W1–W5, a planted
walker that maps `Global(fq)` to `fq.symbol` and consults the binder map with
it fails each row.



---

## 4. Quality attributes

- **Simplicity (Principle 6).** One cluster path, one `TypeExpr` resolver, one
  unification seam and one scope-resolution seam. New behaviour extends these
  seams; a parallel pipeline, resolver or walker is a defect.
- **Observability.** `CheckResult` and the located `CheckError` are the
  diagnostic product. The only trace surface is the symbol-table-ensure hook
  (`design/int/heisenbug-race-closure.md` §8.3.4); per-symbol introspection is
  backend's and `int`'s.
- **Performance.** Cross-module resolution is per-symbol chain-follow; no spec
  criterion pins typecheck time, and performance work waits for a measurement.
- **Testability (Principle 5).** `check_forms` takes its tables as arguments, so
  unit tests drive it through `TestFixture` over `cranelisp-types` alone, with no
  `cranelisp-primitives` dependency.

---

## 5. Pipeline inside `check_forms`

1. **Pass 1 — register** (`program/register.rs`). Each form installs its
   canonical declarations and exposes their module-scope candidates under
   `spec/08-modules.md` §8.6.4: type definitions, trait declarations and
   methods, trait impls, and signature schemes. Distinct canonical declarations
   sharing a spelling are candidates; those that overlap refuse the cluster at
   the end of its inference (§5.3), and use sites select among the rest
   (`use-site-candidate-selection.md`). No body is checked.
   - **Declaration tiers** (S127, ACT-0985 item 2; `spec/05-definitions.md` §5.13.1). A written
     type may name any type or trait of the cluster, wherever it is declared,
     so Pass 1 runs in tiers ordered by what each consumes. Each tier is one
     sweep in form order; `program/register.rs::register_cluster` runs them.
     1. *Type headers.* Every type definition installs a header through
        `crates/cranelisp-typecheck/src/adt.rs::seed_type_header`, the one header installer: its name, type
        parameters and visibility, read from the form with no type resolved,
        and an empty constructor list. A type already resolving to this
        definition (a retry, or a REPL redefinition) keeps its entry. No
        later tier reads a header's constructors: a written type needs only
        the name and arity, and the type's own registration in tier 3
        replaces the header with the complete `TypeDefInfo`.
     2. *Traits.* Every trait declaration classifies its method tails
        (`s116-method-signature-resolution.md`), resolves its method schemes
        against the cluster's type headers, and installs its declaration.
     3. *Written types.* Type definitions (their constructor and accessor
        schemes) and definition signatures resolve, in form order, each
        against every type header and every trait of the cluster.
     4. *Implementations.* Every `impl` runs steps 1–7 of
        [traits §3](traits.md#registration-pipeline), against complete traits
        and types.
     5. *Default-body names.* With every registration of the cluster
        complete, each default body of the cluster's trait declarations is
        checked for undefined names
        ([traits §4.1](traits.md#41-undefined-names-in-a-default-body-are-refused-at-the-declaration)).
        This is a definedness check, not a body check, so §5.2 item 1 holds.

     Nothing in a tier reads what a later tier installs. A cluster that fails
     reports the first error of the earliest failing tier, which may come from
     a form later in the source than another erroneous form. Evidence:
     `crates/cranelisp-typecheck/src/program/register/tests.rs::written_types_name_types_and_traits_declared_later_in_the_cluster`
     and its negative leg. A trait-method signature that names a trait (a
     bound on a variable other than `Self`) has no legal spelling yet
     ([ACT-0985](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-0985-typecheck-forward-reference-and-hkt-intake.md),
     condition 55); when one lands, tier 2 resolves it against every trait of
     the cluster, not only the traits before it in form order.
   - **Every implementation's shell is staged in Pass 1**, and its method bodies
     are checked in Pass 2, as a node of the dependency order
     ([§5.4](#54-dependency-order-and-binding-groups-condition-54);
     [traits §3](traits.md#registration-pipeline)).
     `program/register.rs::register_cluster` drives Pass 1 for `check_forms` and
     the test driver alike, and hands the staged implementations on to Pass 2.
2. **Pass 2 — body check** (`program/body.rs`). Algorithm W checks each body
   against its registration, in dependency order by binding group (§5.4). The
   checked AST and initial canonical callees stay
   in the private body ledger (`checked-body-publication.md`); active expression
   and resolution facts stay on `CheckState`. Initial callees come from
   `crates/cranelisp-typecheck/src/program/callees.rs::harvest_callees`.
3. **Finalize** (`program/finalize.rs`). Generalisation, overload resolution and
   the multi-signature back-flow drain (`monomorphisation.md` §11), the
   ambiguity backstop, the two post-settlement monomorphisation harvest windows
   (`monomorphisation.md` §3.3), and final publication: each body's AST and
   complete callee set are published together, once
   (`crates/cranelisp-typecheck/AGENTS.md` §"`callees` completeness"). The
   ownership pass then runs over the published concrete bodies
   (`design/typecheck/ownership-inference.md` §1.2).

All writes go through `SymbolTableAccess`. `int` commits the staging table only
when the whole cluster succeeds.

### 5.1 Per-form dispatch

`check_forms` drives the crate-private per-form entry `program::check_form` once per
form per pass, merges each `FormCheckResult` into one `ModuleCheckAccumulator`, then
calls `finalize_check_result`. None of these is public; `check_forms` is the entry.

| Form | Pass 1 (`Register`) | Pass 2 (`CheckBody`) |
|---|---|---|
| Type definition | Register the type and its constructors (`adt.md`). | Nothing. |
| Trait declaration | Register the declaration and its methods ([trait declaration](traits.md#2-trait-declaration)). | Nothing. |
| Trait impl | Register the impl and stage its shell ([trait implementation](traits.md#3-trait-implementation)). Its written and generated method bodies are checked in Pass 2 with its binding group (§5.4), which returns the checked definitions. `register_cluster` stages it directly; the per-form `Register` arm for an `impl` runs all nine steps for one form and is reached only by in-crate tests. | Nothing. |
| Single-signature definition | Record the body's registration (fresh parameter and return variables) in the body ledger. | Check the body against that registration. An impl method already checked in Pass 1 is skipped. |
| Multi-signature definition | Register one entry per clause (`monomorphisation.md` §11). | Check each clause body; overload settlement happens in finalize. |

A REPL expression reaches typecheck already wrapped as a zero-parameter definition
named `__expr` and is checked like any definition; it is a monomorphisation root
(`monomorphisation.md` §3.2). The test-only driver (`program/test_driver.rs`)
performs the same wrapping for in-crate tests.

### 5.2 Pass invariants

1. **Every registration precedes every body check.** Checking a body whose
   definition was never registered is an error, not an implicit registration.
   This is what lets a body call a definition later in the cluster (spec §3.5.2),
   and an implementation body use an implementation declared later (spec §5.13.1).
   Implementations meet it because every shell is staged in Pass 1 and every
   implementation body is checked in Pass 2 (§5 item 1); two forms for
   one `(trait, type)` pair refuse the cluster ([traits §3](traits.md#registration-pipeline) step 7).
2. **Pass 1 runs in declaration tiers, each in form order** (§5 item 1). The
   tiers are ordered by dependency, and no other ordering exists. The method
   definitions produced by impls, explicit and generated, are registered after
   the last binding group, and no pass checks their bodies again. A body may
   refer to any definition in the cluster, and a declaration may refer to any type
   or trait in the cluster (spec §5.13.1).
3. **One `CheckState` per cluster.** All bodies share one substitution, so a call
   in one body constrains the callee's registration variables until the callee
   is generalised. Each binding group (§5.4) starts from the trait constraints
   Pass 1 left.
4. **Settlement follows all bodies.** A binding group's schemes are generalised
   and written back when the group closes, so later groups instantiate them
   ([§5.4](#54-dependency-order-and-binding-groups-condition-54)); that writeback neither settles nor publishes. Final generalisation,
   overload settlement and monomorphisation run in finalize, after every body
   has been checked, so a body's expression types are provisional until then.
   Nothing is published before finalize (§5 step 3).
5. **One accumulator per cluster, owned by one call.** The accumulator is created
   before Pass 1 and consumed by finalize. It is never shared across threads; each
   `int` worker owns its call's `CheckState` and accumulator (§7.1).

### 5.3 Overlap at registration (row OV-1)

Status: **in source (S127).** `arch` approved the direction and the exact
signature of the public function below on 2026-12-07
([row OV-1](../arch/interfaces.md#overlap-at-registration-row-ov-1)). The
comparison is `overlap.rs`; asker 1 is `program/finalize.rs::check_cluster_overlaps`;
asker 2 is `check_exposure_overlap`, called by the installer in `src/imports.rs`.

**Requirement.** Spec §8.6.4 refuses a module when two distinct value
declarations under one of its spellings have inferred, generalised schemes that
unify on type structure, bounds disregarded. For a multi-signature declaration,
one unifying pair of constituent signatures suffices. The refusal does not wait
for a use, and §8.6.5 selection applies only after registration succeeds; §8.8.3
applies the rule to the implicit prelude's names.

**One comparison, two askers.** The crate-private `overlap.rs`, beside
`candidate_selection.rs`, owns the comparison, because unification is this
crate's. Typecheck asks it at the end of a cluster's inference, and the binary's
installer asks it through one public function before it writes a batch of
import or export exposures. Neither asker compares schemes itself.

- **The pair.** Two candidates of one spelling with distinct terminals, each a
  value declaration in the sense of candidate selection's value role: a
  callable, a trait method or an overloaded family. A family contributes
  every clause, not only its first, through the constituent projection that
  use-site trials also read ([selection §5.5](use-site-candidate-selection.md#55-multi-signature-candidates-s127-t-msig)). Each constituent signature of one is
  compared with each of the other's. All type variables, quantified or free,
  are renamed apart into a scratch range. The pair is then unified on a
  scratch substitution through the one unifier (`unify.rs`), with no rigid
  variables and no constraint discharge. One success is an overlap.
- **No side effect.** The comparison reads no `CheckState`, advances no
  fresh-identifier counter and writes no table. This is structural for the
  shared comparison: `overlapping_constituents` takes only the two
  declarations' schemes, and renames into identifiers counted down from the
  top of the identifier range, clear of every variable either scheme holds.
- **The candidates of a spelling** come from the `resolve_candidates` that
  use-site selection reads. That is the module's view, staged over live, united
  with the prelude's public candidates when the module has the fallback,
  deduplicated by terminal, then filtered to value declarations. Lexical scope
  never enters. Types, traits and macros are never compared (§8.6.4 category
  separation).

**Asker 1: the end of a cluster's inference.** The comparison runs in finalize
after the overload drain, the final auto-curry drain and
`regeneralize_only_polymorphic`, and before the test-function roots
([monomorphisation §3.3](monomorphisation.md#33-the-driver-and-its-settlement-windows)
step 4). From that point the substitution no longer changes any cluster
declaration's type; every later step validates, mints instances or publishes.

- **What is compared.** Every value declaration the cluster registers is
  compared, under every spelling the module's table holds it:
  - definitions and each clause of a multi-signature definition;
  - the constructors and accessors of its types;
  - the methods of its traits.

  Each is compared against every other value candidate of that spelling:
  cluster siblings, the module's earlier live declarations, its imports and
  exports, and the prelude's names. A pair with no cluster member is not
  compared again, because it passed one of the two askers when its later
  member entered.
- **The cluster declaration's scheme** is its registered type under the
  settled substitution, generalised over what remains free: what finalize
  will publish. It is not a written signature, and not a test root's concrete
  instance, which step 4 mints afterwards.
- **The refusal** is a located `TypeError`, so the live table is unchanged. Its
  location is the declaration's name in its defining form, or the type or
  trait declaration for a derived member. It names the spelling, both
  canonical terminals and both types rendered by the one renderer (§8.3).
  When several pairs overlap, it names the first cluster declaration in
  source order, then the other terminal least in display order. The wording is
  `dev`'s.

**Precedence.** Spec §8.6.4 refuses an overlapping pair whether or not it is
used, and requires the refusal to name the spelling and both declarations. It
also compares inferred schemes, so a pair with a cluster member cannot be
decided before that member's inference ends. The order of diagnostics follows
from where each pair can first be decided:

1. **An exposure pair is refused first.** The installer asks
   `check_exposure_overlap` before it writes an import or export batch, which
   is before any cluster of the module is inferred. A pair of imports, exports
   or the prelude is therefore reported as an overlap before any use of the
   spelling is inferred, and no use-site ambiguity can stand in its place.
2. **A cluster's inference errors come next, and end the cluster.** Every
   located error raised before finalize step 4 is reported as it is today and
   the comparison does not run: a Pass 1 tier error, an impl-body error, a body
   type error, and a use-site no-match or ambiguity, including an ambiguity
   between the two members of an overlapping pair. The pair is still refused
   at the next compile in which the cluster infers. This is the one case where
   a refused pair is reported as something other than an overlap; the
   ambiguity diagnostic names both declarations.
3. **The cluster-end overlap comes next.** A cluster that infers reaches
   step 4, so its pairs are refused whether the spelling is unused, every use
   is qualified, or a use selected one candidate.
4. **Everything after step 4 comes last:** the test-function roots, the
   ambiguity backstop, the declared-bound check, monomorphisation and
   publication. An overlap therefore precedes a residual-type ambiguity or a
   declared-bound error in the same cluster, and a refused cluster publishes
   nothing, so the live table is unchanged and, at the REPL, an earlier
   declaration still answers.

- **Why step 4.** Multi-signature registration (step 2), the overload and
  auto-curry drains (step 3) and `regeneralize_only_polymorphic` are the last
  steps that change a cluster declaration's type. Earlier, a scheme would not
  be the inferred one §8.6.4 compares; later, an error unrelated to overlap
  could pre-empt it.
- **Considered and rejected: parking the use until the cluster end** so that
  the overlap is reported in place of item 2's ambiguity. An overlap of a
  cluster definition cannot be decided during settlement, because the
  definition has no scheme before finalize (§5.2 item 4), so reporting the
  overlap first means deferring every several-survivor verdict. That costs:
  - a change at every site that reports a several-candidate verdict, for value
    and pattern;
  - a tolerance invariant over every step between body settlement and the
    comparison (deferred trait re-resolution, multi-signature registration,
    both drains, the re-generalisations), graded only as asserted with a
    falsifier;
  - an exclusion rule for declarations whose type reaches a parked anchor, and
    a retry rule for parked uses;
  - weakened constraints, under which a later use can select a candidate the
    parked choice would have excluded and fail with a consequential
    diagnostic, which is a worse message than the ambiguity it replaced.

  It buys a different diagnostic for a module that is refused either way, and
  whose ambiguity message already names both declarations. Reopen if `spec`
  states that the overlap diagnostic must precede a use-site ambiguity for a
  pair with a cluster member.

**Asker 2: the installer, through one public function.**

```rust
pub fn check_exposure_overlap<C, L>(
    symbol_tables: &SymbolTables<C, L>,
    module: &ModuleFullPath,
    prelude_fallback: &PreludeFallback,
    exposures: &[(Symbol, FQSymbol)],
    span: Span,
) -> Result<(), CranelispError>
where
    C: CodeStore,
    L: LinkerStore;
```

- **What it compares.** Each exposure is a local spelling and the terminal it
  binds. It is compared against the module's existing candidates of that
  spelling in its live table, with the prelude's public candidates when the
  module's fallback bit is set, and against the batch's other exposures of the
  same spelling. A terminal already present is the same declaration and is
  skipped. A REPL module's earlier definitions are live, so an import entered
  after a definition is compared with it.
- **Published schemes only.** The installer installs only from a module whose
  generation has published
  ([int §6.11](../int/int.md#611-module-cycles-at-publication)), so every
  terminal's scheme is complete. A terminal with no declaration in its home's
  table is an internal error located at `span`, never a gap.
- **The refusal** is `CranelispError::TypeError` at `span`, with the wording of
  the cluster-end refusal. When several pairs overlap it names the least
  spelling, then the least pair of terminals, in display order. Batch order,
  which a glob takes from table iteration, never decides which overlap is
  named.
- **Caller obligations, for the rustdoc.** Call it before writing any exposure
  of the batch. Hold no guard on any table across the call. `span` only
  attributes the refusal. A local spelling is bare, so no alias table is read.
- **Types reused unchanged.** `CranelispError` is the error the installer
  already returns. `CheckError` is not used, because its `Gap` arm cannot
  arise here. The exposure pair uses the published `Symbol` and `FQSymbol`.
  The installer's own `(local, source, visibility)` record stays private,
  because visibility does not bear on overlap.

**Neither asker covers the other** (`arch`'s return condition). The installer
runs before any cluster of the module is inferred, so it cannot see a
definition's scheme. The cluster end sees only pairs with a cluster member, and
a module or REPL turn that only imports runs no cluster.

**Cache schema.** A module cached before the check may hold a pair it
refuses, so `CACHE_SCHEMA_VERSION` steps once (row OV-1). The step is the
backend's constant and rides S127's one schema step with the backend's wave;
typecheck takes no step of its own.

**Grade.** Measured, not structural: the table can still hold an overlapping
pair, and the two askers keep it out.

- **Module tests** in `crates/cranelisp-typecheck/src/overlap/tests.rs`:
  - *the comparison and asker 2:* a definition beside an import; a
    constructor beside a function; an accessor beside a trait method; two
    multi-signature families sharing one clause shape, in either clause
    order; a prelude name under the fallback; two constrained schemes with
    different bounds; and, kept, distinct non-unifying types, one terminal
    reached by two routes, a suppressed prelude, a type beside a function of
    its spelling. The named overlap does not depend on batch order;
  - *asker 1, through `check_forms`:* a cluster definition beside an
    overlapping prelude name; cluster siblings in either order; a family
    clause beside an inferred scheme; a trait method beside a sibling
    accessor; and the precedence list above.
- **The `e2e` cells** are `qa`'s, for spec §8.6.4 (condition 51).

**Not in this design.**

- The definition/export restriction (condition 48) stays the binary's gate.
- An impl-fixed binding does not bear on overlap. The comparison reads a
  trait method's scheme as published and disregards its bounds, their bindings
  included.
- `qa`'s count of refusals in `stdlib/`, `examples/` and `exemplar/` bears on
  wave planning, not on this design.

### 5.4 Dependency order and binding groups (condition 54)

**Requirement.** Spec §3.5.2 (condition 54): a definition is generalised before
its users wherever it is written, and a recursive group is one binding group,
monomorphic inside (§3.10). So `(defn g [x] x)` written after two users at `Int`
and `Float` is accepted, as it is when written first.

**The order.** `program/order.rs::body_check_groups` returns Pass 2's binding
groups. `program/register.rs::check_cluster_bodies` iterates them, for
`check_forms` and the test driver alike.

- **Nodes** are the cluster's definitions, single- and multi-signature, and
  its `impl` forms (below). Every other form comes first, one per group;
  Pass 2 does nothing for them.
- **An edge** runs from a definition to each cluster definition its bodies
  reference *free*, bare or qualified by a path that names the own module
  (§5.5). A parameter, a
  `let` or `ParBind` binding (in sequence), a lambda parameter and a match-arm
  binder are locals in their scope and add no edge. The graph is syntactic,
  read from the expanded forms before inference; a spelling that names a
  cluster definition is an edge whatever it later resolves to.
- **Why binders matter.** Grouping decides generalisation. A false edge that
  closes a cycle merges two groups and makes a polymorphic helper monomorphic
  for its user: `(defn id [use] use)` beside `(defn use [] (if (id true) (id 1) 0))`
  must stay two groups.
- **Groups** are the strongly connected components (Tarjan), emitted callees
  first. Independent definitions keep form order, and a group's members are
  checked in form order.

**Generalisation per group.**

- **A group of one** is generalised and written back at its body boundary
  (`program/body.rs::determine_fn_state`), constrained or not
  (`monomorphisation.md` §5.1). Its own name inside its body stays monomorphic.
- **A group of two or more** shares one constraint frame: the Pass-1 constraint
  snapshot is restored once for the group, not per member. `CheckState::binding_group`
  holds each checked member's function type; no member is written back while
  the group is open, so every reference among members is monomorphic.
  `close_binding_group` generalises every member after the last is checked,
  writes each scheme back, and reports the constrained members.
- **Nothing is re-settled before a later body.** A scheme that names a variable the
  drain decides is generalised again at its release
  ([traits §7.0.7](traits.md#707-what-the-drain-discharges-and-when-it-mints)).

**Implementations are nodes of the order.** Each `impl` form is one node; its
method bodies, written and inherited, are checked together in its
[traits §3](traits.md#registration-pipeline) step 8 when its group comes.

- **Edges out of an implementation:** its bodies' free references to cluster
  definitions and to trait methods, counted as for a definition. An inherited
  default body counts with the implementation that inherits it.
- **Edges into an implementation:** from every node, definition or
  implementation, whose bodies spell free a name that resolves to a method of
  the implementation's trait. The resolution is the checker's own, so a
  renamed import or a dotted member reaches the method it names; an inherited
  default is read in the trait's home. Dispatch cannot be resolved
  syntactically, so the edge goes to every cluster implementation of that
  trait. It is needed because `settle_dispatch` unifies a use's type with the
  selected implementation method's checked scheme. That scheme exists only
  once the implementation's body is checked, and a method whose result the
  trait leaves unannotated (`(deftrait Defaults (value [self] 17))`) has no
  other source for it, so its caller would be left ambiguous.
- **Inside an implementation,** bodies are checked callee first, and what no edge
  orders keeps declaration order ([traits §7.0.2](traits.md#702-every-dispatch-is-refined-where-it-settles)).
- **Inside a group,** implementations are checked first, in form order, then
  definitions in form order, and the group closes as before. A group with no
  implementation is unchanged. What the definitions share with the implementations'
  bodies is undecided until the group closes
  ([traits §7.0.11](traits.md#7011-what-a-binding-group-shares-stays-undecided-while-it-is-open),
  built). Each implementation still starts from the
  Pass-1 constraint snapshot.
- **The cost is conservative grouping.** An implementation body that calls a
  definition which names the trait's method closes a cycle even when the call
  dispatches elsewhere; the definition is then monomorphic for that body, as
  any recursive group member is. Sound; over-restrictive only for that shape.
  Narrowing the in-edge to methods whose trait result is unannotated was
  considered and not chosen: the refinement reads the checked scheme for every
  implementation, and a polymorphic target's method scheme is generalised
  only after its body.
- **Considered and rejected: refinement from declared types only.** Requiring
  every trait-method result to be annotated would make legal programs
  illegal (spec §7.1, §7.1.5); that is a normative change, not this crate's.
- **What does not move.** Shell staging and the duplicate-pair refusal stay in
  Pass 1, so a body can dispatch to any implementation of the cluster (spec
  §5.13.1). Pending overload and auto-curry work still joins the finalize
  drain (defect 1074). The SH-1 frame holds staged shells from Pass 1 to the
  implementation's group, and an error anywhere between abandons every
  implementation not yet checked, as a Pass-1 failure does.
- **Realisation.** `order.rs::ImplOrderNode` holds each staged
  implementation's ordinal, its trait's methods and the defaults it inherits.
  `check_cluster_bodies` checks a group's implementations first, through
  `check_pending_trait_impls` over just those, then its definitions. The
  checked method definitions are registered once, after the last group, and
  the error exits abandon the unchecked pending set.
- **Falsifier.** A definition whose result depends on a same-cluster
  implementation checked after it, which shows as an `ambiguous type` at a
  caller of an unannotated trait method. Measured by the three `spec_07_traits`
  cells (`default_method_body_resolves_in_trait_defining_module`,
  `impl_with_no_methods_inherits_every_default`,
  `s124_default_undefined_override_dispatches`): an inherited default and a
  written override with unannotated results, called from `main`, are
  accepted; annotating the trait's result or the caller is the control. The six §19.29 cells
  ([S127 evidence §19.29](../../tests/plan/s127-evidence-delta.md#1929-two-predictions-from-designtypecheck-as-probes))
  stay green. Module tests:
  `a_definition_naming_a_trait_method_follows_the_traits_implementations` and
  `a_cycle_through_dispatch_is_one_group_implementations_first`
  (`program/order/tests.rs`), and
  `unannotated_inherited_result_is_settled_before_its_caller`
  (`program/body/tests.rs`).

**Evidence.** `program/order/tests.rs` (callees first, a group in form order,
locals add no edge), and in `program/body/tests.rs`
`helper_written_after_its_users_is_generalised_before_them`,
`recursive_group_generalises_only_after_every_member_is_checked` and
`a_local_named_like_a_definition_adds_no_dependency`. The e2e
cells are in [S127 evidence §19.23](../../tests/plan/s127-evidence-delta.md#1923-acceptance-of-1922-two-attributions-and-cells-for-three-review-findings).

#### A contested name waits for an implementation, and joins no group

Designed S130, with [traits §3.11](traits.md#311-a-bound-is-satisfied-only-where-the-implementation-applies);
in source, not yet accepted. A contested name is settled at the end of the body that holds it. Where an
implementation of the cluster decides a candidate's bound by its binding, or by a bound its
body adds, that body must come first, and nothing in the references says so.

**Waiting edges,** beside the reference edges above:

- from a node whose body spells free a name with several value candidates, to each implementation
  in the cluster of a trait that bounds a candidate. The candidates' schemes are read after Pass 1;
- from an implementation, to each implementation in the cluster of a trait that bounds its target.

**A waiting edge orders and never groups.**

1. Take the strongly connected components over both kinds of edge, callees first.
2. Inside a component of more than one node, drop every waiting edge that joins two of its members,
   and take the components of the reference edges alone.

So the groups are exactly those of the reference edges. What is generalised, and where, does not
change, and a cluster without a waiting edge keeps its present order. Which edges are dropped
depends on the edges alone and not on the order of the forms.

**A choice uses only what the order guarantees.** While a body is checked, a candidate's bound reads an
implementation's binding and its body-added bounds only if that implementation is reachable from the
body by kept edges and is in an earlier group. Otherwise they count as undecided and remove no
candidate, even when that implementation happens to have been checked. Its target and written bounds are known
from Pass 1 and are always read. So each verdict is the same for every order of the forms.

| Case | Verdict, in every order of the forms |
|---|---|
| The body waits for the implementation | The one candidate left is chosen |
| **The implementation calls the body,** directly or through others | The waiting edge is dropped and the body goes first, as a callee does. If only the binding or a body-added bound would decide, the name is ambiguous, and a qualified name cures it. Deciding it would need the implementation's body, which needs the body's type |
| Two bodies and two implementations, each waiting for the one that calls the other | Likewise: the waiting edges in the component are all dropped |
| **The implementation's method ends in a call of a several-clause function,** and only the binding would decide | Ambiguous. The call's clause is selected in the drain, after every body, so the binding is still a variable when the choice is made. It is undecided, though the body came first. The cure is a qualified name, or a type on the call or on what hands its result on: `(defn ee [x] :primitives/Int (u2 x))` |
| A candidate defined in this cluster, whose bound is inferred and not written | Pass 1 does not show the bound, so there may be no edge. If the implementation is reachable by reference edges, it is read; if not, ambiguous |

*Not chosen: ordinary edges.* They close a cycle where an implementation calls the body, and the
group makes that body monomorphic. `(defn u [y] (let [k (pk true)] y))` with `(u true)` and `(u 1)` in an
implementation's method is accepted today, and would be refused. *Not chosen: ambiguous when the
`impl` is below the use:* the meaning would depend on the order of the forms.

*Not chosen: settle the several-clause call before the choice.* Either each group settles
as it closes, which rebuilds finalize and was declined in
[traits §7.0.7](traits.md#707-what-the-drain-discharges-and-when-it-mints), or the choice looks ahead at
the queued call, which is a second reader of an undecided type and can need a chain of them. Neither is small, and
what is gained is a program that one annotation cures. Language §8.6.5 says that filtering *may* be
revisited and does not require it. The verdict is the same in every order, and as it was before.

**What can change for an existing program.** Only one with a waiting edge: the body moves after an implementation it
did not name. When two errors exist, the one reported first may be another. No group changes.

*Grade.* Groups unchanged: **structural,** since they come from the reference edges alone. One verdict in
every order: **measured.** Falsifier: a cluster whose verdict or value changes when its forms are
permuted.

The groups, and WE6, are in `program/order/tests.rs`; WE1 is BS7's own leg in `traits/target/tests.rs`; the
others are in `traits/target/tests/waiting.rs`.

| Row | Observes |
|---|---|
| WE1 | BS7 with the `impl` above and below the use, by a binding and by a body-added bound: one answer |
| WE2 | An implementation that calls the body, at two types: accepted as today, with the groups unchanged. Where only its binding would decide: ambiguous, in both orders |
| WE3 | The two-body, two-implementation cycle, in every order of the four forms: one verdict |
| WE4 | A target's bound on a trait whose implementation, below, decides by its binding: one answer |
| WE5 | An implementation's own method body holds the contested name: ambiguous in both orders where its own binding would decide. The same where the form replaces a live implementation: the earlier binding is not read either, since a first turn has none |
| WE6 | A cluster with no waiting edge: the order is as before |
| WE7 | A candidate of this cluster with a written bound, and one with an inferred bound: one verdict in both orders |
| WE8, **to write**; accepted as the rule (S130 evidence delta §13.113) | WE3's "no cycle" with the method's body ending in the call, `(defn ee [x] (u2 x))`: ambiguous in every order. The refusal lists both candidates. With a type on that call, on `u2`'s body or on the `pk` call, or a qualified `pk`: the answer, in every order; one wrongly typed twin refused |

*Detection proof,* each alone: no waiting edge (WE1); waiting edges grouped (WE2); a dropped edge's
implementation read when it happens to be checked (WE3, WE5); the edge between implementations
left out (WE4); edges added for a name with one candidate (WE6).

### 5.5 A qualifier that names the cluster's own module (U1)

Status: **in source (S130).** It corrects defect U1
([S130 evidence delta §3.22](../../tests/plan/s130-evidence-delta.md#322-a-definition-reached-through-an-alias-of-its-own-module));
its acceptance is condition 98, cell U1
([§6.21](../../tests/plan/s130-evidence-delta.md#621-condition-98-c-self-alias-order-cell-u1)).

**Requirement.** Spec §3.5.2 generalises a definition before its callers,
and §8.6.6 step 1 makes an alias of a module name that module. A reference to
a cluster definition therefore has one dependency edge whether it is written
bare, with the module's own name, or through an alias of the module.

**Why the walk and not the written prefix.** Stripping `<module>/` from the
spelling misses an alias. Inside `m`, with the import alias `t` for `m`, `t/k`
would add no edge, `w` would be checked before `k`, and two uses of `t/k` at
different types would refuse a valid program.

**Design.** Whether a spelling names a member of the current module is one
crate-private reading, `checker.rs::own_member`, and both the own-module
decision (§3.7) and the order ask it:

- a spelling with no module qualifier, including a Principle-16 literal
  name, is its own member when its referring module is the current module;
- a qualified spelling names the member after its `/` when the walk
  (`substitute_module_alias`, from the reference's referring module: the
  current module, or `m` for a `Module(m)` reference, §3.10) answers the
  current module;
- otherwise it names no member of the current module.

`normalize_self_qualified` takes its first test from this reading, so the two
cannot drift. `body_order` gives `body_check_groups` the reading as a closure
beside `methods_named`, the checker's method resolution (Principle 24). For a
body spelled in the cluster's own module, or a reference scoped to a module, a
definition edge goes to the definition the reading answers. The graph stays
syntactic in every other respect: binder
scoping, and an edge for a spelling that names a cluster definition whatever
inference later resolves it to (§5.4).

**With row MP-1d's fallible walk** (§3.9). The reading treats a walk that
answers `None` as naming no member, so `super/k` in a top-level module adds
no edge, and inference refuses it at the use. Inside a child, `super/k`
answers the parent, which is not the cluster's module, so it adds no edge to
a same-named cluster definition.

**The edge also places the diagnostic.** With it, `id` is generalised before
its user, so `(primitives/add-i64 (t/id "s") 1)` is refused at the use. Without
it, `w` would bind the ungeneralised `id` and the conflict would surface at
`id`'s definition. Row O6 pins the location; no requirement places it.

**Grade.** *A reference to a cluster definition has one dependency edge
however its qualifier is written*: **structural** within the crate, because
the order and the own-module decision read one function, and the walk is the
crate's one reading of a qualifier. **Measured** by the rows below and by
cell U1. Falsifier: a site in the crate that compares a written qualifier
with the current module to decide an edge or an own-module spelling. The
type-expression collapse still compares the written qualifier, for a
different question, staging visibility (§3.7, §3.9).

**Module rows, in source.** The cluster is in module `m`, with an import alias
`t` for `m` and a second module `n` that defines its own `k`, aliased `u`.

| Row | Home | Observes |
|---|---|---|
| O1 | `program/order/tests.rs` | `body_order` on `w` calling `k` before `k` is defined gives the same groups, `k`'s before `w`'s, for the spellings `k`, `m/k` and `t/k` |
| O2 | `program/order/tests.rs` | `f` calling `t/g` and `g` calling `t/f` are one group |
| O3 | `program/order/tests.rs` | `u/k` adds no edge to the cluster's `k`; a parameter named `k` still adds none |
| O4 | `program/order/tests.rs` | `super/k` adds no edge in a top-level module, nor, inside a child, to the child's own `k` |
| O5 | `checker/tests.rs` | The reading: `k` and `/` are their own members; `m/k` and `t/k` answer `k`; `u/k` and `n/k` answer none |
| O6 | `form/tests.rs` | §3.22's program checks under `t/`, `m/` and no qualifier, and `w` returns 5. The negative `(primitives/add-i64 (t/id "s") 1)` is refused at the use's span under all three spellings |

Detection proof: with a written-prefix strip in place of the reading, O1's
`t/k` leg, O2 and O6 fail; with the reading answering by written equality,
O5's alias row fails.

---

## 6. Mutation discipline

### 6.1 The contract

`check_forms` never receives `&mut SymbolTable`. It writes through
`SymbolTableAccess` (§6.4), and each module table mutates per entry through its
inner `DashMap`. The only whole-table mutations belong to `int` on the initiating
thread: structural declarations at module registration and the REPL
`defn_order` append after a commit.

This is what makes per-symbol gaps operationally sound: a waiter resumed on
`SymbolTypechecked(fq)` can read the other module's table through shared shard
access, and a second worker's cross-module read does not block behind a
whole-table write lock.

### 6.2 What typecheck writes

- The caller-owned AST is annotated in place (`ast-annotation.md`).
- Declarations, schemes, synthesised accessor and monomorphised entries, and
  checked-body publications go to staging through the types-crate funnels. A
  callable's lifecycle state (`Life`) is set only by those funnels
  (`design/arch/symbol-table-lifecycle.md`); typecheck consumes that vocabulary
  and never grows a local variant beside it.
- The checked module's lookup dependencies go to staging once, when the entry
  succeeds ([lookup dependencies](#34-qualified-lookup-dependencies)).
- **One write leaves staging: an implementation's shell** in its trait's home
  table (Decision 45; [traits §1.3](traits.md#13-impl-shell-at-the-traits-home-decision-45)).
  Typecheck never commits it: on `Ok` the cluster frame deposits the token in the
  staging table for the binary to commit with the cluster's publication, and on
  `Err` the frame rolls it back ([traits §3](traits.md#registration-pipeline) step 8,
  defect 1073, row SH-1).
  Every other write, including one made while a body is rechecked in another
  module's scope, targets the cluster's staging module
  ([monomorphisation §3.7](monomorphisation.md#37-cross-module-body-recheck-scoping),
  defect 1071).

### 6.4 Staging-versus-live dispatch

`SymbolTableAccess` selects per module: the cluster's own module reads a
staging-over-live union and writes staging (`SymbolTableRead::Cluster`); every
other module reads live. The distinction is absorbed inside the accessors, so no
register or lookup site branches on it. `cluster.rs` rustdoc records the as-built
shape.

---

## 7. Concurrency model

### 7.1 What the crate sees

An `int` worker supplies the cluster's `SymbolTableAccess`, read-only
`SymbolTables` for other modules, the session's `ModuleAliases` and
`PreludeFallback`, and owns the per-call `CheckState`. The crate reads no session
or scheduler state and never waits; dependencies surface as `CheckError::Gap`.

### 7.2 Worker ordering

One worker per module is a scheduler-ordering rule, not a lock-safety
requirement: per-entry locks make concurrent mutation of one table safe. Mutual
imports are `int`'s to diagnose as a cycle (BC §6); typecheck neither detects
nor waits on them.

### 7.3 Gap-return contract

| Gap | Raised when | `int` response |
|---|---|---|
| `ResolutionGap::SymbolTypechecked(fq)` | A qualified value, constructor or pattern reference names a module absent from the session tables, or a member absent from a present module other than the current one (§3.7). | Typecheck that module, then retry the whole cluster; a member still absent from a terminal module is `int`'s "no member" error. |
| `ResolutionGap::Type(fqt)` | A qualified name in a type position or a stacked trait bound (§3.5) names a module absent from the session tables, or a qualified type position names a member absent from a present module other than the current one (§7.3.1). | As above. |

**The gap names the module resolution probed** (S127, defect 1082; the approved
[gap-module row](../arch/interfaces.md#resolution-gaps)). That is the written
qualifier after one alias substitution (§9.8). `resolve_qualified`'s member-absent
arm substitutes once, binds the result, and uses that one value both for the
own-module test and as the gap's module, as the unknown-module arm and the type gap
do, so `(z/nope)` through `(import [(zz z) …])` names the aliased module, never
the written alias `z`. The binary's consumer must read that module as probed,
never as a written qualifier; that half is `src/`'s.

Typecheck asks for `SymbolTypechecked`, not `SymbolInMemory`: it needs a scheme,
not compiled code, so a gap never waits on codegen. `ResolutionGap` is defined in
`cranelisp-types` with exactly these two variants; typecheck is its only producer
and `int` (`src/process_form/dependency.rs`) its consumer.

#### 7.3.1 Producing the type gap

Status: **implemented 2026-09-25 and committed at `56e4d2e1`; integrated and
QA-accepted** (see *Evidence* below).

`spec/08-modules.md` §8.5.4 edge 1 makes an unresolved qualified type a
resolution-layer `Type` gap, and invariant 8 of
[bounded contexts §2](../arch/bounded-contexts.md#2-typecheck-cratescranelisp-typecheck)
makes a missing module a `Gap`. Both typecheck gaps reach `int` through one
carrier: the pending gap on `CheckState`, which the `check_forms` boundary lifts
when the form fails with a type error.

- **Source.** A type expression resolves through the one `TypeExpr` resolver
  behind the checker's type-expression entries (§3.1). An impl head's target
  resolves through the kind-specific type lookups: its FQ type name, and its
  concrete type with arguments. An absent module fails either route with the
  resolution primitive's `QualifiedModuleUnknown`, which carries the
  alias-substituted module (§9.8) and the member name.
- **Impl targets keep their qualifier.** The frontend preserves the module on an
  impl target's head, and every impl-target lookup resolves the head as written:
  - a head qualified by another module keeps `module/name`, so that module
    decides it and an absent one becomes the gap;
  - a bare or self-qualified head resolves as the bare name, the same collapse
    the type-expression resolver applies, so an in-cluster target stays visible
    through staging;
  - a qualified intrinsic target is named by its canonical symbol, not its
    spelling, so `primitives/Int` names `primitives/Int` once.

  Resolving only the bare head name is the rejected shape: an impl on an
  unloaded module's type could never gap, `(impl Tr b/T …)` was rejected when
  `b/T` was reachable only by qualification, and a same-named local type could
  capture the target. The head's bare name remains for diagnostic text only.
- **Recording point.** The gap is recorded where a type-position failure becomes
  the form's failure, not where resolution fails. A gap recorded by a discarded
  attempt would turn a later, unrelated type error into a load request, and the
  retry would misreport it as a missing member. These callers try a type and
  discard the failure, so they record nothing:
  - the type-or-trait annotation (§7.3.2), in both the parameter and
    value-annotation routes, when the trait arm is taken;
  - the trait-tail recognizer;
  - the impl arity pre-check and the impl accessor-collision pre-flight, which
    leave an unresolvable target to the impl's own lookup.
- **One projection.** The type-expression entries and both impl-target lookups
  return a private type-position failure with no implicit conversion into the
  per-form error. Its conversion into the form's failure is one projection: for
  an absent module it records `Type(module/name)`; for every failure it returns
  the same located error that the plain `ResolveError` conversion produces. A
  caller of these entries cannot bypass the gap with `?` (**structural**: the
  bypass does not compile), and that includes the impl-target route.
- **Limits of the structural grade** (asserted, with falsifiers):
  - `check_type_expr` leaves through one named exit that returns the located
    error without recording, because its callers, platform signatures and REPL
    search, run no gap loop. The type does not stop a gap-loop caller from
    using that exit.
  - The general resolution primitive stays crate-visible for other kinds. A new
    type lookup written directly against it bypasses the projection.
  - Falsifier for both: a qualified type position in a checked form whose
    module is absent reports "not loaded" instead of a `Type` gap.
- **Residual leads** (from review; not executed, no cell scheduled):
  - *HK impl heads drop the constructor's qualifier.* In
    `traits/impl_check.rs`, the higher-kinded path's primitive-name check and
    its arity kind-check read the constructor's bare name, so a qualified
    constructor is kind-checked against a same-named local type, or not at
    all. Both are discarding probes: they record no gap. A cell needs `sprint`
    scheduling.
- **A member absent from another module is a gap too** (current design,
  built S130 as row RG-1; ruled 2026-12-16, on `qa`'s grade D for `:(primitives/Result primitives/Int primitives/String)`).
  Spec §8.5.4 edge 1 puts types in the load-on-reference obligation, and edge 4
  fixes the outcome for a loaded module without the member: "module *X* has no
  member *Y*", independent of load history. The value path already meets both
  (§7.3: a member-absent gap the binary turns into edge 4's message or a park).
  Type position now follows it:
  - when a qualified type reference names, after alias substitution (§9.8), a
    module other than the current one, and that module is present but lacks the
    member, resolution fails with a crate-private type-expression error that
    carries the walked module and the member. The type-expression context
    answers which module a qualified reference names, by the walk, so the
    resolver does not re-derive it. The impl-target lookups raise the same
    failure;
  - the one projection (above) records `Type(module/name)` for it, as for an
    absent module, at the same recording point, so a discarding probe still
    records nothing;
  - the binary then decides from the module's live state, as for a value: a
    terminal module gives edge 4's message, a module still loading parks and
    retries. That makes the outcome independent of load order, which the
    earlier "unknown type" was not for a module mid-load (§11's former item);
  - a bare spelling, a self-qualified one, and a qualifier the walk answers
    with the current module raise no gap: their miss stays a located "unknown
    type", as a value's own-module miss stays `undefined variable` (§3.7).

  *Gate.* Recording `ResolutionGap::Type` for a loaded module changes the
  meaning of a published variant, whose rustdoc said the module "is not
  loaded". `arch` approved it as row RG-1, public API +0, with the rustdoc
  updated in `cranelisp-types`. The binary needs no change: it already treats
  a `Type` gap and a `SymbolTypechecked` gap alike, authoring edge 4's message
  for a terminal module and parking for one still loading (`design`(int),
  2026-12-16). Considered: recording `SymbolTypechecked` instead. Not chosen:
  its rustdoc names value, constructor and pattern references, so it would be
  a change of meaning too, and it would drop the kind the `Type` gap carries.
- **Unchanged.** The carrier, the lift and the recording point are unchanged.

**Rows for the member-absent gap** (`dev`, in `form/tests.rs` unless named):

| Row | Observes |
|---|---|
| T1 | `:m/Absent`, with `m` present and terminal, returns `CheckError::Gap(Type(m/Absent))`. This is `no_type_gap_when_module_present_but_type_absent_neg` with its expectation reversed, written red first and renamed to say what it now pins |
| T2 | the same through an alias `q` of `m`: the gap names `m` |
| T3 | the same at an impl target, `(impl Tr m/Absent …)` |
| T4 | control: `m` absent gives the `Type` gap, as `gap_on_missing_module_plain` already pins |
| T5 | control: bare `:Absent`, self-qualified `:cur/Absent`, and `:t/Absent` with `t` an alias of the current module each give "unknown type" and no gap |
| T6 | control: a type-or-trait annotation `:m/Tr x` where `m` has the trait `Tr` and no type `Tr` resolves as the trait and records no gap |

Detection proof: with the member-absent failure removed, T1 to
T3 report "unknown type"; with the projection recording a gap for every
failure, T5 fails. T6 stays green under that plant, because the trait arm
discards the type failure before the projection runs: it guards the recording
point, which a plant that recorded the gap where resolution fails would turn
red. The e2e cell is `qa`'s: the `Result` annotation
reports "module primitives has no member Result" in every mode and either
load order.

**Evidence.** Reported by `dev` on 2026-09-25 and not re-executed here:

- Unit cells sit beside `gap_on_missing_module_plain` in `form/tests.rs`: the
  parameter annotation, `deftype` field, alias and impl-target routes each
  return the gap, and a present module without the type stays a type error.
  The projection's own cell is in `checker/tests.rs`. The route cells were
  observed RED before the change. The impl-target cell first failed with the
  bare-name face, which exposed the dropped qualifier. A planted
  record-every-failure fault failed the negative cells.
- The spec 7 trait suite, including the qualified impl-target canonical
  controls, stays GREEN.
- E2E: `tests/spec_08_modules.rs::fq_type_annotation_alone_loads_its_module`,
  its alias-only sibling,
  `tests/cache.rs::fq_type_only_reference_loads_its_module_on_a_fresh_compile`
  and `fq_type_annotation_to_missing_module_errors_at_reference_site_neg`
  are GREEN in the integrated full suite. The last one's location leg
  depends on int's reference-site walk
  ([int §6.3.1](../int/int.md#631-locating-a-gap-at-its-reference-site)).
- An independent review found no blocking issue, and QA judged the
  evidence adequate
  ([S122 evidence delta](../../tests/plan/s122-evidence-delta.md#fresh-fq-type-only-loading--evidence-delta-2026-09-25)).

#### 7.3.2 Type-or-trait annotations

Status: **implemented 2026-09-25.** It corrects the defects F-a (value
route) and F-b (parameter route) described below
([S122 evidence delta](../../tests/plan/s122-evidence-delta.md#annotation-trait-fallbacks-f-a-f-b--intake-and-allocation-2026-09-25)).

A single named annotation on a parameter (`[:X x]`) or a value (`:X e`) is a
type if a type candidate exists, otherwise a trait (spec §3.9.3). A qualified
`X` resolves in its named module, which is loaded first (§8.6.1, §8.6.6). Both
routes decide the reading in the same three steps:

- **Step T — type first.** The annotation resolves through the
  type-expression entry. Success is the type reading.
- **Step R — trait reading as written.** If the type attempt fails, a single
  named reference is resolved as a trait through `resolve_trait_as_written`, spelled as
  written (`module/name` when qualified). An impl's constraint slot and an HK
  pairing head already resolve a trait reference this way
  (`traits/impl_check.rs`). That resolution applies alias substitution, the
  existence, visibility and kind checks, and yields the trait's canonical home.
  The trait arm is taken only when it succeeds, and its constraint or
  satisfaction check uses that home.
- **Step F — otherwise the type failure becomes the form's failure.** The
  failed trait attempt is discarded and records nothing. The type failure goes
  through the one projection (§7.3.1), so an absent module records
  `Type(module/name)`.

- **The gap requests a load; it does not decide the kind.** `int` loads the
  gap's module and retries the cluster (§7.3); it reads the gap's member name
  only to locate and word its diagnostic. The retry repeats steps T and R
  against the loaded module. A trait there takes step R, a type takes step T,
  and a name that is neither is a located "unknown type" error. No trait gap
  variant is needed.
- **Why the as-written spelling.** The former fallbacks showed the failures of
  the alternatives:
  - Taking the qualifier as the home without resolving it accepted a reference
    to an absent module, or to a missing member of a present one (F-a, value
    route). The type attempt's failure was dropped, and a still-variable expression passed the satisfaction check.
  - Testing the bare name (F-b, parameter route) let a local or prelude trait
    of the same spelling take the trait arm for `:zz/Tr`. It also rejected a
    trait reachable only by qualification.
  - Either shape also recorded an alias qualifier as the home, so the impl
    lookup in the home missed.
- **One step for both routes.** The two routes are entrances to one constraint
  shape. One crate-private trait-reading step,
  `crates/cranelisp-typecheck/src/checker.rs::resolve_annotation_trait`, serves both; it
  replaced a syntax-only bound reader whose only callers were these two
  routes. Both routes call the step, so the decision cannot diverge between
  them again. The parameter route constrains its fresh variable with the
  resolved home. The stacked bound (§3.5) resolves each member through the
  same step and projects its failure instead of dropping it.
- **Unchanged.** The public surface, `ResolutionGap`, `TypePositionFailure` and
  its projection. Also unchanged: the impl constraint slot and the
  satisfaction-check rules
  ([inference §4.5](inference.md#45-value-position-annotations)).
- **The identity is the declaration's, never the spelling's.** `resolve_trait_as_written`
  returns an `FQTraitName` built from the resolved terminal's canonical module and
  its `TraitRecord`'s own name, as the impl head does
  ([qualified trait impl §2](qualified-trait-impl.md#2-resolve-once-at-the-impl-seam));
  every stacked-bound member (§3.5) and the impl constraint slot consume it. No reader pairs a home with a spelling (Principle 24).
  Pairing them would turn a renamed import (`(import [lib [(Size Sz)]])`, spec
  §8.3.5) into `lib/Sz`, an identity that does not exist, and the constraint's impl
  lookup at the home would miss. A qualified name is the declaration's own, so the
  qualified arm is unaffected.

**Evidence.**

- E2E: `tests/spec_08_modules.rs::fq_value_annotation_neg_missing_module_rejected_unloaded_trait_accepted`
  (FA-1) and `fq_param_trait_annotation_resolves_in_named_module_neg_not_captured_by_bare_trait`
  (FB-1) were RED for their predicted reasons before the change and are
  GREEN after it.
- Unit: these cells sit in `form/tests.rs` beside the §7.3.1 cells
  (`type_or_trait_*`). Every cell was observed RED before the change and
  is GREEN after it.

  | Cell | Route | Setup and annotation | Expected | Before the fix |
  |---|---|---|---|---|
  | U1 | Value | `(defn h [t] :some.mod/T t)`, no `some.mod` | `Gap(Type(some.mod/T))` | RED: accepted |
  | U2 | Parameter | Current module declares trait `Tr`; `[:some.mod/Tr x]`, no `some.mod` | `Gap(Type(some.mod/Tr))` | RED: accepted |
  | U3 | Parameter | Seeded module `b` declares trait `Tr` and is not imported; `[:b/Tr x]` | Accepted; the parameter's constraint is `b/Tr` | RED: type error |
  | U4 | Value | Alias `bb` names `b`; `b` declares `Tr` with an impl for `Int`; `:bb/Tr 5` | Accepted | RED: rejected, because the home is `bb` |
  | U5 | Parameter | As U4; `[:bb/Tr x]` | Accepted; the constraint is `b/Tr` | RED: type error |
  | U6 | Value | Seeded `b` has no `X` of either kind; `:b/X t` | `Gap(Type(b/X))`, which the binary reports as "module b has no member X" (§7.3.1; reversed from a located `TypeError` when RG-1 landed, and renamed `…_is_type_gap`) | RED: accepted. The unresolved home also accepted a present module's missing member |

### 7.4 Rollback

A failed cluster leaves no live mutation: `int` drops the staging table. The
type-variable counter is monotonic and deliberately not rolled back, so ids
minted by a failed attempt are abandoned rather than reused (BC §2 invariant 7).
A failed call's collected lookup dependencies never reach staging (§3.4).
There is no snapshot/restore primitive.

### 7.5 Guard discipline — hold one table guard at a time

`SymbolTables::get` hands out a per-shard `DashMap` guard; cluster staging hands
out a `RefCell` borrow. A lookup that follows a chain — an import hop, a trait
reference to its home, an import collection feeding a write — **clones the entry
out of the first guard, drops it, and only then takes the next.**

Two guards on one shard where one writes deadlock the process; a second borrow of
the staging table panics. Both need a particular module pair or cluster shape, so
a passing suite is weak evidence. Grade: **asserted with a named falsifier** —
nothing in the types prevents holding two guards; the falsifier is a hang or a
borrow panic on an unexercised crossing. `checker.rs::current_symbol_table`
rustdoc carries the rule where the guards are minted.

---

## 8. Error construction (Decision 39)

Every `CheckError::TypeError` carries an `ErrorLocation`.

### 8.1 Producer policy

| Field | Policy |
|---|---|
| `span` | Always, from the offending node (`Span::SYNTHETIC` for synthetic forms). |
| `file` | When the caller supplied it. |
| `fq` | When the error concerns a determinable definition; the formatter uses it to find the per-definition source. |
| `line_col`, `context` | Left `None`; the integration formatter resolves them. |

Batch output renders `file:line:col` from the span; the REPL uses `fq` for an
inline snippet. Warnings follow the same policy.

### 8.3 Type names in error messages

[REPL error presentation §5.3](../../repl/spec/05-error-presentation.md#53-type-error-quality-tested)
requires a type error to name the expected and actual types fully qualified.
Every type rendered into a typecheck message goes through `message_types.rs`, which
calls the shared `render_type` walk with `PrimitiveNaming::Qualified` and letters for
variables; its sites, and the three still to convert, are
[traits §3.3.10](traits.md#3310-types-in-messages). "No impl" messages name the
canonical trait and the fully qualified impl type. The walk and its naming
conventions are `arch`'s
([bounded contexts §7 "Type rendering"](../arch/bounded-contexts.md#7-cross-crate-types-cratescranelisp-types));
do not add a local type printer.

### 8.4 Module capacity keeps its kind (row MC-1)

Status: **in source (S130).** The cross-crate shape is
[arch review §3.8](../../sprints/s130-architecture-review.md#38-row-mc-1-the-module-capacity-diagnostic);
typecheck's part is a kind that survives from the mint to `check_forms`' caller.

- **One mapping site.** `result::lifecycle_error` maps
  `LifecycleError::SlotMint(SlotMintError::Exhausted(e))` to
  `CranelispError::ModuleCapacity { exhausted: e, location }` at a synthetic
  location, and every other lifecycle refusal to its own error. Every
  allocating caller routes through it.
- **The arm.** `form.rs::map_cranelisp_error` maps that variant to
  `CheckError::ModuleCapacity(GotExhausted)` and drops the location: typecheck
  does not locate the refusal, so no synthetic location crosses the boundary.
  The binary locates it from `GotExhausted.definition`
  ([int s130 §5](../int/s130-src-defects.md#5-the-module-capacity-diagnostic)).
- **Display.** `CheckError`'s `Display` for the arm prints `GotExhausted`'s
  rendering, which `cranelisp-types` words. It names no position and no
  "type error". Typecheck adds no wording of its own.
- **Never a gap.** `lift_error` lifts only a `TypeError` to `Gap`, so a capacity
  refusal cannot be retried as a resolution gap. That is structural.
- **Evidence.** `crates/cranelisp-typecheck/src/form/tests.rs::module_capacity_reaches_check_forms_caller_with_the_refused_definition`:
  a real exhaustion reaches `check_forms`' caller as
  `CheckError::ModuleCapacity` with the key whose mint failed, and the arm's
  `Display` names no position. The fixture fills a module's table to
  `GOT_TABLE_SIZE` in process, with no codegen. `result.rs`'s own unit test
  pins the mapping.

### 8.5 Error size (row EL-1)

Status: **in source (S130).** `CranelispError`'s size is held at its owner,
`cranelisp-types`
([arch review §3.2](../../sprints/s130-architecture-review.md#32-row-el-1-the-error-location)).
Typecheck carries no `#[allow(clippy::result_large_err)]`, and writes a
location's identity through its setter (`traits/monomorphise.rs`'s
instantiation-depth refusal).

`cargo clippy -p cranelisp-typecheck` reporting no `result_large_err` is the
evidence and the falsifier ([S130 evidence delta §7](../../tests/plan/s130-evidence-delta.md#7-module-evidence-for-dev-and-arch)).
No field of `ErrorLocation` is read elsewhere in the crate's production source.

---

## 9. Traits, monomorphisation and ADTs

### 9.1 Traits

- Typecheck emits `ResolvedCall::TraitMethod` for a trait-dispatched call,
  operators included. Where the resolved impl is a primitive operator
  (`Num.+` at `Int`, for example), typecheck substitutes
  `ResolvedCall::BuiltinFn` itself (`traits/dispatch.rs`), because backend has
  no trait knowledge (Decision 43).
- A trait method's single unresolved tail is classified once, at declaration
  registration, as a required return type or a default body
  (`TraitMethodKind`; `s116-method-signature-resolution.md`).
- An `impl` head resolves once to canonical trait identity; minting, keying,
  rollback and enrolment consume that settled product and never re-read the
  written spelling (`qualified-trait-impl.md`).
- `impl$` storage keys are minted only by `trait_impl_key`. The written-impl
  record is built from the values the impl shell is built from, inside the
  implementation's staged transaction, and upserts per `(type, trait)`
  ([trait implementation](traits.md#3-trait-implementation).0.1; `design/arch/trait-impl-cache-carrier.md`).
- Impl existence is one keyed probe at the trait's resolved home, keyed by
  the receiver's canonical identity
  ([receiver identity](#911-impl-existence-is-keyed-by-the-receivers-identity);
  [dispatch roots](traits.md#701-dispatch-roots-at-the-methods-home-spec-7112)).
  Bare-name-rooted predicates live only in `checker/test_support.rs`, behind
  `#[cfg(test)]`, with their chain-follow unit cells. Production callers use
  the resolved identity; they cannot call these test predicates.
  The former module-specific and read-view predicates are deleted.
- A deferred trait call retried from settled state that reaches a concrete type
  with no impl propagates the located no-impl error naming the owning trait; a
  nullary return-dispatched method pinned to a type without an impl is rejected
  this way, not at codegen. A caller of `try_resolve_trait_method` that discards
  its error needs a fenced reason. The only one is the auto-curry re-attempt in
  `program/mono_collect.rs`, which falls back to builtin resolution; its no-impl
  face is fenced by `tests/trait_method_noimpl_swallow_siblings.rs`.

`traits.md` carries the subsystem; `hkt.md` the constructor-variable path.

#### 9.1.1 Impl existence is keyed by the receiver's identity

Status: **implemented, independently reviewed and QA-adequate 2026-09-27.**
The final workspace run passes this surface's evidence. It corrects the confirmed
defect BN-1
(`tests/spec_07_traits.rs::impl_for_same_named_type_in_another_module_does_not_satisfy_trait_neg`).
The former home-rooted step scanned the trait's home and compared each
shell's bare type name, so `m`'s impl for `m/U` also satisfied `main/U`.
The permanent regression now rejects that program during typechecking.

**Requirement.** A type's identity includes its home module (spec §8.1,
§3.8.4), and an impl is for that one type (§7.3). Decision 47 permits bare-name
recognition only for the built-in scalar types
([interfaces](../arch/interfaces.md), "Resolved-stage type identity").

**Rule.**

- *Receiver identity.* One crate-private derivation maps a settled type's head
  to its canonical `FQTypeName`:
  - an ADT gives its own `FQTypeName`, with its arguments dropped (the
    registration grain, [mangling](traits.md#31-mangling--mangle_trait_method));
  - a built-in scalar gives its identity in the synthetic `primitives` module,
    where bootstrap installs it (spec §8.9.1). Principle 19 permits the literal
    at this construction site;
  - any other head has none. Each route keeps its own classification of those
    heads.

  Any bare name the crate still reads (for a diagnostic) is this identity's
  `name`, not a second classification. No dispatch decision reads it
  ([traits §7](traits.md#7-method-resolution) step 5).
- *Probe.* Impl existence is the binding at
  `trait_impl_key(receiver, trait)` in the trait's home, read through the
  staging-aware keyed probe. It returns the shell, so existence and
  `impl_module` come from one read. The home is never scanned, and
  no route matches by bare name.
- The probe accepts only an `FQTypeName`, so a bare-name caller does not
  compile.

**Routes.** Every production route to impl existence uses the derivation and
the probe:

| Route | Site | Unchanged |
|---|---|---|
| Call-site dispatch | `traits/dispatch.rs`, method resolution | Deferral on a non-nominal head; the no-impl diagnostic |
| The shared satisfaction step (§9.2.1) | `traits/target.rs::bound_satisfaction` | Its head classification. Its callers, the declared-bound check and `verify_constraints`, need no change |
| Candidate trials | `candidate_selection.rs` | A non-nominal head stays viable ([candidate trials](use-site-candidate-selection.md#53-isolated-candidate-trials)) |
| Value-position trait annotation | `infer.rs::infer_annotate` | Its function-head and variable-head arms and messages (§11) |

**What the correction removes.**

- Dispatch re-resolved a scalar's bare name in the trait's home to build its
  `FQTypeName`. The pre-fix module cell with a home-local ADT named `Int`
  observed a wrong rejection: `unknown type Int (from module test)`.
  The derivation replaces that re-resolution; the cell now dispatches to
  the scalar's implementation. The unused type-in-module lookup is deleted.
- The bare-name fallback that read `impl_module`, and its degrade to
  `current_module`, are deleted. The dispatch mangle's `FQTypeName` is the
  receiver identity.

**Considered.**

- Keep scalar re-resolution in the trait's home: rejected. It re-derives an
  identity the type already carries (Principle 24) and produced the confusion
  above.
- Put the derivation on `Type` in `cranelisp-types`: rejected. It would change
  the public API for one consumer crate. Potential extension: move it through
  `arch` and the user gate when a second crate needs this identity.
- Change the shell key: rejected. That changes the persisted key, and the
  registration side is already correct.

**Not changed.** Public API, persisted shape and cache schema. Impl registration,
the `impl$` key and the mangle grammar. The trait side of the key: every route
already supplies the trait's resolved home. The renamed-trait lead in §11 is
unaffected. The bare-name-rooted predicates of §9.1 are test-only.
The no-impl renderers stay open (§11); the primitive short-circuit is removed
([traits §7](traits.md#7-method-resolution) step 5).

**Grade.** *An impl satisfies only its own receiver type*: **structural** for
the routes, because the probe accepts only an `FQTypeName` and has one key
constructor. The scalar derivation must equal the identity that registration
resolves. That is **measured** by
`crates/cranelisp-typecheck/src/traits/dispatch/tests.rs::dispatch_mangle_equals_definition_writeback_key_lockstep`
at `Int`. In the suite, a mismatch would appear as a new no-impl rejection, not
as a silent acceptance. The bare-name test predicates are structurally
excluded from production by `#[cfg(test)]`.

Review notes that `Float`, `Bool` and `String` rely on the full suite for
registration/dispatch alignment; the module lock-step cells exercise `Int`.
Potential simplification: derive registration and dispatch identity through
one function. This is a design lead, not part of the delivered correction.

**Open review leads (not executed or accepted as residuals).**

- The no-impl renderer can re-resolve a bare type name to the wrong home.
  Falsifier: a caller importing `a/U` dispatches a trait at a `b/U` value and
  receives a diagnostic naming `a/U`. The dispatch site already holds the
  receiver identity. This is the renderer issue retained above, not a failure
  of the keyed existence probe.
- Two unused enumeration pairs in `checker.rs` retain bare-name shell scans:
  the `get_impls_for_type_with_state` and `get_implementing_types_with_state`
  entry points and their module helpers. They have no production consumer;
  review recommends removing the speculative helpers when this surface is
  next changed. They are not the production existence routes graded above.

**Evidence delivered** (`dev`, module; confirmed in the final workspace run):

- The shared step, as a twin: `a/U` has an impl and same-named `b/U` has none.
  `a/U` is satisfied and `b/U` is not.
- Scalar and ADT twins, in both directions:
  - an impl for an ADT named `Int` does not satisfy `Int`;
  - an impl for `Int` does not satisfy that ADT.
- Dispatch at `b/U` gives the located no-impl error, not a resolution to
  `a/U`'s writer.
- The trait home declares its own unimplemented ADT named `Int`, and `Int` has
  an impl. `(tr 5)` dispatches to that impl's `…$primitives/Int` symbol.
- One twin each for the candidate-trial and value-position routes. Each route
  supplies its own type to the derivation, so each needs a twin.
- Detection: seven module cells were RED on the original code and GREEN
  after correction, with their accepted legs preserved. Under QA's RED-first
  allocation, no equivalent bare-name matching plant was repeated.
- The BN-1 e2e cell is GREEN, and its control stays GREEN.
- The alias-target annotation fixture now installs intrinsic `Int` in
  `primitives` and imports it into its trait module, matching production.
  Independent review confirms that its original lookup subject is preserved.

### 9.2 Constraint propagation (Decision 19)

`generalize` collects trait constraints from active type variables into
`Scheme.constraints`. A constrained function is a template whose concrete bodies
are produced by call-site monomorphisation.

#### 9.2.1 Declared bounds are discharged at settlement

Status: **implemented and committed; AD-6's clause-arm rejection cell is
delivered.** It corrects the confirmed defect DB-1
([intake](../../tests/plan/s122-evidence-delta.md#declared-bound-not-checked-at-the-call-site--intake-2026-09-26)).

**Requirement.**

- Spec §3.9.2 restricts an annotated parameter to types that implement the
  trait, and a stacked bound is a conjunction.
- §3.3.2 makes a constraint a claim that the compiler checks and the caller
  relies on.

**Why the mint alone does not discharge it.**

- A caller that instantiates a constrained definition's scheme, in a later
  cluster or as a later binding group of the same cluster (§5.4), demands an
  instance, and the mint verifies the instance at the call site. A
  same-cluster call at a type without an implementation is therefore refused
  at the call, as a later cluster's is (T-NARROW, `monomorphisation.md` §5.1).
- Two routes still pin a declared-bound parameter through the shared
  substitution, with no instance minted: a reference among the members of one
  recursive binding group ([§5.4](#54-dependency-order-and-binding-groups-condition-54)), which is monomorphic, and a sibling
  self-call that pins a multi-signature clause (`monomorphisation.md` §11.3.1).
  Generalisation then drops the bound, because the variable is no longer
  quantified, and the definition settles concrete, so `verify_constraints`
  never runs.
- A bound the body uses is caught by the deferred dispatch at the pinned
  type, located in the body. An unused bound on a pinned parameter has no
  other check.

**Rule.**

- After the cluster's substitution settles, check every declared parameter
  bound of every registration in the cluster's body ledger against that
  parameter's settled type, through the shared satisfaction step below.
- The check runs after multi-signature variant settlement and before the first
  monomorphisation window ([monomorphisation §3.3](monomorphisation.md#33-the-driver-and-its-settlement-windows)
  step 6): `program/finalize.rs::check_declared_bounds`, called from
  `finalize_check_result_inner`. It records nothing (Principle 26).
- Visit registrations in ledger order, which is source order, and each
  registration's bounds in parameter order and then in written order. The
  first failure, which is the one reported, is then deterministic.

**Carrier.**

- Pass 1 records a registration's declared bounds on its ledger registration
  (`RegisteredBody.declared_bounds`). It writes them from the same resolution
  that seeds the active constraint (§3.5, §7.3.2). The trait-impl fast path
  records none (see Grade).
- A bound written on a `fn` parameter is found during body inference, not at
  registration, so `infer_lambda` records it on a cluster-lived list in
  `CheckState`, and the check reads that list after the ledger's registrations
  ([inference §4.6](inference.md#46-a-fn-parameters-annotation)).
- The check reads that record, not `CheckState`'s active constraints. Those
  are reset to the Pass-1 snapshot before each body, and at finalize they
  still hold the last body's instantiation residue, so their content depends
  on processing order.

**Shared satisfaction step.** One crate-private step,
`TypeCheckEnv::bound_satisfaction` (`traits/target.rs`), judges whether a
settled type satisfies a trait. It begins with the type's head:

- A nominal head, a scalar or an ADT, satisfies the trait only if the
  trait's home holds an impl shell keyed by that head's identity (§9.1.1).
  Every shell is written to the trait's home. For a type with arguments, the
  implementation's target must also cover it, and the target's bounds hold there
  ([traits §3.11](traits.md#311-a-bound-is-satisfied-only-where-the-implementation-applies)).
- A function head never satisfies a trait, whatever its arguments: the
  impl-target grammar (spec §7.3) admits no function type.
- A variable or constructor-variable head is undetermined.

The declared-bound check and `verify_constraints` both judge a bound through
this step. One condition more: an
impl-fixed bound is satisfied only when the impl's binding at that receiver
equals the bound's binding ([traits §3.3.4](traits.md#334-bounds-with-a-binding-inference-and-settlement)).

- In the declared-bound check, a still-variable parameter is undetermined and
  is skipped. Generalisation lifts its bound into the scheme, and the mint
  verifies each instance.
- `verify_constraints` sees only concrete signatures. Through the shared step
  it rejects a cross-cluster call of `(defn f [:Ts x] …)` at a function type,
  at the call site. That is the other route's face of the same requirement.

**Failure.**

- The error is the located no-impl error, extended with the declaration:
  ``no impl of trait <FQ trait> for type <type> (declared bound of parameter
  `x` of `f`)`` (§8.3). The settled type renders through `message_types`, so a
  parametric ADT shows its arguments.
- It is located at the declaring registration's span. A multi-signature
  clause's registration span is the clause's own. Its error names the authored
  family, never the internal clause name.
- The pinning call site is not located, because finding it would need a scan
  of the cluster's call sites (Principle 24). Potential extension: locate it
  there if the REPL error-presentation spec or a user ruling requires it.

**Diagnostics that do not move.**

- Deferred-dispatch re-resolution (monomorphisation §3.3 step 1) runs first.
  A bound the body uses therefore keeps its body-located error.
- A cross-cluster call keeps the mint's call-site error.

**Unchanged.**

- Generalisation, and the monotype rule inside a recursive binding group.
- Rigid seeding ([inference](inference.md)).
- Candidate selection's trial constraint filter, and the value-position
  satisfaction check (see §11). Both use the same keyed impl probe (§9.1.1),
  but neither uses this step's head classification.

**Judged by the head alone, which is not enough:** an implementation for `(Box primitives/Int)`
satisfies a bound at `(Box primitives/Bool)`. The repair is designed, not built:
[traits §3.11](traits.md#311-a-bound-is-satisfied-only-where-the-implementation-applies).

**Grade.** *A declared parameter bound holds at every concrete type the program
gives the parameter*: **measured** for the type's head, and false for its arguments until then. The pinning routes are measured by this
check, through the multi-signature cells and their detection proof; the
instantiating routes, same-cluster and cross-cluster, by the mint
verification. Falsifier: a
declared bound pinned by a route that is neither in the body ledger nor
minted. None is known; an impl method checked at Pass 1 with a declared bound
on its own parameter would be one.

**Evidence.**

- E2E: DB-1 (`tests/spec_03_types.rs::declared_trait_bound_is_checked_at_the_call_site`),
  GREEN on all six legs.
- Unit cells in `crates/cranelisp-typecheck/src/program/finalize/tests.rs`:

  | Cell | Subject | Result |
  |---|---|---|
  | `declared_bound_same_cluster_caller_without_impl_rejected_at_the_call` | `(defn f [:Ts x] 7)` and a same-cluster caller at `U` | Rejected at the call by the mint, naming the FQ trait and type |
  | `declared_stacked_bound_second_member_unsatisfied_rejected` | Stacked bound, second member unsatisfied | Rejected at the call, naming that member |
  | `declared_bound_pinned_in_cluster_with_impls_accepted` | Caller at `Int` with both impls | Accepted |
  | `declared_bound_without_caller_stays_constrained_template` | No caller | A constrained template; nothing rejected |
  | `declared_bound_pinned_to_parametric_adt_without_impl_rejected` | Caller at `(Option Int)`, no `Option` impl | Rejected, rendering the arguments |
  | `declared_bound_pinned_to_function_type_rejected` | Same-cluster caller at a function type | Rejected |
  | `declared_bound_cross_cluster_caller_rejected_at_call_site` | `f` in a committed earlier cluster, the caller at `U` in a later one | Rejected by the mint at the call site, as the same-cluster caller is |
  | `declared_bound_cross_cluster_function_type_rejected_at_call_site` | Cross-cluster call at a function type | Rejected by `verify_constraints` through the shared step |
  | `declared_bound_on_multi_signature_clause_satisfied_in_cluster_accepted` | Sibling self-calls pin two clauses at types satisfying their respective bounds | Accepted; both bounded clauses are concrete |

- Detection proof, from DB-1's change-set: discarding the check's result
  failed the same-cluster rejection cells of the time, and the accepted,
  template, control and positive cells stayed silent. Under T-NARROW the
  single-signature same-cluster cells are the mint's; the multi-signature
  clause cell (AD-6, below) is the check's discriminating cell. No cell yet
  pins a declared bound through a recursive group.
- RQ-1's multi-signature positive cell is GREEN and joined the silent leg of
  the detection proof. The HKT cell followed its allocated stop rule: no
  supported parameter syntax binds a constructor variable (spec §7.8.3).
  Finding-scoped review accepted it, and `qa` retired the HKT cell.
- **AD-6:** `declared_bound_on_multi_signature_clause_unsatisfied_in_cluster_rejected`
  in the same file is GREEN. Only a
  rejected program reaches the arm that names the authored family.
  - Subject: the multi-signature world with clause 1's bound changed from
    `:Tr` to `:Ts`.
  - Required: rejected, naming `test/Ts`, `test/U`, parameter `x` and `f`,
    not the internal clause name. The location must lie within `f`'s
    definition.
  - Detection is already recorded: under the discard mutant, the program was
    accepted ([QA allocation](../../tests/plan/s122-evidence-delta.md#corrections)).
    The permanent cell reuses that detection evidence.
- RQ-2's super-import fixture now supplies its required `Eq Int` impl. The
  missing-impl contrast was RED, and the repaired fixture GREEN; its D4
  resolution subject is preserved. Finding-scoped review resolved RQ-2.

### 9.3 Monomorphisation

No non-concrete type reaches codegen under any reachable instantiation:

- A callable is a codegen target only as `Life::Concrete`; a non-concrete
  definition is `Life::Template` and carries no slot
  (`design/arch/symbol-table-lifecycle.md`;
  `design/backend/non-concrete-release-contract.md`). Typecheck consumes the
  settlement funnels and has no local slot gate
  (`non-concrete-producer-obligations.md`).
- Instances come from one reachable-instance worklist seeded from roots, keyed by
  the complete concrete substitution; each instance is named by the one encoder
  `InstanceLink::instance_key` (`monomorphisation.md` §3.3, §3.5;
  `result-context-specialization.md`). No second mangle grammar.
- A polymorphic product-accessor instance is re-synthesised from its template
  recipe, never produced by re-checking a body.
- A residual type in a codegen view may be defaulted only under the licence in
  `non-concrete-producer-obligations.md` §3.2; otherwise the ambiguity backstop
  refuses it at a located position (`monomorphisation.md` §4).
- Replayed demands carry `Span::SYNTHETIC`; a stale demand declines to a warning
  (`monomorphisation.md` §3.8).

`CheckResult` carries no instance list: instances are ordinary concrete
callable bindings published through staging, and `MonoDefn` is a plain
`Defn` wrapper.

### 9.4 ADT typing

`TypeDefInfo`, `ConstructorInfo` and `FieldInfo` describe registered ADTs;
patterns infer by unification with nominal constructor resolution, and
exhaustiveness is checked in `adt.rs` (`adt.md`). Explicit type parameters and
field types are enforced by frontend before typecheck (`spec/05-definitions.md`
§5.2.4); typecheck adds no declaration-shape reject and owns only named-type
resolution. Product types generate accessors named canonically `Type.field`;
bare `field` is a candidate for that spelling, selected at each use
(`fixme-0365-field-accessor-dotted.md`); sum payload labels generate none.

### 9.6 Multi-signature definitions and auto-curry

A multi-signature `defn` produces one entry per signature. It is inference-
equivalent to its clauses as separate mutually recursive functions
(`spec/05-definitions.md` §5.1.2; `monomorphisation.md` §11), and each
constrained clause follows the ordinary template path. Private clause labels
select declarations; executable identity is the authored family plus its full
concrete signature. Auto-currying and its drain seams are in `auto-curry.md`.

### 9.7 Record from settled state (Principle 26)

Every span- or entry-keyed carrier this crate produces is derived once from the
state its settlement window guarantees, never recorded early and patched. The
resolution carriers meet this: each verdict is written at its resolution seam
or settlement point, and the `Apply` verdict is order-independent
([recording the verdicts](ast-annotation.md#21-recording-the-resolution-verdicts)).
One standing, tripwired re-derivation remains (`overload_homes`,
`monomorphisation.md` §11.8.9).

The same classification over the rest of the producer surface — callees,
codegen views, pattern constructors, deferred self-call dispatch, scheme
write-backs — has not been done; it is the open typecheck leg of the Principle 24
classification kept among QA's [unresolved leads](../../tests/plan/PLAN.md#active-allocation-and-unresolved-evidence),
under the carve-outs and corollary of [Principle 24](../arch/principles/24-resolve-once.md).

### 9.8 Module aliases

Typecheck follows `ModuleAliases`; it never populates them. Qualified-name
normalisation passes the referring module to `substitute_module_alias`; typecheck
never walks alias segments or spells an alias key itself, fixtures included
(`design/arch/module-alias-scoped-lookup.md`). Every entry it meets is an
import alias or a public mount; a declared child writes none
([§3.8](#38-a-colliding-module-path-row-mp-1)).

**`super` as a qualifier.** The walk reads `super` as the referring
module's parent and answers no module where there is none
([§3.9](#39-a-parent-reference-with-no-parent-row-mp-1d)).

---

## 10. Document map

| Subject | Document | Standing |
|---|---|---|
| Inference and substitution | `inference.md` | Current |
| Use-site candidate selection | `use-site-candidate-selection.md` | User-approved; implemented |
| Checked-body ledger and publication | `checked-body-publication.md` | User-approved; implemented |
| Traits: registry, impls, dispatch, defaults | `traits.md` | Current |
| Method-tail classification | `s116-method-signature-resolution.md` | Implemented |
| Canonical trait identity at `impl` | `qualified-trait-impl.md` | Implemented |
| Higher-kinded traits | `hkt.md` | Current |
| Monomorphisation, demand replay, ambiguity backstop, multi-signature back-flow | `monomorphisation.md` | Current |
| Complete-substitution specialization identity | `result-context-specialization.md` | Implemented |
| Non-concrete producer obligations | `non-concrete-producer-obligations.md` | Current: the funnel, one instance identity, accessor re-synthesis, synthesised bodies' types and residual-parameter defaulting; §5 is the S124 census scope |
| Return-polymorphic dispatch signal | `return-poly-dispatch-signal.md` | Implemented (`CheckResult.unresolved_dispatch`) |
| `TypeExpr` resolver convergence | `type-expr-resolver-convergence.md` | Implemented |
| ADT typing | `adt.md` | Current |
| Field accessors | `fixme-0365-field-accessor-dotted.md` | Current |
| Dotted constructor registration | `dotted-ctor-registration.md` | Current |
| Auto-currying | `auto-curry.md` | Current |
| AST annotation, resolution carriers and publication | `ast-annotation.md` | Current |
| IO typing | `io-types.md` | Current: the opaque, constructorless `IO` (row IO-T, S125) |
| Importable-symbol signature match | `signature-match.md` | Current |
| Ownership inference | `ownership-inference.md` | Current; governed by `design/arch/ownership-inference.md` |

The `program/` and `traits/` cuts are §3.1 and the finalize ordering is
`monomorphisation.md` §3.3. Deleted records and where their content now lives
are listed in `design/typecheck/AGENTS.md` §"Redirections".

---

## 11. Open design items

- **Principle 26 classification of the remaining producer surface** (§9.7).
- **A qualified trait in an impl's trait slot whose module is not loaded.**
  Spec §8.6.1 requires the module to be loaded, or an unknown-module error
  (§8.6.6 step 5), for every kind of name. The slot resolves through
  `resolve_impl_trait_ref`, which reports "unknown trait" with no gap. The
  constraint slot does not share this: it goes through the one bound resolver,
  whose failure is projected as a stacked bound's is (§3.5). This is a
  source-read lead, not executed and not allocated. The trigger is a failing
  cell. The repair would project the trait slot's failure the same way; no new
  gap variant is needed, because the `Type` gap only requests a load (§7.3.2).
- **One no-impl diagnostic has two type renderers.** The §9.2.1 check renders
  the settled type through `message_types`. The nominal face of
  `verify_constraints`, and the dispatch no-impl error in
  `traits/dispatch.rs`, instead re-resolve the bare type name in the caller's
  scope (`fq_type_name_for_diagnostics`), which drops type arguments and falls
  back to the bare name when the type is not in scope, contrary to §8.3. The
  same requirement at the same type can therefore print differently by route.
  Decide whether to converge on `message_types`, which changes existing message
  text. Source-read (S122 review AD-4). One instance was observed: DB-1's
  cross-cluster leg X1 renders `main/U` as bare `U`. §9.1.1 leaves these
  renderers unchanged.
- **The value-position satisfaction check differs on a function head.** It
  rejects only a fully concrete function type, while §9.2.1's shared step
  rejects any function head. When the value check's head classification next
  changes, or a cell accepts `:Tr` on a function with a residual variable,
  converge it onto the shared step. §9.1.1 changes only its nominal arm.
- **Candidate trials treat a function head as viable.** The trial filter
  passes any head without a nominal identity. So a trait obligation settled
  at a function type does not eliminate the candidate, although
  [candidate trials](use-site-candidate-selection.md#53-isolated-candidate-trials)
  make a concrete unsatisfied obligation incompatible. Changing this could
  change which candidate a use selects. It is a source-read lead and has not
  been executed. The trigger is a failing cell. §9.1.1 keeps the current
  behaviour.
- **Some bare type positions do not filter to type candidates.** Spec §8.6.5
  rule 2 keeps only types in a type position, and `resolve.rs` does
  (`resolve_type_candidate`). `resolve_type` and the scrutinee-in-scope gate
  of `check_constructor_pattern` instead take the single-terminal scope
  resolve. A type whose spelling another type's constructor shares is
  therefore predicted to be ambiguous there. The gate discards the error, so
  it would fall through to candidate selection rather than reject. This is a
  source-read lead (S122, ACT-1002 assessment), not executed. The trigger is
  a failing cell; the repair would route these readers through the
  type-filtered candidate resolution. The impl-target readers
  (`concrete_type_for_impl_target` and the two arity checks) take the one
  type-filtered head resolution of [traits §3](traits.md#registration-pipeline)
  step 2 (S127, T-0985).
- Subject-level open items are in their subject documents: [trait open items](traits.md#11-open-items)
  and [checked-body open items](checked-body-publication.md#10-open-items),
  for example.

---

## 12. Designed changes not yet in source

Each row below is designed and not yet in source, in source only in part, or built
and not yet accepted. A row leaves this section when its last part is accepted; the
subject document then states it as current design.

| Item | Grade | Element | State |
|---|---|---|---|
| 1067 | A | [Stack depth](inference.md#6-stack-depth-s127-defect-1067): a frame budget for inference, pinned by a module test | Not built. The worker stack is `src/`'s and in source; typecheck's frame budget and its module test are owed |
| Types in messages | D | [Traits §3.3.10](traits.md#3310-types-in-messages): one renderer, so no message prints an internal variable | Built, not yet accepted; the phrase for a rigid variable alone is accepted (DO10 green). Outstanding: three sites to convert, and legs o to r of CM2 |
| Selection at the use's type | C | [Traits §7.0.6](traits.md#706-selection-reads-the-methods-type-at-the-use): a method dispatched on its result can be used as a value or partially applied | Built, not yet accepted |
| Drain order | A | [Traits §7.0.7](traits.md#707-what-the-drain-discharges-and-when-it-mints): a settled variable is never bound, and no drain step chooses by position | Built, not yet accepted. Its claim that order refuses no valid program waits for §7.0.11. Outstanding: the exact place in OD12's and OD15's twins, rows OD16 and OD17, and the proofs marked owed |
| Place of a refusal in another text's body | C | [Traits §7.0.10](traits.md#7010-a-refusal-in-a-body-from-another-text): a refused instance of an imported or earlier template is placed at this cluster's call and names the definition | Not built. In the correction of the drain-order build |
| What a binding group shares | B | [Traits §7.0.11](traits.md#7011-what-a-binding-group-shares-stays-undecided-while-it-is-open): an impl-fixed binding, and a definition in a cycle with an implementation, stay undecided until the last body that can decide them | Rules 1 to 7: built and accepted, 2026-12-17. Rule 8, [a required bound determines the binding](traits.md#a-required-bound-determines-the-binding) (language §7.3.6): not built, grade C, last and the first to carry |
| The key of an implementation's method | B | [Traits §3.1](traits.md#the-key-names-the-traits-module): it names the trait's module, so two traits of one name can be implemented for one type in one module | Built, 2026-12-17, not yet accepted (TK1 green). Approved by `arch`, [row TK-1](../arch/interfaces.md#an-implementation-methods-key-names-its-traits-module-row-tk-1); cache step 50 covers it |
| A renamed constructor variable | B | [Higher-kinded §5.4.1](hkt.md#541-the-constructor-variable-may-be-spelled-differently): an `impl` head may spell the trait's constructor variable differently | Built, 2026-12-17, not yet accepted (HK2 green) |
| A call entered at the prompt | C | [Traits §7.0.9](traits.md#a-call-entered-at-the-prompt): an undecided result is refused as ambiguous when evaluated, not an internal error | Not built. EV1; in the same correction. One public field, `CheckResult::undecided_value` (row UV-1), and one read in the binary, placed by its §43. What `/type` shows waits for Q-0072 |
| A re-entered trait's default | B | [Traits §2](traits.md#a-default-keeps-its-inferred-type): a re-entered `deftrait` that changes a default's inferred type is refused | Not built. In the same correction |
| A new default and its live inheritors | B | [Traits §3.10](traits.md#310-a-new-default-is-refused-when-a-live-implementation-could-not-inherit-it): a trait edit is refused when a loaded implementation could not inherit it | Not built (RT2). To be built in S130, after §3.5 and §3.6. Row WI-1, which it needs, is built |
| What a default returns | B | [Traits §2](traits.md#the-trait-determines-what-a-default-returns): a `deftrait` is refused when nothing in it determines its default's result, and the type is read once, with no implementation consulted | Not built (CI1, DF8, `qa`'s DT1). Rulings on Q-0076 and Q-0082, 2026-12-17. The rest of [§3.6](traits.md#36-a-method-conforms-to-the-type-its-default-fixes) is built; its acceptance waits for this row |
| The wrapper's name | A | [Interfaces, row XN-1](../arch/interfaces.md#the-compilers-own-names-and-the-entrys-preload-rows-xn-1-and-rc-1): a program's own `__expr` is not the REPL's wrapper, and a name starting `__macro_` is checked as any other ([binary design §31](../int/s130-src-defects.md)) | Typecheck's six sites built, 2026-12-17; not yet accepted (XN1, XN2), which need the steps of the other crates |
| A second target on one constructor | B | [Traits §3.7](traits.md#37-one-target-for-a-trait-and-type-constructor-for-now): refused as not supported yet, the first kept | Built, 2026-12-17, not yet accepted (CX1 green) |
| A bound and the implementation's target | B | [Traits §3.11](traits.md#311-a-bound-is-satisfied-only-where-the-implementation-applies): a bound is judged by the target's arguments and bounds, not by the constructor alone, and a value's bound is judged again once its type is decided | Built, not yet accepted (BN1), with [the cost of one judgement](traits.md#the-cost-of-one-judgement) (BN3) and the bound of [a written parameter](traits.md#a-written-parameters-bound-that-the-signature-does-not-guarantee) (BN2). Owed, text only, in step 11: the prefix of BN2's refusal |
| An implementation that nobody imports | B | [Traits §3.12](traits.md#312-an-implementation-counts-only-where-its-writer-is-imported): an implementation counts only where its writer is imported, so a verdict does not depend on what is loaded | Not built (IB1). Waits for Q-0093. One build with the binary's half |
| A caller that does not know the receiver | C | [Traits §3.8](traits.md#38-a-caller-that-does-not-know-the-receiver-reads-what-the-default-fixes): it reads the type the method's default fixes | Not built (BD1). In step 1 of the order below |
| An instance's written variables | C | [Traits §3.9](traits.md#39-an-instance-does-not-know-its-templates-written-variables): an instance's body is checked in its template's scope | Sized, not designed (GL1). Needs a stored field and a cache step; with `arch` |
| Targets that coexist | C | [Traits §3.7](traits.md#the-capability-sized): `(Box Int)` beside `(Box a)` | Not designed; sized. Carried with the cell CX2; needs `arch` |
| Place of a refusal in an inherited default | D | [Traits §4.2](traits.md#42-an-inherited-copy-has-its-own-node-identity): at the `impl` form when the trait is in another text | Not built. In the same correction |
| Ambiguous bodies | C | [Traits §7.0.9](traits.md#709-an-ambiguous-body-is-refused-in-every-position): one ambiguity verdict in a definition, a clause and an implementation method | Built, not yet accepted |
| Bare bound on a parameterised trait | — | [Traits §3.3.9](traits.md#339-a-bare-bound-on-a-trait-declared-with-a-parameter-is-refused): `:Lookup s` and `:Functor x` are refused by the one bound resolver | Built, not yet accepted. User ruling, 2026-12-16 |
| A family's callers | B | [Below](#a-call-of-a-family-is-an-edge-to-the-family-fd1): a call of an overload family records the family in the caller's `callees`, whether or not a clause is chosen, so REPL §18.3's block sees it | Built (FD1, `step5-f`), closed under §13.205; measured, ACT-1153 open. Cache step 50, while uncommitted; no `arch` row |
| Constructor-pattern arm | — | Below | Not built |
| Scoped `None` arm | — | [§3.10](#310-a-reference-read-at-a-named-module-row-mh-1): the dispatch retry reads an uncarried spelling at the current module | Residual of row MH-1, asserted with a falsifier |

**Built of the correction,** 2026-12-17: [traits §7.0.11](traits.md#7011-what-a-binding-group-shares-stays-undecided-while-it-is-open)
rules 1 to 7; traits §3.5; §3.3.10's phrase; §3.6 but for step 1 below; the private instance
([monomorphisation §3.6.1](monomorphisation.md#361-an-instance-is-not-a-name)), with row DS-1.

**The order of the next session.** Each step lands with its rows and its proof.

| | What | Cell, grade | Waits for |
|---|---|---|---|
| **Next** | [Traits §3.11](traits.md#311-a-bound-is-satisfied-only-where-the-implementation-applies), a bound and the implementation's target, **built,** with BN2 and BN3; then [§3.12](traits.md#312-an-implementation-counts-only-where-its-writer-is-imported), the writer's import. It uses step 4's reading of a live target, and merged two of the readers that step 1 marks | BN1, IB1: B | §3.12: Q-0093; its interface, row IB-1, is approved for answer A |
| Step 1 | What a default returns, [whole, below](#step-1-whole), with Q-0088's answer. **Matrices** | CI1, DF8, DT1: B; BD1: C | `test`'s two frozen lists and `dev`'s list hashed again for the overloaded rows |
| Step 2, **built** | [Higher-kinded §5.4.1](hkt.md#541-the-constructor-variable-may-be-spelled-differently), the renamed constructor variable. Small | HK2: B | — |
| Step 3, **built** | [Traits §3.1](traits.md#the-key-names-the-traits-module), the key names the trait's module. Alone, since it changes expected text in many tests | TK1: B | — (row TK-1, no change in types) |
| Step 4, **built** | Traits §3.7, the second target. Its way of reading a live target serves step 6 | CX1: B | — |
| Step 5 | Traits §2, the comparison at a re-entered trait. Small after step 1 | RT1: B | — |
| Step 6 | Traits §3.10, the live inheritors | RT2: B | — (row WI-1, built) |
| Step 7 | Traits §7.0.7, the rows, exact places and proofs outstanding. No verdict changes | — | — |
| Step 8 | Moved into step 1 (BD1) | — | — |
| Step 9 | Traits §7.0.9, a call entered at the prompt | EV1: C | — (row UV-1 is typecheck's own field; the binary's one read is placed by [binary design §43](../int/s130-src-defects.md#43-an-undecided-value-is-refused-before-any-compile-ev1)) |
| Step 10 | Traits §7.0.10, the place of a refusal in another text's body | TL1: C | — |
| Step 11 | Traits §4.2 and the rest of §3.3.10, places and texts; a [`let` name that begins `__`](#a-binder-that-begins-__-is-named), and the [prefix](traits.md#a-written-parameters-bound-that-the-signature-does-not-guarantee) of a parameter's late refusal, text only | TL2: D | — |
| Step 12 | Traits §7.0.11 rule 8, the required bound. **Matrices** | GS14, GS21: C | — |
| Step 13, **typecheck's part built** early | Row XN-1's sites: two in `program/finalize.rs`, two in `finalize/ambiguity.rs`, one in `mono_collect.rs`, one in `support.rs`; and two in the test driver | XN1, XN2: A | The frontend's and `src/`'s steps, with which it is committed |

- **Steps 2, 3 and 4 went before step 1,** while the rulings behind step 1 are
  confirmed. None of them reads a default's type. Three consequences:
  - the lock of DF8 stays in the tree until step 1, so the increment cannot close without it;
  - step 3 rewrites expected keys in the test files that step 1's list of changed tests names,
    and step 4 changes verdicts over a second target. So the hashes of that list, and
    `test`'s frozen lists, are taken again after step 4, and the names kept;
  - a test that steps 2 to 4 add uses a default that its trait determines.
- Nothing here waits for `cranelisp-types`: WI-1 and XN-1's three names are in source.
- **Step 13's part here is in the tree,** so the binary is wrong until the frontend's and
  `src/`'s steps are in. No end-to-end run, and no run of the matrices, is made between; so the
  binaries that §3.11 and step 1 are measured on are built after them. The four are committed
  together, and by its grade it is not carried.
- *To carry if the increment is cut, in this order:* step 12, step 11, step 10. No part of
  step 1 can be carried.
- Steps 1 and 12 change what a default, a binding or a caller publishes, so `dev` replays
  the matrices after each. `qa` judges them once, at the end. Once step 12 is built, the rows of steps 5 and 6 that have an
  associated type run again.

### A call of a family is an edge to the family (FD1)

Built S130 as `cranelisp-step5-e`; review's B1 and B2 corrected as `cranelisp-step5-f`. Closed
under S130 evidence delta §13.205; the grade stays measured, with
[ACT-1153](../../sprints/actions/ACT-1153-make-the-global-reference-writer-structural.md) open. Cell FD1, grade B
([S130 evidence delta §13.200](../../tests/plan/s130-evidence-delta.md)). REPL
[§18.3](../../repl/spec/18-redefinition.md)'s block reads callers at family grain; a generic
caller of a generic family records none, so a change of the family's type is published.

**The cause.** The two places that record a value reference as an edge,
`checker.rs::record_reference_target` and the candidate selection's commit
(`candidate_selection.rs`), write `user_fn_refs` only when `Binding::callable()` is a `Plain`
or `TraitMethod` callable. A family's binding is `Decl::Overloaded`, for which `callable()` is
`None`, so they write no edge for a family. A family call does not reach them anyway: it goes
through `infer_apply`'s overload gate (`infer.rs`), which recorded the family as a reference but
not as an edge. A family got an edge only from a chosen
clause's dispatch (`resolved_call_to_fqsymbol`, `SigDispatch`), and in a generic caller of a
generic family the clause is chosen only in the instance, which records none.

**What a template's `callees` hold.** Every statically resolved reference to a user
function, as now, and also **every family its body references, at family grain:** the family's
canonical identity, `home/name` of its `Decl::Overloaded` binding, whether or not a clause is
chosen. A chosen clause adds its dispatch edge as today. The identity is the one resolution
gives, so an imported family, one written in full, and one reached through a re-export record
the same identity.

- *As built on `step5-e`:* `infer_apply`'s overload gate writes the family as an edge beside its
  reference carrier, and the value-reference places share `candidate_selection.rs::is_dependency`.
  Two paths miss it (S130 evidence delta §13.202). **B1:** a contested family that the use selects
  is replayed by `replay_selected_family` (`candidate_selection.rs`), which writes the carrier and
  no edge. **B2:** the gate rebuilds the family's identity from the written spelling, its last
  segment under `overload_homes`' module, so a renamed import stores `m/pk`, which names nothing,
  for `m/pick`.
- **The correction: one writer, from the resolved identity.** Every route already ends by writing
  `VarRef::Global(identity)` at the reference's span, with the identity resolution gave. One
  method, `record_global_reference(state, span, identity)`, becomes the only body-check writer of
  that carrier. It writes the carrier and, when `is_dependency` admits the identity's binding (a
  `Plain` or `TraitMethod` callable, or a family) and the identity is not the definition being
  checked or its own family, the edge. So no route writes a use without deciding its edge, and the
  edge is the carrier's identity. It replaces the three `user_fn_refs` inserts
  (`checker.rs::record_reference_target`, `candidate_selection.rs::replay_selected_candidate`,
  `infer.rs::infer_apply`'s gate) and the five carrier inserts beside them, and covers
  `replay_selected_family` by construction. The dotted-member and self-recursion carriers in
  `record_reference_target` and `infer_var` pass through it too; a self reference is refused an
  edge by the same comparison, and a dotted member's binding is not a dependency.
- **The identity the gate passes is the resolved one.** The rehydration that admits an imported
  family (`maybe_rehydrate_imported_overload_base`, `scoped_overload_key`,
  `canonical_overload_key`) already resolves its terminal. It records that canonical `FQSymbol`
  under the queue key, in place of `overload_homes`' module alone (crate-private state; each reader
  takes the module from it). The gate reads it; for a key not recorded, the writer's own group, the
  identity is the write module's, not `current_module`'s. Nothing is rebuilt from spelling
  (Principle 24).
- **Grade: measured, by the single writer and two invariants** (decided 2026-12-19, after `dev`'s
  count). `record_global_reference` is crate-private and every production writer of a `Global`
  carrier goes through it, `replay_selected_family` included; B2's gate change comes with it. A
  direct insert still compiles. It is caught by S130 evidence delta §13.203's second invariant:
  every carrier of a resolved global whose binding is a dependency, and is not the function itself,
  has its edge in the stored callees. The first invariant, that every stored callee names a binding
  that exists, catches an identity rebuilt from spelling. Both are silent over the lib tier's 1453
  fixtures and fire on B1 and B2. The second invariant is also checked where an implementation
  method's callees are finished (`traits/impl_check.rs`); the first is proven by a row of its own.
- *As built on `step5-f`:* every body-check writer of a `Global` carrier goes through the writer.
  `overload_homes` holds the family's canonical `FQSymbol`, which the gate reads. A second copy of
  B2, an identity rebuilt from spelling in the multi-signature drain (`register/multi_sig`), is
  corrected with it.
- *Not built now: the private ledger,* which would make it structural within typecheck (`arch`,
  interfaces "Method Resolutions", §13.203: no public line). `dev` measured it at 150 to 250 lines in
  about 15 files, against this section's estimate of about 53. It must also re-plumb the harvest,
  since edges travel apart from carriers in `body_frame.user_fn_refs`, and the eight places in
  `mono_collect.rs` and `monomorphise.rs` that save and restore the whole `MethodResolutions`. That
  is not a bounded cost inside a B fix whose grade the invariants already measure. It is carried as
  ACT-1153, to `design` on typecheck: the ledger is designed with the harvest, so that a carrier and
  its edge are one record.
- *Routes* (§13.202), each reaching the writer:

  | Route | Place that calls the writer, with the resolved identity |
  |---|---|
  | Own module, import by name, `*` import, written in full, re-export, prelude | A plain function: `record_reference_target`. A family: the gate, with the identity its rehydration recorded |
  | Renamed import | The same places; the identity is the terminal's (`m/pick`), never the alias |
  | Contested with a plain function | `replay_selected_candidate` when a plain function is selected; `replay_selected_family` when the family is |
  | Contested between families | `replay_selected_family` |

- *Not recorded:* a parameter or local of the family's name, which the gate's local check
  (`callee_is_carrier`) keeps out of the family path; and a family's own clauses calling the
  family. A clause's dispatch to its own family was already recorded as an edge before the
  repair. The self-skip now sits in `program/finalize.rs`, where each clause's late dispatch edges
  are collected, and compares the family, not the clause's own identity.

**What an instance's `callees` hold: nothing, by design.** `recheck_body_for_mono` does not
harvest (`program/callees.rs`, the rustdoc of `harvest_callees`; crate `AGENTS.md`, "`callees`
completeness"): an instance's body is its template's, whose edges with this repair are complete
at owner grain, and the minting caller's edge reaches the template. `qa`'s grade stands:
*asserted*, with its falsifier. The one candidate known to `design`: a dependency decided only in
the instance and not at owner grain, a trait method whose implementation the instance's type
selects. The template records no edge to that implementation, and a reader that takes the
instance's list as complete would miss it. Implementations are guarded at trait grain by §18.6
and §18.7, not by this list; that is not FD1's.

**Every reader of `callees`.**

| Reader | Reads | Lists |
|---|---|---|
| `src/redefine.rs::blocking_dependents`, §18.3's block | `callee_edges::binding_callees`: callables, families' clauses and macro clauses, both lives | Template and instance; each instance is folded to its template, so the template's list decides |
| `src/redefine.rs::ReverseIndex` (stale callers at a change of calling convention, `/refs`) | `Binding::callees`, which reads `callable()` only | A plain callable's, template or instance. The lead that a family's clauses go unseen here did not reproduce (S130 evidence delta §13.204): `/refs helper` lists the family, and the mirrored change is refused |
| `src/cache/dependency_record.rs::callee_modules` (the dependency record, the reload plan's recorded edges, the restore walk) | `binding_callees` | Every list, by module; own module excluded. FD1 adds an edge only for a family of another module |
| `src/worker.rs::first_reference_span` | `binding_callees` over the staging table | Where a dependency refusal is placed |
| `cranelisp-backend` `compiler/control_flow/utilization.rs::build_call_graph` (spark statistics only) | `Binding::callees` | Plain callables, both lives |
| `cranelisp-backend` `cache/serialize.rs` restore validation | `Binding::callees` | Each identity must name a module and a symbol |

No reader takes an instance's list as complete for a decision but the block, which folds it to
the template. Link reachability does not read `callees`.

**The cache.** Yes: a module cached before the repair is read back without the family edges,
so its callers would not block. The crate's rule is that a change in what `callees` records is a
step (crate `AGENTS.md`). The working tree is at `CACHE_SCHEMA_VERSION` 50, not committed; FD1
joins that step, as [traits §7.0.8](traits.md#708-one-cache-step-for-the-build) allows, and steps
again if 50 is committed first. Tables written at 50 by earlier builds of this tree are not
trusted, so evidence starts from no cache. *No `arch` row:* the field's shape and the kind of
value are unchanged. A family's identity is already recorded today, for a generic caller of a
concrete family (`pick` of `user`), and every reader above already handles it.

**Size.** Small, in `infer.rs`, `candidate_selection.rs` and `program/finalize.rs`.
Public API +0.

**Grade.** *A caller of a family blocks its change of type:* **measured** by the rows and by
the binary's `fd1_a_generic_caller_of_a_generic_family_blocks_its_change`. Falsifier: a
definition that checks and settles while calling a family, after which a change of that family's
type is published.

| Row | Observes (`dev`, red first, `program/callees` tests through `callees_of`; template and instance) |
|---|---|
| FD-a | `(defn pick ([x] x) ([x y] y))`, `(defn wrap [x] (pick x x))`: `wrap`'s template holds the family `pick` of `user`; its instance at `Int` holds nothing |
| FD-b | `pick` in `m`, imported into `user`: `wrap` holds `m/pick` |
| FD-c | The same written `m/pick` without importing it: `m/pick` |
| FD-d | The family as a value, `(defn wrap [x] (let [f pick] (f x x)))`: refused, and the row asserts the refusal |
| FD-e | Inside a closure, `(defn wrap [x] ((fn [y] (pick y y)) x))`: the family |
| FD-f | In a default method's body, `(deftrait T (tm [self] (pick self self)))` with an inheriting `impl`: the inherited copy holds the family |
| FD-g | Negatives: a parameter `(defn wrap [pick x] (pick x))` and a local `(let [pick (fn [a] a)] (pick x))` hold no edge to the family |
| FD-h | Negative: `(defn pick ([x] (pick x x)) ([x y] y))`: no clause holds the family. Red before the repair: the clause's dispatch to its own family was recorded |
| FD-i | Controls: a concrete caller of the generic family holds the clause's instance, now beside the family; the row asserts the instance is present, not that it is the only callee. A generic caller of a concrete family holds the family `pick` of `user` once |

*Detection proof,* each alone:

| Plant | Fails |
|---|---|
| The family's edge dropped where no clause is chosen (the code before the repair) | FD-a, FD-b, FD-c, FD-e, FD-f; FD-d and FD-i stay green |
| The finalize self-skip comparing the clause's identity, not the family's | FD-h |
| P3b: the overload gate's local check, `callee_is_carrier`, removed | FD-g, and two existing shadowing rows |
| The correction's: `replay_selected_family` writes its carrier directly, not through the writer (`step5-e`) | §13.202's contested routes where the family is selected, and the second invariant |
| The correction's: the gate's identity rebuilt from the spelling (`step5-e`) | §13.202's renamed-import route, which stores `m/pk`. The second invariant trips before the first |

As run on `step5-f` (§13.205): plant b trips the second invariant before the first, and plant e is
caught by a missing edge in its row, not by either invariant.

*FD-g is not structural.* The local check is a branch in the gate, so removing it still compiles.
The claim "a shadowing name records no edge" is **measured** by FD-g: P3b is the plant of the place
the edge is written, and FD-g reddens under it. That two other rows redden too does not weaken
this; a plant is applied alone, and the rows it reddens need not be one. Falsifier: a function that
blocks a family it only shadows. Removing `record_reference_target`'s `is_local` branch is not
FD-g's plant: a family call never reaches that place, and it reddens 451 other rows.

### A binder that begins `__` is named

Designed S130; not in source; grade D, text only. `find_ambiguous_value_position`
(`program/finalize/ambiguity.rs`) leaves such a binder out of the message, so that no name of
the compiler's appears. A program can write one, and gets the poorer text:

| `(defn cst [x] 3)`, then in `main` | Today |
|---|---|
| `((fn [k] (cst k)) [])` | "ambiguous type: the parameter `k` in `main` remains unpinned after inference …; add a `:Type` annotation to `k`" |
| `((fn [__k] (cst __k)) [])` | "ambiguous type; add an annotation to pin the type of the polymorphic value bound in `main`" |

*It becomes* the first text, naming `__k`. The condition on the spelling goes, and nothing
takes its place. The binders the compiler still makes so (`__args__`, `__t0__` and the like,
`crates/cranelisp-frontend/src/defmacro.rs`) are in macro clauses only, where each has the type
`macros/Sexp` or a list of it, so none is ever ambiguous. Falsifier: an ambiguity message that
names one. The condition on the reference's scope stays.

*Rows:* the pair above; a clause of a family; a macro clause of every parameter shape gives no
ambiguity. *Proof:* the condition put back. It can go into any change-set; step 11 has the other
texts.

### Step 1, whole

One change-set. It is not accepted unless BD1 is green.

1. **One reading** of a default, the implementing type, the binder and the written variables
   held, with unknown parts ([traits §2](traits.md#the-trait-determines-what-a-default-returns)).
   It replaces the inference with a flexible implementing type.
2. **No implementation consulted** in that reading: the mark and its three readers
   ([traits §3.6](traits.md#no-implementation-is-consulted)). DF8.
3. **The comparison by substitution** (traits §3.6, *How it is decided*). The matching of
   parameters goes. CI1.
4. **The refusal** at the `deftrait`, with its message (traits §2). DT1; RD1 to RD5, RD7, RD8.
5. **The live search** judges a default again also where the trait has no implementation
   (traits §2 and §3.6). RD6, DF5.
6. **A caller that does not know the receiver** reads the same type, in the drain
   ([traits §3.8](traits.md#38-a-caller-that-does-not-know-the-receiver-reads-what-the-default-fixes)).
   BD1; BC1 to BC5; RD1's leg `(relay self)`.
7. **The module tests** whose world is now refused get the trait's parameter as the result;
   the rows that go or change are [listed](traits.md#the-trait-determines-what-a-default-returns)
   with what replaces each.

Rows: RD1 to RD8, the rest of DF1 and DF8, BC1 to BC5, and the changed RM and GS10. The changed
TD rows land with step 5, and TI7 with step 6. Every plant runs alone and its output is kept.
Before the build `test` freezes the two lists of
[S130 evidence delta §13.83](../../tests/plan/s130-evidence-delta.md).

*Q-0088, answered 2026-12-18.* Items 3 to 6 are as designed. Items 1 and 2 change one rule:
an overloaded call in an unannotated default whose clause `self`'s type would choose is
refused as ambiguous, whatever the clauses return
([traits §2](traits.md#the-trait-determines-what-a-default-returns)). The comparison of clause
results goes, and a count of the clauses left replaces it; the size stays medium. Rows that
change: RD1 (`(pj self)` refused; `(pa self)` and `(pq self 3)` accepted), RD7, TD1, TI7, and one plant
more. A test whose world rests on `(pj self)` moves to its row's replacement, so `dev`'s list
and `test`'s frozen lists name those tests again before the build.

*The annotated case is one switch,* open with the user: whether an annotated default whose
overloaded call `self`'s type would choose, `(sz [self] :Int (size self))`, is refused too. Built
as accepted, the design's present answer, with the check of the overloaded call made once at the
entry of the one reading and skipped for an annotated default. If the answer is to refuse, the skip
goes (a few lines), the six module tests and four cells that turn on it change their expectation,
and the matrices are replayed once more. Their legs are written now, each naming the case, so the
change is a list of expectations and not a search. Public API +0; cache
step 50 covers it.

### A constructor-pattern arm in every match

**A constructor-pattern arm in every match (S126).** Spec §6.1, as ruled on
2026-11-26 (S125-Q6), requires every `match` to contain at least one
constructor-pattern arm, for every scrutinee type. A match whose arms are only
wildcards and variables is a located compile-time error.

- **Where it is checked.** `infer.rs::infer_match` checks the arms' pattern shapes
  syntactically, before inference and exhaustiveness. It reads no scrutinee type and
  names no type, so it covers `IO` (`io-types.md` §1.1) without an IO-specific
  rule.
- **What it affects.** About 92 test programs use the refused form, as the annotation on
  `spec/06-pattern-matching.md` §6.1 records
  ([S125 evidence delta](../../tests/plan/s125-evidence-delta.md) §7), so the change-set needs their migration to
  `let`.
- **Owners.** `spec` carries the `[S126]` annotations, and `qa` schedules the
  evidence.

### Rows that have left this section

Source and test comments cite some of these rows as "typecheck §12".

| Row | Now at |
|---|---|
| R18-1, with rows Y2–Y4 | [Synthesised bodies carry their types](non-concrete-producer-obligations.md#27-synthesised-bodies-carry-their-types-row-r18-1) |
| R18-1's universe membership, with rows V1–V4 | [Ownership inference §1.2](ownership-inference.md#12-placement-and-universe) |
| IV-1, I1, ACT-0985 ruling "A", target-variable rigidity | [Traits §3.3](traits.md#33-the-impl-fixed-binding-and-bounds-with-an-argument-row-iv-1), [inference §4.3](inference.md#43-realisation) |
| I2 | [Traits §3.4](traits.md#34-an-impl-targets-bound-is-an-applicability-condition) |
| L1 | [Inference §4.6](inference.md#46-a-fn-parameters-annotation) |
| Z1 | [Resolver convergence §2.1](type-expr-resolver-convergence.md#21-a-refusal-names-what-was-written-and-the-scope-searched-s130-z1) |
| O1, O2 | [Monomorphisation §11.3.3](monomorphisation.md#1133-definition-site-overlap-on-written-signatures) and [§11.4](monomorphisation.md#114-constrained-and-polymorphic-clauses) |
| Trait re-declaration, RT-1 | [Interface identity](traits.md#interface-identity) |
| Overloaded-call result | [Inference §3](inference.md#3-generalisation-and-instantiation) |
| Implementations in the order; U1 | [§5.4](#54-dependency-order-and-binding-groups-condition-54); [§5.5](#55-a-qualifier-that-names-the-clusters-own-module-u1) |
| MP-1d; MH-1; MC-1; EL-1 | [§3.9](#39-a-parent-reference-with-no-parent-row-mp-1d); [§3.10](#310-a-reference-read-at-a-named-module-row-mh-1); [§8.4](#84-module-capacity-keeps-its-kind-row-mc-1); [§8.5](#85-error-size-row-el-1) |
| 1104, VS-1 | [Traits §3 step 2](traits.md#registration-pipeline) |

The S127 wave 4 rows are in source and stated in their subject documents:
1071 ([recheck scoping](monomorphisation.md#37-cross-module-body-recheck-scoping)),
1073 ([shells published with the cluster](traits.md#registration-pipeline) step 8),
1074 (step 8 there), 1075 ([collectors read the verdict](monomorphisation.md#31-components)),
1076 and 1103 ([method resolution](traits.md#7-method-resolution) steps 2 and 5),
1080 ([roles in a mismatch](inference.md#21-roles-in-a-mismatch-s127-defect-1080)),
1082 ([§7.3](#73-gap-return-contract)),
1097 ([no scalar by spelling](type-expr-resolver-convergence.md#3-ruling--the-never-error-named-fabrication-arms-are-deleted)),
T-0985 ([traits §3](traits.md#registration-pipeline) step 2),
T-NARROW and condition 54 ([§5.4](#54-dependency-order-and-binding-groups-condition-54);
[monomorphisation §5.1](monomorphisation.md#51-generalisation-ordering-debt)),
the file-loaded scheme ([inference §3](inference.md#3-generalisation-and-instantiation)),
§8.1 and ACT-0985 items 1–3 ([declaration tiers](#5-pipeline-inside-check_forms);
traits §3 step 7; [hkt §4](hkt.md#4-declaration-registration)),
OV-1 (§5.3), TE-1 (§2) and ACT-1098 R2, R4 and R5.

The S124 rows T1–T7 are in source: T5 is §7.3.2, and T7 is
[traits §3.0.1](traits.md#301-the-writer-side-record). The value-position primitive
note formerly here is
[AST annotation §2.1](ast-annotation.md#21-recording-the-resolution-verdicts).
