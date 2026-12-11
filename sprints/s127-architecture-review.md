# Sprint 127 architecture review (Phase 2)

Working packet for the Phase 2 → Phase 3 checkpoint. `arch`, 2026-12-05, at
`main` `66561a42`. Retired at the S127 close, when its rows are reported.
Batch rows live in
[the public-API batch record](../design/arch/interfaces.md#approved-changes-not-yet-in-source-s124)
and are cited by label (AC-1, HF-1, TE-1, the gap-module row).

- No test suite was run. Every source reading below was made by opening the
  file named.
- Eight probes ran the existing debug binary (built 12:42 on 2026-12-05,
  after `66561a42`) with `--no-cache --run` in a scratch directory, no library
  path. They confirm symptoms and one mechanism control; attribution is `qa`'s.

## Verdict

Signed off for Phase 3, with one escalation and two questions for the user
(§5), and the scope adjustments in §6.

- **The user's observation holds, twice over.** The access decision for a
  name reached through a module is made in two places that apply different
  rules, and the module-load drive is written four times with the
  private-submodule check in one copy (§1).
- **D1 is not in typecheck.** Its mechanism is in `cranelisp-types`, in the
  qualified arm of the resolver (§1.3). `qa` owns the re-attribution.
- **One converged structure fixes D1 and D3 and the two further divergences
  found here** (§2). It needs one public addition to `cranelisp-types`
  (row AC-1), whose exact delta `arch` states in Phase 3 after the ACT-1125
  ruling.
- **Defect 1018 needs a host free callback across the platform ABI** (row
  HF-1). All three questions answer yes; it is escalated because it changes
  what a platform author compiles against.
- **One narrowing is approved** (row TE-1) and **one earlier row is now
  scheduled** (gap module, ACT-1082).
- **No other item in the focus band is known to change a crate's public
  API** (§4.4). A design that finds one returns to `arch`.

## 1. Where names are resolved through a module

### 1.1 The access decision: two rules

| | Qualified reference `m/n` | `import` and `export` of `[m [n]]` |
|---|---|---|
| Site | `crates/cranelisp-types/src/resolve.rs:574` `resolve_qualified_candidates`, foreign arm at `:627`–`:664` | `src/imports.rs:805` `collect_name` |
| Callers | typecheck (`checker.rs:1103`, `:1184`), the binary's macro-head recognition (`src/expander.rs:335`), REPL commands (`src/repl/mod.rs:668`) | `install_imports` (`src/imports.rs:158`), `install_exports` (`:226`) |
| Which exposures of `n` in `m` are considered | Public ones only (`:641`); if none, `m`'s own binding stored under the key `n` (`:654`) | Every exposure, public or private (`:818`) |
| Privacy test | The **terminal** declaration's visibility against its **home** module (`visibility_check`, `:1198`) | The **exposure's** visibility, or the accessor is in the subtree of the **named** module (`:824`) |
| Subtree predicate | `in_subtree` (`resolve.rs:1220`) | `is_in_subtree` (`src/imports.rs:893`) |

- The two rules agree on a private function reached from its subtree or
  refused outside it. They disagree wherever the exposure and the terminal
  differ in visibility or home (§1.3).
- Neither rule is a mode branch. The fork is on the **syntactic form** that
  asked. [FIXME 0939](../design/arch/fixmes/0939-arch-principle-11-early-branch-duplication-acid-test.md)'s
  acid test applies unchanged: an early branch whose arms re-do the same
  work. [Principle 24](../design/arch/principles/24-resolve-once.md) and
  [Principle 07](../design/arch/principles/07-single-source-of-truth.md)
  govern.
- Two more copies of the subtree predicate exist:
  `src/process_form/dependency.rs:1387` (mount ownership) and
  `src/session_v4/index_worker.rs:748` (what `/search` may show). The search
  scan is sanctioned by Principle 24; its visibility predicate is still a
  copy.
- `resolve.rs:667`–`:1140` holds about 450 lines under `#[cfg(any())]`: the
  retired single-result walk, including an earlier `resolve_qualified`. It is
  not compiled. It is a third, stale account of the qualified rule.

### 1.2 The module-load drive: four copies

The sequence "ready? in flight? resolve the file, record it for the watcher,
try the cache, load fresh, record the edge" is written four times in
`src/process_form/dependency.rs`:

| Site | Asked by | Private-submodule check (§8.2.3) |
|---|---|---|
| `handle_import`, `:140` | `import` | Yes: `check_private_submodule_import` (`:74`, called at `:164`) |
| `drive_module_dep`, `:442` | Qualified reference (`src/process_form.rs:780`, `:806`, `:970`), `/mod`, platform declarations, cache restore | No |
| `handle_export`, `:1526` | `export` | No |
| `handle_mod`, `:1657` | `(mod name)` | Not applicable: the declarer is the parent |

- This is D3 as `qa` read it: the check exists on the `import` copy only.
- The check returns `Ok` when the declaring parent has no table (`:95`–`:98`).
  It is then never repeated unless the importer is visited again, so it is
  not a deferred check. It is a skipped one.
- A qualified reference to a module that is **already loaded** reaches none
  of these copies: typecheck resolves it against the tables. A check placed
  only at the load drive cannot close D3.

### 1.3 What the two rules do today

Probes, all in the shape of the S126 evidence delta §35.1 (`p` declares
`(mod c)`; `main` calls `(p.c/run)`).

| Case | Import | Qualified | Reading |
|---|---|---|---|
| **D1.** `p.c` reaches the bare constructor `Bx` of `p`'s `(deftype- Box (Bx …))` | exit 42 (S126 control) | `(p/Bx 42)`: refused, `module 'p' has no member 'Bx'`. **`(p/Box.Bx 42)`: exit 42** | `Bx` is a private exposure of the terminal `p/Box.Bx`, with no binding stored under `Bx`. The qualified rule drops it at `resolve.rs:641` before any subtree test, and `:654` finds no binding. The dotted key is a stored binding and passes. The mechanism is in `cranelisp-types`. *Refuted if* the dotted control passes for another reason, for example a different route through `dotted_member_identity` that would also fail once that route used the candidate filter |
| **D3.** `main` reaches `p.internal` declared `(mod- internal)` | refused (S126 control) | exit 42 (S126) | §1.2 |
| **New: re-exported private name.** `p.c` holds `(export [p [hid]])` for `p`'s `defn- hid` | `main` imports `[p.c [hid]]`: exit 42 | `main` writes `(p.c/hid)`: refused, `` `hid` is private to module `p` ``. Public twin: exit 42 | The user ruled the export legal (2026-12-05). "If it's importable, it should be addressable with FQname" then makes the qualified refusal the defect. The qualified rule tests the terminal's home, so an export cannot grant access |
| **New: an ancestor's import.** `p` holds `(import [q [x]])`; `q` defines public `x` | `p.c` imports `[p [x]]`: exit 42. `main` imports `[p [x]]`: refused, not public | `p.c` writes `(p/x)`: refused, `module 'p' has no member 'x'` | The import rule treats `p`'s import as a private name of `p`. §8.7.3 speaks of the **defining** module, which is `q`. Which outcome is right is not stated; the two paths must agree either way |

- Not probed, read in source only: `handle_export` has no private-submodule
  check, so `(export [p.internal [leaf]])` from outside `p` is unchecked.
- [ACT-1123](actions/ACT-1123-dotted-member-through-a-re-exporting-module.md)
  (dotted member through a re-exporting module) fails on the same foreign
  arm. It belongs with this work; `qa` attributes it.

## 2. The converged structure

**One access rule, owned by `cranelisp-types`, asked once per reference by
every form** ([Principle 24](../design/arch/principles/24-resolve-once.md),
[Principle 15](../design/arch/principles/15-facade-types-live-with-behavior.md)).

- **The question.** What does module `m` expose under the spelling `n` to
  the accessing module `x`? The answer is the set of terminal candidates, or
  a typed refusal: module unknown, not found, or private.
- **The rule it encodes,** from §8.7.3, §8.2.3 and the rulings of
  2026-12-05:
  1. `m` is reachable by `x`: for each ancestor that declares a module on
     `m`'s path with `mod-`, `x` is in that ancestor's subtree.
  2. A public exposure in `m` (a public definition or an export) is exposed
     to every `x`. The terminal's own visibility is not consulted again.
  3. A private definition of `m`, including a bare member spelling of one,
     is exposed to `x` in `m`'s subtree.
  4. An import held by `m`: exposed to no one, or to the subtree. Open (§5).
- **Consumers.** The resolver's qualified arm (already in `cranelisp-types`)
  and the binary's `collect_name` both read it. `collect_name` keeps only
  what is the installer's: binding the result under the local name with the
  import's or export's visibility.
- **Deleted.** the binary's `is_in_subtree` copy in `src/imports.rs` (deleted in wave 3),
  `check_private_submodule_import`, the terminal `visibility_check` on the
  foreign arm, the compiled-out walk in `resolve.rs`, and the subtree copies
  in `dependency.rs` and `index_worker.rs` in favour of one predicate.
- **The load drive.** `handle_import`, `handle_export` and `handle_mod` call
  `drive_module_dep` for the load and keep only their own installation. This
  converges §1.2 and is independent of the access rule.
- **Where each defect closes.** D1, the re-export case, the ancestor-import
  case and ACT-1123's foreign face close in the one access function. D3
  closes in rule 1 of the same function, for a loaded and an unloaded
  module alike. No fix is written at a second site.
- **Grade.** Structural for "import and qualified reference agree": there
  is one decision point, so a second rule does not exist to diverge.
  Measured for the rule's content: condition 49's cells.

### 2.1 Interim-architecture risk

- **Rule 1 needs the declaring parent's declarations.** Today a child can
  load with no table for its parent, and the check is skipped. The converged
  rule must not carry that skip forward. `design`(int) states the readiness
  condition in Phase 3: either a child never loads before its declaring
  ancestors' `mod` declarations are recorded, or the resolver reports the
  ancestor as the module to load and the existing load-and-retry answers.
  The second must not turn a legal reference from a module the parent
  depends on into a false cycle.
- **Converging picks a behaviour.** The two rules disagree, so no
  convergence is behaviour-preserving. Building the access function before
  the ruling would encode a guess at rule 4 and at the glob question. The
  load-drive convergence carries no such guess.
- **Patching per defect is the hazard.** A D1 fix in `resolve.rs:641` and a
  D3 check added to `drive_module_dep` would turn both reds green and leave
  two rules. That shape is declined
  ([Principle 08](../design/arch/principles/08-no-interim-implementations.md)).

## 3. What the ACT-1125 ruling can change here

| Question in the study | What it moves | What it does not move |
|---|---|---|
| Ambiguity refused at registration or at the use site | Whether a table holds one candidate or several per spelling: the contract of `SymbolTable::expose_candidate` and the cardinality of the access function's answer | The access rule. It decides who may see an exposure, not how many there are |
| Whether `[*]` carries private names visible from the subtree | The glob arm of the same function, public-only on both paths today (`collect_glob`, `src/imports.rs:750`) | Named access |
| Whether an ancestor's import is a private name of that ancestor | Rule 4 | Rules 1 to 3 |
| Re-export of a private name and qualified access through the exporter | Confirms or withdraws rule 2 | — |
| The definition/export restriction (condition 48) | Where its gate sits. If it is a table invariant, `expose_candidate` gains a refusal and that is a public-API row | — |

- `arch` asks `spec` to carry the two new cases of §1.3 into the study's
  case table, so the ruling covers them.
- Rules 1 to 3 rest on rulings already given. Only rule 4, the glob and the
  cardinality wait.

## 4. Public-API batches

### 4.1 Row AC-1 — the access rule (`cranelisp-types`, module `resolve`)

> Superseded 2026-12-07 by the approved AC-1 delta in [interfaces.md](../design/arch/interfaces.md); this section records the Phase 2 estimate only.

- **Delta, in shape.** One public function answering §2's question, read by
  the binary's import and export installer; one public subtree predicate on
  `ModuleFullPath`, replacing four copies. A refusal for a private submodule
  is either a new `ResolveError` variant or the existing
  `PrivateInaccessible`; the enum is `#[non_exhaustive]`. Nothing public is
  removed.
- **Producers and consumers.** Producer: `cranelisp-types`. Consumers:
  typecheck and macro recognition through `ResolutionScope`, unchanged; the
  binary's `src/imports.rs` and `src/session_v4/index_worker.rs`, a new
  consumer edge on an existing dependency.
- **Schema and ABI.** None. No persisted shape changes.
- **Expected baseline.** `cranelisp-types` +2 or +3; every other baseline +0.
- **The three questions.** Bounded context: yes, the rule is a query over
  the symbol tables, which types owns. Simple API: yes, it replaces a second
  copy and adds no second path. Strongly typed: yes for the refusal;
  `NameCandidate.visibility` still means "exported from this table" for an
  exposure and "declared private" for a definition, told apart by the
  candidate's home. That reading stays inside the function and is not
  published.
- **Decision.** Approved in direction, not yet a buildable row. `arch`
  states the exact signatures in Phase 3 after the ACT-1125 ruling, since
  the answer's cardinality and rule 4 depend on it. No implementation starts
  on this surface before then.

### 4.2 Row HF-1 — the host free callback (`cranelisp-platform`), escalated

- **Finding verified.** `CLHeap::dec_rc`
  (`crates/cranelisp-platform/src/lib.rs:1369`) calls `std::alloc::dealloc`
  at `:1388`. `HostCallbacks` (`:610`) carries `alloc` and `alloc_with_tag`
  only. The platform library cannot reach the host's accounting without a
  callback, so no fix avoids the boundary.
- **Delta.** `HostCallbacks` gains one field, a free of a block by its base
  pointer, wired by `cranelisp_intrinsics::host_callbacks`
  (`crates/cranelisp-intrinsics/src/lib.rs:270`) to the allocator's counted
  free. `dec_rc` calls it. `ABI_VERSION` 11 → 12 in the same change-set, and
  `platforms/shapes-badabi` is re-pointed
  ([Principle 14](../design/arch/principles/14-ffi-layout-discipline.md)).
- **Producers and consumers.** Producer: intrinsics. Consumers: the platform
  crate's wrappers; every platform rebuilds. Platform authors' source does
  not change.
- **Expected baseline.** platform +1 (the field); intrinsics +0.
- **The three questions.** Bounded context: yes, and it improves: the free
  returns to the allocator's owner, and the platform stops assuming it
  shares the host's allocator. Simple API: yes, one free path. Strongly
  typed: yes at the level the struct already holds. The pair still disagrees
  on payload and base pointers; a free taking the base matches what every
  `CL*` wrapper stores. `design`(platform) may propose a typed pointer; that
  would be a larger change and is not this row.
- **Why escalated.** The change steps the ABI stamp and the struct a
  platform author compiles against
  ([escalation test](../design/arch/AGENTS.md#public-api-discipline)), and it
  reverses the stated ground "platform code never explicitly frees"
  ([platform DLLs §2](../design/platform/platform-dlls.md)). `arch`
  recommends approval.
- **Alternative declined.** A host callback that performs the whole
  decrement. It moves more across the boundary than the defect requires and
  changes who owns the count.

### 4.3 Row TE-1 — typecheck's table guards leave the public surface

- **Delta.** `TypeCheckEnv::current_symbol_table` and
  `current_symbol_table_mut`, the two methods of the same names on
  `SymbolTableAccess`, and the guard types `SymbolTableRead` and
  `SymbolTableMut` become `pub(crate)`. `SymbolTableAccess` and its
  constructors stay public.
- **Consumers.** None outside the crate: the binary constructs
  `SymbolTableAccess` (`src/worker.rs:339`, `src/platform.rs:594`,
  `src/repl/mod.rs:871`) and calls neither method. The facade rustdoc already
  describes them as crate-private (ACT-1098 R5).
- **Expected baseline.** typecheck −19 (lines 26, 27, 34 to 48, 59 and 60 of
  the current file); every other baseline +0. No schema or ABI effect.
- **Decision.** Approved by `arch`, 2026-12-05. Each answer is yes and no
  bounded-contexts statement changes. A consumer `arch` missed fails the
  build.

### 4.4 The rest of the band

- **Gap module (ACT-1082).** Approved 2026-11-19, unscheduled until now.
  Scheduled for S127 with defect 1082. The row is unchanged.
- **Typecheck carries 1067, 1071, 1073, 1074, 1075, 1076, 1080, 1097, 1103,
  1104, T-NARROW, T-0985.** No public-API change is known to be needed. Not
  graded: `arch` read the register rows, not each seam. 1071 (an imported
  instance's published home) and 1103 (a trait selected by its spelling,
  against [Principle 19](../design/arch/principles/19-no-module-privileged-by-name.md))
  are the two most likely to reach a boundary.
- **ACT-1122.** Test fixtures inside typecheck. No public change.
- **ACT-0985.** Evidence allocation. No public change.
- **Condition 48.** Waits on the ruling (§3).

## 5. For the user

1. **Row HF-1 (escalation).** Approve a host free callback on the platform
   ABI, version 11 → 12, to fix defect 1018. Recommended.
2. **An ancestor's import (rule 4).** `p.c` can import a name that `p` only
   imported, and cannot write it qualified. Either both are refused, reading
   "private name" as a definition of the module, or both are allowed. `arch`
   recommends this go into the ACT-1125 study, not be ruled alone.
3. **ACT-1098 R3, the ownership analysis with no dev-tier consumer.** The
   audit asked `arch` to put retention against removal.
   [Principle 27](../design/arch/principles/27-dev-tier-optimises-only-against-blow-up.md),
   ratified at the S123 close four days before the audit, says these facts
   keep being produced and producer-tested. `arch` recommends no S127 work
   and that the finding be closed by that citation. Reopening it is a
   principle revision, taken at a close.

## 6. Scope adjustments

1. **D1 moves to `cranelisp-types`,** subject to `qa`. The typecheck
   settling target is unaffected; the defect is still fixed, by row AC-1.
2. **Three leads to `qa` for cells:** the re-exported private name refused
   when qualified; the ancestor's import (outcome unruled, so a recorded
   question until §5 item 2 is answered); `export` from a private submodule
   from outside its parent (unprobed).
3. **The retired D2 cell is inverted, not deleted,** and gains the qualified
   twin, so the ruling has a cell on both faces.
4. **Condition 48 is pulled in.** The convergence is a larger change to
   `src/` (four load copies and the installer). That is the clean-house
   trigger the sprint plan names.
5. **The load-drive convergence does not depend on the ruling** (§1.2 above). It
   may be scheduled in an early wave. D3's red still waits for row AC-1,
   because an already-loaded module never reaches the drive.
6. **ACT-1098.** R2 rides defect 1075. R3 per §5 item 3. R4 (settlement) is
   not scheduled as a restructure; if 1074 or T-NARROW can only be fixed by
   adding another settlement window, `design`(typecheck) returns to `arch`
   before building it
   ([Principle 26](../design/arch/principles/26-record-from-settled-state.md)).
   R5 is in scope: row TE-1 for the facade, `design`(typecheck) and `dev`
   for their own texts.
7. **Clean-up item, `arch`'s own:** delete the compiled-out walk in
   `crates/cranelisp-types/src/resolve.rs` with row AC-1's change-set.
8. **Order.** The four grade A carries and row HF-1 depend on nothing here
   and go first. Conditions 48 and 49 follow the ruling.

## 7. Phase 3 work this review creates

| Role | Item |
|---|---|
| `spec` | ACT-1125 study with the two cases of §1.3; record the D2 ruling in §8.7.3; restore the §8.2.3 antecedent (S126 evidence delta §35.6) |
| `qa` | Re-attribute D1; cells for §6 items 2 and 3; attribute ACT-1123 |
| `arch` | Row AC-1's exact delta after the ruling; row HF-1's contract text and the platform bounded-context wording if approved |
| `design`(int) | The parent-declaration readiness condition (§2.1); the single load drive; where condition 48's gate sits |
| `design`(typecheck) | The carries; confirm row TE-1; ACT-1098 R2, R4, R5 |
| `design`(platform) | Row HF-1's interior: the free slot and its uninitialised-host fallback |
