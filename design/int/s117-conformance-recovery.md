# Sprint 117 — REPL conformance and failed-turn recovery

This subordinate design elaborates the Binary/int master for Sprint 117 Tracks
A and B. It covers FIXME 0816 (macro-expanded declaration staging), 0817
(failed-codegen recovery and diagnostic attribution), 0839 (`/info <Type>`
inverse impl enumeration), 0802 (constraint rendering), and FIXME 0800's
multi-definition REPL result. `def` remains the zero-argument stdlib macro
specified in `stdlib/defs.cl`; function-valued `def` behaviour (DF-3) is a later
stdlib/REPL API choice, not a core-form or language-spec decision.

The design stays inside the one v4 pipeline (Principle 11 — Single pipeline,
mode parameters) and adds no instrumentation or memory mechanism. S117 changed
no public crate interface; the S121 amendment consumes the separately approved
and baseline-confirmed `publish_compiled_staged` types boundary plus the
separately user-approved absent-key `ChangeAbi` semantic extension. The latter
changes no generated Rust surface line; int adds no further public delta.

> **S121 macro-checkpoint amendment (user-approved 2026-09-03).** The original
> cluster-wide macro staging in §§1.1.2 and 2.1 is superseded. A complete
> authored or expansion-produced `defmacro` is an immediate, one-module
> publication checkpoint. A later form failure retains that macro. Ordinary
> definitions still form one HM binding cluster and retain the prepared
> all-or-nothing publication described by §1. `PreparedMacroTurn`,
> `TurnCheckWorld`, `TurnDelta`, candidate invocation, reserved unpublished GOT
> cells, and cross-module rollback are deleted rather than adapted. The current
> design is stated in the amended sections below.

> **S122 failed-codegen evidence amendment.** The four historical
> `vec-flatten` witnesses no longer produce a backend codegen failure and two
> can pass without observing recovery. Source inspection found no legitimate,
> stable public-language replacement. The production transaction and exact
> `CallableTarget` diagnostic identity remain unchanged. The reviewable choice
> is either a private `src/worker.rs` compile-operation parameter used by a
> deterministic unit that performs real compilation for a real prepared target,
> proves its GOT cell changed while the local JIT owner remains live, then
> returns an error before publication, with production still passing the
> existing backend operation; or retaining TX-1..TX-4 open
> until a public trigger exists. No public flag, API, faulty language program,
> or production fault branch is authorized. The concrete seam, assertions,
> risk, and limit are in `design/int/s122-closure.md` §5.

## 0. Phase-5 refinement against the W1 guards

The W1 results narrow W3:

- **MB-1 through MB-4 are green.** The existing expansion → structural peel →
  one `check_forms` path already satisfies §2. W3 must preserve it and must not
  add a trait-specific or per-expanded-form staging path. S121's macro-local
  owner-free staging is the executable `defmacro` checkpoint, not an alternate
  route for the ordinary declarations emitted by expansion.
- **IN-1 and IN-2 are green; IN-3 is red.** The inverse relation is already
  complete enough for local/re-impl and inverse-twin coverage. The remaining
  defect is mixed local/imported presentation order, not a missing canonical
  impl index.
- **TX-1 through TX-4 are red.** Typecheck commits staging before the REPL's
  codegen boundary, so a backend failure leaves live residue.
- **TD-1 and TD-2 are red.** The scheme renderer discards the module component
  of each `FQTraitName`.
- **DF-1 and DF-2 are red.** The singular definition result selects one emitted
  definition and cannot report a statement's complete definition set.

Use three serial dev/review sub-rounds:

1. **W3a — transaction and diagnostic identity (TX-1..TX-4).**
2. **W3b — scheme and impl-drawer presentation (TD-1, TD-2, IN-3, with IN-1
   and IN-2 as controls).**
3. **W3c — ordered multi-definition result presentation (DF-1, DF-2).**

W3a is the stateful/high-risk change and establishes the ordinary prepared
carrier. W3b is pure/read-only formatting. W3c consumes exact publication
identities; S121 records macros at their checkpoint while ordinary definitions
remain pending until W3a publication. Each sub-round receives its own
`/review`; combining them would obscure attribution (Principles 5 and 6).

## 1. One ordinary HM cluster, with source-ordered macro checkpoints

The REPL actor submits one source cluster. Int walks it in source order,
committing each complete `defmacro` as a checkpoint while accumulating the
expanded non-macro forms into one ordinary HM binding cluster. The REPL reports
the terminal result after processing stops, but publication may already have
crossed one or more macro checkpoints.

```text
entered cluster
  -> walk authored and emitted forms in source order
       defmacro -> check all clauses and expansion-time closure
                -> codegen all clauses
                -> publish parent + clauses in one module transaction
                -> checkpoint the remaining work
       ordinary -> expand and accumulate
  -> typecheck the complete ordinary HM binding cluster into fresh staging
  -> prepare exact codegen batch
  -> codegen
       success -> publish ordinary cluster + dependent-redefinition handling
       failure -> discard ordinary products; keep earlier macro checkpoints
```

The ordinary-cluster transaction owns all non-macro products created after
expansion:

- staged symbol-table entries and their staged slots;
- the exact codegen enrollment derived from the turn's finalised program;
- turn-local typecheck-product and introspection updates.

An error before ordinary publication drops these products. Earlier live
definitions and every successful macro checkpoint remain unchanged. The next
prompt therefore starts from the last successful publication boundary. This
extends the existing type-error discard rule through ordinary codegen while
making macro availability match its source-ordered compile-time semantics.

### 1.1 Implementation shape

For the accumulated ordinary HM cluster, `process_cluster_with_staging` must
stop treating successful `check_forms` as
the publication point. It returns an int-private `PreparedTurn`; it does not
drain staging, replace the caller's `CheckState`, update
`typecheck_products`, or write introspection. The carrier owns:

- the fresh staging table and the post-check `CheckState`;
- warnings, unresolved-dispatch sites, source/introspection records, and the
  source-ordered final program;
- the exact, already-derived codegen name batch;
- an ordered `CommitPlan`, one row per staged entry, containing its final live
  slot, redefinition classification, retained-code action, terminal-closure
  verdict, and final entry shape;
- the precomputed typecheck-product and presentation updates.

Preparation is a pure planning phase with respect to live state. Under the
existing single-owner-per-module cadence, it snapshots the live module's
`next_got_slot`, classifies every entry against the prior live entry, assigns
fresh indices arithmetically from that snapshot, and proves the complete plan
fits `GOT_TABLE_SIZE`. It does **not** call `allocate_got_slot`, advance
`next_got_slot`, push retention owners, patch a GOT cell, or install an entry.
It also runs `check_terminal_closure`, computes slot-less displacement
retention, derives the dependent-redefinition outcomes (as built; retiring,
§1.1.3), and checks that every
batch member has a callable prepared entry. The final types-owned publication
still revalidates the submitted staging and owner set against the live table;
its refusal is an expected internal error path, not an unreachable state.

The module cadence is the isolation lock for this optimistic plan: no second
turn for the same module may prepare or publish between snapshot and commit.
Immediately before codegen, the driver revalidates that the module and its
`next_got_slot` still equal the prepared snapshot; a mismatch discards the
turn before any backend/GOT action. The cadence owner is then held through
codegen and publish, making a post-codegen mismatch unrepresentable. Other
modules may progress concurrently because their tables and GOT slabs are
disjoint.

`process_form::finalize_cluster` carries the owned `PreparedTurn`; it does not
first manufacture a committed `ProcessedCluster`. Both the eval driver and the
worker/batch cadence invoke the same three operations:

1. `prepare` — typecheck into staging, derive the exact batch, and construct
   the complete commit plan without live mutation;
2. `compile_prepared` — codegen that exact batch against the prepared view;
3. `publish` — consume prepared+compiled state through
   `publish_compiled_staged`, then issue cadence notifications.

On any error from steps 1 or 2, dropping the carrier drops its staging table,
candidate `Code` owners, and pending metadata. A step-3 refusal returns every
submitted owner; int keeps those owners alive while restoring every touched
GOT cell, then releases them. The caller retains its prior `CheckState`; live
entries, slot authority, retention pools, typecheck products, introspection,
and redefinition state remain unchanged. The dependent-redefinition
transaction is invoked only after publication.

The batch is explicit and closed over the prepared turn. A later prompt must
never discover an earlier failed definition through a module-wide
`code: None` sweep. `derive_codegen_batch` remains the single enrollment
authority, but it reads the staging-first prepared view once and stores the
result on `PreparedTurn`. `compile_prepared` accepts that stored slice; it
neither re-derives nor widens it. This is Principle 7 (Single source of truth)
and Principle 26 (Record from settled state): enrollment is recorded from the
fully expanded, fully typechecked program.

#### 1.1.1 Prepared module view and GOT isolation

The backend's table parameter consumes a `DashMap`, so int materialises an
int-private map for codegen. Unchanged modules are cloned as ordinary read
views. The target module is a staging-over-live overlay whose entries have
already been rewritten to their final planned live slots. Its `got` is
`Arc::clone` of the canonical live `GotTable`, not staging's short-lived slab:
generated calls and `Jit::new`'s `__cranelisp_got_{module}` data symbol must
embed the session's long-lived slab base.

The existing backend call has a batch-finalization tail:

1. `compile_to_module(module, exact_names, prepared_map, jit, ...)` collects
   and compiles **all** names in the supplied slice;
2. it finalises the whole JIT;
3. only after both operations succeed does
   `write_finalized_got_slots` perform the infallible per-symbol stores.

Therefore a body-compile or JIT-finalise error occurs before the first shared
GOT write. W3a preserves one `compile_to_module` call for the entire exact
batch. A loop of per-name calls is a transaction violation: an early name
could patch the shared slab before a later name fails.

There is no existing isolated GOT that can replace this arrangement. A fresh
table would make final machine code embed the wrong slab base; copying its
pointers later would not repair baked indirect-call addresses and would
disconnect future hot reloads. The canonical cells are therefore used, but
the module writer guard is acquired before backend finalization can touch them
and retained through publication or restoration. A reader cannot observe the
intermediate cell values.

The shared-GOT call is not the live table commit point. `compile_prepared`
retains the returned owners and snapshots every touched cell before backend
entry. It then submits the original owner-free staging, decisions and exact
per-symbol owner map to `publish_compiled_staged`. Success atomically installs
the final lifecycle bindings and owners and returns displaced owners for int to
retain before release. Refusal leaves the table unchanged and returns all
candidate owners; int restores reused cells to their prior pointers and fresh
cells to null while those owners are still alive. No ownerless body becomes
visible and no pointer outlives its owner.

An ABI-preserving redefinition deliberately compiles against its existing live
slot. The module writer guard prevents readers from pairing that temporary new
pointer with the old binding; publication installs the new binding and owner,
while refusal restores the old pointer before releasing the guard. An
ABI-changing or new definition writes its precomputed fresh slot, which is not
reachable by a live entry until publication.

This consumes the approved `publish_compiled_staged` types boundary and needs
only int-private orchestration around it. It adds no further backend entry
point, types carrier, cache schema, or public API (Principles 1, 2, and 6).

Batch `--run`/`--link` and worker compilation use these same operations at
their existing cadence boundary. Their notification timing changes to
post-publish; there is no REPL-only typecheck or codegen path (Principle 11).

#### 1.1.2 A complete `defmacro` is its own publication checkpoint

Macro registration does not join the later ordinary `PreparedCommit`. Int
processes direct and expansion-produced `defmacro` forms at their source-order
position. For one macro it constructs an owner-free staging table containing
the parent group and every active synthesized clause, checks all clauses as one
definition unit, compiles the complete clause batch, and publishes that table
through the ordinary one-module `publish_compiled_staged` path. A failed
clause check, dependency resolution, codegen, or publication publishes neither
the parent nor any clause. Once publication succeeds, a later form cannot roll
it back. An earlier form of the same REPL turn whose failure is found after
the walk withdraws it
([S130 band §11.3](s130-src-defects.md#113-withdrawing-a-checkpoint)).

This ordering is the availability rule:

```text
ordinary form before macro -> expands without seeing that macro
defmacro                  -> complete check + codegen + publication
ordinary form after macro -> may invoke the committed macro
```

Ordinary forms on either side remain members of the same eventual HM binding
cluster. They are accumulated, not published at the macro boundary, and cannot
be expansion-time helpers for the macro. A macro may use only already-committed
same-module macros and already-available dependency-module functions or
realizations. This is why a macro checkpoint is independently valid while an
arbitrary locally successful ordinary form is not.

The source-order driver checkpoints its **remaining work**, not compiled
candidate state. The retry carrier retains the already-expanded ordinary forms
that precede the checkpoint, the unprocessed source/emitted suffix, and the
entered-form provenance needed for presentation. After a `ResolutionGap`:

- a gap before or during a macro leaves that macro uncommitted and retries it;
- a gap after a committed macro retries only the uncommitted suffix;
- ordinary forms accumulated before the macro remain in the eventual HM
  cluster; and
- a generated macro is never recreated by re-expanding its originating form.

Thus retry does not interpret a committed checkpoint as a duplicate source
definition. A second same-named `defmacro` occurrence in the original work
packet is still an illegal same-cluster redefinition; only a later REPL turn or
reload generation may request redefinition. The scheduler continues to own the
sole `ResolutionGap` wait/requeue crossing. The retained continuation is source
work, not a typecheck world, compiled-owner stack, or reserved-GOT rollback
carrier.

An allowed dependency gap is handled independently: the macro transaction is
discarded, the dependency module finishes its ordinary publication, and the
same macro is retried against that larger live world. A successfully published
dependency remains even if the macro or a later form fails. Any concrete
realization required from a dependency follows that module's normal scheduler
and publication path; it is not copied into or rolled back with the macro.

Macro redefinition and reload use the same checkpoint. The prior macro remains
fully executable until all replacement clauses have checked and compiled. The
module writer guard then publishes the new parent metadata and every active
clause owner together. Shared clause indices preserve their ABI-compatible
slots; new indices receive new slots. When a prior parent has `N` clauses and
its replacement has `M < N`, int derives the exact surplus keys for the
half-open index range `M..N` from that prior parent's clause metadata. It does
not scan the symbol table by spelling or prefix. Every selected live row must
be private and have `CallableOrigin::MacroClause { group }` naming that same
parent; a missing row, a foreign group, or any other origin is a transaction
refusal.

The replacement staging deliberately omits those surplus keys and supplies one
explicit absent-key `StagedPublicationDecision::ChangeAbi` for each of them in
both the isolated plan and the final `publish_compiled_staged` call. This uses
the approved absent-key meaning of `ChangeAbi`: retire this exact prior
callable, retain its slot as an `AbiChanging` tombstone, and publish no binding
at the key. Int never emits an absent-key decision for `Plain`, `Clause`,
trait-method, platform, primitive, constructor, accessor, or any other
ordinary callable removal. Two sets are eligible: the validated surplus
`MacroClause` set, and a macro binding that a checkpoint of the same turn
published where no binding stood, withdrawn because an earlier form failed
([S130 band §11.3](s130-src-defects.md#113-withdrawing-a-checkpoint)). The decision list for plan and final publication is identical.

The publication record for each retired clause returns its displaced owner.
Int moves all such owners into session retention before releasing the writer
guard. Their old GOT slots remain frozen at the old pointer and permanently
unallocatable through the table's tombstones; neither publication nor rollback
clears or reuses them. Thus a 3-clause macro redefined to 1 preserves index 0
and retires indices 1 and 2, while a later 1-to-3 redefinition preserves the
current index 0 and mints fresh slots for new indices 1 and 2 rather than
reclaiming either tombstoned slot. A successful replacement remains after a
later reload form fails. A failed replacement leaves the prior parent,
clauses, pointers, owners, tombstones, and introspection unchanged.

Dependent-recompilation handling begins only after the checkpoint has
published. It is not part of macro success and must not keep a checked macro in
candidate state. If the §18 redefinition/reload cure later reports or blocks,
its own rules govern dependants, but it does not roll the committed macro back.

A Replace/reload continuation also records that generation setup has already
run. Retrying after a gap must not clear or reconstruct the module a second
time, because that would erase the macro checkpoint just committed by the same
reload. A new watcher event or explicit reload starts a new generation against
the then-current live table and may redefine the macro normally. Consequently,
a successful macro replacement followed by an ordinary-form failure leaves the
new macro alongside the last successfully published ordinary definitions; the
reload still reports the later error.

This deletes `TurnCheckWorld`, `TurnDelta`, `PreparedMacroTurn`, candidate
invocation, reserved unpublished slots, and cross-module rollback. It changes
no public crate interface, cache schema, platform contract, backend contract,
or trait-implementation behavior.

#### 1.1.3 Post-publication outcomes (retired)

Retired in S123 Phase 3, never built. The approved S121 rule moved a
publication's committed `RedefinitionOutcome`s into a stack-owned, move-only
receipt, so that a later `Err` in the same turn could not discard the §18
dependent work they drove. The REPL redefinition rules
(`repl/spec/18-redefinition.md`) now require no such work, and the outcomes
were deleted with the superseded redefinition residue in S123
([session transaction §5.2](session-transaction.md#52-no-symbol-is-left-broken);
[arch §6](../arch/bounded-contexts.md#6-binary-int-src-cratescranelisp-exe-bundle)).

- Nothing post-publication survives a later `Err`. A successful macro
  checkpoint stays published (§1.1.2); that is its own state, not a receipt.
- Retry still stores only the uncommitted source or emitted suffix, the
  generation-started bit and the macro-head lookup dependencies
  ([lookup dependencies](int.md#762-lookup-dependencies)).
- **Potential extension.** A requirement that post-publication work must
  survive a later `Err` reinstates a stack-owned receipt. Its earlier shape is
  in Git. Scheduler or session storage of such outcomes stays rejected: it
  duplicates a settled fact and adds reset and drain ordering.

### 1.2 Recovery scenario matrix

The implementation-strategy unit matrix is:

| Prior live state | Failed turn | Required post-failure state |
|---|---|---|
| no same-named entry | new def fails codegen | name absent; independent literal succeeds |
| compiled same-named entry | ABI-preserving redefinition fails | prior entry, slot, code, and display remain |
| compiled same-named entry | ABI-changing redefinition fails | prior entry remains current; no dependent transaction runs |
| several ordinary generated entries | one generated unit fails | none of the ordinary HM cluster publishes; earlier macro checkpoints remain |
| no generated code | type/build failure | existing typecheck discard behaviour is unchanged |
| near-full live GOT | plan needs too many fresh slots | preparation fails; `next_got_slot` and all cells are unchanged |
| compiled batch | second name fails before finalise | first name has not patched its prior live slot |
| successful ABI-preserving redefinition | backend returns success | GOT patch, entry replacement, `Code` owner, metadata, and outcome all publish as one terminal transition |
| successful ABI-changing redefinition | backend returns success | fresh slot publishes; old slot and code owner remain frozen before prior entry drops |
| cadence interference (unit seam) | live slot cursor differs before codegen | preparation is discarded before any GOT write |
| expansion emits macro, macro compilation fails | no parent, active clause, owner, GOT pointer, or introspection from that macro publishes |
| expansion emits macro, later form invokes it, later typecheck/codegen fails | the committed parent, all active clauses, owners, and introspection remain; the later ordinary cluster does not publish |
| macro replacement succeeds, later reload form fails | the new macro generation remains current; the prior macro is not restored |
| gap after a committed macro | retry begins from the retained uncommitted continuation; the macro is neither rebuilt nor diagnosed as a duplicate |
| 3-clause macro successfully becomes 1 clause | exact old indices `1..3` are absent-key `ChangeAbi` retirements; both old slots remain frozen and tombstoned; no surplus binding remains |
| 3→1 macro later becomes 3 clauses | active index 0 preserves its current slot; indices 1 and 2 receive fresh slots distinct from both retired slots |
| macro shrink plan/publication refuses | prior parent, all prior clauses, pointers, owners, tombstones, candidates, and source continuation remain unchanged; no partial retirement occurs |

Unit strategy splits by seam:

- **prepare:** classification matrix (`New`, ABI-preserving, ABI-changing,
  slot-less displacement), deterministic final slots, closure rejection, exact
  enrollment, capacity exhaustion, and no mutation of live/check/product
  snapshots;
- **ownership:** a changed slot cursor fails the pre-codegen revalidation; a
  held module-cadence token admits no second same-module prepare/publish;
- **compile:** a two-name batch whose second member fails proves zero GOT
  writes and zero `Code`/introspection installation; success returns owned
- **publish:** success moves exactly the planned entries, advances the cursor
  once, retains old owners before replacement, installs products, and returns
  the prepared outcomes; no branch returns `Err`;
- **macro checkpoint:** direct and expansion-emitted macros remain invisible
  until every clause has checked and compiled, then parent, active clauses,
  owners, metadata and introspection publish through one module gate;
- **checkpoint continuation:** a later invocation sees the committed macro; an
  injected later failure retains it, and a gap retry resumes the uncommitted
  source/emitted suffix without rebuilding or duplicate-registering it;
- **clause-set replacement:** 3→1 derives only exact prior indices `1..3`,
  publishes their absent-key `ChangeAbi` decisions with the parent and active
  clause, retains displaced owners before guard release, and leaves their old
  slots frozen and tombstoned; the following 1→3 mints fresh slots for indices
  1 and 2; an injected late refusal leaves the complete prior generation and
  tombstone set byte-identical;
- **cache bijection:** restore accepts exactly one private same-group
  `MacroClause` row per active parent index and no surplus owned row; both
  missing and surplus directions regenerate;
- **cadence parity:** eval and worker drivers both call the same
  prepare/compile/publish helpers and notify only after publish.

The sprint QA plan owns the e2e recovery and subsequent-literal guards.

## 2. Macro-expanded declaration staging (0816)

Macro output is not a special ordinary-declaration registration class. Int
flattens structural `begin` once at the expansion site and preserves emitted
order. Expansion-produced `defmacro` forms cross the checkpoint in §1.1.2 at
their emitted position; all remaining declarations accumulate into one
`ParsedEntry` sequence for the ordinary `check_forms` Passes 2/3.

Pass 2 registers every declaration head in that sequence before Pass 3 checks
dependent bodies and impl conformance. Consequently, in:

```lisp
(begin
  (deftype T ...)
  (impl Trait T ...))
```

the `impl` resolves the staged `T` regardless of which trait is named or which
macro emitted the forms. `Display`, `Eq`, user traits, and qualified trait
references share the same staging-first lookup. A trait-specific registrar,
derive-macro whitelist, pre-registration scan, or retry after `unknown type`
is rejected (Principles 7, 12, 17, and 24).

The implementation seam is the existing `process_cluster_once` expansion →
structural peel → build → `check_forms` chain. The fix must remove any
per-form call that checks an expanded `impl` before the complete flattened
cluster has entered staging. It must not alter defmacro-before-use or make
same-module non-macro definitions available during macro execution; this
ordering applies after expansion has completed.

### 2.1 Macro checkpoint: exact clause identity and one-module publication

Int prepares one macro from its parsed `DefmacroInfo`; it never discovers a
macro or its clauses by scanning live names. For every clause index it derives
the exact synthesized FQ identity from the parent macro identity and index.
Before `check_forms`, the private target staging table declares that exact key
as `Private` with `CallableOrigin::MacroClause { group }` and the canonical
one-argument macro ABI scheme:

```text
(Fn [(macros/SList macros/Sexp)] macros/Sexp)
```

This prebirth is the authority for clause identity. A matching existing live
`MacroClause` may be replaced across turns; a `Plain` callable or clause owned
by another macro at that exact key is a collision. A name prefix is never
evidence of clause origin. Typecheck may preserve `MacroClause` only from this
exact staging-local prebirth; it must not inherit the origin from the live
table during an ordinary user definition or redefinition.

After the single macro-unit check returns, int validates every active clause:
exact FQ and parent group, private visibility, the synthesized one-parameter
shape, canonical ABI scheme, and concrete body state. It also validates that
the staging table contains no trait-implementation mutation. This is a
defn-only path; existing `TraitImpl` registration, conformance, publication,
and cache behavior do not change.

The macro unit then uses the ordinary one-module prepared path:

```text
parent + every active clause in owner-free staging
  -> derive one module slot/redefinition plan
  -> compile all active clauses in one backend batch
  -> retain every returned owner and drop-glue pair
  -> publish_compiled_staged under the module writer guard
```

All lookups, capacity checks, lifecycle validation, owner-key validation, and
introspection construction occur before backend entry. Backend failure leaves
the live table untouched. Compiled-publication refusal returns every owner;
int restores all touched canonical GOT cells while those owners remain alive,
then releases them. On success every active clause has an owner at the same
publication that exposes its parent metadata. `PreparedCommit` is the only
prepared publication carrier; it may carry several exact per-symbol owners
from the one macro batch but does not acquire a cross-module form.

The macro reader and replacement writer use the same module-table guard. A
reader snapshots parent clause metadata and, for the selected clause, its
validated `MacroClause` origin, ABI, GOT pointer, and cloned `Code` owner while
holding one read guard. It releases the guard before invoking JIT code; the
owner clone keeps the pointer alive. A replacement holds the write guard from
before backend finalization first touches a reusable canonical GOT slot through
the table publication. Thus a reader sees the complete old generation or the
complete new generation, never old metadata with a new pointer.

Macro parents and generated clauses are not language values. Typecheck's
language-value candidate projection and unique-scheme extraction exclude
`CallableOrigin::MacroClause`; the backend's private checked carrier rejects an
ordinary value/call reference to one before emission. The macro executor still
uses the exact internal binding directly. `Binding::is_callable_target` and
module codegen enumeration remain broad enough to compile that internal
binding.

Cache restoration validates each active parent-metadata index against the
exact expected clause key, `MacroClause` origin and group, private visibility,
canonical ABI and concrete body state. It also validates the converse: every
persisted `MacroClause` row owned by that parent is named by exactly one active
parent-metadata index. Parent metadata and its active clause rows therefore
form a bijection; an orphan, duplicate, missing, surplus, wrong-group, or
formerly-`Plain` clause makes the cache stale and triggers regeneration rather
than repair or retagging. Runtime owners and GOT pointers remain non-persisted
and follow the ordinary cache load path.

Dependency work is not part of this staging table. A missing dependency or
generated realization produces the ordinary `ResolutionGap`; the dependency
module publishes independently and the macro retries. Only when the complete
expansion-time closure is live and codegenable does the target macro batch
compile and publish. This is the exact provenance boundary without an owned
clone of every module.

### 2.2 Descriptor and executable clause are distinct states

The pre-codegen clause descriptor carries syntax and matching data only:

```rust
struct MacroClauseDescriptor {
    params: Vec<MacroParam>,
    rest_param: Option<Symbol>,
    clause: FQSymbol,
}
```

It has no callable pointer and cannot be invoked. Successful publication
constructs the separate execution state:

```rust
struct ExecutableMacroClause {
    entry: NonNull<u8>,
    owner: Code,
    abi: MacroClauseAbi,
    params: Vec<MacroParam>,
    rest_param: Option<Symbol>,
}

enum MacroClauseAbi {
    SexpListToSexpI64V1,
}
```

`Code` is non-optional. `NonNull<u8>` makes a null callable unrepresentable,
and `MacroClauseAbi` records the exact witness required before the cast. The
only unsafe seam converts `entry` under
`SexpListToSexpI64V1` to `extern "C" fn(i64) -> i64`. Its caller must hold the
`ExecutableMacroClause` (therefore its `Code` owner) across argument
marshalling, the signal-protected call, result unmarshalling, and span
rewriting; the input word is a live runtime `(SList Sexp)` allocation and the
returned word is interpreted under the same ABI. No `Option<Code>`, raw
pointer plus separately looked-up lease, or descriptor-with-late-pointer state
survives this split (Principles 20 and 22).

### 2.3 Macro-checkpoint test strategy

The strategy-bearing seams live with focused unit scenarios:

- **checkpoint isolation:** parent and all active clauses remain absent until
  the one macro batch has checked, compiled and published; any failure retains
  the complete prior macro generation;
- **dependency independence:** a required dependency realization publishes
  through its own module; later macro failure does not remove it, and unrelated
  concurrent realizations never enter the target macro staging table;
- **source-order visibility:** an earlier form cannot call a later macro, a
  later form can call a committed macro, and ordinary forms on both sides
  still typecheck as one HM binding cluster;
- **retry continuation:** gaps before/during a macro retry that macro, while a
  gap after it resumes the uncommitted suffix with the checkpoint present and
  without a duplicate-definition path; include an expansion-produced macro;
- **multi-clause atomicity:** a failure in any clause exposes neither parent nor
  siblings; success exposes the parent metadata and every active owner in one
  module publication;
- **origin authority:** fresh birth and replacement preserve exact
  `MacroClause` group identity; a same-spelling `Plain` callable collides, and
  bare, self-qualified and child-qualified user references to a real clause
  are rejected before backend emission;
- **reader generation:** concurrent replacement snapshots either all-old or
  all-new metadata/pointer/owner under one guard, and the cloned owner survives
  invocation after the guard is released;
- **owner-before-pointer:** executable publication installs JIT/drop-glue and
  displaced-code owners before any pointer/entry replacement;
- **state split:** a `MacroClauseDescriptor` cannot enter invocation;
  `ExecutableMacroClause` construction rejects null/missing-owner/wrong-ABI
  inputs, and invocation retains the owner for the complete unsafe call
  window.

The production path must cover fresh, cache-restored, redefinition and reload
faces. A later failing form must leave an earlier successful macro callable in
all modes; a failed replacement must leave the old macro callable. Cache rows
with `Plain` generated clauses must regenerate. These are ordinary production
guards and require no allocator, fault injection, or cross-module rollback
instrument.

### 2.4 Where int commits and discards a staging table (for row SH-1)

Status: a reading of source at `66561a42` plus the working tree
(2026-12-05), for `arch` to state row SH-1's delta
([interfaces](../arch/interfaces.md#an-impl-shell-is-published-with-its-cluster-row-sh-1)).
§2.4.1 designs the binary's part. Nothing here is in source.

**Every `check_forms` call in the binary checks into a staging table the
binary allocates and owns until it publishes the table or drops it.** The
table is the one value present on every exit, so it is where the shell
tokens can ride.

| Caller | Staging owner | Commit | Discard |
|---|---|---|---|
| A cluster with a session: `src/process_form.rs::finalize_cluster` → `src/worker.rs::prepare_cluster_commit_with_demands` → `PreparedCommit` (§1.1) | `PreparedCommit`, in `ProcessedCluster.prepared` | `src/worker.rs::publish_prepared_generation_with`, when `publish_and_retain` returns `Ok`. The target module's write guard is held, and the staging is consumed into the live table | Every exit that drops the `PreparedCommit` unpublished: a refused codegen target, a codegen error from `compile_under_swapped_slab`, the target table missing, or a `ProcessedCluster` dropped with `prepared` set by a later failure of its attempt |
| A macro checkpoint (§2.1): `src/process_form/macro_clause.rs::compile_macro_checkpoint` | A scratch `clause_staging`. A separately assembled table is what publishes | That separate publication. The scratch table is never published and holds no tokens, because a `defmacro` stages no shell (§2.4.1); the types drop check measures that | Always, for the scratch table. On any failure, for the assembled table |
| `/type`, through `src/process_form/type_query.rs` and `check_cluster_to_staging` | The returned `PreparedCheck` | Never | Always |
| The agent's dry run, `src/worker.rs::validate_forms_dry_run` | A local | Never | Always |
| A session-less cluster, `src/worker.rs::process_cluster_with_staging`: unit harnesses only ([int §7.6.2](int.md#762-lookup-dependencies)) | A local | `commit_staging_to_live` on `Ok` | Every `Err` |
| The background index worker, `src/session_v4/index_worker.rs` | Its isolated tables (R13) | Into those private tables only | Not live state |

#### 2.4.1 The staging owner (row SH-1's binary interior; designed 2026-12-05, built S127 as `src/worker/impl_shells.rs`)

Row SH-1 puts the shell tokens on the staging table
(`SymbolTable::hold_staged_impl_shell` and `take_staged_impl_shells`).
This subsection is how the binary meets SH-1's binary contract.

**One owner type**, `ImplShells`. It holds the tokens that a staging table
received when `check_forms` returned `Ok` into it, together with a weak
reference to the session (`SharedState::this`), which it rolls back
through. A borrow of the live map was the 2026-12-05 design. It would have
put a lifetime on the `pub` types `ProcessedCluster` and `ClusterOnce`, so
the weak reference replaced it (agreed 2026-12-09).

The owner is constructed in one place, the `Ok` arm after every
`check_forms` call in the table above. If a staging table is dropped with
tokens still on it, the types crate's holder asserts in debug builds; see
the last bullet.

- **Publish.** Publication consumes the owner. It takes the tokens
  (`take_staged_impl_shells`) before the staging table is drained into the
  live table, and commits each once `publish_and_retain` has returned `Ok`.
  Commit touches no table, so it may run under the target's write guard.
  - For `PreparedCommit`, the owner replaces the bare `staging` field.
  - **A macro checkpoint's scratch table holds no tokens, so there is no
    transfer.** Option (a), chosen 2026-12-09 on `qa` §19.20. Only a
    cluster's `impl` forms stage a shell (`close_impl_shell_frame`, from
    `impl_check`). A checkpoint checks a `defmacro` alone, whose clause
    bodies are expressions: an `impl` there is refused by the AST builder,
    and a quoted one is data. Code that moved tokens which can never exist
    would never run, and code that never runs cannot be proved to detect
    anything. `dev` deletes the transfer. The measurement is the types
    crate's drop check on a staging table (last bullet): a scratch table
    dropped with tokens fires it in every debug run.
  - The session-less unit path commits on `Ok` through the same owner.
- **Discard.** The owner's `Drop` takes the tokens and rolls each back,
  latest first. A caller that holds the tables calls `discard_in` instead.
  Each rollback is `SymbolTable::rollback_trait_impl_shell`, on the live
  table of the token's `trait_home`, taken through the map one table at a
  time. Two ends are not refusals, because no live table holds the shell:
  - an owner whose session has been dropped. Its tables went with it;
  - a trait home that has been unloaded (§2.6 of the S127 load drive),
    whose shell went with its table.

  An owner built without a session and dropped holding tokens is a
  refusal, because the caller should have discarded explicitly.
  - Every exit discards the same way: an `Err`, a `?`, a panic unwind, or a
    `ProcessedCluster` dropped with its prepared generation unpublished. None
    of them calls a discard function.
  - `/type` (`PreparedCheck`) and the agent's dry run hold an owner and
    never publish, so they always roll back.
- **No other write guard while rolling back.** The owner rolls back only
  where it can prove no module write guard is held.
  - In `publish_prepared_generation_with`, the target's guard is released
    by an explicit `drop` before any early return that drops the owner. This
    replaces the reliance on declaration order.
  - The owner is never dropped while a caller holds a `get_mut` on any
    table. `review` checks every owner's scope for a live guard.
  - **A held table defers the rollback into its home; nothing waits**
    (revised 2026-12-09 after the review of the built owner withdrew the
    5 s bound; revised again 2026-12-15 to `arch`'s row SH-2,
    [S130 review §3.12](../../sprints/s130-architecture-review.md#312-row-sh-2-a-deferred-rollback-lives-with-its-trait-home)).
    Codegen holds a module's write guard for the whole compile, and a
    `DashMap` shard can be held by an unrelated module, so a rollback must
    not wait for its home.

    *Why it changed.* Until SH-2 a deferred token went to a queue on the
    session, and the key stayed reserved in its home's registry until a
    drain site found the home free. `qa` reproduced the falsifier this
    section named: a REPL `begin` prepares its definitions, drops the
    cluster while another thread holds the home's shard, and the next
    `prepare_unit` restages the key under typecheck's blocking guard and is
    refused, "already has an active staging token". A drain before each
    restage could not close it, because a drain must not wait. The guard
    that holds the home at a restage is the types crate's own: the `&mut
    self` receiver of `SymbolTable::stage_trait_impl_shell`. The earlier
    statement here, that the guard is taken in the typecheck crate, was
    wrong; typecheck only acquires the table it then hands to types.

    The policy:
    - **Free home: roll back.** Each token tries its home table without
      waiting (`try_get_mut`). Present: `rollback_trait_impl_shell`, as
      before. Absent: the unloaded home took the shell with it.
    - **Held home: park the rollback with the home.** The owner calls
      `StagedImplShell::defer` on the token. It takes only the home
      registry's lock, never the table, so it is safe on any thread and
      under any guard but the home's own write guard, which the owner never
      holds (the bullet above). The key stays reserved until the parked
      rollback is applied.
    - **Every writer of the key applies it first.** `stage_trait_impl_shell`
      and `enrol_written_trait_impl` apply their key's parked rollback,
      under the guard they already hold, before they read the key. So a
      restage cannot meet a pending rollback, for any caller: the begin
      stop, a gap retry, or a pattern not yet written. A refusal of the
      parked rollback is that write's error.
    - **Order across tokens is immaterial.** The registry admits one live
      token per key, so the owner no longer keeps tokens of a held home
      behind one another; each token is rolled back or parked on its own.
    - **The session keeps homes to visit, not tokens.** The queue of tokens
      on `SharedState` goes. What stays is a set of home modules in which
      the owner parked a rollback, a hint for the drain sites; the parked
      rollback itself is the registry's single fact. A home missing from
      the set loses nothing: its next writer applies the rollback.
    - **The drain sites stay, to shorten the window** in which a reader that
      is not a writer of the key, such as a lookup of the trait's impls,
      sees a shell whose rollback is parked. Each site takes the set and,
      for each home, tries its table without waiting: free, it calls
      `SymbolTable::roll_back_deferred_impl_shells` and reports each
      refusal it returns; held, the home stays in the set. The sites are
      unchanged:
      1. `settle_loads`, after `wait_no_load_in_flight`;
      2. the end of `run_reload_plan`, the save route's plan;
      3. the end of every code turn, on the eval thread, before the answer
         is returned;
      4. a compile worker's start of a cluster pass, before it checks;
      5. before `main` runs: the return of `wait_inmem_complete`, for
         `--run` and the test child, and both returns of
         `wait_object_complete`, for `--link`.

    **A held shard, not only a held home** (`qa` §19.59; verified against
    source 2026-12-10). The session's table map is a `DashMap` with 64
    shards, and a guard on one module's table holds its whole shard, read
    guards included. `Locked` therefore covers a shard-mate's guard, so a
    rollback can be parked because an unrelated module in the same shard is
    held. Under SH-2 that costs only a later rollback: the parked rollback
    is applied by the key's next writer or the next drain site that finds
    the shard free, and no path waits on a home's table to roll back. The
    only waiting rollback is `ImplShells::discard_in`, for a caller with no
    session, whose tables no other thread shares.

    **The teardown assertion retires.** `drain_at_teardown` asserted that
    the session's token queue was empty, measuring that no token outlived
    its session. There is no queue now: a parked rollback lives in its
    home's registry, so it cannot outlive the table whose shell it would
    undo, and a dropped table takes the shell and the parked rollback
    together. The teardown keeps one last non-blocking drain of the visit
    set, which reports any refusal, and asserts nothing.

    So the transaction is never abandoned: a token leaves the owner only by
    commit, by rollback, or by being parked with its home, and a parked
    rollback is applied by the key's next writer, by a drain site, or with
    its table's end.

    Taking the rollback under publication's guard was not chosen: it covers
    only the exits at publication, not an `Err` before it, `/type` or the
    dry run. An unbounded wait at the drop was not chosen either: no
    structure can prove that a `DashMap` guard is absent on the dropping
    thread.
  - **Grade of the restage refusal: structural** (row SH-2). Every writer
    of a shell key applies the key's parked rollback first, under the guard
    it holds, so a second staging of a key whose rollback is pending cannot
    be expressed.
  - **Falsifiers:**
    - a deadlock or a `DashMap` re-entrancy panic in a rollback or a
      `defer`;
    - a home left in the visit set with a parked rollback after a drain
      site that found its table free;
    - a cluster published after the settle that binds to a shell whose
      methods never published;
    - the module row for a held home table: hold the table on another
      thread, drop the owner, release it and settle, then read the home
      table. The shell must be absent, and a planted drain that skips the
      visit set must turn the row red.
  - **The begin-stop row** (`qa`'s, for SH-2; beside the `begin` stop's
    rows in `src/eval.rs`). A session whose trait home `h` holds a trait,
    and a REPL `begin` holding an `impl` of that trait for a new type. The
    `begin` first prepares its definitions as one cluster to find its stop
    (band §11.2) and drops that preparation; its units are then prepared
    and published one by one, which stages the `impl`'s key again. The row
    has another thread hold `h`'s `DashMap` shard, by a guard on `h` or on
    a shard-mate, around that first preparation only, so the dropped owner
    finds the home held; the thread releases before the units are
    prepared, and the `begin` runs on. Red before SH-2: the unit's staging
    is refused, "already has an active staging token". Green after: the
    `begin` publishes the `impl`, `h` holds one shell for the key, and no
    refusal is reported. Detection proof: with `ImplShells`' drop queuing
    the token on the session again instead of calling `defer`, the row is
    red; with the holder removed, both versions are green.
- **A refused rollback is reported** on stderr as
  `error: internal: impl shell rollback refused: …`, and module tests
  capture it per thread. The 2026-12-05 design named a "session diagnostic
  sink", but the session has none, so that claim was wrong. A `Drop` cannot
  return an error, and a compiler fault is not a user diagnostic, so stderr
  is the channel (agreed 2026-12-09). The refusal is never dropped
  silently. Publication's error, if any, still leads.
- **A dropped staging table is checked** (recommended 2026-12-09; owner
  `dev` of `cranelisp-types`, private, no public-API change). The private
  holder `HeldImplShells` has a `debug_assert` in its `Drop` that fires
  when it still holds tokens, and it skips while the thread is panicking.
  It catches a `check_forms` caller that has no owner, including a future
  caller, in every debug test run. That makes it measured, not asserted,
  once its detection proof lands in the same change-set:
  - a planted caller that skips `ImplShells::take` turns a module test
    red;
  - the full suite stays silent without the plant.
- **Index worker.** The index worker keeps its private tables and its own
  owner shape. Its tokens commit into those private tables (row SH-1,
  *Producers and consumers*). No live table is touched.
- **Grade.** Asserted, with the falsifier of the table above. `dev` adds
  module rows for each exit:
  - codegen failure;
  - a refused target;
  - an owner dropped unpublished;
  - `/type`;
  - the dry run;
  - a refused rollback.

  Each row reads the trait home's live table after a settle, and each has a
  planted control that skips the rollback, which turns the row red.

  - **Observable for every row under SH-2.** After the route returns
    and the session settles:
    - the visit set is empty and the home holds no parked rollback for the
      key;
    - the home table holds no shell for the key;
    - no refusal was reported.

    Nothing is timed. The 5 s wait is gone, so "returns well inside the
    rollback wait" is not an observable.
  - **The refused target** (`publish_prepared_generation_with`'s early
    return) also requires the key to take a fresh `impl` after the settle.
  - **A guard still held when the owner drops** shows as a rollback parked
    with the home before the settle and applied by it, or by the key's
    next writer. It is never a refusal.

## 3. Failed-unit diagnostic attribution (0817, separate cell)

Rollback and naming are independent obligations. The codegen error wrapper
must receive the exact `FQSymbol` currently being compiled from the explicit
batch iterator. It must not infer an owner from the failing AST's callee,
ambient module cursor, punctuation spelling, a last-seen symbol, or iteration
order.

The resulting diagnostic identifies:

- the module-qualified compilation unit (`collections.vec/vec-flatten`, or its
  actual generated unit);
- the original located backend error and source file/span when available.

`codegen failed for /` in an error about `vec-concat` is therefore a
wrong-unit-attribution defect even when recovery works. The wrapper is a pure
formatting carrier over the batch identity; it neither controls rollback nor
retries. This follows Principle 24 (Resolve once): the batch already contains
the identity, so the diagnostic consumes it.

Where the backend reports only a batch-level error, int names the batch member
it deliberately asked the backend to compile at that call boundary. It must
not parse the backend message to rediscover a name.

## 4. `/info <Type>` inverse impl enumeration (0839)

The REPL already has the canonical impl relation used by `/info <Trait>`.
`/info <Type>` must read the inverse projection of that same relation:

```text
canonical impl rows: (FQTraitName, FQTypeName)
       trait query -> filter by trait, display target types
       type query  -> filter by target type, display traits
```

This is complete-set enumeration, not name resolution (Principle 24's
enumeration carve-out). The existing `impls_for_type_in_view` relation reader
is retained; IN-1 and IN-2 prove that it already supplies the required local
and inverse-twin pairs. W3 must not replace it with a second global scanner or
mutable reverse index.

The type branch compares the queried type's canonical `FQTypeName`, including
an imported or qualified query resolved to its home. Its `; impl:` rows render
through the existing normative related-symbol layout: **unqualified names,
locally-defined traits first, then imported traits**, with deterministic order
within each partition. Canonical identity is retained until that final display
projection; it is not reconstructed from the rendered bare name. Re-entering
the same `(trait, type)` impl replaces methods but does not add a row. Name
poisoning upstream makes two distinct visible same-bare-name traits illegal,
so the final bare-name projection does not conflate two live candidates.

The implementation refinement is narrow: retain enough provenance to partition
each candidate as local versus imported before projecting to `TraitName`. A
single lexical sort of bare names is wrong because it can put an imported
trait before a local trait; sorting by fully-qualified identity is also wrong
because this drawer's normative order is scope-relative.

The reader is REPL-only and int-private. It adds no compile-necessary index and
no cross-crate API. Complexity remains linear in the visible impl set on an
explicit `/info` request (Principles 6 and 7).

## 5. Canonical constrained-type rendering (0802)

`Scheme.constraints` already carries `FQTraitName`; the renderer currently
throws away the module by mapping each item to `t.name`. `format_scheme_type`
must instead carry the full identity into
`format_type_with_inline_constraints` and render `:{module}/{trait} var`.

There is one scheme renderer for definition echoes, bare lookup, `/sig`,
`/info`, `/list`, overloaded-variant rows, and search envelopes. Callers must
not add qualification after rendering. Constraints sort by canonical
fully-qualified text for deterministic output. Primitive/ADT type rendering
and unconstrained schemes are unchanged.

This is an int-local formatting correction: no stored type or public API
changes. It applies Principle 7 and preserves the typecheck-produced settled
constraint identity (Principle 26).

## 6. Multi-definition REPL presentation (0800)

`def` is not recognised by the parser or compiler as a core form. Int must not
branch on the literal spelling `def`, on `-def`, or on the stdlib module
(Principles 10 and 19).

### 6.1 Binding identity remains visible

The REPL does not reinterpret a zero-argument macro as the type of the form it
would emit. A `defmacro` binding remains a `defmacro` in its definition echo,
bare-symbol introspection, `/info`, and `/sig`. Its expansion result is visible
only when the macro is invoked. This follows `spec/09-macros.md` §§9.5, 9.10.2,
9.13 and `repl/spec/11-macro-introspection.md` §11.2.

Consequently there is no `PreparedPresentation`, `presentation_scheme`, dry
typecheck of a nullary macro, selected presentation subject, or parallel
presentation store. The REPL reads each published binding's ordinary
`ModuleEntry` classification.

The result carrier is instead an ordered record of the turn's published
definitions, unrelated to the retired §1.1.3 receipt:

```rust
EvalResult::Definitions {
    symbols: Vec<FQSymbol>,
    warnings: Vec<Warning>,
}
```

`TurnDefinitions` is int-private and stack-owned by one eval. It records each
definition's canonical `FQSymbol`, emitted position, and whether that
definition crossed its publication boundary. It is never stored in
`SharedState`, the scheduler, a symbol table, or introspection. Compiler-only
generated realizations are absent because rows arise from typed `TopLevel`
definitions and parsed `defmacro` checkpoints, not a table scan.

### 6.2 Collection is total and structural

Every definition emitted by the entered statement and successfully published
is listed, in emitted order. Visibility does not select a subject: a private
definition entered or emitted at the REPL is still a definition produced by
that statement. An arbitrary expression or structural form contributes no
definition row. A mixed definition-plus-expression statement retains its
ordinary value-result behavior; this section changes definition-only results.

Ordinary definitions enter the receipt as pending and become displayable only
after the complete HM/codegen publication succeeds. A `defmacro` enters as
published at its immediate checkpoint. On a dependency retry, exact canonical
identities already present in the stack receipt are reused, so neither an
earlier pending definition nor a durable macro checkpoint is duplicated or
reordered. A later error returns the error rather than a successful definition
result, while the macro checkpoint remains live under §1.1.2.

### 6.3 Source sequence

1. The source-order walk records each typed ordinary definition as pending and
   each successfully published macro checkpoint as published. Expansion
   products are consumed from their actual flattened order.
2. A gap returns only the established source continuation. The eval-owned
   receipt remains on its caller's stack; the retry merges repeated pending
   identities without rescanning live tables.
3. Successful ordinary codegen/publication marks the exact typed definition
   identities published. Structural forms leave the receipt unchanged.
4. A definition-only turn constructs one `EvalResult::Definitions` from every
   published row. `format_eval_result` renders each symbol through the existing
   single-symbol `ModuleEntry` formatter, separated by newlines. Warnings are
   attached once to the batch.
5. Persistence consumes the same complete symbol list; it does not infer a
   primary definition.

For the current stdlib expansion:

```clojure
(def n 42)
```

the definition result is:

```text
:(Fn [] primitives/Int) user/n-def ; defn
:user/n ; defmacro
; [] -> Sexp
```

`/info n` and `/sig n` continue to describe the binding `n` as `defmacro`. Entering
bare `n` invokes the zero-argument macro, expands to `(n-def)`, and evaluates
to `:primitives/Int 42`. No binding changes classification between those
surfaces.

### 6.4 Production-test contract

`/dev` must add private unit tests for the carrier/publish seams and
`/testing` must retain production REPL tests for user-visible behavior:

- one and several direct definitions render in source order;
- an expansion emitting both an ordinary definition and `defmacro` lists both
  in emitted order, with their ordinary classifications;
- private emitted definitions are included without becoming public;
- arbitrary-expression and structural-only output take the ordinary path;
- an expansion-emitted macro is visible to the next form in the same cluster
  at the established availability point, while an earlier form cannot see it;
- before its checkpoint, an emitted macro parent, clauses and introspection
  exist only in that macro's owner-free staging; after it, a later-form
  invocation reads the live generation without compile-again publication;
- dependency retry neither duplicates nor reorders receipt rows;
- a failed ordinary cluster exposes no successful definition result, while an
  earlier successful macro checkpoint remains live;
- `/info` and `/sig` keep a zero-argument macro classified as `defmacro`, while
  entering its bare name exercises expansion and displays the evaluated type;
- Run/Link controls compile the same expansion without allocating a REPL
  receipt or consulting introspection for result selection.

### 6.5 S121 checkpoint reconciliation

Result presentation does not participate in macro publication: the macro checkpoint publishes its
ordinary binding and introspection, then records the canonical identity on the
eval-owned receipt. A later failure does not erase the checkpoint. Ordinary
emitted definitions remain pending until the ordinary HM cluster publishes.

No drop-glue row moves between prepared carriers: the macro checkpoint and the
ordinary cluster each publish their own `{artifact, owner}` pairs through the
same ordinary publication machinery. No candidate-world seed classification
survives. A cache-restored macro whose active clauses lack runtime owners is
recompiled as one macro checkpoint before use.

## 7. Quality attributes and interface assessment

- **Simplicity / maintainability:** one ordinary `PreparedCommit` shape serves
  both a macro checkpoint and the later HM cluster. The cloned multi-module
  world, semantic-delta scanner, candidate invocation and reserved-slot stack
  delete; there is no trait-specific macro path or reverse index.
- **Observability:** ordinary located compiler errors remain; only their owner
  identity is corrected. No new trace, allocator/RC diagnostic, fault
  injection, or cyber-sensitive instrumentation is introduced.
- **Concurrency:** source continuations may be requeued, but no partially
  checked or compiled world is parked. Macro readers and replacement writers
  share one module guard; publication remains at the existing module gate.
- **Performance:** only explicit `/info` performs complete impl enumeration.
  Codegen batch derivation is bounded to the entered turn.
- **Testability:** macro-checkpoint commit/discard, retry continuation,
  provenance selection, reader generation, complete-record replacement, and
  impl-pair collection are int-private seams with the matrices above;
  production REPL tests pin fresh/cache/redefinition/reload parity.
- **Public API:** the S121 implementation consumes the already approved and
  baseline-confirmed `publish_compiled_staged` types operation and the approved
  absent-key meaning of its existing `ChangeAbi` decision. `src/` gains only
  private types/helpers; `cranelisp-exe-bundle` is untouched; no further types,
  frontend, typecheck or backend public change is required. BC §6
  explicitly narrows the accidental `Introspection` exposure; no new public
  DTO or cache-schema field is introduced.

## Next skills

- `/dev` — narrow to Binary/int for §1.1.2 and §2.1: source continuations,
  one-module macro preparation/publication, exact `MacroClause` birth and
  language-value exclusion, then deletion of the retired temporary machinery.
- `/testing` — retain
  `build_confidence::mode_equiv_macro_user_defined` as the production
  mode×cache defect guard; no new e2e mechanism is required.
- `/review` — verify source-order checkpoint semantics, macro-local atomicity,
  ordinary HM-cluster atomicity, exact retry behavior, one-guard reader
  generation, and zero interface/cache-schema drift.
- `/sprint` — sequence the checkpoint implementation before the remaining C6
  reader migration and retain the independent public-API gate already closed.
