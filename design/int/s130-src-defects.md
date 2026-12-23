# The S130 binary band

> **Owner:** `design`(int). **Readers:** `dev`(`src/`), who builds it; `qa`,
> for evidence and the falsifiers; `arch`, for §5, §7 to §10 and §12 to §14.
> **Status:** designed 2026-12-13 (S130 Phase 3), against `main` at
> `cacc2f7a`. A section built since says so at its head; for the others the
> [sprint plan](../../sprints/archive/sprint-130.md) records the state. Every source reading below was made by
> opening the file named; nothing was built or run.
> **Authority:** [S130 plan](../../sprints/archive/sprint-130.md) items 2–4 and its user
> decisions on the capacity floor;
> [S130 architecture review](../../sprints/s130-architecture-review.md) §1,
> §2.2, §3.1, §3.4, §3.6, §3.8, §4 and §5; the
> [row IV-1 record](../arch/interfaces.md#the-impl-fixed-trait-variable-row-iv-1)
> and [traits §3.3](../typecheck/traits.md#33-the-impl-fixed-binding-and-bounds-with-an-argument-row-iv-1);
> the records of ACT-1127, ACT-1132, ACT-0995, ACT-1117,
> ACT-1112 and ACT-1128 under `sprints/actions/`, ACT-1139 (closed, Git
> history), and FIXME 0915
> under `design/arch/fixmes/`;
> [S129 evidence delta](../../tests/plan/s129-evidence-delta.md) §16.1, §19.9,
> §20 and §21; [S127 evidence delta](../../tests/plan/s127-evidence-delta.md)
> §19.19.

**In overview.** The `src/` items, each with its rule in its established
carrier and its mechanism here.

| § | Item | Grade | Rule's carrier |
|---|---|---|---|
| 1 | ACT-1132 and ACT-1127: a write about a module's own attempt carries the registration that made it; the rebuild's settle wait and hold are one operation; a superseded attempt is purged if unstarted, or runs to its end with its outcome suppressed, so one attempt per module is in flight (§1.5) | C, unreproduced; no residual accepted (Q-0010 item 1, Q-0054 A) | [int §7.1](int.md#71-cache-hit-flow-inside-register_module), rules 5 and 6 and *A write about a module's own attempt* |
| 2 | L-1: one plan reads each root's text once | B | [load drive §2.5](s127-module-load-drive.md#25-a-child-whose-declaration-a-save-removes), step 1 |
| 3 | L-7: a turn that installed anything regenerates, whatever its answer | C | [session persistence §1.1](session-persistence.md#11-trigger) |
| 4 | Row MP-1's binary part under the ruling "D": a declared child's short name is removed from the alias map, the spec resolver and the prompt commands; the standard library's four short-name exports are spelled in full; an alias-led import gets one module before any reader | ruling built ("D", 2026-12-14); the alias-led hang proposed C | [int §6.9](int.md#69-bare-module-names-in-import-and-export), [§7.6.7](int.md#767-child-classification-members-row-mp-1) |
| 5 | The module-capacity diagnostic: one conversion and one locator in the binary, over row MC-1 | D | here |
| 6 | The `src/` part of ACT-1117 (`Result`) and ACT-1112 (`race`) | ruling built | here |
| 7 | ACT-1139: a platform is a member of its importers' records, keyed by the interface the session loaded. Built, with row GS-1's binary sites (§7.5); ACT-1139 closed. §7.4 is withdrawn | A (`qa`) | [int §7.6.6](int.md#766-platform-members-act-1139) |
| 8 | FIXME 0915 item 4: a codegen failure names the subject the user wrote, through the binary's one conversion (row CE-1) | D; not built in S130 (user ruling, Q-0007 B), carried on FIXME 0915's trigger | [int §9.1](int.md#91-the-compiler-stage-subject-is-presented-never-carried--ruling-s119-fixme-0915-item-4) |
| 9 | Row IV-1's binary part: the bound with its binding in the displayed type, the trait's head in its line, the redefinition comparand, the reference walk and the type-query reader | user decision D1 | here; the comparand in [session transaction §2.2](session-transaction.md#22-the-comparand), the walk in [int §6.3.1](int.md#631-locating-a-gap-at-its-reference-site) |
| 10 | Row TS-1: a retired slot lasts for its table, so a restart returns capacity as a save does | user decision, "build now" | [session transaction §7.5 and §8](session-transaction.md#75-got-exhaustion) |
| 11 | A REPL `begin` stops at its first failed member, whatever step finds the failure; a checkpoint after the stop is withdrawn | C, ruled fix (Q-0017 item 1); ruling 8 | [load drive §2.3](s127-module-load-drive.md#the-code-turn-refused-as-that-input-only), *A `begin` is refused per form* |
| 12 | Row RT-1's binary part: the guard and commit admit a re-established trait; the backing form and a restart then hold the second declaration (cells W4 to W6) | A, ruled (Q-0020, "Q20 A") | [arch's row RT-1](../arch/interfaces.md#a-re-established-trait-publishes-row-rt-1); REPL §18.6 |
| 14 | Row R18-1's binary part: the bootstrap builds each seeded constructor's view with the strict builder | user ruling, Q-0008 A | [arch's row R18-1](../arch/interfaces.md#approved-changes-not-yet-in-source-s124); [S130 review §3.5](../../sprints/s130-architecture-review.md#35-rows-dg-1-and-r18-1) |
| 15 | Row MH-1's binary part: a template symbol carries the module it is read in, stamped as an expansion returns, behind a census | user ruling ("Q57. B"); `arch`'s row MH-1 | [expansion qualification §5](expansion-qualification-scope.md#5-row-mh-1-a-templates-references-bind-where-the-macro-is-defined) |
| 16 | L-8: the entry's cached declaration lists grow by one copy per warm run (cell E1) | D (`qa`) | here |
| 17 | Q-0062 B: a presented span counts Unicode scalar values; an error carries its position from where its text is in hand, so presentation converts nothing | user ruling, "Q62: B" | here; the types lines are `arch`'s approved row EL-2 (§17.6). Built, with one position per diagnostic (§17.9, SP6; D) |
| 18 | A null import is no dependency of the cache record: a module that null-imports an unloaded module caches again | C (`qa`), fixed in S130 | [int §7.6](int.md#76-dependency-record-and-validity), *Edges* |
| 19 | Q-0065: no source module is named `platform`, whatever gives it the name; so none lies under `platform.`. Built | A (`qa`), user ruling | here; language §8.1.2 |
| 20 | A gap on a loaded platform's absent member is refused, and a load request that changes nothing is an error, not a retry. Built, with §20.6 (B) and §20.7 (B); the last is not yet accepted | A (`qa`) | [int §6.3.2](int.md#632-the-gap-verdict-reads-readiness-before-the-tables) |
| 21 | `--link` names and places the executable from the entry's source file, so `a.b` writes `a/b`. Built, not yet accepted | C (`qa`) | here; REPL §0.2.1.1 |
| 22 | A save keeps the rest of the file: an agent's edit (step 1) and a definition at the prompt (step 2). Step 1 built and accepted; step 2 ruled and ready to build | B (`qa`), step 1 | [session persistence §1](session-persistence.md#1-regeneration) |
| 23 | A replaced template replaces its instances: an implementation's method (step 1, RG1), and a generic function's or method's instances held by another module (step 2). Step 1 built and accepted (`qa`); step 2 is not built: `arch`'s single instance replaces it in S131 (Q-0069, ruled A). A reload that skips a module with no file (§23.8): built. Definitions a reload loses (§23.9): first change-set and RL5's small version built; the rest of RL5 is §32 | A (`qa`), both | [session transaction §2.5](session-transaction.md#25-trait-implementation-redefinition) |
| 24 | A multi-module import or export refused for one module leaves nothing of the others (IM2). Built | B (`qa`) | here; REPL §15.4 |
| 25 | A save that closes a module cycle is always reported, names a file of the cycle, and is released by a save of any of them (CY1 to CY3). CY1 built, in review; CY2 and CY3 not built | B (`qa`), CY3; C, CY1 and CY2 | here; REPL §14.5 |
| 26 | The half of the demand step that installs an instance of a settled clause is removed, and its state refused by name. Built, in review | ruled (`arch`) | here |
| 27 | A family's signatures may be changed at the prompt when nothing outside it depends on them (FR1). Built, in review | B (`qa`) | here; REPL §18.3 |
| 28 | A save that fails shows an error with the result. Built; blocked by `review` until §33; §32 extends it | ruled by the user | here; REPL §15.1 |
| 29 | A start never takes the entry's slots from a cache that reading its file did not make (MN1). Built, in review, and the preload is deleted (§29, *The preload goes*). Released together with §34, or not at all | A (`qa`) | [int §7.6.5](int.md#765-a-regenerated-modules-key-r-meta-span) |
| 30 | A cached start does not see its own imports before it loads them (CO1). Cured by the deletion in §29, which is built; no repair of its own | B (`qa`) | [session transaction §8.2](session-transaction.md#82-faithful-writes) |
| 31 | The compiler's own function names cannot be typed (XN1), nor a macro clause's (XN2). Designed, not built | A (`qa`), both | here |
| 32 | A save that failed, and a loaded module's file that is missing or cannot be opened, are written after every turn. Designed, not built | ruled by the user (Q-0081); RL5 is B | here; REPL §14.9, §15.1 |
| 33 | A refused `mod` leaves the declarations as they were (MD1, and `review`'s finding on §28). Built, in review; held for the files of nested children, which §35 closes | B (`qa`), MD1 | here; language §8.5.4 |
| 34 | The prompt refuses a macro that uses a definition of its own module (MC1). Q-0085 ruled C: ready to build. Released together with §29, or not at all | B (`qa`) | here; language §9.3.4 |
| 35 | An inline `mod` whose child has a file already is ignored, and `--run` then deletes the typed body from the source (MI1). Built: a file that is read, and a typed form (part P, Q-0087 as ruled), which writes the files and takes the save's path | A (`qa`) | here; language §8.2.2 |
| 36 | A new alias at the prompt that would change what an older path refers to is refused (AL1, AL2). Sized for Q-0089, not ruled, not built | A and B (`qa`) | here; language §8.11.2.1 |
| 37 | A trait method call sees any implementation that happens to be loaded (IB1). The fault is typecheck's; this binary supplies the import closure. Designed for answer A of Q-0093, which is open; not built | B (`qa`) | here and typecheck's design; language §8.6.7 |
| 38 | A child of a module that the prelude imports cannot use the prelude, and a cycle through the prelude is refused at a module that varies (PR1, PR2). A module waits for the prelude, or is refused as the cycle's first offender. Built, with its four corrections; PR5, the aliases and the missing edges owed, points 5 to 7; needs no answer to Q-0093 | B, PR1; C, PR2 (`qa`) | [int §6.12](int.md#612-the-implicit-prelude-dependency); language §8.8.1, §8.10.2 |
| 39 | A start from the cache does not load the prelude for a module that uses it, nor a module whose type is named by a path (PR3, LK1). Built | B (`qa`) | here; [int §7.1](int.md#71-cache-hit-flow-inside-register_module) |
| 40 | A refused turn discards what it loaded while other workers still compile it: a worker panics (MI5) or the prompt never answers (MI6). Built, with row DL6 | A (`qa`), both | here; [load drive §2.6](s127-module-load-drive.md#26-unloading-a-module) |
| 41 | The background index checks a module without its prelude (IX3); and it never finishes when a module fails by another's failure, so the session's end waits 3 s (IX4). Built | D, IX3 and IX4 (`qa`) | here |
| 42 | Moving an inline body, or any save, can lose text: on a full disk, with two starts at once, or through a file named `user.cl.tmp` (found by `review` in §35 as built). Built, with WS12 to WS14 | A, FW1 to FW4; C, FW5 (`qa`) | here |
| 43 | A prompt call whose value type is never decided gives an internal error, not §3.11's refusal (EV1, step 9). Site ruled | C, EV1 (`qa`) | here |

Every item is private to `src/` except §5, whose types and typecheck steps
are `arch`'s approved row MC-1, §8, whose backend step is `arch`'s
approved row CE-1 (not built in S130), §9, whose public lines are row IV-1,
§10, whose one attribute is row TS-1, and §14, which consumes row R18-1. §11 uses the published types surface as it stands,
and §12 consumes `arch`'s approved row RT-1 with no line of its own.
§7.5 consumes row GS-1, §15 row MH-1 and §17 row EL-2, each with no line
of its own.

**Open questions.**

- **A definition before a `begin`'s stop that refers to one after it**
  (§11.2): the definition after the stop is not processed, so the earlier
  one cannot publish. This design publishes no definition of that `begin`
  and reports the stop's error, then the earlier definition's refusal.
  `spec` decides whether the user is told the second
  ([Q-0021](../../sprints/questions/next/Q-0021-cross-stop-definition-diagnostic.md)).
- **A capacity refusal with no definition to name** (§5.3, step 3) is
  reported against its module with no position. REPL §5.1 exempts only the
  missing-`main` refusal from a position; `spec` decides whether this one
  joins it (§13). The two capacity cells do not reach it.
- **L-7's second face** (a mixed `begin` echoes no definition) is `spec`'s
  framing. §3's shape serves either answer without a persistence change.
- **A binding variable that occurs nowhere else** (Q-0005) is shown or
  omitted by one predicate of the display's layout (§9.1). The draft's
  omitted spelling letters the remaining variable `b`; this design letters it
  `a` (§13).
- **The trait's head in its line** (§9.2) is the binary's proposal: REPL
  §1.4 requires the binder distinction and §4.1.4 gives no spelling for a
  trait with a head. `spec` transcribes one on the user's word (§13).
- **No binary site compares a trait's head** (§9.4). Row IV-1's handoff named
  one; the comparison is typecheck's, and it returns to `arch` (§13).

## 1. Registration-gated writes and the rebuild's hold (ACT-1132, ACT-1127)

### 1.1 What is wrong

S127 gave a pass an identity, its `Registration`, and made a stale pass's
reports count for nothing ([int §7.1](int.md#71-cache-hit-flow-inside-register_module),
rules 1–5). The gate is optional: the gated entry points take
`Option<Registration>`, module-keyed wrappers pass `None`, and several
records take no registration at all. Read in source on 2026-12-13:

| Write (`src/scheduler.rs`) | Non-test caller today | What a stale write leaves |
|---|---|---|
| `record_structural_type_refusal` | `worker.rs`, the staging comparison | a refusal on a registration that redeclares nothing |
| `record_cycle_failure` | `session_v4/lifecycle.rs`, the plan's refusal-chain classification | a cycle failure credited to a later attempt |
| `cache_static_closure` | `process_form/dependency.rs`, the static closure | a closure from the superseded source |
| `refuse_failed_dependency` (wrapper, `None`) | `process_form/cache_restore.rs::require_walked_table` | a refusal of a later registration of the restored module |
| `finish_restore` (via `PublishedRestore`) | the restore walk | a restore's end credited to a later registration |
| `fail_claimed_load`, `fail_load_claim`, `queue_fresh_claim`, `publish_restored_claim` | the claim types | gated by claim flags, not by registration; `publish_restored_claim` draws a fresh registration through `ModuleState::new_cached` |
| `fail_generation` | `process_form/dependency.rs::fail_before_registration` (a claimant's prologue) | a failed generation over whatever registration stands, including a rebuild's hold: ACT-1127's first consequence |
| `open_object_generation`, then `record_source_hash` | `register_dep`, step 3 (a claimant's prologue) | an object generation opened after the rebuild's publication closed it: ACT-1127's second consequence |
| `release_rebuild` answering `false` | `rebuild_from_file` ignores it | designed under rule 5, *When `release_rebuild` answers…*, not built |

`ModuleCompiler.registration` is `None` at four constructions: the eval
thread (`eval.rs`), the cache-restore walk (`cache_restore.rs`), a parent's
drive on a child's behalf (`dependency.rs`), and one test fixture.

### 1.2 The rule

**A write about a module's own attempt carries the registration that made
the attempt, and counts only while that registration is current.** The rule
is in [int §7.1](int.md#71-cache-hit-flow-inside-register_module), *A write
about a module's own attempt*. Its shape:

- **The token names its module.** An own-attempt record takes the
  registration and no separate module argument, so a write cannot pair one
  module's token with another module. The `Option<Registration>` parameters
  and the wrappers that pass `None` retire.
- **A compiler is an owner or a visitor, explicitly.** An owner holds its
  current module's token. A visitor drives on another module's behalf and
  holds none, so it cannot reach an own-attempt record: the absence is an
  answer in the type, not a `None` passed through. The `dependency.rs`
  parent drive is a visitor. `dev` chooses the representation.
- **Who holds a token:**
  - a pool pass, from its work packet (today's rule 1);
  - a load claim, drawn at the grant and kept through its fresh queueing
    and through restore publication. Publication keeps the claim's
    registration instead of drawing one, so the published restore and its
    walk compiler write under it;
  - a rebuild, from its hold. `rebuild_from_file` returns that registration
    with its outcome, so the plan's later writes about the module, such as
    the cycle failure, carry it;
  - the eval thread's turn in module `M`: `M`'s current registration, read
    under the scheduler lock at the turn's start. Only the eval thread
    re-registers a module between its turns, so the read is the turn's
    ownership, not a search.
- **A stale write does nothing**, as rule 2 already says of reports. One
  that finds a pending re-registration dispatches it, as
  `admit_report_locked` does today.
- **A claimant's prologue failure ends its claim.** `fail_before_registration`
  fails the claim with its located error rather than starting a failed
  generation. Starting a failed generation stays an operation of the plan
  owner, under its hold (`fail_rebuild`).
- **`release_rebuild`'s `false` is acted on** as rule 5 designs: the save is
  reported superseded, neither updated nor failed.

**Built in Wave 3c, and what remains (2026-12-15).** `dev` built the queue
model, the claim's grant registration kept through publication, the
claimant's prologue failure ending its claim, and the hold. Not built: the
token on the five own-attempt writes of §1.1 (`record_structural_type_refusal`,
`record_cycle_failure`, `cache_static_closure`, the `refuse_failed_dependency`
wrapper from `require_walked_table`, `finish_restore`), the owner/visitor
representation, and `release_rebuild`'s `false` reported as superseded.

- **Required for S130's cells: yes, for one allocation.** `qa`'s evidence
  delta allocates, for ACT-1132, "per record kind of the census, a scheduler
  row in which a stale token's write changes nothing and a current token's
  write proceeds", beside K1 to K6. The user accepted ACT-1132 as held by
  module rows only, so those rows are its whole evidence. K1 to K6 do not
  cover them: K1's fixture ends in a type error, so its pass never reaches
  the structural-refusal or static-closure writes, and no K row drives a
  restore, a cycle classification or a failed-dependency refusal.
- **Separable: yes.** The census changes no answer a cell observes end to
  end (ACT-1132 is not reproduced; grade C, provisional). It is its own
  change-set and depends on nothing unbuilt. If it is not built in S130,
  the token rows can be written now and stand red, one per record kind, a
  stale write that today changes the record: ACT-1132 then carries on
  failing rows with no ruling needed, and K1 to K6 remain the queue
  model's evidence.
- **What remains, if built:**
  1. Each of the five writes takes `&Registration`, which names its module,
     in place of a module and an `Option<Registration>`; the `None`
     wrappers go. A stale registration's write returns having changed
     nothing; one that finds a pending re-registration dispatches it, as
     `end_pass` does.
  2. `ModuleCompiler.registration` becomes an owner-or-visitor value at its
     four constructions: the eval thread is an owner holding `M`'s current
     registration, read under the scheduler lock at the turn's start; the
     cache-restore walk is an owner holding its claim's registration, which
     publication now keeps; a parent's drive on a child's behalf is a
     visitor; the test fixture names one. A visitor has no token, so it
     cannot call the five writes.
  3. `rebuild_from_file` returns its hold's registration with its outcome,
     and the plan's cycle failure carries it.
  4. `release_rebuild`'s `false`: the save's outcome gains *superseded*,
     printed as neither updated nor failed. No public input reaches it
     today (§1.5's basis); its evidence is a scheduler row.
  5. Rows: per write, a stale leg (nothing changes) and a current leg (the
     write lands); a visitor construction that does not compile is the
     structural half and needs no row. One row for item 4. Detection proof:
     a gate that admits every token turns each stale leg red.

**Why structural.** ACT-1132's preferred closure is that an ungated write
does not compile. With the token mandatory and the visitor holding none, a
new own-attempt write without a token is a compile error, which is the
grade the [assurance rule](../../AGENTS.md#assurance--how-we-know-something-holds)
prefers ([Principle 18](../arch/principles/18-enforce-invariants-structurally.md),
[Principle 20](../arch/principles/20-model-invariants-by-representation.md)).

### 1.3 The rebuild's settle wait and hold are one operation (ACT-1127)

Today the rebuild calls `wait_module_typecheck_settled` and then
`hold_for_rebuild`: two lock acquisitions. A load claim won between them
runs its prologue against the held module. The prologue writes outside the
scheduler: the preamble onto the module's table, the typecheck product, the
file map and the source hash. A registration check under the scheduler lock
cannot order those writes against the rebuild's table install.

**The rule** (int §7.1, rule 5): one scheduler operation takes the
registration in its first critical section, which supersedes a running pass
and purges the module's queued packets (§1.5). It then waits for that pass's
end report, any cached load outstanding and any open load claim.
`wait_unattempted` takes its hold the same way; it has the same split today.

- **Every claimant write lands before the rebuild's prologue,** which
  displaces the table those writes reached.
- **No claim can be won after the hold,** because the hold registers the
  module and `claim_module_load` answers `Lost` for a registered module.
- **The wait is bounded.** A claimant section never waits (int §7.1, *The
  walk waits for a claimed table*). A started pass ends at its publication
  attempt or at its first gap, without waiting on the rebuild. The caller
  holds no table guard, the settle wait's existing precondition.

ACT-1127's resolution offered this alternative or a losing claim that
touches nothing. This one was chosen because it orders the prologue's
non-scheduler writes, which the other cannot. §1.2 still covers a claim
superseded by a re-registration.

### 1.4 Evidence

- **ACT-1127's red row stays the subject,** with the claimant run on its own
  thread and paused by a hook mid-prologue, as its record requires. The
  rebuild's hold waits for the claim to end, and the rebuild reports its own
  outcome.
- **Its second closing row is unreachable by construction:** a claimant
  cannot lose to the hold. The reachable row is a claim attempted after the
  hold: it answers `Lost`, opens no generation, and a wait on the module's
  object returns. `qa` re-derives the closing condition.
- **ACT-1132:** structural for the compile-time shape. For each record kind
  in §1.1, a scheduler row in which a stale token's write changes nothing and
  a current token's write proceeds. `qa` allocates; `dev` derives the
  interleavings per seam.
- **Falsifiers:** ACT-1132's own (a module reported refused after a save that
  repaired it, or a restored module missing code after a re-registration),
  and ACT-1127's (`refused_dotted_entry_save_stays_refused` red again, or a
  session that does not exit on `/quit` after a save).

### 1.5 One attempt in flight per module (Q-0010 item 1)

**Required.** Two user rulings govern this section:

- Q-0010 item 1, verbatim: "we should cancel previous attempts somehow so
  that only one can be in flight".
- Q-0054, "A, queue model", whose model the user stated verbatim: "a queue,
  that on enqueue, unstarted instances of an earlier version are purged, and
  started instances are allowed to finish (error or not) but would be
  eventually replaced. terminating in-flight typechecking/compiling seems
  excessively complex for the rarity. if pulling an earlier instance from
  the queue, then no need to notify the user. however, if a superceded
  compile completes with errors, then perhaps those errors should be
  suppressed in favour of the later version."

Both are recorded in the [S130 plan](../../sprints/archive/sprint-130.md). The
replaced-attempt race of ACT-1132 is not accepted as a residual. The rule is
in [int §7.1](int.md#71-cache-hit-flow-inside-register_module), rule 6. This
section answers `qa`'s seven statements
([S130 evidence delta §5.3](../../tests/plan/s130-evidence-delta.md#53-what-the-allocation-needs-from-the-cancellation-design)).

**The mechanism: the registration is the version.** §1.2 already gives every
attempt the registration that made it. Drawing a new registration for a
module enqueues a newer version. An attempt under an older registration is
*superseded*: "superseded" and "not current" are one fact, with no second
flag. The queue treats a superseded attempt in one of two ways, by whether
it has started:

- **Unstarted** (a work packet still queued, including a gapped pass's
  resumption): purged when it is taken. It runs nothing and reports nothing,
  and the user is not told.
- **Started:** it runs to its end, error or not. Its publication is refused
  (rule 4), its reports count for nothing (rule 2), and its error and
  warnings are therefore suppressed. It makes one *end* report, which records
  no outcome. The scheduler dispatches the newer version's first packet only
  after that report, so a module never has two attempts running.

Today a superseded pass already runs to its end with its reports discarded
(rule 3). Rule 6 adds two things: the purge of unstarted packets, and the
end report as the newer version's dispatch condition. Nothing stops a pass
mid-way.

**The seven statements.**

1. **Which public actions replace an attempt, and whether one can meet an
   attempt in flight.**
   - *A save seen at a REPL turn* (the reload executor's rebuild of each
     changed module and its reload graph). The REPL reads input only between
     turns, and a turn returns after its loads settle, so the poll never
     finds an attempt that the previous turn started. Inside one reload,
     though, a rebuild's ancestor step can admit the module on a worker
     while the rebuild re-registers it: the cell51 double admission
     (int §7.1, rule 5). That is the one reachable overlap, and it needs no
     timing from the user beyond the save.
   - *A redefinition, or any other REPL turn in `M`,* runs on the eval
     thread. That thread runs one turn at a time and is `M`'s only
     re-registrar between turns, so it cannot meet its own earlier turn.
   - *`/reset`, `/mod` and a restart* begin after the session settles.
   - *`--run`, `--link` and `--test`* have no replacing action: no watcher
     and no turn.

   So a slow compile replaced by a later save cannot be constructed from
   public input: the save is read after the slow compile settles.
   *Falsifier:* a live module's pool pass still running when a REPL turn
   returns.

   **Inside one reload, after the rebuild draws its registration first**
   (int §7.1, rule 5). The rebuild holds the module, establishes its
   ancestors, opens and displaces, reads the saved source and releases.
   These are the actors that can touch the held module, and whether each
   still overlaps:

   | Actor | Today, rule 5 built | With §1.3 and rule 6 |
   |---|---|---|
   | A pool pass of the module dispatched before the hold (an earlier admission in the same reload, or a parent's declared-child drive), started | Runs to its end under a stale registration; its reports and publication are refused, and its table writes land | The same, and the rebuild's prologue waits for its end report |
   | The same, still queued | Taken later, it runs under a stale registration | Purged when taken |
   | A load claim, fresh or a cache restore, won *between* the settle wait and the hold | Overlaps: its prologue writes the preamble, typecheck product, file map and source hash against the held module (ACT-1127) | Cannot happen: the hold is one section (§1.3) |
   | A load claim opened before the hold | Waited out by the settle wait | Waited out by the hold, before the prologue |
   | A claim asked for after the hold | Answers `Lost` | Answers `Lost` |
   | A parent's declared-child drive during the ancestor step | Finds the module registered and starts nothing | The same |
   | The nice worker's object pass on the previous generation | Not a compile attempt; int §7.7's generation bump rewrites it | The same |

   So once §1.3 and rule 6 are built, no reload interleaving reaches an
   overlap. The race `qa` measures at about 1% in
   `refused_dotted_entry_save_stays_refused` is the third row: a claim's
   prologue, which the queue does not touch and §1.3 closes. This is not
   verified at its seam. *Falsifier:* that test still failing in its loop
   after §1.3 is built.
2. **The replacing action returns after the superseded attempt has ended,**
   not when it is superseded. The rebuild's hold (§1.3) draws the
   registration and holds the module in one scheduler section, which also
   purges the module's queued packets. It then waits for a started pass's
   end report, and for any open claim or cached load to end.
   - **The bound is one whole pass, not a time.** A started pass is not
     stopped, so the wait is the rest of that pass, up to its publication
     attempt or its first gap. Its duration depends on the input (`qa`'s 35 s vector literal
     is one form), so no time threshold is stated. The user accepted this
     cost for the rarity of the case: only the reload overlap of item 1
     reaches it.
3. **Where an attempt notices.** At two points, both existing binary
   boundaries checked under the scheduler lock:
   - **when a pass takes its work packet:** a superseded packet is purged
     there;
   - **at publication, under the target's write guard** (rule 4): a
     superseded pass is refused there.

   A gap ends a pass. The gap's block report is stale and records no edge,
   so the pass's resumption is a queued packet, which the take purges. The
   two mid-pass points of the earlier design, the gap and the position
   before a cluster's typecheck, are dropped. Every own-attempt write
   between the two points is token-gated (§1.2), so a superseded pass
   writes nothing to the scheduler while it runs.
4. **What a superseded attempt may leave, per sink.**

   | Sink | Left |
   |---|---|
   | Scheduler records | Nothing. Every own-attempt write is token-gated, and the end report records no outcome |
   | The module's table | The structural writes of its Pass 0 and whatever its run wrote outside the staging tables. Its staging tables are discarded when its publication is refused ([S117 §2.4](s117-conformance-recovery.md)). The newer version starts only after the end report, and its prologue displaces the table (a whole-file rebuild starts the records empty), so no reader of the newer version sees them. Another module's pass can read them before the end, as it can read any live table mid-pass, and the reload graph re-runs such a dependent |
   | Typecheck product, file map, source hash | Nothing from a pool pass, which writes none of them. They are a load claim's prologue writes, and a claim is not superseded (item 6) |
   | Cache files | Nothing. A refused publication bumps no object generation, so the nice worker writes no `.meta`, `.o` or entry for it (int §7.7) |
   | Diagnostics | Nothing. Its error and warnings travel in its reports, which rule 2 discards. The user sees the newer version's outcome only, and is not told the earlier one was superseded |

5. **The token rule and the hold.** §1.2's token rule is kept whole: it is
   the version check and the guard of every write between the two points.
   §1.3's hold is kept, with its order fixed by Q-0054. It draws the
   registration first, so a started pass is superseded and its outcome
   suppressed, rather than waiting for the pass to finish and then counting
   its outcome. It then waits for the end report and for any open claim or
   cached load. A claim still cannot be won after the hold, because the
   module is registered from the first section. ACT-1132's rows of §1.4
   stand, and so does ACT-1127's closing condition as `qa` re-derived it.
6. **Which attempts.**
   - *A pool pass:* superseded, as above.
   - *A load claim's prologue and a cache restore:* not superseded. Each is
     short, never waits (int §7.1, *The walk waits for a claimed table*),
     and is waited out by the hold, so neither overlaps its replacement. A
     restore claims only an unregistered module, so nothing replaces it
     mid-restore.
   - *The eval thread's own turn:* not replaceable (item 1), so the rule is
     met by construction.
   - *The nice worker's object pass* is not a compile attempt. It writes one
     published generation, and §7.7's object claim already keeps one pass
     per module.
7. **The module-test seam.** In `src/worker.rs` tests, use a `#[cfg(test)]`
   hook at the typecheck call (`hooks::reach`, as `REBUILD_OPENED` uses).
   Register `M`, run its pass on its own thread to the hook, re-register `M`
   from the test thread, then release the hook. Required:
   - the pass runs to its end;
   - its publication is refused, and it leaves no own-attempt record;
   - a pass that ends in error adds nothing to the failed set and no
     diagnostic;
   - the newer version's packet is dispatched only after the end report;
   - the rebuild's hold, run in place of the bare re-registration, returns
     only after it.

   A scheduler-only row in `src/scheduler/tests.rs`: a packet queued under
   the earlier registration is purged at its take, with no report and no
   dispatch of work. Negative legs: an unsuperseded pass publishes as
   today, and a current packet is taken as today.

**Boundary.** Both points sit at binary boundaries, so the public API is +0
and there is no `arch` row. No point inside typecheck or the backend is
designed. A requirement on reload latency would be the trigger for one, and
it would be `spec`'s first.

**Notice.** No notice is printed for a purged packet or a superseded pass
(Q-0054).

## 2. One text per plan root (L-1)

The rule is load drive §2.5 step 1: the plan reads each root's file once,
and the rebuild uses that text. Its carrier:

- **The declaration phase makes one saved-text value per root:** the read's
  result (text or read error), the source state the read recorded, and the
  parse result. The state is recorded when the value is made, from that
  text.
- **The root's attempt consumes the value.** The rebuild takes it in place of
  the path and does not read the file. `read_saved_source`'s separate read
  retires. The plan entry owns the value and the attempt moves it, so a
  second read has no input.
- **A failure keeps its place.** A read or parse failure carried in the value
  surfaces where it surfaces today, after the rebuild's prologue
  ([session transaction §7.3.1](session-transaction.md#731-the-whole-file-rebuild)).
- **A member with no declaration-phase value reads at its attempt,** as
  today: a dependent, a follow-on root, and `/mod`'s recompile of a
  cache-installed module, which runs no declaration phase. Each is still one
  read.

**Evidence.** Condition 65's cell, whose limit §16.1 states (it can pass on
the delivered binary). `dev`'s module row saves between the declaration
phase and the rebuild through a hook. It requires that the rebuilt body and
the declarations come from one text, that the recorded state names that
text, and that the next poll rebuilds from the later save. **Falsifier:** a
child the parent's last loaded text does not declare answers after a poll.

## 3. A turn that installed anything regenerates (L-7)

The rule is [session persistence §1.1](session-persistence.md#11-trigger).
Today two front-ends decide it from the answer's variant:
`main.rs::handle_compile_result` and `agent/pull.rs` regenerate when
`EvalResult::is_defining()`, never on the error arm, and always on
`Ok(None)`. A third, the end-of-input flush in `main.rs`, never regenerates.

- **The turn keeps one record of what it installed.** The turn-definitions
  receipt (`TurnDefinitions`) moves from one per unit to one per turn,
  owned by the session's turn. Every unit of the turn writes into it: each
  member of a `begin`, each form of a multi-form line, macro checkpoints. A
  structural form that Pass 0 records marks it too.
- **The session decides, once, at the end of its turn,** on every answer,
  after the turn's deferred rollbacks drain. It regenerates when the record
  is non-empty. No front-end decides from the answer, and none calls
  regeneration for an eval turn. This puts the decision in `eval`'s own
  scope ([Principle 7](../arch/principles/07-single-source-of-truth.md),
  [Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md)).
- **Unchanged:** the write chokepoint (locked, or refused by an ancestor
  hold), the agent's own edit routes, which regenerate themselves, and what
  regeneration renders.
- **Changed besides L-7:** an empty or comment-only input no longer
  regenerates. No requirement asks for that write.

Condition 72's four wrong implementations are each rejected by this shape:
the decision is not the answer's variant, both arms read one record, the
record holds emitted definitions rather than written heads, and regeneration
renders the table, never the turn's text.

**A face derived from source, not observed.** A multi-form line,
`(defn a [] 1) 5`, has the same defect: its last result is the value, so
`is_defining()` is false. The per-turn record covers it. `qa` decides
whether a leg is owed.

**L-7's second face.** A definition echo for a mixed `begin` would read the
same record. Either answer `spec` frames is a formatter change and touches
no persistence.

**Measurement owed (`dev`).** Moving the decision into the session's turn
means a module-test session that calls `eval` now writes its backing file in
its temporary project. `dev` runs the `src/` unit tier and reports any test
that depended on no write.

## 4. Module-path collisions and a later `mod` (row MP-1, ACT-0995)

The rule and its mechanism are
[int §6.9](int.md#69-bare-module-names-in-import-and-export), implementing
[spec §8.11.2.1](../../spec/08-modules.md#81121-module-path-ambiguity) on the
user's ruling "D" (2026-12-14), which replaces "Q51 C": a child declaration
installs no short name, and every written module path starts at the top
level. [Arch's row MP-1](../arch/interfaces.md#module-path-ambiguity-row-mp-1)
has no public line. Row MP-1a removes `resolve_module_by_name_chain`. This
section is the band's view: what `dev` builds, in what order, and what `qa`
needs.

- **Removals** (int §6.9.1), built in Wave 3b:
  - the two child-alias writers, `register_submodule_alias` and the
    submodule loop of `install_declared_aliases`;
  - the spec resolver's child row (the resolver is now `SpecResolver`);
  - `/mod`'s `resolve_mod_target` and `/exports`' `resolve_module_by_name`;
  - the declared child names in the displaced-module alias cleanup.
- **Not built:** ACT-0995's check, the declaration refusal and the record
  fact. Under D, a later `(mod q)` changes no earlier import.
- **Prompt commands** (int §8.5.2): `/mod`, `/exports` and `/doc <module>`
  read the typed name from the top level through the current module's
  explicit aliases, and load an unloaded module. A failed
  `/doc` or `/exports` load does not lock the session.
- **The alias-led import that does not finish** (int §6.9.7). The resolver
  and the drive give one import two modules. An alias may lead an import's
  path (language §8.11.2.1), so the resolver substitutes the module's own
  alias once, for a `Path` only, and every reader and the drive take one
  module. A `Parent` is the parent and reads through no alias.
- **Rows MP-1b to MP-1d** (`arch`): a spec's module is a `ModuleReference`.
  The binary's readers handle both arms. Regeneration writes `super` for
  `Parent`, and the prelude test by spelling reads `Path` only (int §6.9.1).
  The alias walk reads `super`, so the prompt commands need no step for
  it. In a top-level module the walk answers no module: its nine binary
  callers name no module, load nothing and add no edge, so `NoParentModule`
  is the one refusal in source (at expansion for a macro head, by typecheck
  otherwise), and the prompt reports
  REPL §3.9's unknown-module error naming `super`, even beside a top-level
  `super.cl` (int §6.9.2).

### 4.1 Build order and module cells

The binary's change-set holds:

1. The removals of int §6.9.1, with their callers.
2. `/mod`, `/exports` and `/doc <module>` on int §8.5.2's step. Row MP-1a's
   removal, in the types step, leaves the function with no caller.
3. **The standard library's four exports**, spelled in full in the same
   change-set: `core.syntax`, `core.io` and `core.trace` in `stdlib/core.cl`,
   and `seq.lazy` in `stdlib/seq.cl`. Without them the prelude's closure
   names top-level modules. The work is `dev`(`stdlib/`)'s, and the test and
   guide repairs belong to `test` and `docs`
   ([Appendix D census](../../spec/appendix-d-open-questions.md#s130-q11-dotted-import-under-a-declared-child)).
4. The `CACHE_SCHEMA_VERSION` step rides one the wave already takes.
5. The resolver's alias row (int §6.9.7), the `Parent` arm at every reader
   of a spec's module, regeneration's `super`, the prelude test on
   `Path`, and the `None` arm at the walk's nine callers. They follow the types and frontend steps of rows MP-1b to MP-1d,
   whose changed field and changed walk result stop the binary compiling
   until each reader decides both arms and each walk caller decides `None`.

**Module cells for `dev`** are int §6.9.8's unit rows and §8.5.2's module
evidence, by submodule:

- `src/imports/tests.rs` for the resolver, the restore writer and the
  prelude test;
- `src/save.rs` tests for regeneration's `super`;
- `src/process_form/dependency.rs` tests for `handle_mod`;
- `src/session_v4/lifecycle.rs` tests for the alias cleanup;
- `src/repl` for the three commands.

Arm C15's restated rows, the commands' loading rows and the alias-led
import red first.

**For `qa`.** Condition 96 is restated: a short name is not a path. Cell C6
expects a refusal at once. Cell C9 holds the parity of a restored and a
fresh module: no public input writes an old cache, so the schema step is
`review`'s to read, not a cell's. Cell C15 expects `/doc q` not to find `user.q`, and
`/doc user.q` to find it. The alias-led import needs its discriminating
control before the fix (int §6.9.7). `super/f` and `/mod super` in a
top-level module beside a top-level `super.cl` are refused and load
nothing: one cell in source (`--run` and the REPL) and one per prompt
command (int §6.9.2, §8.5.2).

**Public API:** +0 for `src/`. Row MP-1a, types −1, is `arch`'s.

### 4.2 A mount whose target extends its own path

**The report** (`qa`, after Wave 3b; grade C proposed; the checkpoint binary
hangs too). With `p.cl` holding `(export [(p.s.a s) []])`,
`(import [p.s [h]])` never finishes under `--run` or at the prompt. A mount
to an unrelated missing path (`zz.a`) and one a level down in `p`'s subtree
(`p.k`) are refused at once.

**Mechanism, read in source 2026-12-15** (`src/process_form/dependency.rs`).
`drive_through_mount` calls `follow_mounts`, which loops on
`through_mounts` until a path is present, does not change, or repeats
exactly. The mount `s` of `p` is the alias entry `p.s` → `p.s.a`. One walk
of `p.s` gives `p.s.a`; that is absent, and still led by `p.s`, so the next
walk gives `p.s.a.a`, then `p.s.a.a.a`. No path repeats and none is
present, so the loop never ends. Each single walk is bounded, because the
types walk counts its substitutions against `CHAIN_FOLLOW_DEPTH_LIMIT`;
`follow_mounts` restarts that count at every hop, so nothing bounds the
hops. The `p.k` and `zz.a` controls stop after one hop, because their
target is not led by the mount's own path. `qa`'s mechanism is confirmed by
reading; the hop sequence is `dev`'s to observe in the first row below.

**Decision: refused in the walk, by the chain-follow depth limit counted
across hops.** Not at the mount's declaration, for two reasons:

- *A self-led mount is not always dead.* With a file `p/s/a.cl`, `p.s`
  reaches `p.s.a` at the first hop and loads; only a path that continues
  past it grows. Refusing the declaration would refuse that working
  program.
- *Growth also arises across modules,* where no declaration sees it: `p`
  mounting `s` → `q.t.x` and `q` mounting `t` → `p.s.y` turn `p.s.z` into
  `q.t.x.z`, `p.s.y.x.z`, and on. Only the walk sees both mounts.

Language §8.6.6 already bounds this: substitution "restarts on the
rewritten `module_path`" and continues until a match, no substitution, or
"the chain-follow depth limit is reached". The restarts are the hops, so
the limit applies to the whole walk, and the binary's loop is where it was
not counted.

- **The rule.** `follow_mounts` counts its hops; every hop that changes the
  path applies at least one mount. A walk whose hop count would pass
  `cranelisp_types::CHAIN_FOLLOW_DEPTH_LIMIT` (10, public, no new line)
  stops and is refused. The exact-repeat check stays first: a true cycle
  keeps its own message, which names the loop.
- **Shape for testing.** The loop becomes a private pure function over
  `&ModuleAliases`, a presence predicate and the limit, which
  `follow_mounts` calls with the constant and the module search. Its answer
  gains a third arm beside the present path and the cycle: *unsettled*,
  holding the hops walked.
- **Message,** beside `mount_cycle`'s:
  `module 'p.s' not found (imported by 'main'): its export mounts do not
  settle within 10 steps: p.s -> p.s.a -> p.s.a.a -> … (spec §8.6.6)`.
  The asker's noun is the one `module_not_found` uses (imported,
  re-exported or referenced by). The chain prints the first hops and an
  ellipsis.
- **Location:** the asking span, as `mount_cycle`'s and
  `module_not_found`'s: the import or export spec, or the qualified
  reference. Not the mount's declaration in `p`, which may be in a file the
  user did not write.
- **No cache or record effect:** a refused walk loads nothing and records
  no edge.

**Module rows (`dev`), beside `follow_mounts`:**

1. The reported case: aliases holding `p.s` → `p.s.a`, nothing present.
   The walk answers *unsettled*, and its hops begin `p.s`, `p.s.a`,
   `p.s.a.a`.
2. The boundary pair, with a chain of distinct mounts and nothing present
   until the end: a walk that settles in exactly the limit's hops answers
   the present path; one that needs one hop more is *unsettled*.
3. The cross-module growth of the second bullet above is *unsettled*.
4. Negative legs: the `p.k` and `zz.a` controls answer at once with no
   module (not found, not *unsettled*); an exact two-mount cycle keeps the
   cycle answer; `p.s` → `p.s.a` with `p.s.a` present answers `p.s.a` at
   the first hop.
5. `drive_through_mount`: an import of `p.s` under the reported mount
   refuses with the message above at the import's span, and loads nothing.

**Detection proof.** Row 1 runs the walk on a spawned thread and fails if
no answer arrives within five seconds, so a missing bound fails the row
rather than hanging the suite; run against the walk without the bound, it
fails, and with it, it passes. Row 2's pair fails an off-by-one either
way. Row 4 is the negative leg: the controls are not caught by the new
arm.

**For `test`:** the e2e repro under a timeout, `--run` and the prompt, the
reported `p.cl` with `(import [p.s [h]])`, expecting the message at the
import; the `p.k` control expecting the ordinary not-found refusal.

## 5. The module-capacity diagnostic

**Required** ([S127 evidence delta §19.19](../../tests/plan/s127-evidence-delta.md)):
a refusal that states the capacity, is not reported as a type error, names
no expansion, and is located on the first definition past the capacity,
under `--run` and the REPL.

**The rule.** The capacity refusal travels as the typed exhaustion from the
failed slot mint to the report. No layer renames it a type error or a module
error, and no layer reads its text
([Principle 24](../arch/principles/24-resolve-once.md), *resolution products
travel typed*). It is located at the definition whose slot could not be
minted. Row MC-1
([review §3.8](../../sprints/s130-architecture-review.md#38-row-mc-1-the-module-capacity-diagnostic))
carries it to the binary: `GotExhausted::definition` is the table key whose
mint failed, typecheck reports `CheckError::ModuleCapacity`, and
`CranelispError::ModuleCapacity { exhausted, location }` is the kind the user
reads. This section is the binary's part: one conversion, one locator, and
the four places the refusal crosses on its way out.

**It holds under any capacity.** The diagnostic fires at the failed mint and
reports the constant through the exhaustion's own rendering. `int` states no
number and predicts no count. Under answers A, B and C of
[S130-Q1](../../spec/appendix-d-open-questions.md#s130-q1-what-module-capacity-is-promised-and-can-it-be-renewed)
nothing here changes: a size is read from the constant, and a renewal or
reuse cycle still ends in a failed mint. A cap promised in written
definitions is not a failed mint and returns to `arch` through row MC-1. A
binary pre-count of definitions against the constant is rejected: a second
decision point that disagrees with the mint whenever slots and definitions
differ (retired-slot tombstones, slot-less templates, reuse).

### 5.1 Where the refusal arises

Read in source at `cacc2f7a`. Every site below that maps a `LifecycleError`
today flattens it to text; each sends `SlotMint(Exhausted)` through §5.2 and
every other refusal as it does now.

| Site | Reached by | Located by |
|---|---|---|
| `check_error_to_cranelisp_error` (`worker.rs`), the fold of typecheck's new arm | a cluster's check: a whole file, a `begin`, an entered form; `/type`'s scratch check; the macro checkpoint's clause check | the attempt (§5.3); for the checkpoint, its form |
| `plan_staging_commit_inner`'s planning publication (`publish_staged` on a copy of live) | every prepared turn, and the macro checkpoint | the attempt |
| `commit_staging_to_live` (`publish_staged`) | a cluster checked with no shared state (`check_program_compat`) | the attempt |
| The prepared generation's `publish_compiled_staged` | only when the module gained claims between planning and publication. Planning published the same staging onto a copy of live, and a mint is a function of the claims it scans | nothing: module-level (§5.3, step 3) |
| The macro checkpoint's own installs (`macro_clause.rs`: the clause declarations, retained instances and `install_macro`) | a fresh table each, so only a macro with more clauses and instances than the capacity | the checkpoint's form |

Not capacity sites:

- **A platform's installs** take the slot the manifest names, and refuse an
  index past the table as `SlotOutOfRange`, not as a failed mint. That
  refusal is the platform loader's and is unchanged.
- **The bootstrap's installs** fill the primitive tables with fixed contents.
  An exhaustion there is a compiler defect and stays the bootstrap's internal
  error.
- **The agent index's private publication** (`index_worker.rs`) reports its
  own text to the index and is never a user diagnostic.
- The remaining installs in `src/` are module-test fixtures.

### 5.2 The conversion

- **One crate-private conversion** in `worker.rs`, beside
  `check_error_to_cranelisp_error`, makes `CranelispError::ModuleCapacity`
  from a `GotExhausted`, with an unlocated location. The fold's new arm and
  every site of §5.1 call it; nothing else constructs the variant.
- **The macro checkpoint's mapper** sends an exhaustion through it rather
  than reporting "invalid macro clause", and locates the result at the
  checkpoint's form. Every key the checkpoint mints belongs to that one
  `defmacro`, so the form is the definition past the capacity.
- **The fold's default arm** is untouched. It reports any other future
  variant as a type error; the capacity arm is matched explicitly before it.

### 5.3 The location

One crate-private locator in `process_form.rs` places an unlocated capacity
refusal from the attempt that raised it. `finalize_cluster` calls it in both
error arms, the prepared path and the `check_program_compat` path, and
`/type`'s check (`type_query.rs`) calls it with its one queried form. A
capacity refusal goes to the locator and never to `reanchor_finalize_error`: the
routing reads the typed variant, not a message, and the refusal is not an
expansion diagnostic
([re-anchoring §5](macro-diagnostic-reanchoring.md#5-scope)).

**What the attempt holds.** Each built form of the attempt paired with the
span of the authored form it came from: the written form in a file (the
macro call, for a definition a macro produced) and the entered form at the
REPL. `BuiltProgram::extend` already pairs each built definition's identity
with its written origin, for file forms only. It keeps the authored span for
every built form, entered or written, with the identity where the form has
one. The written-origin records are the file subset, recorded as now; the
discriminator of [I/O integration §1.4](io-integration.md#14-each-definitions-written-origin-row-wo-1)
is unchanged.

The locator does not read the table's `written_origin`. On the cluster path,
the check and the planning publication both run before
`record_written_origins`, so the table has no record for the attempt's
definitions; and an entered form records none.

**The order.**

1. **By key.** When `exhausted.module` is the attempt's module and a built
   definition's `BuiltIdentity::Keyed` symbol equals
   `exhausted.definition`, the refusal is located at that definition's
   authored span. This is typed equality on the key that keys written
   origins; nothing parses `definition`.
2. **One authored form.** When every built form of the attempt came from one
   authored form, such as one REPL input or one macro call, the refusal is
   located there. That form's check or publication minted every slot the
   attempt asked for.
3. **Module-level.** Otherwise the refusal stays unlocated: it is reported
   against the module, with no position (§5.4).

**Which keys step 1 finds.** A declaration's name, so a `defn` with its
overload arms, a `deftrait`, a `deftype`, and a product type's sole
constructor, which shares the type's key. A `defmacro` and its clauses go
through the checkpoint (§5.2). Not found, by MC-1's statement of
`definition`: a sum type's constructors, field accessors, impl methods and
minted instances. In a one-form attempt step 2 places them; in a file they
are module-level. That is row MC-1's asserted residual.

**Why not a forward read for generated keys.** On the publication paths the
staged entry exists and its `CallableOrigin` or `template_owner()` reaches a
written key by typed reads. On the check path the mint failed before the
entry was installed, and only a typecheck that located its own refusals would
reach the cause, which row MC-1 declines. A forward read on one path would be
a second way to locate one refusal.
*Potential extension*, triggered by a module-level capacity refusal reported
from a file in practice: return to `arch` for the typecheck span or a typed
owner in `GotExhausted`.

### 5.4 From the binary to the user

- **The module's file.** `locate_in_own_file` (`worker.rs`), whose work moves
  to the scheduler's failure write under §17.3, attaches the
  failing module's file to a capacity refusal, located or not. Its condition
  that the span be real does not apply: a module-level refusal still belongs
  to the module's file, and without the file a dependency's refusal would be
  reported in the entry.
- **A waiter's wrap.** `wrapped_message` (`scheduler.rs`) gives the
  exhaustion's own rendering, as it does for a platform error, so an
  importer's failure never re-categorises it. `ModuleFailed` already carries
  the dependency's span and file.
- **Re-anchoring elsewhere.** `rebuild_error_with` (`process_form.rs`) gains
  an explicit arm: relocating a capacity refusal keeps the exhaustion and
  appends no provenance. Only `publish_defmacro`'s re-anchor of a
  macro-written `defmacro` can reach it, and it moves the refusal to the
  authored call.
- **Batch presentation.** A located refusal is formatted as every located
  error is. A module-level refusal takes the position-free shape of the
  missing-`main` refusal: the module's file, the category and the rendering,
  with no line or column.
- **REPL presentation.** The REPL prints the variant's rendering, which
  `arch` fixes in the types step (§13).

### 5.5 Wording

The message's unit follows `spec`'s framing of the cap: the table counts
slots, not definitions
([architecture review §2.2](../../sprints/s130-architecture-review.md#22-act-1128-the-module-definition-cap)).
Its text is `GotExhausted`'s rendering and the variant's, which
`cranelisp-types` owns and `arch` fixes once S130-Q1 is ruled. The binary
adds only the batch prefix.

### 5.6 Evidence for `qa` to allocate

Fixtures are sized from `GOT_TABLE_SIZE`, not from a literal, so a size
ruling does not move them. "The first definition past the capacity" is the
first whose mint fails: with `k` free slots, the `k + 1`-th slot-holding
definition in the order typecheck settles them. For a file of plain `defn`s
that is source order; a cell that sees another line has found a typecheck
order question, not a binary one.

Module cells, at the conversion and the locator:

1. **Fold.** `CheckError::ModuleCapacity` becomes
   `CranelispError::ModuleCapacity` with the exhaustion intact. *Negative:*
   it is not `TypeError`, and its rendering has no "type error".
2. **Publication sites.** A staging past a full live table, through
   `plan_staging_commit` and through `commit_staging_to_live`, yields the
   capacity variant naming the staged key. *Negative:* not `ModuleError`.
   The generation's site needs a module whose claims grow after planning;
   `qa` decides whether that fixture earns its cost.
3. **By key.** An attempt with several authored definitions and an
   exhaustion naming the second is located at the second's span.
   *Negative:* the same symbol in another module's exhaustion is not
   matched, and falls to step 3.
4. **Macro-produced definition.** A definition a macro call produced is
   located at the call, and the rendering has no "in expansion of".
5. **One authored form.** An unmatched key, such as an instance key, in a
   one-form attempt is located at that form.
6. **Module-level.** An unmatched key in a multi-form attempt stays
   unlocated. *Negative:* it is not at the first form, and does not pass
   through `reanchor_finalize_error`.
7. **File.** A dependency's capacity refusal, located and unlocated, carries
   the dependency's file.
8. **Wrap.** A waiter on a dependency that failed for capacity reports the
   exhaustion's rendering, not a type error.
9. **Macro checkpoint.** An exhaustion in the checkpoint's installs is the
   capacity variant at the `defmacro`'s form, not "invalid macro clause".
   *Revised 2026-12-15 on Wave 3c's report:* the row as built reaches the
   refusal through the planning publication and the one-authored-form rule,
   so removing `checkpoint_capacity` (`src/process_form/macro_clause.rs`)
   leaves it green. The conversion is **not dead**: the checkpoint's own
   installs go to a fresh table, which runs out only for a macro whose
   clauses and retained instances outnumber the capacity, and without the
   conversion that refusal reads "invalid macro clause". The row changes,
   not the design: (a) the existing row is kept and named for what it
   proves, the publication route located at the `defmacro`; (b) a new row
   drives the install route alone, giving the checkpoint's installs a
   staging table already at capacity through the test hook
   (`exhaustion_for_test`, `src/worker.rs`), and expects the capacity
   variant at the `defmacro`'s span. Detection proof: with
   `checkpoint_capacity` removed, row (b) reads "invalid macro clause" and
   fails; row (a) stays green.

End-to-end, the two S127 §19.19 cells: `--run` on a file one definition past
the capacity, and the REPL importing it. Each observes the capacity read from
the constant, the line of the first definition past it in that file, no
"type error" and no "in expansion of". An entered definition at the REPL
past a full table is located at the entered form; `qa` decides whether that
leg earns a cell.

**Residual, asserted.** A file whose failing key is generated (a sum
constructor, an accessor, an impl method or an instance) is reported
module-level. The two cells do not reach it. *Falsifier:* a capacity refusal
from a file reported at line 1, at the file's first form, or "in expansion
of". `qa` decides whether a cell is owed; its expected presentation waits on
`spec` (§13).

## 6. The library moves: `Result` and `race` (ACT-1117, ACT-1112)

### 6.1 `Result` leaves `primitives`

- **The bootstrap stops seeding it** (the former `register_result_type` in the bootstrap,
  step 4c). The stale citation of test discovery's ruling 1 leaves with it.
- **No binary reader of the type exists.** A search of `src/` outside tests
  on 2026-12-13 found only the seed and its own bootstrap rows.
- **Bootstrap rows.** The `Result` seed row inverts: `primitives` holds no
  `Result`. `bootstrap_mounts_no_catch_runtime_error` takes a type that stays
  seeded, such as `Option`, as its control.
- **What users see.** A `Result` value renders as its type's case like any
  library sum type ([sum-type words](sum-type-words.md)), under the
  library's module path in place of `primitives/Result`. The `/search`
  seeded list is derived from the mounted modules and loses it with no
  change.

### 6.2 `race` becomes a library definition

- **The bootstrap stops seeding `race`** (`register_combinators`); `select`,
  `sleep`, `bind` and `pure` are unchanged. The generic uniform-body roster
  row loses `primitives/race`.
- **The IO-scheduling pass needs no change.** It reads only `sleep`'s
  identity
  ([bind-chain analysis](bind-chain-analysis.md) §3.1). A library `race`
  call is an ordinary call, as a `select` call is in that position today.
- **The equivalence measurement is `qa`'s** and precedes the build: tie
  order, a panicking branch and cancellation timing.

### 6.3 Order and cache

- **Each move lands with its library definition in one wave.** Between the
  seed's removal and the definition, the library's re-export of `Result`
  breaks. For `race`, a seeded and a library `race` must never both be in
  scope.
- **`CACHE_SCHEMA_VERSION` steps once** if both moves land in one wave
  (architecture review §4). The constant is the backend's; that wave's
  dispatch names the one-line edit.
- **At landing,** [bind-chain analysis](bind-chain-analysis.md) §3.7's list of
  host-promised installs and [int §16.0](int.md#160-open-binaryint-obligations-verified-against-source-2026-09-21)'s
  ACT-1063 note lose `race`.

## 7. A rebuilt platform invalidates its importers (ACT-1139)

**Built in S130 Wave 3c.** `rebuilt_platform_with_reordered_effects_rebuilds_its_importer_run`
(`tests/cache.rs`, cell P1) measures it, and
`rebuilt_platform_with_identical_interface_keeps_its_importer_cached` is its
negative leg. Built narrower than §7.1 in one point, stated there.

The rule, the fault and why the layout-hash gate does not cover it are in
[int §7.6.6](int.md#766-platform-members-act-1139). Read in source on
2026-12-13: an importer calls a platform effect at a slot baked into its
object (`crates/cranelisp-backend/src/compiler/apply.rs`, the GOT-indirect
arm); `is_compiler_owned` (`src/cache/dependency_record.rs`) drops every
`platform.` target from the record; only a dependency reaches
`try_cache_hit_load`; and the gate's roots are the staged table's
signatures (`src/process_form/platform.rs`). Of the two outcomes ACT-1139
allows, only this one is available: a design statement that the gate covers
the restore path would be false.

### 7.1 The mechanism

- **Key at staging.** `stage_platform` (`src/platform.rs`) computes the
  interface key from the sequence it already builds: each effect's
  `PlatformFnSpec` with its slot. `PlatformFnSpec` is the one per-effect
  input `install_platform_fn` takes, so the key covers everything staged.
  The fingerprint destructures it without `..`. The same step computes the
  platform's signature modules with the one existing enumeration
  (`referenced_sig_modules`). The staged platform carries both.
- **Published with the table.** `StagedPlatform::retain` publishes the key and
  the module set in a session-wide map keyed by the platform module, in the
  same step as the table. A refused load publishes nothing. An accepted
  reload replaces both together.
- **The record keeps platform targets.** The record builder's edges set aside
  each `platform.` target, before the compiler-owned filter drops it.
  *As built, narrower than designed:* the design recognised a platform by the
  session's map, and the source by the name's prefix
  ([int §7.6.6](int.md#766-platform-members-act-1139), *As built*). Every other construction of the edge sets drops it as
  today: the reload edges, the ancestors, the restore walk, the publication
  cycle walk, the covered set and `begin` discovery. A platform module has
  no file, no ancestor and no reload.
- **Builder.** A platform member is keyed by its published key, in a form
  disjoint from `<hash>+slots:<hash>`. Its signature modules join the
  pending walk as source members. It contributes no table edges. A target
  with no published key makes the record unsettled.
- **Current key.** `ModuleSources` reads the same map. `current_key` answers
  a member the session holds a platform for from the map, before any file
  resolution. A recorded platform member with no published platform falls
  to the file path, which gives a source-form key or none. Either is a miss.
- **`CACHE_SCHEMA_VERSION` steps once** in the same change-set, from
  whatever it is at landing (44 at the checkpoint). Without the step, a
  record written before the change names no platform and validates once more
  against a rebuilt library. The constant is the backend's; the wave's
  dispatch names the one-line edit (architecture review §4).
- **Cost.** One fingerprint per platform load. Validation reads a map and
  opens no file or library. A platform change confined to a docstring or a
  parameter name also invalidates its importers. That is accepted, so that
  no staged fact has to be classified as one an importer cannot embed.

### 7.2 Evidence

- **The red-first cell.** The entry declares `(platform p)` and imports a
  non-entry module `a`; `a` calls `p`'s first effect. `p` has two effects
  with one signature and distinguishable results. A cold run caches `a`.
  The library is then replaced by a build with the two effects swapped in
  declaration order. No `.cl` file changes, and the schema does not change,
  so the gate passes. Warm `--run`:
  - required: `CRANELISP_MODULE_TRACE` shows no cache hit for `a`, and the
    result equals `--run --no-cache`;
  - before the change: a hit for `a`, and the second effect's result.

  How the second build is produced is `test`'s choice. If a rebuild inside
  the suite costs too much, a copy of the library with one staged fact
  patched at equal byte length can stand in, as S128 §13.1 patched the hash
  header ([S128 evidence delta](../../tests/plan/s128-evidence-delta.md#131-the-lead)).
  It discriminates hit from miss, but not the wrong call.
- **The negative leg.** A library with an identical interface keeps `a` a
  hit, whether it is rebuilt or the same file copied again. Two consecutive
  warm runs both hit, which shows the key is stable across processes.
- **Module rows.** `src/cache/dependency_record/tests.rs`:
  - a record naming a platform member validates against the same published
    key;
  - it misses against a key that differs in slot order, in signature text or
    in scheduling class, and when no platform is published;
  - the builder records the platform member and its signature module, and a
    record whose platform is not published is unsettled.

  `src/platform.rs`: a refused load publishes no key, and an accepted reload
  replaces it.
- **Modes.** Every mode goes through the one validity query. Whether a REPL
  warm-start leg adds anything is `qa`'s call.

### 7.3 The measurement

- **An entry that imports `a` before its `platform` form** does not build
  cold (`qa`,
  [S130 evidence delta §3.1](../../tests/plan/s130-evidence-delta.md#31-act-1139-a-rebuilt-platform-does-not-invalidate-the-cache)).
  The rule costs no warm miss there.

### 7.4 Follow-up: a platform is recognised by the session (PX1)

**Withdrawn 2026-12-16; not to be built.** It asked the session, not the
name, whether `platform.x` is a platform, because a source module could have
that path. The user then ruled that "platform is an illegal name for a module"
(Q-0065), and §19 refuses every such source module. Each program that gave
this section a wrong result needs one:

- a reader through a macro restored stale;
- a save that did not reload, or refuse, a reader by qualified name;
- a source module `platform.x` beside the loaded platform `x`, which ended
  in SIGSEGV, in an internal cache error on the second run, or in a hang.

**Why the prefix test is now right.** A table whose path begins `platform.`
has one producer left, `StagedPlatform::retain`. A source module needs a file
from `resolve_module_file`, which answers none for such a path (§19.1). So in
`is_compiler_owned` and `is_platform` the prefix names the platform namespace
the language reserves, and privileges no module by its name
([Principle 19](../arch/principles/19-no-module-privileged-by-name.md)). Both
functions stay as they are. *Falsifier:* a table at a `platform.` path with
no published interface.

### 7.5 Row GS-1: the binary's sites

**Built in S130 Wave 3f.** `arch` approved
[row GS-1](../arch/interfaces.md#a-table-names-its-own-got-symbol-row-gs-1) on
2026-12-16: a table answers its own GOT symbol, and
`got_data_symbol_name` is gone. The binary's step followed the types,
primitives and backend steps.

With §19 in place no source module lies under `platform.`. The row still
separates a root module's escaped name from a platform's export: `platform-x`
escaped to `platform_hx`, the symbol of a platform named `hx`.

| Site | Change |
|---|---|
| `load_platform_dll` (`src/platform.rs`) | The name it looks the slab up by is kept on `LoadedPlatform` beside `got_base`, as a `LinkerSymbol`. It is the only place in the binary that spells a platform's symbol |
| `StagedPlatform::retain` (`src/platform.rs`) | Passes that symbol to `GotTable::with_static_backing` with the slab. It does not spell the name again |
| `session_linker` (`src/worker.rs`) | Registers `table.got_data_symbol()` for each table, with that table's base |
| `generate_main_alias_object` (`src/exe.rs`) | Takes the entry table's symbol in place of the module path. Its one caller, the link step in `src/session_v4/lifecycle.rs`, reads it from the entry's table, where it reads `main`'s slot |

A staged table answers its path's escape until `retain` gives it the slab.
Nothing reads the symbol in between: the layout-hash gate reads signatures
only.

**Module rows** (`dev`).

1. A retained platform's table answers the symbol its library exports, for a
   name with a hyphen too (`test-capture`), and its base is the library's
   slab.
2. `session_linker` over a source table `platform-x` and a static-backed
   table of a platform `hx` holds two symbols, each with its own table's base.
   `session_linker_holds_every_symbol_group` builds its platform fixture over
   a static slab, as production does, and expects that slab's symbol.
3. The alias object imports exactly the symbol it is given, and the link
   step's symbol equals the one the entry's object defines, for an entry
   named `platform_x`. That path's symbol changes with the new escape.

**Detection proofs.** Building the platform's table with a runtime backing
fails row 1. Spelling the symbol from the path by the old rule in
`session_linker` fails row 2. Doing so in the alias fails row 3.

**End to end, for `qa`.** A linked entry `platform_x.cl` starts (cell GS2).

**Grade.** *Structural:* the path-taking function is gone, so no site can
decide from a path that a module is a platform. +0 public API in the binary.

## 8. The codegen subject (row CE-1, FIXME 0915)

**Required** (`repl/spec/05-error-presentation.md` §5.5): a codegen failure
names its subject as the user would write it. Today the rendered noun is
`__expr` or an instance key.

**The rule** is [int §9.1](int.md#91-the-compiler-stage-subject-is-presented-never-carried--ruling-s119-fixme-0915-item-4):
one conversion in the binary, taking the error and the tables the failed
compile ran against, presents the subject by the error's own typed target.
`arch` approved the public half as row CE-1 and amended it in Phase 3
([S130 review §3.4](../../sprints/s130-architecture-review.md#34-row-ce-1-the-codegen-subject)).

**Not built in S130; the design is retained.** The user carried FIXME 0915
on 2026-12-13 (Q-0007 B;
[FIXME 0915 §Where this stands](../arch/fixmes/0915-codegen-diagnostic-exposes-mangled-doubled-internal-subjects.md#where-this-stands-carried-not-built-in-s130-user-ruling-2026-12-13)).
Its trigger, a user-visible codegen message whose subject is `__expr` or a
compiled instance's key, schedules the build, in the order below. Until
then that message is the falsifier.

### 8.1 The mechanism

- **One change-set, backend step first.** The backend loses `From`,
  `Display` and `Error` and stores the `CallableTarget` in `CodegenFailed`
  (row CE-1). The binary's six sites then stop compiling; that broken build
  is the checklist, and the removal is what makes skipping the projection
  uncompilable ([Principle 18](../arch/principles/18-enforce-invariants-structurally.md)).
- **The conversion** is a crate-private function beside the worker's
  codegen calls. It takes a `CompilationError` and the symbol-table map,
  returns a `CranelispError::CodegenError`, and holds the four presentation
  cases of int §9.1 statement 1. Its one table read is the target's owner
  module's table, `callable_target` on the error's own target, then
  `template_owner()`, a link recorded when the instance was minted
  ([Principle 24](../arch/principles/24-resolve-once.md)). It writes Rule 3's sentence over the presented subject
  and puts the error's location in the result, so the one located prefix is
  the `CodegenError`'s own rendering (Rule 1).
- **Which tables each site passes**, read at `cacc2f7a`. Each is the map its
  compile ran against, which condition 2 requires:

  | Site | Tables |
  |---|---|
  | `worker::compile_and_publish_prepared` (inside its compile closure) | the prepared turn's staged tables |
  | `trace_recompile::compile_from_view` | the drain's view |
  | `session_v4/nice_worker::emit_object` | the session's live tables; the stop cause is the converted error's rendering |
  | `exe::write_release_object`, `platform/releases::register_releases` | the tables passed in; only `ModuleFailed` reaches them, and each replaces the location with the `platform` form's span as today |
  | `worker::inline_jit_codegen_for_names` (test-only) | `tc_modules` |

- **The wrapper is recognised by identity.** The binary builds the
  entered form's binding under `SYNTHETIC_EXPR_WRAPPER` and compares the
  target's owner symbol with that constant. Nothing parses a key or label.
- **Statement 3's secondary.** For an instance, the conversion appends the
  instance's own table key under a label. An arm or clause gets none; its
  owner and the location identify it.
- **Rows that move.** `worker/tests.rs`'s attributed-`CodegenFailed` row
  reads `target` in place of `module` and `symbol`, and calls the conversion
  in place of `into()`.

### 8.2 Evidence for `qa` to allocate

Module cells at the conversion reach every case without a public trigger.
Each fixture builds a `CompilationError` and a table, or reaches one through
production `compile_to_module`.

1. **Wrapper.** An `__expr` binding target renders "this expression" and no
   `__expr`; its location is kept.
2. **Instance.** A binding target whose entry has a recorded
   `minted_from` renders the template's owner as the headline, with the
   instance key only as the labelled secondary.
3. **No parse (negative).** A binding whose key has an instance key's
   readable shape but whose entry has no recorded link renders as itself.
   A parsing projection would render a template; the keyed read does not.
4. **Missing entry (negative).** A target absent from the tables renders its
   own owner, with no error and no lookup by name.
5. **Arm and clause.** An overload arm and a macro clause render their
   owning declaration; neither generated label appears.
6. **Staged tables.** An instance minted only in a failing turn's staged
   tables renders as its template. A conversion that read the live tables
   would fall back to the key (cell 4's outcome), so this cell discriminates
   condition 2.
7. **One prefix.** The converted error renders one `codegen error at`,
   at the backend's location; the subject appears once and the module as a
   separate noun.
8. **Module failure and release sites.** `ModuleFailed` renders its module
   only, and a release site's result is located at the `platform` form.
9. **Object pass.** The `.o` stop cause carries the presented subject, not
   the key.

The e2e §5.5 frame guard rides a public trigger if `qa` finds one (review
§6, item 2). The structural half, a site that skips the conversion not
compiling, needs no cell: removing `Display` and `From` is its proof.

## 9. The impl-fixed trait variable: the binary's part (row IV-1)

**Required.** REPL §1.4 and language §7.10.2 fix the displayed lines of an
impl-fixed bound and require them to paste back; REPL §1.4 and language
§7.10.1 require trait introspection to keep the binder distinction; REPL
§18.1–§18.3 compare a callable's language type, constraints included.
Acceptance: `tests/s127_impl_fixed.rs`, `impl_fixed_display_pasteable` and
`impl_fixed_declaration_accepted`.

**What the binary receives** ([row IV-1](../arch/interfaces.md#the-impl-fixed-trait-variable-row-iv-1)).
A scheme's bounds are `TraitBound { trait_name, binding }`, the binding
present exactly for an `ImplFixed` trait. A trait declaration carries
`TraitHead`. A written bound is a `BoundRef` with its arguments, in
`TypeExpr::Bounds`, `TypeExpr::BoundedVar` and `TraitImpl::type_constraints`.
`check_type_expr` refuses a bound type variable. The binary adds no public
line and builds in the migration after the types, frontend and typecheck
steps ([review §5](../../sprints/s130-architecture-review.md#5-the-order-the-boundaries-impose)).

**Read in source at `cacc2f7a`.** The binary's production code reads no
`TraitDecl::type_params`, builds no `ConstrainedMeta`, calls no
`TraitMethodRecord::new` and reads no `TraitImpl::type_constraints`. Its bound
readers are the scheme display (`display::format_scheme_type`) and the
redefinition comparand (`redefine::LanguageType`); its `TypeExpr` readers are
the reference walk (`process_form::type_expr_mentions`) and the platform
signature normaliser (`platform.rs`); its one type-query reader is
`written_type` (`src/repl/mod.rs`). Every other scheme it builds has an empty
bound map, which compiles unchanged.

### 9.1 The displayed type

`display::format_scheme_type` stays the one funnel from a scheme to its
displayed type
([multi-signature introspection §2.4](multi-sig-introspection.md#24-constraints)).
Bare lookup, `/sig`, `/info`, `/list`, the definition line, each arm of a
multi-signature definition, a trait method's line and the guard's
type-change refusal all read it, so each gains the binding with no change of
its own.

- **A bound's text.** A bound with no binding is `:Trait`, as today. A bound
  with a binding is `:(Trait binding)`, the binding written as any type in the
  line is: qualified names, lettered variables. One variable's bounds are
  ordered by trait name, as today.
- **Placement.** A bound is written on each occurrence of its variable in a
  parameter position, as today. A bound variable with no such occurrence has
  its bounds written at its first printed occurrence instead: in the result,
  in an applied type's arguments, or inside another bound's binding, as
  `(user/Opt :user/Disp a)`. Today that bound is not written at all, which
  `qa` grades a display defect
  ([S130 evidence delta §3.9](../../tests/plan/s130-evidence-delta.md#39-a-bound-on-a-variable-that-is-not-itself-a-parameter-is-not-displayed),
  cell V1),
  and row IV-1 adds a case of it: a bound variable that occurs only in a
  binding. A bound type variable is admitted in each of those positions
  ([row IV-1](../arch/interfaces.md#the-impl-fixed-trait-variable-row-iv-1)),
  so the line still pastes. A *parameter position* is a function
  parameter whose whole type is the variable, at any depth of a function
  type; `nest`'s `(Opt a)` is not one, so V1 is this rule's case. A variable
  with both kinds of occurrence, `(Fn [(Opt a) a] …)`, keeps today's bound
  at `a`; REPL §1.4's "first occurrence" would put it inside `(Opt …)`,
  which is the placement question under *Not decided here*.
- **Letters follow the printed line.** Variables are lettered `a`, `b`, … in
  order of first occurrence reading the line left to right, a bound's
  arguments included. Today's lettering walks the scheme's type only, so a
  variable that occurs only inside a binding would print as `t{id}`. For a
  scheme with no binding the two orders agree, so no current line changes.
- **One layout.** The line is decided once, as a sequence of what it prints:
  for each parameter, its bounds and then its type; then the result; each
  placed bound at the occurrence placement chose. The lettering is derived
  from that layout and the renderer reads both, so no second walk restates
  the order in which the line prints
  ([Principle 07](../arch/principles/07-single-source-of-truth.md)). The
  renderer therefore walks applied types itself where a bound is placed
  inside one, rather than handing the whole applied type to the shared
  `render_type`.
- **Two open choices, one predicate each.** Each `spec` answer changes its
  predicate and nothing else; the lettering follows the layout.
  - *Elide this binding* (Q-0005). Under answer A it never holds. Under
    answer B it holds for a binding that is a bare variable printed nowhere
    else in the line and carrying no bound of its own; the bound is then
    written bare.
  - *Place a bound at a constructor variable* (Q-0016). A constructor
    variable's first occurrence is an application's head, which has no
    spelling and no grammar. Under answer A the bound is written at that
    head, `(:user/Functor c a)`; under answer B it is not written.

| Scheme | Line (the trait in `user`) |
|---|---|
| `∀σ. {σ: Lookup(Int)} => (Fn [σ] Bool)` | `:(Fn [:(user/Lookup primitives/Int) a] primitives/Bool)` |
| `∀ασ. {σ: Lookup(α)} => (Fn [α σ] Bool)` | `:(Fn [a :(user/Lookup a) b] primitives/Bool)` |
| `∀ασ. {σ: Lookup(α)} => (Fn [σ α] Bool)` | `:(Fn [:(user/Lookup a) b a] primitives/Bool)` |
| `∀βσ. {σ: Lookup(β)} => (Fn [σ] Bool)`, answer A | `:(Fn [:(user/Lookup a) b] primitives/Bool)` |
| the same, answer B | `:(Fn [:user/Lookup a] primitives/Bool)` |
| `∀α. {α: Disp} => (Fn [(Opt α)] Int)` | `:(Fn [(user/Opt :user/Disp a)] primitives/Int)` |

- **Pasting.** Each line parses once the frontend builds `BoundedVar`
  (Q-0013). An annotated name whose type stays polymorphic still reaches the
  ambiguity refusal; that is not display, and `qa` attributes it
  ([review §3.1](../../sprints/s130-architecture-review.md#31-row-iv-1-the-impl-fixed-trait-variable),
  item 4 of the checkpoint list).
- **Not decided here.** Whether a bound repeats at every parameter
  occurrence or is written once, at the first (REPL §1.4's example
  `:(Fn [:num.num/Num a :a] a)` is under `spec`'s review). Placement is one
  rule of the layout, so either reading is local to it.

### 9.2 The trait's head in its line

The trait line is built once, by the trait display, at the trait's home
module, from the declaration it already reads there; the definition line and
bare lookup share it. With row IV-1 it also reads that declaration's head.

- A `Plain` head adds nothing: `:user/Display ; deftrait - Format as string`
  is unchanged, as are REPL §4.1.4's examples and every current cell.
- Any other head follows the classification as declared:
  `:user/Lookup ; deftrait (Lookup [a])` and
  `:user/Functor ; deftrait (Functor f)`. A docstring follows the head.
- The head is metadata, not the annotation: a trait is not a type, and
  `:(user/Lookup [a])` would read as an applied type. Inside the head the
  trait's name is written bare and the binder as declared, as a `deftrait`
  head is written.

This spelling is the binary's proposal; `spec` records one in REPL §4.1.4 on
the user's word. `impl_fixed_declaration_accepted` requires only
`(Lookup [a])` in the output.

### 9.3 `.cl` regeneration: no new rule

Regeneration writes each definition's authored form: its verbatim source
slice, or the recorded `Sexp` rendered as written
([session persistence §2.4](session-persistence.md#24-authored-form-records)). It reconstructs no
declaration from a record. A head `(Lookup [a])` is a list holding a bracket;
an applied bound `:(Lookup primitives/Int) s` and a bound type variable
`:(user/Lookup a) b` are each a `Sexp::Annotated` node, which renders as
`:annotation subject`. The three heads, an applied bound and a bound type
variable therefore regenerate as written, with no `src/` change. The risk is
regression in the renderer, which §9.7's round-trip cell observes.

### 9.4 The redefinition comparand

**Rule** ([session transaction §2.2](session-transaction.md#22-the-comparand)):
two schemes have one language type exactly when a single renaming of
variables makes them equal, bindings included.

- **The canonical walk** numbers variables by first occurrence in the type,
  then continues into bindings: for each numbered variable in number order,
  its bounds by trait name, each binding walked in turn. A binding may number
  a new variable, which is visited in its turn. A variable's bounds compare
  as (trait, canonical binding) pairs.
- A quantified variable the walk does not reach compares by its sorted
  bounds, and an unreached variable inside one of them compares as unreached.
  That is today's treatment of an unused constrained variable, and no
  stricter.
- **Consequences.** A body-only change keeps the binding and stays
  `AbiPreserving`. A change from `:(Lookup Int)` to `:(Lookup String)` is a
  language-type change: refused when a dependent blocks it, otherwise
  `AbiChanging` (session transaction §2.1, §3). The refusal prints both lines
  through §9.1.
- **An impl's binding** is judged by typecheck before anything publishes
  ([traits §3.3.2](../typecheck/traits.md#332-determination-at-the-impl)).
  Session transaction §2.5 is unchanged: a conforming re-`impl` keeps each
  method's language type and its binding.
- **The binder.** The binary compares no trait interface. A same-name
  `deftrait` in a turn meets typecheck's identity probe
  ([traits §2](../typecheck/traits.md#2-trait-declaration) step 1; §3.3.1,
  *Identity*); the binary's guard checks a trait's declaration class and
  visibility only, and a rebuild may change a trait's interface
  ([session transaction §7.3.1](session-transaction.md#731-the-whole-file-rebuild)).
  So a head's binder has no binary comparison site; §13 returns the handoff.

### 9.5 The reference walk

**Rule** ([int §6.3.1](int.md#631-locating-a-gap-at-its-reference-site)):
the walk offers every type reference the program wrote, including one inside
a bound's arguments. A trait reference raises no gap and is still not
offered.

- `type_expr_mentions` visits each `BoundRef`'s arguments for `Bounds` and
  for `BoundedVar`. Its match stays exhaustive with no wildcard arm, so a
  further `TypeExpr` variant fails to compile until the walk decides it.
- An `impl` is located at its form when its target or one of its
  `type_constraints` arguments matches, before its methods are searched.
- `platform.rs`'s two walks keep their wildcard arms. They pass a bound type
  variable through unchanged, and `check_type_expr` refuses it by name, so a
  platform signature carries no bound.

### 9.6 The type-query reader

`written_type` returns `None` for a type that holds a bound, because
`check_type_expr` refuses one; its code does not change, and its comment
states the case. Its one production reader is `/search`'s scheme axis, which
then searches by name, as it does today for a type that does not parse. The
`code_facts` tests pass concrete types.

- *Potential extension:* matching a scheme query that holds a bound.
  *Trigger:* `spec` states how the scheme axis treats a bound
  ([REPL §17.19.1](../../repl/spec/17a-agent-language-awareness.md#17191-the-command-shape--search-query)).

### 9.7 Evidence for `qa` to allocate

Module cells:

1. **Display.** The lines of §9.1's table, from schemes built with arbitrary
   variable ids, and a bound variable that occurs only inside a binding.
   *Negative:* no line contains `t` followed by a number; a scheme whose bound
   variables all occur in a parameter position, with no binding, renders as
   it does before the change.
2. **The two predicates.** Q-0005's and Q-0016's ruled answers; each other
   answer's line is its negative leg.
3. **Trait line.** Each of the three heads. *Negative:* a `Plain` trait's line
   is byte-identical to today's.
4. **Comparand.** Two schemes equal up to renaming, with different ids and a
   binding-only variable, compare equal. *Negative:* bindings `Int` and
   `String` differ; a bare bound and a bound with a binding variable differ.
5. **Walk.** A missing qualified type inside a parameter bound's argument,
   inside a `BoundedVar` in an annotation, and inside an `impl` target's bound
   is each located at its form. *Negative:* a trait spelled like the missing
   member is not matched.
6. **Type query.** A type holding a bound gives `None`; the same type with
   the bound removed gives its `Type`.

End to end:

7. **Round trip.** A REPL session declares the three heads, `has-zero-explicit?`,
   `member?` and a definition with a value-position annotation holding a bound
   type variable, then restarts on the regenerated file. Each display line is
   identical across the restart, and the file holds each form as written.
8. **Redefinition.** A callable bounded `:(Lookup primitives/Int)` with a
   dependent is refused when redefined at `:(Lookup primitives/String)`,
   naming both lines. *Control:* a body-only change is accepted.

### 9.8 For `dev`: the compile breaks

- **Production:** the display funnel (§9.1), the trait display (§9.2), the
  comparand (§9.4) and the reference walk (§9.5).
- **Fixtures building a trait declaration** (`head: TraitHead::Plain`):
  `src/repl/format_type.rs`, `src/repl/mod.rs`, `src/save.rs`,
  `src/worker/tests.rs` and `src/imports/tests.rs`.
- **Fixtures building a non-empty bound map:** `src/display.rs` tests,
  `src/redefine.rs` tests and `src/repl/format_type.rs`.
- **Unchanged:** the `WrittenTraitImpl::new` callers, every empty bound map,
  `platform.rs`, the macro clause and `.cl` regeneration.

## 10. A retired slot lasts for its table (row TS-1)

**Decided** by the user on 2026-12-13, "build now"
([S130 plan](../../sprints/archive/sprint-130.md), user decisions on the capacity floor).
Row TS-1 is `arch`'s: `retired_slots` is not persisted, and
`CACHE_SCHEMA_VERSION` steps once. `arch` measured it with that attribute on a
probe binary
([review §2.2](../../sprints/s130-architecture-review.md#22-act-1128-the-module-definition-cap)).
The binary changes no production line; this section states its consequences.

**Rule** ([session transaction §7.2, §7.5, §8](session-transaction.md#75-got-exhaustion)).
A retirement protects the code of the table that recorded it and lasts as
long as that table. A table decoded from `.meta.json` holds none. A restart
therefore returns the capacity a session's type-changing redefinitions used,
as a save does; inside one session a retired slot is still never reissued.

### 10.1 The entry preload

- `preload_entry_slot_assignments` and `release_bodies_the_recompile_restages`
  do not change. The persisted table still holds each minted instance and the
  expression wrapper with their slots, and the recompile mints them again, so
  the release is still owed.
- The decoded table holds no retirement, so session transaction §8.2's
  "existing tombstones are kept" leaves. A restarted entry's capacity is
  `GOT_TABLE_SIZE` less its persisted claims; no earlier session's history
  counts.
- The next mint may take any index no claim holds, a formerly retired one
  included. `arch` measured slot 0 taken after a restart.

### 10.2 Why reissue is safe in the binary

A retired index may be reissued only where no code that embeds it can still
run against the same GOT.

- **This process.** Every decoded table brings the fresh GOT that
  deserialization creates: the entry preload and a dependency's cache restore
  both install a decoded table, and neither keeps a live table's GOT. The
  only replacement that keeps a GOT, the rebuild's displacement
  ([session transaction §7.3.1](session-transaction.md#731-the-whole-file-rebuild)),
  installs a fresh empty table, never a decoded one.
- **Other modules' cached objects.** An importer's record is keyed by each
  dependency's written slot layout, so an object that embeds an index its
  dependency has since moved is a miss (review §2.2, *Why that holds*).
- **The module's own object** is written with its metadata, by one compile.
- **Inside a session** nothing reads a retirement back from disk. The nice
  worker writes `.meta.json` without the live table's retirements, and cache
  validation reads only the written slot layout
  (`cache::dependency_record::AuthoredSlotLayout`), which has none.

*Grade: asserted with named falsifiers.* A binary path that installs a decoded
table while keeping a live table's GOT; or `arch`'s, a cached object that
relocates against a module's table at an index the table has since reissued.

### 10.3 Cells that change

Searched at `cacc2f7a` for every `retired_slots` and `retire_abi_changing`
use in `src/`, `tests/` and the crates. **No committed cell asserts a
retirement restored from disk**, so none turns red.

- `session_v4::lifecycle`'s `PersistedSlots` keeps a `retired` leg that is
  empty on every launch already (a batch launch retires nothing). Under TS-1
  it is vacuous; `dev` removes it or replaces it with cell 1 below.
- `cranelisp-types`' publication-atomicity tests compare a whole table's
  serialised form before and after a refused publication. With the field
  skipped, that comparison no longer sees a retirement; those that do not
  also compare `retired_slots` directly lose that observation (§13).
- `repeated_rebuilds_reuse_got_slots_while_increments_retire_theirs` and the
  `worker` retirement tests are in-session and unchanged.

### 10.4 Evidence for `qa` to allocate

1. **Preload, module cell** (the `src/` half of the module row T1 leaves to
   `dev`). A session retires a slot by a type-changing
   redefinition of the entry and its object is written; the next session's
   preload installs a table with no retirement, every written definition at
   its persisted slot. *Negative:* inside the first session the retired index
   is not reissued.
2. **Capacity across a restart, end to end, red first.** Allocated as
   [cell T1](../../tests/plan/s130-evidence-delta.md#612-condition-83-c-restart-returns-capacity-row-ts-1-and-the-entered-definition).
   One leg is not in it: `--run` and `--link` of the regenerated file after
   the session (`--link` is unmeasured); `qa` decides whether it earns a leg.
3. **A stale importer is a miss, end to end.** `arch`'s probe: an importer
   cached against a callable that a later session changed and retired, loaded
   after a restart that reissued the index, returns the new value. This is
   §10.2's falsifier made executable; without it the grade stays asserted.

## 11. A `begin` stops at its first failed member (ruling 8)

**Required.** Language
[§5.13.2](../../spec/05-definitions.md#5132-repl-input-boundary-and-begin-clusters),
second paragraph, kept by ruling 8
([S130-Q6](../../spec/appendix-d-open-questions.md#s130-q6-does-every-per-member-failure-stop-later-begin-members)):
the members before a failed member stay in effect and the members after it
are not processed, whatever the failure kind. A failed non-macro cluster
still publishes nothing. Acceptance:
[S130 evidence delta §3.12 and §6.10](../../tests/plan/s130-evidence-delta.md#610-condition-81-c-begin-stops-at-failure-ruling-8),
cells S1 and S2 and the re-pointed
`begin_generated_macro_not_visible_before_its_position`; Q-0017 item 1, ruled fix in S130.

### 11.1 What is wrong

Read in source at `cacc2f7a`. A `begin` takes three steps in
`src/eval.rs::process_begin`:

1. **The walk** (`process_form::walk_begin`, load drive §2.3) expands,
   discovers loads and checkpoints each form in source order. A refusal
   here, from a load, an expansion or a checkpoint, ends the walk, so
   nothing after it is processed. This is the stop that works today.
2. **The cluster** of every definition the walk kept is checked, compiled
   and published as one unit.
3. **Each expression** is then checked, compiled and run as its own unit.

A type error is found in step 2 or 3, after two effects of later members
have already happened:

- every `defmacro` the walk reached has published at its checkpoint
  (`form_walk.rs`, `checkpoint` through `publish_defmacro`), including one
  after the failing member: §3.12's first and fourth rows and the
  re-pointed cell, whose `make-m` emits `m` after the refused first member;
- the cluster has published before any expression is checked, so a
  definition after a failing expression is live: the second and third rows.

So `process_begin` decides the stop in three places: the walk's refusal,
the cluster's `?` and each expression's `?`. Only the first is in source
order. `qa`'s provisional locus `src/eval` is confirmed: the decision is
`process_begin`'s, and the early effect is the walk's checkpoint.

### 11.2 One stop, decided before any non-macro effect

- **The stop** is the first refused form in walk order, whichever step
  finds it. It holds the form's position in the walk, its rule and its
  error. The rule is the walk's existing one (load drive §2.3, *A
  refusal*): a definition or checkpoint refuses the cluster, and an
  expression or call refuses its member whole.
- **The turn decides it before anything non-macro publishes.** After the
  walk, the turn prepares without publishing: first the cluster of every
  kept definition, then each expression in source order, each prepared
  together with that cluster. To prepare is to run the cluster driver to
  its prepared commit and drop it, which is the existing discard arm and
  leaves the live tables unchanged
  ([s117 §2.4](s117-conformance-recovery.md#24-where-int-commits-and-discards-a-staging-table-for-row-sh-1)).
  The first refusal is the stop. The walk kept only the forms before its
  own refusal, so a refusal found by preparing is always earlier than the
  walk's and replaces it.
- **The commit reads only the stop.**
  - *No stop:* today's path. The cluster publishes, then each expression
    runs in source order, and the answer is the last expression's.
  - *A cluster stop:* no non-macro definition publishes and no expression
    runs, as today.
  - *A member stop at member `k`:* the definitions of the members before
    `k` are prepared and published as their own cluster, their expressions
    run in source order, then the stop's error is reported. If that cluster
    is refused, because one of its definitions refers to a definition after
    the stop, nothing non-macro publishes, no expression runs, and its
    refusal is reported after the stop's error (the open question above).
  - *In every case,* each checkpoint after the stop's position is withdrawn
    (§11.3), and each checkpoint before it stays.
- **Loads.** No module stays loaded solely for members after the stop:
  loading one is processing that member, which language
  [§5.13.2](../../spec/05-definitions.md#5132-repl-input-boundary-and-begin-clusters)
  forbids with no exception for a load that succeeded ([Appendix D, S130-Q6](../../spec/appendix-d-open-questions.md#s130-q6-does-every-per-member-failure-stop-later-begin-members), the Q-0022
  disposition). A walk refusal discards the loads since its last passing
  settle, as today. A stop found by preparing discards every load made from
  the stop's form onwards, through the same discard (§11.8).
- **Convergence.** Yes. Every failure kind reaches one value, the stop, and
  the commit and the withdrawal read nothing else
  ([Principle 07](../arch/principles/07-single-source-of-truth.md)). The
  three present decision points become one, between the walk and the
  first non-macro publication.
- **Nothing loads while preparing.** A gap met there is the discovery
  defect load drive §2.3 names (*After the walk, nothing loads*), and it
  refuses that unit.
- **Locating a cluster refusal.** The refused form is the kept form whose
  authored span holds the error's location. An emitted form's error is
  re-anchored to its member's call, so it takes the first form of that
  member. An error with no location takes the cluster's first definition.
  Both fallbacks choose the earlier position, which withdraws more.
- **Residual: one error per check.** A cluster check reports one error.
  When two definitions fail, the stop may be the later one, and a
  checkpoint between them stays. *Falsifier:* a `begin` with failing
  definitions in its first and third members and a `defmacro` in its
  second, after which the macro is defined.
- **Residual: codegen.** Preparing stops before code generation. A
  cluster's codegen failure is a cluster stop and is handled exactly. An
  expression's codegen failure after the cluster published leaves the
  definitions after it live. No user-visible codegen failure is known
  ([S130 evidence delta §3.7](../../tests/plan/s130-evidence-delta.md#37-fixme-0915-no-user-visible-trigger-found)).
  *Falsifier:* such a trigger, written as a `begin` member before a
  definition.
- **Cost.** One preparation of the cluster and one per expression, before
  the commit's own. A REPL `begin` holds a few forms.

The stop is decided in `process_begin`. The walk adds each checkpoint's
position and prior state to the turn's record (§3), and the withdrawal is a
step of the turn, after the commit and before the session's persistence
decision.

### 11.3 Withdrawing a checkpoint

The S121 rule that a later form cannot roll back a published checkpoint
([s117 §1.1.2](s117-conformance-recovery.md#112-a-complete-defmacro-is-its-own-publication-checkpoint))
still holds for a failure after the checkpoint. A failure before it, found
after the walk, withdraws it.

- **What the walk records.** For each checkpoint: its position, and the
  macro's state just before it published. That state is *absent*, or the
  prior declaration's `defmacro` form, which the declaration already keeps,
  with its declaration order and its introspection entry. One turn publishes a name at most once, because a second
  same-named `defmacro` in one turn is refused.
- **Order.** Reverse publication order. Each withdrawal then sees the macro
  layer as it stood when its checkpoint published. No checkpoint that stays
  can have used a withdrawn macro, because each one that stays precedes the
  stop in source order.
- **A macro that was absent** is retired by one publication of an empty
  staging table with an absent-key `ChangeAbi` for its name. The types
  surface accepts a macro binding there
  ([s117 §1.1.2](s117-conformance-recovery.md#112-a-complete-defmacro-is-its-own-publication-checkpoint)
  lists it as the second eligible case). The displaced owners enter the
  retention pool before the guard is released
  ([Principle 22](../arch/principles/22-published-pointers-have-retention-owners.md)),
  the slots become tombstones, and the introspection entry and the turn
  record's entry are removed.
- **Written origins need no step** (reconciled 2026-12-15 with the build).
  A written origin is recorded only for a definition read from a module's
  file (`written_origin` in `src/process_form.rs` answers `None` for an
  eval-driven compile), and a `begin` stop is a REPL turn. So a checkpoint
  the turn published recorded none, a retire has none to remove, and a
  bound macro's prior origin, if it came from the file, was never displaced
  and stands for the restore. The types crate has no origin removal, and
  none is needed; no line goes to `arch`. *Falsifier:* a withdrawal from a
  compile that records origins, which only a file compile does and which no
  `begin` stop reaches.
- **A macro that was bound** is restored by checkpointing the prior form
  again, with the prior declaration order, through the
  checkpoint's compile and publication. That is the ordinary redefinition
  path, so shared clause indices keep their slots. The withdrawal does not
  pass through the generated-redefinition guard or the introspection
  writer, which govern authored definitions. The prior introspection entry
  is reinstated from the record.
- **The restore's fidelity is asserted with a falsifier.** The restored
  macro is compiled again. It differs from the displaced one only where its
  clauses expand a macro that has been redefined since the prior compiled.
  *Falsifier:* a macro restored after a stop that expands differently from
  before the `begin`. *Potential extension:* reinstate the displaced
  binding with its retained owners, which needs a types operation from
  `arch`. *Trigger:* that falsifier observed.
- **A restore that fails** is reported after the stop's error, and the new
  macro stays, recorded as the session's macro (`dev`'s row proves it with
  a prior form that cannot compile). The earlier claim that only a defect
  reaches it is **withdrawn** (2026-12-15, on `review`'s reading): capacity
  reaches it with no defect.
  - *The capacity path, real by reading.* In a table at capacity, a `begin`
    that redefines a two-clause macro with one clause publishes the
    redefinition at its checkpoint; the dropped clause's slot is retired,
    and inside a session a retired slot is never reissued (§10). The stop
    then restores the prior two-clause form, whose second clause needs a
    fresh mint, and the table is full: the restore fails with the capacity
    refusal. Nothing else is needed.
  - *It earns its own row* (rows below, 7): the defect-shaped row exercises
    a compile failure and cannot show that a capacity refusal reports as
    one, at the prior's form, after the stop's error, leaving the
    one-clause macro recorded.
  - *Residual, accepted by construction:* after such a stop the session
    holds the turn's one-clause macro, which ruling 8 would withdraw. The
    closure is the potential extension above, reinstating the displaced
    binding with its retained owners, which mints nothing; it needs a types
    operation and goes to `arch` with this case as its trigger. Until then
    it is reported, not silent.
- **What stays.** The table's lookup dependencies are a union that never
  loses a member, so a withdrawn macro's dependencies stay recorded. This
  over-approximates the entry's cache key and costs a revalidation, not a
  wrong answer.
- **No one else observes the window.** Reloads run between turns (load drive
  §2.3, *Site*), so no other compile sees a macro between its checkpoint
  and its withdrawal.
- **Persistence.** The session's persistence decision reads the turn's
  record after the withdrawal (§3,
  [Principle 26](../arch/principles/26-record-from-settled-state.md)). A
  withdrawn macro is absent from the record and from the regenerated file;
  a restored macro keeps its prior entry.

### 11.4 The same order in a single-form turn

Derived from source, not observed. A bare form whose macro output holds a
failing form before a `defmacro`, such as `(mk)` emitting
`(begin (primitives/add-i64 true 1) (defmacro z [] …))`, takes the same
order: the walk checkpoints `z`, then the unit's check fails. Load drive
§2.3 already states that a member's forms after its refused form are not
processed. The record and the withdrawal are the turn's, so they serve
this case unchanged once the unit's check failure is located as in §11.2.
*Trigger:* `qa`'s probe (§11.6, cell S3) is red.

### 11.5 Module tests (`dev`)

1. **The stop.** From recorded walk positions, a walk refusal and
   preparation results: no refusal gives no stop; each step's refusal alone
   gives it; a preparation refusal before a walk refusal wins; the rule is
   the refused form's. *Negative:* an expression's refusal never gives a
   cluster stop, and a definition's never a member stop.
2. **Locating.** A written definition's error locates its form; an emitted
   form's re-anchored error locates the first form of its member; an
   unlocated error locates the first definition.
3. **The withdrawal plan.** From recorded checkpoints and a stop: the
   checkpoints after the stop, in reverse order, each marked retire or
   restore by its prior state. *Negative:* none at or before the stop.
4. **Retire.** On a table fixture, after retiring a macro published in the
   turn: no binding or introspection entry at its name, its written origins
   unchanged (the turn recorded none), its
   slots tombstoned, its owners returned for retention, every other binding
   unchanged. *Negative:* a non-macro binding is never planned.
5. **Restore.** On a fixture with a redefined macro: after the restore, its
   form, clause count, declaration order and introspection entry equal the
   prior's.
6. **Preparation discards.** After a prepared commit is dropped, the live
   table compares equal to before.
7. **A restore refused by capacity.** A table one retirement short of
   capacity holds a two-clause macro; a `begin` redefines it with one clause
   and then fails. The stop's error is reported, then the capacity refusal
   at the prior's form; the one-clause macro stays recorded, and the
   regenerated file holds it. Detection proof: with the restore's
   capacity mapping removed, the refusal reads as a type error or
   "invalid macro clause".

### 11.6 Evidence for `qa` to allocate

S1, S2 and the re-pointed cell are the acceptance and need no change. This
design adds:

- **S3, a probe:** §11.4's single-form input, then `(z)`. Undefined under
  the rule.
- **Redefinition:** `(defmacro m [] (macros/SexpInt 1))`, then
  `(begin (primitives/add-i64 true 1) (defmacro m [] (macros/SexpInt 2)))`,
  then `(m)`: 1. *Control:* without the failing member, 2.
- **A reference across the stop:**
  `(begin (defn f [] (g)) (primitives/add-i64 true 1) (defn g [] 1))`: `f`
  and `g` undefined, and the expression's error reported. Its message line
  waits on the open question.
- **Unchanged success:** `(begin (g) (defn g [] 1))` answers 1. Preparing
  each expression with the whole cluster keeps an expression's reference to
  a later definition.
- **The backing file:** after S1's first input, the regenerated file holds
  `before` and not `after`.
- Whether the two residuals of §11.2 earn cells.

### 11.7 Public API

+0. The withdrawal uses `publish_compiled_staged` with an absent-key
`ChangeAbi`, which the types crate already accepts for a macro binding, and
the checkpoint's existing compile. The record, the stop and the plan are
crate-private.

### 11.8 No load survives from after the stop

The rule is §11.2's *Loads*, from language §5.13.2 ([Appendix D, S130-Q6](../../spec/appendix-d-open-questions.md#s130-q6-does-every-per-member-failure-stop-later-begin-members)).

**Mechanism.** The walk already records a reference point, the set of
loaded modules, at each passing settle (`walk_begin`'s `loaded_before`), and
keeps only the last. It now keeps the reference point at which it entered
each form. On a stop found by preparing, at form `p`, the turn:

1. withdraws the checkpoints after `p` (§11.3), so no published macro names
   a module about to go;
2. commits what precedes `p` (§11.2);
3. discards back to `p`'s reference point through the existing discard of a
   refused code turn: every module registered since then is unloaded,
   deepest first
   ([load drive §2.6](s127-module-load-drive.md#26-unloading-a-module)).

**Why nothing retained loses a module.** The walk settles each form before
it moves on, so every load a form before `p` made, including an
ancestor's, is in `p`'s reference point. What survives the turn is made of
forms before `p`: the prefix cluster and its expressions, and the
checkpoints before `p`. A restored macro's dependencies were loaded before
the turn began. The preparations were dropped unpublished. So the discard's
own precondition (load drive §2.3, *Discard*: nothing published or
installed names the set) holds by the walk's order.

**Cost.**

- `src/` only. Public API +0, no `ABI_VERSION` or `CACHE_SCHEMA_VERSION`
  step, no persisted shape. No new seam: one more reference point kept per
  walked form, and one call of the existing discard. It lands in §11's
  change-set.
- **One residual cost, accepted elsewhere.** A table's lookup-dependency
  set never loses a member, and the walk's macro heads join it. A head
  used only after `p` may then name a module that is no longer loaded. That
  is the state int §7.6.2 already accepts for a restored module's
  lookup-only member: the entry module's next cache entry is deferred and
  dropped, and it rebuilds once in the next session. The prefix cluster's
  publication takes only the heads of forms before `p`, so the residual
  arises only through a withdrawn checkpoint's dependencies.
- **Tests.** One module test for `dev`: the reference point chosen is the
  one at `p`'s entry, and a module first loaded by a form after `p` is in
  the discard set while one loaded before `p` is not. One cell for `qa`:
  `(begin (primitives/add-i64 true 1) (extra/value))` with `extra` not
  loaded before it, after which `extra` is not loaded, observed through a
  load-order effect the spec defines (an impl of `extra`'s that would
  conflict with a later load, language §8.6.7). Its control is the same
  `begin` without the failing member.
- **Fit.** Small beside §11: no new decision point, and the withdrawal
  order is unchanged.

**Not proposed.** Preventing the loads instead, by not discovering a form's
modules until the forms before it are checked, would reintroduce the
forward-reference problem of §11.2. A definition before `p` may refer to one
after it, so the walk cannot know a form is after the stop until the
preparation has run.

## 12. A re-established trait: the binary's part (row RT-1)

**Required.** REPL §18.6: an equivalent same-name `deftrait` updates the
trait's and its methods' documentation, and a default body's replacement
reaches later realisations; existing impls keep their bodies until a
conforming re-`impl`, a reload or a restart. Cells W4, W5 and W6
([S130 evidence delta §3.17](../../tests/plan/s130-evidence-delta.md#317-a-same-name-deftrait-is-compared-by-method-names-and-arities-only)).
[Row RT-1](../arch/interfaces.md#a-re-established-trait-publishes-row-rt-1)
widens the types table's publication collision rule, and typecheck stages
the equivalent declaration on a probe hit in the live table. The binary adds
no production line for it.

### 12.1 The guard and the commit admit it

Read in source at `cacc2f7a`. A staged trait key and its method keys reach
the live table on both of the binary's publication paths, and nothing in
the binary refuses them before the table's rule:

- **The paths.** A REPL turn plans through
  `worker::plan_staging_commit_inner` and publishes the prepared generation
  through `publish_compiled_staged`; a session-less cluster uses
  `commit_staging_to_live` and `publish_staged`. Both go through the types
  crate's one `plan_staged_publication`, whose collision rule RT-1 changes.
- **The redefinition guard** (`redefine::validate_guarded_redefinition`)
  compares declaration class and visibility. A trait's class is `Trait` on
  both sides; an equal visibility passes, and a changed one is refused here
  first with the binary's message, which RT-1's own visibility condition
  repeats. A trait-method record has no declaration class, so the guard
  passes it. Neither is a callable, so no language-type comparison or
  blocking-dependent scan applies.
- **The structural type pass** (`redefine::structural_type_change`) reads
  only a binding with type information, which a trait does not carry.
- **The slot decisions.** A trait record and a trait-method record hold no
  slot, so `classify_redefinition` answers `New`, and neither path supplies
  a `PreserveAbi` or `ChangeAbi` decision for them. RT-1 needs none.
- **The export check** (`refuse_staged_definitions_beside_exports`) refuses
  a definition only beside a public candidate from another module. A
  method's projection names the trait's own module, so it passes.
- **The candidate closure check** reads staged public candidates; a method
  projection's source is its own module, which the closure admits.
- **Codegen.** A trait and its method records have no body, so the
  codegen batch is unchanged.

So the binary admits the staged keys exactly when the table does. No guard
change is owed, and the guard's visibility refusal stays ahead of the
table's.

### 12.2 The confirmation line and the backing form

- **The definition line is unchanged.** The turn's echo is built from the
  form's built identity, recorded when the walk builds it
  (`record_built_definition`), not from what staging holds. A redeclared
  trait already echoes today; RT-1 changes what is published under that
  name, not the line.
- **The backing form is the second declaration, today and after RT-1.**
  Form processing stages one authored record per built definition,
  whatever typecheck put in staging, and publication installs it whole
  ([session persistence §2.4.1](session-persistence.md#241-who-writes-a-record)).
  A trait renders from that record
  ([§2.2](session-persistence.md#22-render-source-per-kind)), verbatim, so
  the file holds the second form with its docstrings and default bodies.
  Today the file and the live table disagree; RT-1 makes the table agree
  with the file.

### 12.3 What a restart materialises, and W6's mechanism

**Attributed at its seam, from source.** W6's warm restart does not
restore the entry module from the cache: a regenerated file is keyed by
its regeneration key, which no wholesale restore accepts
([int §7.6.5](int.md#765-a-regenerated-modules-key-r-meta-span)). The entry
is compiled from its file. Before that compile,
`preload_entry_slot_assignments` (`src/session_v4/lifecycle.rs`, removed in S130) installs the
persisted table as the live table whenever the manifest validates the file
under its plain hash or its regeneration key, so persisted slots are
reused
([session transaction §8](session-transaction.md#8-persistence)). That
`.meta` was written from the live table, which never took the second
declaration, so the preloaded trait record is the first. The file's
`deftrait` then meets typecheck's identity probe in the live table, which
today writes nothing for an equivalent declaration, and `(impl Dt A)`
clones the first declaration's template. With the cache removed there is
no preload, the trait is new, and the impl takes the second template.

`qa`'s hypothesis is right about the record and wrong about the key: the
key is not matched for a restore, but the preload, which accepts the
regeneration key by design, carries the stale record into the compile. It
is W5's defect reached through the preload rather than through a later
turn.

**What RT-1 changes, with no binary change.** With the live table holding
the second declaration, the faithful `.meta` write after the redeclaring
turn records it. And on any restart whose preload carries a first
declaration, the file's equivalent `deftrait` is a probe hit in the live
table, which RT-1 stages and publishes over the preloaded record. Either
fix alone turns W6 green; the second also covers a `.meta` written before
the fix, which row IV-1's `CACHE_SCHEMA_VERSION` step retires anyway.

**What the restart materialises.** The file holds one `deftrait`, the
second, in its trait section, ahead of its impls
([session persistence §1.3](session-persistence.md#13-section-order)).
After the restart:

- the trait's and its methods' docstrings are the second declaration's;
- every impl that does not override a default method takes the second
  declaration's body, including an impl made before the redeclaration.
  REPL §18.6 permits this: a restart materialises the latest template;
- an impl that overrides the method keeps its own body.

**One condition for typecheck, named here.** The file is compiled as one
cluster, so the impl registers in the cluster that stages the trait. It
must clone the staged template, which holds because typecheck's probe and
template lookup read staging before live
([row RT-1](../arch/interfaces.md#a-re-established-trait-publishes-row-rt-1),
*Read in source*). *Falsifier:* W6 red on the warm leg after RT-1 lands.

### 12.4 Evidence for `qa`

W4, W5 and W6 are the signal and need no change. W6's warm leg runs
through the preload, which is the seam above, so it covers the restart
case without a cell of its own. A module test for `dev` is owed only if
W6 stays red after RT-1: a preloaded table holding a first declaration,
compiled from a file holding an equivalent second, holds the second.

## 13. Returns and handoffs

| To | What |
|---|---|
| `arch` | **§5 over row MC-1: no return.** Every written form's key is found from `definition` by typed equality, with no parse (§5.3); the keys that are not are MC-1's stated residual. The binary adds no public line: the conversion, the locator and the carrier of authored spans are crate-private. For the types step: the variant's rendering is what the REPL prints, so it should name no position when the location is unlocated, matching the batch shape of §5.4 |
| `test` | **§17.8:** six end-to-end legs beside `s130_presented_spans_count_unicode_scalars`, each with its ASCII twin |
| `dev` (`src/`) | One leg for §22.5's row 8, the form comparison alone. Then §22's step 2, after `test`'s cells SV1 to SV8 are red |
| `qa` | **§23:** RG1's controls need one more. A target with no parameter is not always correct: a method generic in another argument fails there too. And **a second defect, observed:** after a generic `defn` is redefined in its module, another module's instances keep the old body (§23.5). `qa` has graded it A, cell XM1. **§23.6:** the proofs of rows 5 and 8 are corrected after the build, and what row 8 shows is narrower |
| `qa`, `test` | **§24:** a cached leg must ask `(a/a1)` before `(a1)`, or it passes with the fault present. **§23.9:** `/mod` to a cached module whose file is deleted locks the session, a further leg of RL4. RL3 with a file turns green with §22's step 2 |
| `test` | **§28:** one cell at the prompt and one for the agent, and the changed stream in the two XM2 legs of `tests/repl_watch.rs` |
| `test` | **§23.8:** the end-to-end leg for a cycle reached by expressions alone (evidence delta §13.60, item 2) |
| `qa`, `test` | **§32, RL5:** `s130_rl5_startup_mended` becomes "open, with the notice, `k` undefined", and wants a second leg, `m.cl` saved broken once more before the deletion. A file deleted after its own failed save no longer keeps the lock |
| `test` | **§26, *Grade*:** the check on every captured output, with its detection proof, in the change-set that adds the refusal |
| `qa`, for a grade and a cell | **The background index and `tr/gen`** (evidence delta §13.67). [Index isolation §3.1](index-worker-isolation.md#31-private-tables-and-aliases) has the cause: a module named only by a qualified reference is not provided to the index. It is not row IN-1's: the same line is in the log of `cranelisp-src239`, built before it |
| `test` | **§25:** the cells of evidence delta §13.64, and before the build of §25.2 its list of every cell that asserts a cycle's text, file or position in `--run` or `--link` |
| `dev` (`src/`) | **§25:** CY2 with CY3 after §22's step 2, the last of the `src/` work. Show the cause of row 5 by a control first |
| `sprint` | **§27, last table:** the build order |
| `spec` | **§32:** the text of one notice, for an entry that opens empty because it never compiled and its file is gone; and three readings to confirm (*Read from the words*) |
| `qa`, `test` | **§32 and §33:** cells. WF2 and RL5 as §13.81 restates them; the count of forms in a repeated error; a file that is not text keeps its bytes |
| `sprint`, for the user | **§34, *Two neighbours*:** MB1, a macro called in another macro's body, to be fixed or accepted by name; and [Q-0085](../../sprints/questions/ruled/Q-0085-templates-that-name-the-modules-own-functions.md) |
| `qa` | **§35:** two more faults of the same step, seen under `--run`: `(mod- jj …)` is rewritten to `(mod jj)`, so the child is private no longer; and the comments inside a body are lost |
| `spec` | **§35:** language §8.2.2 is read so: it holds for a child's file written by hand; a start at the prompt rewrites the parent, as step 2 says; a child that is loaded follows the rules of a reload (REPL §14.2), and a form that fails is a refused turn, with no lock. Is a notice wanted where a file is replaced? |
| `test` | **§29, *The preload goes*:** seven assertions in `tests/cache.rs`, `tests/regression.rs` and `tests/s127_module_rules.rs` read the trace line "entry metadata preloaded" as their proof that the cache was used. The line goes, and each gets another proof: a cache hit named in the trace (evidence delta §13.82) |
| `arch` | **§29, *The preload goes*:** row CO-1 is withdrawn, and row RC-1 removes `SymbolTable::release_callable`: the binary no longer calls it |
| `test`, `qa` | **§29:** the cells without a `$`; MN1's "same result with and without the cache"; the changed leg of `tests/cache.rs` |
| `arch` | **§31, approved as row XN-1; to build, first of its four sessions:** three names of the compiler's own in `cranelisp-types`. The changed clause function of step 3 is approved in the same row |
| typecheck `dev`, frontend `dev` | **§31:** typecheck's six sites that read the two names, and the frontend's fixed clause name with its check of a definition's name |
| `test` | **§31:** the tests that assert no output holds `__expr` or `__macro_` must also look for the new names, or they assert nothing. **§30:** a prompt leg of CO1 needs at least three starts: today it fails at every other one |
| `sprint`, for the user | **§29, over Q-0084:** the crash needs no `$`, so neither answer repairs it, and it does not wait for one |
| `sprint` | **§23.5:** closed, nothing built. XM1 is carried red to ACT-1148 |
| `sprint` | **§23.2, *A second target*:** if typecheck's §3.7 does not land in S130, one refusal text in `src/worker.rs` is owed |
| `sprint` | **§20.7:** the refusal stands. The user's direction is that the agent does only what a user can do ([S130 user rulings](../../sprints/archive/sprint-130.md), Q-0066), so it works in the current module and switches with `/mod`. Nothing more is designed until the user rules |
| `qa`, then `spec` | **§36:** an alias spelled as a child the module declares takes that child's full path in a function's body, in a file too. [Q-0089](../../sprints/questions/first/Q-0089-an-alias-that-changes-existing-paths.md) does not cover it |
| `qa` | **§22.4 and §22.5, step 2:** the removal rule, changed and graded; its amendments in §13.51 are taken. Two cells now differ after `spec`'s answers: SV4 (an old `begin` keeps its wrapper) and SV1 (another layout replaces the form). `persist_file_loaded_begin_spanning_sections_written_once` joins the changed tests |
| `qa` | **§22:** its rows. AG2's twin, clearing a preamble, has no route at the prompt, and the specification requires none (§22.2). Row 2 holds it at the module; the end-to-end leg goes. Step 2 has its own row |
| `arch`, if a several-signature function is to take a docstring edit | **§22.2:** one types addition: the docstring setter also accepts an overloaded declaration |
| typecheck `design` | **§37:** the judgement of an implementation's writer, in `impl_shell`'s callers, and which of them do not judge |
| `spec` | **§37:** §5.11.1, §7.11.1 item 3 and §7.11.2 (a) read alone admit what §8.6.7 forbids |
| `qa` | **§22.5:** the claims regraded under *What the plants do not show*; the edit with no file yet, now refused for a macro-made function (§22.2) |
| `arch` | **§20.7:** information only: what a session map that cannot be inserted into would cost the public API |
| typecheck `design` | **§20.7:** its three `ensure_module_exists` calls in `form.rs` can become assertions: the binary's calls are gone |
| `qa` | **§17.5:** allocation of §17.8's legs, and the two residuals: a span from another definition's text, and an error produced with no position |
| `arch` | Everything else here is +0 public API: the token, the writer identity, the saved-text value, the turn record and the check are crate-private to `src/`. §7 (built) is +0 too: `check_manifest`, the record's opaque strings and `OwnedPlatformFnDescriptor` are read as they are. Only the stored record's meaning changes, which is review §4's ACT-1139 step |
| `arch` | Row MP-1 (§4): +0 for `src/`. Row MP-1a stands: `/exports` leaves `cranelisp_types::resolve_module_by_name_chain` for the prompt's alias walk (int §6.9.2, §8.5.2). The binary consumes rows MP-1b to MP-1d with no line of its own. The macro-template lead is not confirmed (int §6.9.8, *Residuals*) |
| `qa` | §8.2's cells and the REPL §5.5 guard, owed only when FIXME 0915's trigger schedules §8; §1.4's re-derived ACT-1127 closing condition; ACT-1132's attribution against §1.1's census; the multi-form-line face of L-7 (§3); §4's cells, restated under "D", and the alias-led import's discriminating control (int §6.9.7); §5.6's nine module cells and the two end-to-end capacity cells, sized from the capacity; whether the generation-site fixture, the entered-definition leg and the residual of §5.6 earn cells; the REPL and test text that names `primitives/Result` or `primitives/race` (§6) |
| `arch` | §8 needs no types item and no further public line beyond row CE-1 as amended; the binary's conversion is crate-private |
| `spec` | L-7's second face (§3); the capacity's unit (§5.5, with S130-Q1); whether REPL §5.1 item 2 exempts the module-level capacity refusal from a position, as it does missing `main` (§5.3, step 3; §5.4); for row MP-1, which module reads a qualified path a foreign macro's template writes (int §6.9.8) |
| `arch` | **§9, row IV-1: the binder.** The handoff's "redefinition comparison includes a head's binder" has no binary site (§9.4): trait re-establishment is typecheck's identity probe. Also for typecheck: the row's `TraitHead` equality includes the binder's spelling, while language §7.1.6 and REPL §18.6 admit an alpha-renamed binder; a probe that compares heads by that equality refuses `(deftrait (Lookup [b]) …)` after `(deftrait (Lookup [a]) …)` with an otherwise identical interface |
| `arch` | §9 adds no public line. The binary reads `TraitHead`, `TraitBound` and `BoundRef` as published; `written_type` needs no `check_type_expr` change |
| `arch` | **§10, row TS-1.** The binary changes no production line and relies on one condition of its own, stated with its falsifier in §10.2. In the types step: the publication-atomicity tests in `crates/cranelisp-types/src/module/tests.rs` that compare a table's serialised form stop observing `retired_slots` once the field is skipped; each refused-publication case should compare `retired_slots()` directly, as some already do |
| `qa` | §9.7's six module cells and two end-to-end cells, and whether the round trip earns its cost beside `impl_fixed_display_pasteable`; the attribution of the ambiguity refusal on a pasted polymorphic line (§9.1, *Pasting*). §9.1's placement gives cell V1's line for `nest`; V1's `lift` clause waits on Q-0016, which is §9.1's second predicate. §10.4's cells 1 and 3 (cell 2 is T1); cell 3 is the only measurement that moves §10.2's grade |
| `spec` | **Q-0016** (§9.1): either answer is one predicate of the layout. **Q-0005** (§9.1): the draft's answer B prints `:(Fn [:user/Lookup b] primitives/Bool) user/g`; with letters consecutive from `a` over what is printed (REPL §1.4), B reads `:user/Lookup a`. **The trait's head in its line** (§9.2): REPL §4.1.4 has no spelling for a trait with a head; this design proposes `:user/Lookup ; deftrait (Lookup [a])`, with a `Plain` trait unchanged |
| `spec` | **§11.8** is now the design of §5.13.2's load consequence; its heading changed, so Appendix D's S130-Q6 link to `#118-sizing-q-0022-option-a-no-load-survives-from-after-the-stop` should read `#118-no-load-survives-from-after-the-stop`; `qa`'s evidence delta §6.10 carries the same link. Q-0021 is §11.2's open question |
| `arch` | **§12, row RT-1: confirmed with no binary change.** The guard admits a staged trait and its method keys whenever the table does, and refuses a visibility change first. The backing form was already the second declaration. W6's warm leg runs through the entry preload, which carries the stale first declaration into the compile; RT-1 closes it in the live table and in the faithful `.meta`. No guard change, no line, no cache step of its own |
| `qa` | **§12.** W6's mechanism (§12.3): the entry preload, not a cache restore or a key match. W6 needs no change; the restart leg is covered. Q-0020's grade may read §12.3 |
| `spec` | **§4.1, Q-0051 option A sized:** `src/` only, one predicate of the one import resolver, +0 public API, one `CACHE_SCHEMA_VERSION` step riding another in the wave, fits S130. Two scoping points for the ruling: A also changes `export` paths, since the resolver serves both; and A does not treat an import alias as a prefix, as the full name does. Under A, Q-0050's later `mod` is refused by widening §4's check to the leading segment; `super` capture widens (§4.1) |
| `qa` | **§11.** S3, the probe for the single-form face (§11.4); the redefinition, cross-stop reference, unchanged-success and backing-file cells (§11.6); whether §11.2's two residuals earn cells. `failure-kind-keyed-stop`'s locus is `src/eval.rs::process_begin`, with the early effect at the walk's checkpoint (§11.1) |
| `spec` | **§11.2:** whether a `begin` whose stop leaves an earlier definition without the later one it refers to reports that definition's refusal after the stop's error. Information only: a stop found after the walk keeps the loads the walk made (§11.2, *Loads*) |
| `arch` | **§11: +0 public API.** Int now also retires, through the published absent-key `ChangeAbi`, a macro binding its own turn published (s117 §1.1.2 amended). A restore that reinstates retained owners rather than compiling again would be a types operation; it is a potential extension with its trigger (§11.3) |
| `arch` | **§14, row R18-1: +0 public API in the binary.** One call changes; the refusal is rendered privately, so no `Display` for `ViewBuildError` is asked for. `src/AGENTS.md` (`dev`'s) says the backend resolves `(Vec t1)` through `lenient_from_expr`'s placeholder; the review's census found that walk's one production caller to be `synthetic_local_from_expr`, so the sentence appears stale now and is false once the walk leaves production; `dev` checks it in the binary's step |
| `qa` | **§14.** Accepted as Y5 on `macros/SexpStr` (evidence delta §7.2); the negative leg is the types step's |
| `sprint` | §10.1 to §10.3 and the corrections to session transaction §7.2, §7.3.5, §7.5 and §8.1 to §8.4 describe row TS-1 as designed; they become as-built when the types step lands. Phase 5 order: the binary's IV-1 step follows the types, frontend and typecheck steps; its TS-1 step is test changes only, after the types step |

## 14. Row R18-1: the bootstrap's seeded constructor views

**Required.** No production build fabricates a node type
([row R18-1](../arch/interfaces.md#approved-changes-not-yet-in-source-s124);
[safety register R18](../arch/safety-invariants.md#4-the-foundational-invariant-register)).
Built in S130 on the user's ruling of 2026-12-13 (Q-0008 A).

**Read in source at `cacc2f7a`.** `bootstrap.rs::register_synth_adt` is the
binary's one production caller of `MonoExpr::synthetic_local_from_expr`. It
builds a codegen view for each seeded constructor whose scheme is concrete,
from the body `build_adt_entries` returns; a generic seed installs a
template and builds no view. The concrete seeds are `macros/Sexp`'s eight
constructors and `primitives/Trace`'s one. Their bodies carry no node type
today, so every node takes the lenient walk's placeholder
([S130 review §3.5](../../sprints/s130-architecture-review.md#35-rows-dg-1-and-r18-1):
405 views, 1,035 nodes, all refused by the strict builder). No other `src/`
production site reaches either lenient builder; the binary's other callers
are test fixtures through `test_support`.

**The change.** One call, in the binary's step of the EL-1 and IV-1
migration, after the types step that stamps each constructor body with its
declaration's types and removes `synthetic_local_from_expr`. That removal
breaks this call, which is the checklist.

- The view is built by `MonoExpr::from_expr` with empty resolution maps.
  Every node of a seeded body has the synthetic span, so the strict
  builder's synthetic carve-out gives each reference the all-local verdict
  the lenient walk gave it, and the views differ only in carrying real
  types.
- A refusal returns through the bootstrap's internal-error constructor, as
  the function's lifecycle refusals do. The seeds are fixed compiler data,
  so a refusal is a compiler defect reported at session start, never a
  user's error and never an unwind. `ViewBuildError` has no `Display`; the
  binary renders it privately rather than asking for a public impl.
- No persisted shape, cache step or public line is the binary's: the cache
  step rides the backend's one step for rows IV-1, R18-1 and TS-1.

**Evidence: cell Y5**
([S130 evidence delta §7.2](../../tests/plan/s130-evidence-delta.md#72-synthesised-bodies-carry-their-types-row-r18-1)).
One module cell beside the bootstrap's tests, red first: after the session
bootstrap, `macros/SexpStr`'s view carries `macros/Sexp` on its
construction and `String` on its field reference. Both are the `Int`
placeholder today. The seed is `SexpStr`, not `SexpInt`, because an `Int`
field equals the placeholder and would pass unstamped. The negative leg, an untyped
body refused rather than installed, has no binary seam: the bodies come
only from `build_adt_entries`, and the strict builder's refusal is the types
step's cell. The suite run of the migration is the measurement named by the
row's asserted residual; a new not-concrete refusal at session start returns
to `arch`.

## 15. Row MH-1: a macro template's references (the binary's part)

The user ruled "Q57. B": names a macro's author writes in a template bind
where the macro is defined ([language §9.8](../../spec/09-macros.md#98-hygiene)),
and "B" on the carrier: a symbol carries the module it is read in.
`arch`'s [row MH-1](../arch/interfaces.md#a-macro-templates-references-row-mh-1)
sets the boundary; the binary's interior is
[expansion qualification §5](expansion-qualification-scope.md#5-row-mh-1-a-templates-references-bind-where-the-macro-is-defined).
In summary:

- As an expansion returns, every symbol of the result that is not an
  argument's own carries `Module(defining module)`; an argument's symbol
  comes back with its own scope (§5.2).
- When a form is fully expanded, a template symbol bound or declared by its
  own expansion returns to `Enclosing`; nothing is resolved (§5.4).
- A macro head is resolved at its scope's module, and every qualifier scan
  reads a symbol's scope (§5.3).
- A module-phase declaration (`import`, `export`, `mod`, `platform`) in a
  macro's output, alone or in an emitted `begin`, is refused at the written
  call by one head predicate that `begin_members` shares (§5.5). The
  predicate reads the clause's own output in `invoke_recognized`, before
  today's cross-module rewrite can qualify a head (revised on `review`'s
  Wave 3a finding), so the refusal holds whatever qualification does. The emitted-specifier reading and
  `ModuleReference::Resolved` are withdrawn.
- The rewrite in the former `qualify.rs` (deleted in Wave 3e), the
  read-back, the capture refusal, the syntax predicate and census counters
  C3 to C6 leave (§5.6).
- **The hold** (user ruling "build the hold", J11): a macro call's output
  is held until its group is fully expanded, then passed, built and
  discovered in source order, so a reference to a later sibling's
  inner-macro declaration is accepted. A yield re-holds the expanded forms
  on resume; a checkpoint still publishes in place (§5.7). It is in
  change-set B unconditionally; census counter C7 is measurement only.

**Build order.** The refusal of §5.5 first, on its own: it reads a head's
spelling and waits on nothing. The binary is the migration's last step.
Change-set A: the census, computing scopes into a side map with no change
of behaviour, and its detection proof; it runs over the suite, `examples/`
and the exemplar.
Change-set B: the scope on every one of the binary's `Sexp::Symbol` sites
(about ninety outside tests, three classes, §5.1), stamping, the pass, the
hold, and the removal of the rewrite, with the counted macros respelled by
`dev`(`stdlib/`) and `dev`(`exemplar/`) for theirs and `test` and
`training` for theirs. The `CACHE_SCHEMA_VERSION` step is the migration's.

**The gate on change-set B** (§5.8). It lands only when typecheck's and the
backend's rows are green with their detection proofs, `qa`'s heap-balance
cells for a template name under a same-spelled caller local pass on a build
that stamps, and the census is at zero or respelled. Otherwise S130 closes
with the carrier unwritten and the former `qualify.rs` rewrite kept, and the
alias, candidate and type-position cases return to the user.

**Public API:** +0 for `src/`; the binary consumes row MH-1's types lines.

**For `qa`:** the census result and the heap-balance cells are gate inputs
(§5.8). Allocate J11's later-sibling cell (prompt, file, across a yield),
the emitted module-phase refusal, four heads at the prompt and in a file;
`arch`'s
cells (S130 review §3.11) in every mode and from a cache, and §5.9's
additions: a template symbol passed through an inner macro, a same-module
macro under a caller local, and nested expansions of one macro.

## 16. L-8: the entry's cached declaration lists grow (cell E1)

**The report** (`qa` §3.6, grade D; cell
`cache::entry_metadata_import_records_do_not_grow_across_warm_runs`, red
1, 2, 3). An entry that imports one module holds one more equal import
record in its cached metadata after each warm `--run`; a non-entry module's
stays at one.

**Mechanism, read in source 2026-12-15.** Confirmed at its seam:

1. A warm run of the entry calls
   `preload_entry_slot_assignments` (`src/session_v4/lifecycle.rs`, removed in S130). When the
   cache validates the current source, it decodes the entry's cached table,
   releases the bodies the recompile restages
   (`release_bodies_the_recompile_restages`), and installs the rest as the
   live table, so the entry's slots stay stable.
2. "The rest" includes the table's source-derived declaration lists:
   `imports`, `exports`, `platforms` and `submodules`.
3. The entry is then compiled from source. Pass 0 records each structural
   form on the live table: `record_imports_on_symbol_table` and
   `record_exports_on_symbol_table` extend, and
   `record_platform_on_symbol_table` pushes
   (`src/process_form/form_dispatch.rs`), with no test for what is already
   held. `record_submodule_on_symbol_table` alone skips a held name.
4. The publication writes the table back, so each run adds one copy of each
   import, export and platform the source declares. A non-entry module is
   either restored, with no recompile, or compiled into a fresh table, so
   it never meets both writers; that is the cell's control.

Exports and platforms grow the same way; the cell measures imports only.

**The fix: the preload keeps what it exists for, the slots.** A sibling of
`release_bodies_the_recompile_restages`,
`release_declarations_the_recompile_records`, clears `imports`, `exports`
and `platforms` on the decoded table before it is installed. The preload
runs only when the cache validates the current source, so the recompile
records the same declarations again, once. `submodules` is left: its
writer already skips a held name, and the table holding its declarations
before Pass 0 is row SM-1's reading.

- **Why not at the writers.** Skipping an equal spec at
  `record_imports_on_symbol_table` would also merge two REPL turns that
  each write the same import at the same offsets, since a turn's spans
  count from its own text; regeneration would then lose a line the user
  entered. The duplication's cause is the preload, so it is mended there.
- **The retry from the top, confirmed and designed (2026-12-15).** Row 3
  is red: a cluster whose second import blocks retries "from the top"
  (`pass0_peel_structural` in `src/process_form.rs`), and the first import,
  recorded on the try that blocked, is recorded again on the retry. Both
  strategies retry this way: a file's cluster yields, and the eval path
  "retries itself" (`src/process_form/dependency.rs`, `asker_wait`).
  - **The rule: a Pass 0 that blocks leaves the lists as it found them.**
    The observable rule is the design's; the mechanism is `dev`'s, as
    built and confirmed here (2026-12-15). Each spec is recorded as it
    resolves, because a later form's route check reads the specs already on
    the table (`ModuleRoutes::recorded`; five `spec_08_modules`
    alias-conflict cells depend on it, and an end-of-pass write broke
    them). `pass0_peel_structural` notes the lengths of `imports`,
    `exports` and `platforms` at its start and truncates them back when it
    returns with a block. A pass that completes or is refused keeps what it
    recorded, so a failed turn still records the structural forms it
    installed (review finding 3's rule). The retry then records each spec
    once.
  - **Why not dedupe at the writer:** two REPL turns may write equal specs.
    **Why not clear the lists at each try:** an additive turn's table holds
    earlier turns' specs.
  - `mod` forms are unaffected: they are recorded on sight, before any
    form can block, by a writer that skips a held name.

**Module rows (`dev`):**

1. `src/session_v4/lifecycle.rs`: a decoded table holding one import, one
   export, one platform and one submodule, after
   `release_declarations_the_recompile_records`, holds no import, export or
   platform, still holds the submodule, and keeps every slot assignment.
2. The same file, a session row: an entry preloaded from a cache that holds
   one import, then compiled from its source, holds exactly one import; a
   second preload and compile still holds one. Detection proof: with the
   release removed, the row reads 2 and fails, and cell E1 reads 1, 2, 3.
3. `src/process_form/dependency.rs` tests,
   `pass0_resumed_after_a_blocking_import_records_each_import_once` (red
   today): a cluster whose second of two imports blocks, then resumes,
   holds each import once.
4. `pass0_records_its_declarations_only_when_it_returns_without_a_block`:
   a pass that blocks leaves the lists at their starting lengths; a pass
   refused at its second form keeps its first; exports likewise. Under the
   additive strategy, a turn that blocks and retries records each import
   once beside an earlier turn's equal import, which stays. The platform
   leg needs a platform library in the test harness and is `qa`'s to place
   end to end. Detection proof: with the truncation removed, rows 3 and 4
   fail.

**Evidence:** cell E1 turns green; its control, the imported module's count,
stays green. No language requirement is involved (`qa` §6.4); no cache
schema step, since the record's shape does not change and an old record's
extra copies are cleared at its next preload.

## 17. A presented span counts Unicode scalar values (Q-0062 B)

**Ruled** 2026-12-15, verbatim "Q62: B". REPL §5.1 item 2 carries the rule: a
numeric span counts Unicode scalar values, from zero, with an exclusive end,
and every compiler or command error but the missing-`main` refusal has a
position, in batch too (§5.5). Internal spans stay byte ranges
(`crates/cranelisp-types/src/span.rs`).

**In overview.** An error's position is fixed where the text it counts from is
in hand, and the error carries it from then on. Presentation converts nothing
and looks up no text. Three kinds of site hold a text, and each fixes the
positions of the errors it lets out: the reader, the scheduler's one failure
write, and a prompt turn or batch gate. `CranelispError`'s `Display` then
prints scalars wherever it is used, inside another error's message included.

This replaces the design of 2026-12-15, a presenter that looked up the text
when it printed. That design needed the text to outlive every presentation of
the error, and source falsified it (§17.1). The types crate's part is `arch`'s approved row EL-2 (§17.6).
**Built and accepted in S130 Wave 3f**, types and binary steps, and then
§17.9.

### 17.1 What source does

Read and probed 2026-12-16, with the tree's debug binary in a scratch
directory, before the build. Every span below was in bytes then.

| Premise of the earlier design | What source does |
|---|---|
| A dropped module's error goes with its text | A refused turn unloads the failed module, with its text and file mapping, and then prints: `refuse_turn_load` and the direct `discard_turn_loads` calls in `src/eval.rs`, `load_module_argument` and `refuse_measured_definition` in `src/repl/commands.rs`, through `unload_modules` (`src/session_v4/settle.rs`). `(import [m [bad]])` prints `module error in …/m.cl: at 27..34` for a module the session no longer holds |
| A wrapped failure keeps no inner span | The scheduler's `wrapped_message` keeps none. Five binary wrappers embed the inner error's `Display`: `chained_failure`, `scheduler_copy`, the ancestor hold in `settle_rebuild`, `reported_after`, and the two-error `/mod` report. `(import [p.c [f]])` under a failed `p` prints `at 35..42: module 'p' failed: type error at 35..42` |
| Every file-located error names its file | A reader error in the entry names none, and `register_module_with_source`, `register_dep` and `SavedText::read` parse before anything records the text |

Four more, found by the census:

- **A macro's refusal embeds a span of its own.** `MacroInvokeError`'s
  `Display` writes its call span, and the expander puts that text in a
  `MacroError` located at the same span: `macro error at 12..21: macro
  user/one returned malformed sexp at 12..21: …`.
- **A wait cycle is recorded by the scheduler itself.**
  `fail_on_wait_cycle_locked` writes the failure with a span and no file
  before the worker's `locate_in_own_file` sees it, so a reader between the
  two finds it unlocated.
- **A cache restore's refusal has a span in the restored module's text** and
  no file (`install_module_session_env`), and the raw error also goes back to
  the loader, whose text it does not count from.
- **A platform refusal names the library as its file** while its span counts
  from the declaring module's text (`src/platform.rs`), so batch derives line
  and column from a binary.

### 17.2 The position an error carries

- **One operation fixes it**, `CranelispError::locate_in` (§17.6), beside
  `Display`: given the
  file, if there is one, and the text an error's span counts from, it records
  the file, the 1-based line and column range, and the span in scalar values.
  The byte span stays as it is for the readers that compare it with byte
  spans, such as the `begin`'s locators (§11).
- **`Display` prints the scalar span** of an error whose position is fixed,
  and the byte span of one whose position is not, in every variant's arm.
- **The first text wins.** Fixing a fixed position changes nothing, so an
  error about a dependency that passes through an importer's turn keeps the
  dependency's position. A copy of the location copies the fixed position.
- **`Span::SYNTHETIC` names no text** and is left alone. Such an error
  presents as it does today.
- **The conversion is total.** `start` is the count of scalar values before
  it. An offset inside a multi-byte character rounds outward, start down and
  end up. An offset past the text takes its end.
- **The file is the file of the text.** It replaces or clears one the error
  already names, which corrects the platform refusal: the library stays in the
  message, from `PlatformError`'s own field. For a prompt turn there is none.

### 17.3 Where a position is fixed

**The text travels as one value**, proposed as a small private module of
`src/` holding a text with its file, if it has one. It fixes an error's
position through §17.2's operation, and attaches the module's file to a
module-level capacity refusal, as `locate_in_own_file` does (§5.4). The
binary has no other caller of the operation.

1. **The reader door.** Every production parse of a source text goes through
   one function of that module, which returns the forms with the shared text,
   or the reader's error with its position fixed. Its callers are
   `register_dep`, `SavedText::read`, `register_module_with_source`, the
   prompt's `eval_turn`, `typecheck_only` and `expand_form_sexp`, the agent's
   `validate_one_form` and the index worker. A platform's signature, parsed
   as a type, is fixed the same way: its error counts from the signature its
   message quotes. A caller that discards the reader's error (the
   pretty-printer, the saver, the agent's classifier,
   `refuse_measured_definition`) may keep the bare parse.
2. **The scheduler's one failure write.** A module's registration carries the
   text its forms were read from: a first load, a rebuild's release and a
   cache restore, which has just read the file to hash it, in every mode. The
   scheduler holds it with the module's state. `notify_module_failed_locked`
   is the only writer of a module's recorded error, and it fixes the position
   there against that text. This covers the pass, the wait cycle, the load
   claims and the cascades. `locate_in_own_file` retires.
   - *Leaving the scheduler.* `SchedulerError::ModuleFailed` carries the
     recorded location whole, in place of its span and file, so the refusals
     and waits that rebuild the error keep the fixed position.
   - *A module with no text* (an empty placeholder, a rebuild held before its
     read, a failed generation) has no error that counts from one: a reader's
     error is already fixed, and the others are synthetic.
   - *The REPL's own module* is never failed by a turn: the eval thread
     records only the cycle-check edge (`block_dep`, Invariant SW). So a
     turn's span never meets the backing file's text here.
3. **A cache restore** fixes the errors it returns against the restored
   module's text before they leave it, recorded or returned.
   `finish_restore` records its cause's location rather than a synthetic
   one.
4. **A prompt turn** fixes whatever leaves it against its input, at the edge
   of each entry that takes a text: `eval_turn`, `typecheck_only`,
   `expand_form_sexp`, `refuse_measured_definition` and `validate_one_form`.
   A module's failure passing through is fixed already.
   - `reported_after` joins two errors inside a turn, so it fixes both
     against the turn's input before it embeds them. The input is held for
     the turn beside the turn's record, which `eval` already starts anew.
5. **The batch gates after the load**, the `main` gate and the
   `discover-tests` refusal (`validate_entry_main`,
   `refuse_dev_session_externs`), fix their refusals against the text the
   scheduler holds for the module they name.

**Copies and re-anchoring.**

- `scheduler_copy` rebuilds the same variant with the same message and
  location. It no longer wraps the error in a second located prefix.
- `reanchor_expansion_diagnostic` returns an error whose position is fixed
  unchanged: it is about another text. Any other it re-anchors with a fresh
  location at the origin span, keeping the definition's identity, so there
  is no line and column to clear.
- The remaining wrappers do not change. They embed `Display` text that is
  now right, so `chained_failure` may state one position twice, in one unit.

**Presentation.**

- The REPL's error sites, the watcher notice, the startup report and the
  agent's turn record do not change: each prints `Display`.
- `src/main.rs::format_error` takes line and column from the error and reads
  no file; `derive_line_col` goes. An error with no fixed position keeps
  today's shape for a synthetic one, and a debug build asserts that its span
  is synthetic.
- `/run-tests` on a failed module prints `SchedulerError`'s text, which has
  no position. It prints the converted `CranelispError`, as every other wait
  does.

### 17.4 The census

Every route by which a located error reaches a user, and the site of §17.3
that fixes it. *Fixed by* names the rule above.

| Route | Fixed by |
|---|---|
| A reader error at the prompt, in `/type`, `/expand`, `/time`, `/mem`, or at end of input | 1 |
| A reader error in the entry, a dependency or a saved file: batch, startup, import, `/mod`, reload | 1 |
| An expansion, build, check, publication or codegen error of the turn | 4 |
| The same in a module's pass, under every mode | 2 |
| A `begin`'s stop joined with a withdrawal failure or the prefix's refusal | 4, `reported_after` |
| A failed import, qualified reference or `/mod`, its module then unloaded | 2; the text is no longer needed |
| An import refused by a failed ancestor; a rebuilt module held for one | 2, then `chained_failure` |
| A dependent refused or failed by cascade; a waiting module | 2; the text of `wrapped_message` has no span |
| A wait cycle in the pool, and a publication cycle | 2 |
| A cycle closed at the prompt | 4 |
| A cache restore's refusal | 3 |
| A platform declaration's refusal | 2 from a file, 4 at the prompt |
| A `main` of the wrong shape; a batch reference to `discover-tests` | 5 |
| A macro that aborts or refuses its arguments | 2 or 4; its message loses its own span (§17.6) |
| The watcher notice, startup report, locked-session refusal | 1 and 2; the locked refusal names files only |
| `/run-tests` on a failed module | 2, with the conversion above |
| The agent's dry run, submit and turn record | 4 |
| `--test`'s child | as `--run` |
| A warning | none: no warning presents its span |

Not user diagnostics: traces, the template census, and the internal errors
of bootstrap, linking and object emission, which have no source position.

### 17.5 What holds it, and the residuals

| Property | Grade |
|---|---|
| A module's recorded failure has its position fixed against its own text | *Structural:* one writer, and the text arrives with the forms |
| An embedded error shows one unit | *Structural* for `Display`; no other code renders a span |
| A new error variant is converted | *Structural:* the operation and `Display` are exhaustive matches in the crate that owns the enum |
| Every turn's and gate's error is fixed before it is presented | *Asserted.* Falsifier: the batch formatter's assertion, or a numeric span at the prompt that a non-ASCII text shows to be bytes |
| No production parse bypasses the reader door where its error is used | *Measured* by the source census of row 8 |

- **Residual: a span from another definition's text.** A codegen failure in
  an instance of a template written elsewhere is located in that template's
  text, and is counted against the attempt's. Finalize errors are re-anchored
  first, unless the foreign offset falls inside a form of the attempt by
  chance. The result is in the promised unit and within the text, at a wrong
  place, as today. Its repair needs the holder's identity on the error, which
  is §8's subject (FIXME 0915, row CE-1) and its trigger. Falsifier: a
  user-written program that reaches it.
- **Residual: an error produced with no position** still presents `0..0`.
  Q-0062 rules the unit, not this; REPL §5.1 and §5.5 ask for a position, and
  `qa` owns whether any reachable one earns a cell.

**Rejected.**

- *Keep a dropped module's file and text until its error is presented.* It
  adds a lifetime rule for each route that discards, and a span already
  embedded in a message is past converting.
- *A presenter that converts when printing.* It needs that lifetime rule and
  a separate rule for wrappers, at about twenty sites.
- *Overwrite the byte span with the scalar one, in the binary.* It needs no
  public line, but one `Span` then means two units, and every byte reader
  must run before the overwrite.

### 17.6 Public API: row EL-2

`arch` approved the types batch on 2026-12-16, as amended:
[row EL-2](../arch/interfaces.md#an-errors-position-is-fixed-in-its-text-row-el-2)
carries the exact lines, the contract and the build order. What the binary
step relies on:

- **The operation is `CranelispError::locate_in(&mut self, file:
  Option<&Path>, text: &str)`.** It sets the location's file to `file`, so a
  prompt turn's `None` clears a file the producer set. On a synthetic span
  or a fixed position it changes nothing, the file included.
- **`ErrorLocation::line_col()` answers `Some` exactly when the position is
  fixed.** The batch formatter and its debug assertion read that. The scalar
  span has no accessor; only `Display` states it.
- **`ErrorLocation::set_line_col` is removed.** Its one production call, in
  `reanchor_expansion_diagnostic`, goes with or before the types step.
- **`ErrorLocation::span` stays a public byte range.** Code that writes it
  after the position is fixed leaves the scalar span stale, which is EL-2's
  stated residual. The binary writes it in one place, the re-anchor, and
  §17.3's fresh location removes that write.

The binary adds no public line, and there is no schema, ABI or cache step.

### 17.7 Module rows

In the types crate, with its step:

1. **The conversion, per variant.** For every current variant that presents a
   span, with the text `(begin "é" missing)` and bytes `12..19`: `Display`
   says `11..18` once fixed and `12..19` before; an ASCII text gives its
   bytes. A `"𝄞"` before the span shifts it by three.
2. **The edges.** A span ending inside a character rounds outward; one past
   the text takes its end; `SYNTHETIC` is unchanged, its file included;
   `line_col()` is `None` before and `Some` after; a `None` file clears a
   held one; on the second of two
   lines, line and column count scalars; a second text changes nothing; a
   cloned location keeps the fixed position; the file becomes the text's.
3. **`MacroInvokeError`** renders no span.

In the binary (`dev`). Each text has a non-ASCII character before the fault,
so a byte span differs from the expected one:

4. **The reader door:** a broken text with a file answers an error with the
   file, line, column and scalar span, for `register_dep`, `SavedText::read`
   and `register_module_with_source`.
5. **The scheduler's write** (`src/scheduler/tests.rs`): a module registered
   with a text, then failed by its pass, by a wait cycle and by its claim,
   holds a fixed position each time. A waiter's refusal and the failure a
   wait returns have the same location, with the module since forgotten.
6. **The restore:** a restored module holds its text; its environment refusal
   is fixed against that text, as recorded and as returned to a loader whose
   own text differs.
7. **The turn:** `eval`, `typecheck_only`, `expand_form_sexp` and
   `/time`'s refusal each answer scalars. `reported_after` over two errors
   of one turn shows two scalar spans. A failed import through `eval` shows
   the module's span, not the turn's count of it, with the module gone.
   `chained_failure` and the ancestor hold show no byte span.
8. **The census over `src/`:** a production call of the bare frontend parse
   outside the reader door appears only in the named discarding callers.
9. **The copies:** `scheduler_copy` keeps a type error a type error, with one
   prefix; `reanchor_expansion_diagnostic` returns a fixed error unchanged.
10. **The gates and the formatter:** `main`'s refusal and the
    `discover-tests` refusal carry their module's position; the batch line
    shows one line, column and span, unchanged after the file changes on
    disk. A platform refusal names the declaring file.

**Detection proofs.**

- Row 1 fails with `Display` printing the byte span.
- Row 5 fails for the wait cycle if the position is fixed in the worker
  instead of the write, and for the waiter if `ModuleFailed` keeps only a
  span and file.
- Row 6's returned leg fails if the loader's text is used.
- Row 7's joined leg fails if `reported_after` runs before the turn's text is
  applied.
- Row 8 is armed by adding one bare parse.
- Each has its negative leg in the ASCII twin, which stays as it was.

### 17.8 End-to-end legs for `test`

`s130_presented_spans_count_unicode_scalars` (`tests/repl_negative.rs`) holds
the prompt, `/mod`, `--run` and later-save legs. These are added, each with
its ASCII twin. `BAD` is `(defn bad [] (let [s "é"] missing))`, whose fault is
`26..33` in scalars and prints `27..34` today.

| Leg | Program | Expected |
|---|---|---|
| A failed import at the prompt | `m.cl` = `BAD`; `(import [m [bad]])` | `at 26..33`, naming `m.cl` |
| An import refused by a failed ancestor | `p.cl` = `(mod c)` then `BAD`; `p/c.cl` defines `f`; `(import [p.c [f]])` | `34..41` in both places; `35..42` nowhere |
| The entry the reader rejects | `user.cl` = `;é` then `(defn main [] (pure 0)` | `--run`: `user.cl:2:1` and `at 3..25`; startup: `[errors: user.cl]` and `at 3..25` |
| An imported file the reader rejects | `m.cl` = `;é` then `(defn x [] 1` | `at 3..15` at the prompt and under `--run`, naming `m.cl` |
| A macro's refusal | `(begin "é" (one 1 2))`, `one` taking one argument | `at 11..20`, once |
| `main` of the wrong shape | `;é` then `(defn main [] 1)` | `user.cl:2:1` and `at 3..19`, under `--run` and `--link` |

The existing cells that read a span from an ASCII source stay valid.

**Build order.** The types step lands first with rows 1 to 3 (row EL-2); the
binary step follows as one change-set. Between the two the workspace builds
and `Display` prints bytes as today, since nothing has fixed a position. The
types baseline guard reports EL-2's two lines until the checkpoint
regenerates it, an expected red.

### 17.9 One position per diagnostic (SP6)

**Built in S130 Wave 3f**, after the binary step above. Condition 103 of the
[S130 evidence delta](../../tests/plan/s130-evidence-delta.md#132-condition-101-c-span-counts-scalars-q-0062-b).
REPL §5.5 allows one located category prefix per diagnostic, and `spec` read
on 2026-12-16 that this covers an inner prefix of another category.

**The rule.** An error that wraps another carries its position in its own
location, and only its category word and bare message in its text. The
scheduler's `wrapped_message` already is that text (int §6.11, *Diagnostic*).
It is visible to the crate, and the binary's three wrappers use it in place
of `Display`:

| Wrapper | Location | Message |
|---|---|---|
| `chained_failure` (`src/session_v4/settle.rs`) | the inner error's, as now | `module 'p' failed: ` and the wrapped text |
| The ancestor hold in `settle_rebuild` (`src/session_v4/lifecycle.rs`) | the chained error's, in place of a synthetic one | `<file> is refused until its ancestor 'p' compiles: ` and the wrapped text |
| `reported_after` (`src/eval.rs`) | the first error's, as now | the first error's wrapped text, then the second error's `Display` on its own line |

- A failed ancestor then reads as a failed import does: `module error in
  …/p.cl: at 35..42: module 'p' failed: type error: undefined variable:
  missing`.
- The hold's message still names the held file, which is the one to repair or
  save. Its position is now the ancestor's fault. Without that change the
  position would be lost, since the wrapped text has none.
- `reported_after` reports two diagnostics, so two positions remain, one
  each. Before, the first was stated twice.
- The two-error `/mod` report joins two texts with no wrapper and stays.
- `wrapped_message` must keep a wildcard arm, because `CranelispError` is
  `#[non_exhaustive]` and the function is outside its crate. The arm returns
  `error: ` and `error.message()`, which holds no category or position. So a
  new variant can lack its category word there, but cannot bring a second
  position. Moving the function into the types crate, or removing the
  attribute, would buy only that word, at the cost of a public change.

**Module rows** (`dev`).

1. `chained_failure` over each located variant, and over a chained error:
   `Display` holds one ` at N..M`, the inner error's, and the category word.
2. The ancestor hold: one position, in the ancestor's file; the message names
   the held file. A dependent refused by the hold also shows one.
3. `reported_after`: two lines, each with its own position once.

**Detection proof.** With `Display` restored in a wrapper, its row counts two
positions, or three for row 3. Row 2 counts none if the hold's location stays
synthetic. The plain failed import, which shows one today, is the negative
leg.

**Grade.** *Structural* that a located variant adds no prefix of its own: no
arm of `wrapped_message` calls `CranelispError`'s `Display`. *Measured* by
row 1 for the category word of each variant that exists, and by the rows that
these wrappers use it. *Asserted* for the word of a variant added later;
falsifier: a wrapped text that begins `error: `.
*Falsifier* for another wrapper: a diagnostic with two ` at N..M` for one
fault. Cell SP6 holds it end to end.

**Effect on §17.8.** The failed-ancestor leg shows `34..41` once, not in both
places. `qa`'s SP2 already requires only that it is present. +0 public API;
no cache effect.

## 18. A null import is no dependency of the record

**The report** (`qa`, grade C, scheduled to fix in S130; the reason cell
J10's warm leg is red). With `(import [o []])` in `a.cl`, every module on
the import chain logs "manifest entry for a deferred: o unsettled" on every
run and never takes a cache hit. `o` is correctly never compiled.

**Mechanism, read in source 2026-12-16** (`src/cache/dependency_record.rs`).
`ModuleEdges::of_declarations` adds every import and export target to the
record's edges, a null one included, as int §7.6 then said.
`build_dependency_record` walks each edge and needs its loaded source:
`o` has none, because language §8.3.7 loads nothing for a null import, so
the record answers `Unsettled { member: o }`. `record_manifest_entry`
defers the entry, the retry finds `o` still unloaded, and the entry is
never written; the importers' records then reach the same member through
their walk and defer too. Every run rebuilds the chain.

**The rule** (int §7.6, *Edges*, revised): a name-less import or export
contributes no edge to the dependency record. The record keys only what the
compile read. A null import reads nothing of its target (§8.3.7); a
qualified use through an alias-only spec is read at the use and recorded
there, as a callee module or a lookup dependency, keyed by the target's
loaded source like any member.

- **The change.** `of_declarations` filters the import and export specs by
  `names_load`, the one test the reference edges, the Pass-0 handlers and
  the static closure already read, before resolving them. Declared
  children, the prelude, callees and lookup dependencies are unchanged.
- **Invalidation stays sound.**
  - A later edit of `a.cl` to a real import of `o` changes `a`'s source
    hash, so `a` rebuilds and its new record walks `o`.
  - A qualified use `p/x` through `(import [(o p) []])` loads `o` at the
    use and records it as a lookup dependency, so an edit of `o` misses
    `a`'s entry.
  - An edit, creation or deletion of `o.cl` while `a` only null-imports it
    changes nothing `a` compiled against, so `a` keeps its hit.
  - `(import [prelude []])` suppresses the fallback bit by its spelling,
    which `a`'s source hash covers; it adds no prelude edge, as before.
- **No cache step.** The record's shape does not change. An entry written
  before the change and still holding `o` validates while `o`'s current
  key matches and misses once otherwise; the rebuilt entry omits `o`. The
  modules this defect affected never had an entry written, so none is
  stale.

**Module rows (`dev`), in `src/cache/dependency_record.rs` tests:**

1. `ModuleEdges::of_table` for a table holding `(import [o []])`,
   `(import [(o2 p) []])` and `(export [o3 []])` holds none of `o`, `o2`
   or `o3`; a table holding `(import [o [f]])` holds `o`.
2. `build_dependency_record` for that first table, with `o` never loaded,
   is `Settled`, and `record_manifest_entry` writes the entry rather than
   deferring it.
3. A lookup dependency on `o2` through the alias-only spec, with `o2`
   loaded, puts `o2` in the record, keyed by its source.

**Detection proof:** with the `names_load` filter removed, row 2 reads
`Unsettled { member: o }` and the entry is deferred; with it, `test`'s
end-to-end repro (`a.cl` null-importing `o`, run twice) takes a cache hit
on the second run and logs no deferral, and its control, a real import of
`o`, hits as well.

## 19. No source module is named `platform` (Q-0065)

**Ruled** 2026-12-16, verbatim "Q65: platform is an illegal name for a
module". **Built in S130 Wave 3f.** `(mod platform)`, the platform name and an alias are
refused by the frontend as a reserved word. This section refuses the
name when a file gives it. The ruling names `platform` only: a file named by
another reserved word stays accepted, and so do `platform_x` and
`platform-x`.

**In overview.** One judge in `src/pipeline.rs` says whether a path may be a
source module's. The module-file resolver asks it and finds no file for a
refused path, so no route can load one. Two sites ask it again to say why.

### 19.1 The judge

- **The rule** (language §8.1.2)**:** a path with a component that is exactly
  `platform`, at any depth, is never a source module. It compares components,
  not a string prefix.
- **The resolver asks it.** `resolve_module_file` answers none for such a
  path. It is the one resolver of every module-file question, so this covers
  imports, exports, qualified references, `/mod`, an ancestor, the static
  walk, record validation, the cache restore walk, trait homes and the
  `/search` index, and a library directory as well as the project root.
- **A nested name** such as `m.platform` is already no module: `m` must
  declare it (language §8.1.1), and the frontend refuses that `mod`. The rule
  covers it so that a request for an undeclared `m/platform.cl` says why.
- **A loaded platform is untouched.** The load drive answers a path that has
  a table before it asks for a file, and a platform has no file.

### 19.2 The two refusals

| Site | When | Effect |
|---|---|---|
| `CompilerSession::new` (`src/session_v4/lifecycle.rs`), first | the entry module's path is refused | no session, cache directory, backing file or prompt; exit 1. It covers `--run`, `--link`, the `--test` child and REPL startup, with or without the file |
| `drive_load` (`src/process_form/dependency.rs`), after the table test and before the resolver | the path is refused, and a file exists for it or for its prefix that ends in `platform` | the located refusal at the import, export or reference. The asker fails as for any failed import |

- **The message** names the file and says that `platform` is a reserved word
  and cannot name a module (language §8.1.2). It ends "rename that file or
  directory". An entry with no file has nothing to rename, so its message
  ends "choose another entry name". Both wordings are beside the judge.
- **With no such file** the drive reports "not found", as now. That is what a
  program reads when it imports `platform.stdio` and forgets `(platform
  stdio)`. A `platform/` directory with no `platform.cl` was refused before
  this ruling; its message changes only by naming the rule.
- **The prompt commands.** `/mod`, `/exports` and `/doc` ask
  `has_module_file` before they load, which alone would say "not found". They
  print the same refusal when the file exists. The current module stays.
- **The entry's position** is the placeholder the batch formatter gives an
  error about no text (Q-0064, "B for now").
- **A save.** A saved module that begins to import `platform` fails its
  reload and locks the session, like any refused import; a save that removes
  the import repairs it. `platform.cl` is never mapped, so creating or saving
  it does nothing.
- **An unrequested `platform.cl`** is not refused: no module has that name
  until something asks for it.

### 19.3 Cache and public API

- **It needs an older entry refused, and takes no step of its own.** A reader
  whose only edge to `platform.x` was a macro has a settled record without
  it. Such a record validates, so the reader would restore without asking for
  `platform.x`, and an illegal program would run. S130's other
  `CACHE_SCHEMA_VERSION` steps refuse every entry written before the sprint:
  row GS-1 took 48, and typecheck's later step took 49.
- Any other old record names `platform` or `platform.x` as a source member.
  The resolver then finds no file, the key is none, and the entry misses.
- **Public API:** +0. No frontend line is needed, because the rule is one
  word and the frontend's reserved list stays private.

### 19.4 Evidence

**Module rows** (`dev`).

1. The resolver answers none for `platform`, `platform.x`, `platform.a.b` and
   `m.platform` with each file present, in the project root and in a
   library directory. It answers the file for `platform_x`, `platform-x`,
   `platformx` and `plat.x`.
2. `CompilerSession::new` refuses the entry `platform`, with and without the
   file, and creates no cache directory. It accepts `platform_x`.
3. The drive refuses an import, an export and a qualified reference of
   `platform`, and an import of `platform.x`, at the form's span, naming the
   file; no table and no file mapping exists afterwards. With no file it
   says "not found".
4. With a platform `x` loaded and `platform.cl` and `platform/x.cl` on disk,
   an import of `platform.x` reads the platform.
5. A record naming `platform.x` by a source key misses.
6. `/mod platform` prints the refusal and leaves the current module.

**Detection proofs.** Without the judge in the resolver, rows 1 and 5 fail.
Without the test in `CompilerSession::new`, row 2 fails. Without the test in
the drive, row 3 says "not found". A string-prefix test in the judge fails
row 1's accepted names. Testing before the table fails row 4.

**End to end:** `qa`'s cell PN1 (condition 111).

**Grade.** *Structural* that no source module gets such a path: the resolver
and the session constructor are the only sources of a module's file and of
the entry's name. *Measured* that each route says why, by rows 2, 3 and 6.

### 19.5 The faults this closes, route by route

Probed 2026-12-16 with the tree's debug binary. Each fault of §7.4 needs a
table built from source at a `platform.` path.

| Route to such a table | Before | Now |
|---|---|---|
| `platform.cl` declares the child | accepted | refused |
| `platform/x.cl` with no `platform.cl`, by import or qualified name, with or without a loaded platform `x` | already refused: `platform` has no source file | refused |
| `m/platform.cl` that `m` does not declare | already refused: `m` does not declare it | refused |
| `(mod platform)` in the entry, in another module, or with an inline body | already refused by the frontend | the same |
| an import or export alias named `platform` | already refused by the frontend | the same |
| `platform.cl` in a library directory | accepted | refused |
| `platform` as the entry, with or without a file | accepted | refused |
| `cranelisp platform/x.cl`, or a directory `platform` as the project | the module is `x` or `user` | the same |
| a warm cache written before the change | restores | misses, by the schema version (§19.3) |

**A separate fault** found by the same probes, a misspelled member of a loaded
platform that never ended, involves no source module. §20 closes it.

## 20. A load request without progress is refused

**Built in S130 Wave 3f; not yet accepted.** As first built, its refusal could
meet a dotted entry not yet registered, by timing. §20.6 fixes that, and
§20.7 closes a maker it missed; both are built. The end-to-end cell PM1 is accepted. Found while probing §19 (§19.5).

**In overview.** A module that no load made, such as a platform, had no
"loaded" record in the scheduler. So a reference to a member it lacked asked
for a load that could not happen, and the scheduler granted a retry at once.
Now every table that is ready without a load has that record, and the
scheduler refuses a retry when nothing is loaded or loading.

### 20.1 What happened before

Probed 2026-12-16 with a copy of the tree's debug binary and the
`test-capture` platform, here `p`.

| Reference to an absent member | Before |
|---|---|
| `(platform.p/zz)` in the entry or an imported module, `--run` and `--link` | never ends, one core busy |
| `:platform.p/Zz` in a type position; a macro body that calls it | never ends |
| A save, at the prompt, of a loaded module that now holds it | **the session hangs at its next turn** |
| The same at the prompt | "in-memory codegen incomplete for 'platform.p'" |
| In a prompt `begin` | "internal: module 'platform.p' was not loaded before its member was checked" |
| `/type (platform.p/zz)` | "module 'platform.p' is not loaded", which is false |
| `(import [platform.p [zz]])` | refused: not found in the module |

**The mechanism**, before the fix. Two scheduler answers disagreed about a
module it does not track.

1. `gap_verdict` answers `Load`: `p` is not registered, was never terminal
   and is not seeded.
2. The drive finds `p`'s table, so it loads nothing, and asks the scheduler
   to block the asker on `p`.
3. `block_for_typecheck_as` asks `ready_for_declaration_locked`, which
   answers *ready* for any unregistered module. It requeues the asker at
   once, and the attempt repeats with the same answers.

**The control.** One program, with the same loaded platform and the same
reference, differing only in the scheduler's record. An imported module first
loads a source module at the path `platform.p`, so the path has been
terminal; then the platform is loaded over it. The reference is refused:
"module 'platform.p' has no member 'zz'". (§19 makes that program illegal;
row 1 below holds the same control.)

**Other loaded kinds.** The loop needs a table, no registration and no
"loaded" record.

| Kind | Loops? |
|---|---|
| `primitives`, `macros` | no: the seed list is tested by name. Probed |
| A source module, empty or restored; the entry; a module that failed at the prompt | no: registered, once terminal, or its table purged. Probed |
| A module the scheduler forgot after it compiled | no: the terminal record keeps it. Read |
| A failed, reset module between its reset and its table's purge | the same three facts hold for that interval. Read, not observed; §20.3 closes it |
| A future module made without a load | it would have, until someone added it to the list; §20.3 now refuses it |

### 20.2 One "loaded" record

- **The scheduler holds it.** Its `loaded` set is the modules that have been
  loaded: each that reached a terminal typecheck, and each whose table was
  installed ready without one. One operation, `install_ready`, adds the
  second kind and covers the table's insert (§20.6, change 3).
- **Its two callers** are `StagedPlatform::retain` and the session's
  construction, for the seeded modules.
- **No readiness reader tests the seed list.** `gap_verdict` and
  `fq_module_is_loaded` ask the scheduler only. So does the search index's
  dependency test. The list keeps its other uses.
- `forget_module` clears the record with the module, as now.
- **A platform published during the attempt** is loaded now but was not at
  the observation. The verdict is `Load`, the asker retries once, and the
  retry's observation shows it loaded. That is int §6.3.2's rule, unchanged.

### 20.3 A retry needs progress

- **`block_for_typecheck_as` decides a whole-module wait in three outcomes**,
  under its one lock:
  1. the needed module is registered and ready, or is unregistered with the
     loaded record: requeue, as now;
  2. it is registered and not ready: wait, as now;
  3. it is neither registered nor loaded: an error at the reference, "module
     'x' is not loaded and no load of it is in progress". It registers no
     waiter and does not requeue.
- **`ready_for_declaration_locked` did not change.** It answers *ready* for
  an unregistered module, and the signature barrier and the covered set rely
  on that: a member that never registers has no transition to wake a waiter.
  The fault is granting a retry on that answer, so the test sits where the
  retry is granted.
- **The prompt's wait agrees.** `wait_module_declaration_ready_blocking`
  returns at once for an unregistered module with the loaded record. It
  errors, as now, for one without.
- **Why the loop cannot recur.** A retry follows only outcome 1 or the end
  of a wait in outcome 2. In outcome 1 the next observation shows the module
  ready, so a second gap on that member is `Absent`. Only a reset or a reload
  takes readiness away, so those events bound the retries. A module kind
  that forgets its record is refused with outcome 3 and cannot spin.
- **The interval of a failed module's purge** gives outcome 3. The asker's
  dependency has just failed, so a refusal is right. §20.6 removed the
  interval.

**Rejected.**

- *Add platforms to the seed list, or test the published interfaces in
  `gap_verdict`.* It fixes this kind and leaves the retry without progress.
- *A retry limit.* The prompt has one (`MAX_DEP_RETRIES`). It turns a wrong
  answer into a late one, and a long legal chain can reach it.
- *Keep a platform registered with the scheduler.* It would then need a pool,
  a text and an object state, and every wait on all modules would count it.
  §20.6 registers it only while its table is installed.

### 20.4 Module rows (`dev`)

1. **Verdict:** with a platform retained before the observation, an absent
   member is `Absent`. Retained after it, the first answer is `Load` and the
   retry's is `Absent`. With the table inserted and no record, it is `Load`.
2. **The pass:** a pool module with `(platform.p/zz)`, and one with a type of
   `platform.p`, fail on the first attempt with "has no member", located at
   the reference. One whose macro body calls `platform.p/zz` fails on the
   first attempt with the refusal an ordinary module gives there (§20.5). A
   member that exists compiles in the value and macro positions. A platform
   exports no type, so the type position's control is an ordinary module: its
   existing type compiles, and an absent one gives the same refusal.
3. **No progress:** `block_for_typecheck_as` on a module neither registered
   nor loaded answers outcome 3, with the asker not queued and no waiter. On
   a loaded unregistered module it requeues; on a registered one it waits.
4. **The prompt:** the turn, the `begin` and `/type` each answer "has no
   member", and the next turn answers. A save that puts the reference in a
   loaded module fails that module's reload on its first attempt, with "has
   no member", and locks the session, as the same save naming an ordinary module does; the next
   turn gets the locked refusal, and a repaired save unlocks it.
5. **The seeds:** `primitives` and `macros` have the record before the first
   attempt, and `(macros/zz)` is refused as now.
6. **A refused platform** has no record.

**Detection proofs.** Without the call in `retain`, rows 1 and 4 fail, and
row 2 fails with outcome 3's text instead of hanging, which shows §20.3 works
alone. With outcome 3 requeueing again, row 3 fails. Without the
construction's call, row 5 fails. Each row bounds its attempts, so a
regression fails and does not hang the suite.

**Risk.** A route can rely on the old answer by timing, which the full suite
cannot show. `review` found one. §20.6 lists every route and fixes it.

### 20.5 End to end, effects and grade

- **For `qa`:** the misspelled member under `--run`, `--link` and the prompt;
  in the entry and in an imported module; in a value and a type position; and
  the save at the prompt, after which a repaired save answers. Each has a
  time limit and the ordinary module's refusal as its twin.
- **In a macro body** the refusal is the one an ordinary module gives there,
  "unresolved cross-module reference" (int §6.3.2).
- **Cache:** no step. No stored form changes, and a program that hung wrote
  no entry for the module that held the fault.
- **Public API:** +0; every item is in `src/`.
- **Grade.** *Structural* that a wait without progress cannot requeue: one
  function decides it under one lock. *Measured* that each ready table has
  its record, by rows 1 and 5. That no valid program meets the refusal is
  §20.6's.

### 20.6 No table without a load (follow-up)

**Built in S130 Wave 3f; rows accepted by `qa`, the build not yet accepted**
(evidence delta
[§13.21 and §13.23](../../tests/plan/s130-evidence-delta.md), grade B, a
regression). The fault was read in source on 2026-12-16; no run has shown it.
*Today* below means before this build.

**The fault.** int §7.1 says that a table exists only for a registered module.
The entry breaks it. Its table stands from the session's construction, and
`register_module_with_source` loads a dotted entry's ancestors before it
registers the entry. If `a`'s pass reaches `a.b` in between:

| `a` holds | Result |
|---|---|
| `(a.b/f)`, or a type of `a.b` | before §20, a retry until `a.b` was registered; now outcome 3, and a valid program is refused |
| `(import [a.b [f]])` or an export | `dependency_table_is_ready` answers *ready* for an untracked module, so the import reads a table with no definitions: a false "not found in module". This is older than §20 |
| nothing, but `a` is restored from the cache | `a` completes without waiting for its declared child `a.b` |

**In overview.** The entry takes a load claim, as every other load does.
A platform's install and a failed load's reset each stop leaving a table
without a scheduler state. One predicate reads readiness, so any state missed
here is refused by one fixed text and never read as ready.

#### The changes

1. **The entry claims its load.** `register_module_with_source` takes
   `claim_module_load` once its text has parsed, before it writes the table.
   It writes the head through `publish_module_head`, establishes the
   ancestors, and ends the claim with `register_fresh`. An ancestor's pass
   that meets the entry then waits on it, as on any load.
   - A refusal by step 5 ends the claim with that error, and the caller
     returns it. The entry then stands `Failed` in the scheduler, so a
     module waiting on it is refused by it. An entry refused because an
     ancestor's file cannot be read or parsed now *waits* on that ancestor,
     as any dependent does (REPL lifecycle §1.3.1): the prompt's report names
     the ancestor's file once, not both files, as REPL §14.5 requires.
   - A lost claim means the module is already registered. The call then
     queues nothing and waits, as today.
   - **The claim is held across the ancestors' loads**, an exception to the
     rule that a claimant's section loads and waits for nothing (int §7.1).
     It is safe because a thread waits for a claim's end only when the module
     has no table, and the entry has one. Pool modules that need the entry
     park; they hold no thread. A restored writer whose trait home is the
     entry finds it unpublished and is rebuilt from source.
2. **The order cannot be written wrongly.**
   - `establish_dotted_ancestors` and `publish_module_head` take a
     `Registration`, which only the scheduler makes. The entry passes its
     claim's, and a rebuild passes its hold's. Loading an ancestor before
     the module is registered then does not compile.
   - `register_module_continuation`, `register_module` and the
     `re_register_module` pair become test-only. Production registers through
     `claim_module_load` or `hold_for_rebuild` alone, and each queues only
     through the value it returned.
   - `apply_module_preamble` and `record_declared_children` go; their one
     production caller was the entry.
3. **A platform's install is claimed.** One scheduler operation replaces
   `note_installed_ready`: it claims the module, runs the caller's table
   insert, then in one critical section adds the loaded record, removes the
   registration and releases the waiters. `retain` uses it, then returns to
   the search index any module deferred on the platform. The index's own
   recheck, `dependency_settled`, must answer yes for an untracked module with
   the loaded record; today it answers no, which would strand a module
   deferred just after the install. Recording before
   inserting would not do: an observation between the two would read the
   platform as ready before its table was there, and int §6.3.2 would answer
   a false "has no member". The session's construction uses the same
   operation for the seeds, before any worker starts.
4. **A failed load's table goes before its registration.** Today every reset
   removes the registrations and then purges the tables. In between, the
   tables are untracked, and a worker that loads one again can have its new
   table purged. One session operation now takes the failed modules outside
   `held`, drops each table that never compiled, and then resets exactly
   those modules. In the interval a reader finds no table, and its wait is
   refused by the standing failure.
5. **An emptied module is rebuilt under a hold.** `restart_entry_empty` takes
   `hold_for_rebuild`, replaces the table, and releases the hold with an empty
   source; an error fails the hold, as a rebuild's does. At startup the reset
   returns the entry's record and leaves it registered `Failed` until that
   hold. `reach_user` uses the same operation when `user.cl` fails to load.
   Its blank table insert, which has neither registration nor record, goes;
   load drive §2.5 already asked for this.
6. **One readiness predicate.** `dependency_table_is_ready` goes, and its
   readers ask `fq_module_is_loaded`: an untracked module is ready only with
   the loaded record. `ready_for_declaration_locked` still answers the
   signature barrier alone (§20.3).
7. **One fixed text.** Outcome 3 and the prompt's declaration wait give the
   same message, from one place: "module 'x' is not loaded and no load of it
   is in progress". The prompt's wait says "in-memory codegen incomplete"
   today.

#### Every site that makes a table

| Site | What tracks the module before the table |
|---|---|
| Session construction: the seeds and the entry | no worker runs, and no module can be queued before the entry's claim (changes 1 and 2) |
| `publish_module_head`: a dependency's load, the entry, a rebuild | the claim, the claim, the hold; required by its signature |
| `install_cached_table` | the restore's claim |
| `preload_entry_slot_assignments` | writes the entry's table before its claim, with nothing queued |
| `StagedPlatform::retain` | the install's claim (change 3) |
| `displace_table`: a rebuild, a waiting module, an emptied module | the hold (change 5 for the last) |
| `ensure_module_exists` in a pass, the cluster body, a turn, `begin`, `/type`, `/time` and `/mem` | the module is the pass's own, or the prompt's, and is registered; the call found the table there. §20.7 removed these calls |
| `save::apply_preamble_edit`, from the agent's `set-preamble` | **nothing.** `review` found this site, which the table had missed; it is gone (§20.7, §22.2) |
| Removal: an unload, a refused rebuild | the table goes first |
| Removal: a failed load's reset | the table goes first (change 4) |

#### Every site that queues a module

| Site | Why registration precedes it |
|---|---|
| `queue_fresh_claim`, `fail_load_claim`, `publish_restored_claim` | reached only from a claim, which is the registration |
| `release_rebuild` | takes the hold's `Registration`, and does nothing unless it is current |
| A stale report's pending re-registration | acts on the state of a registered module |
| `try_unblock_locked` | returns when the module is not registered |
| `register_module*`, `re_register_module*` | test-only (change 2) |

#### Every wait on a whole module

| Site | Why the module is registered or loaded |
|---|---|
| `asker_wait`, for every asker of the drive, after *present* | the module has a table: the first table above |
| `asker_wait` after *started* | the drive won the claim, or lost it to a registered module |
| The implicit prelude's `block_dep` | the same two answers, in `inject_prelude_if_needed` |
| `register_dep_for_eval`: a turn, `begin`, `/mod`, the measured commands; and `begin`'s own `block_on` | waits on the module the drive answered |
| `await_in_flight_child` and both signature barriers | an untracked member answers *ready* by design. A member with a table is tracked; one with none has no signatures to read, and its reference drives it |
| A rebuild, an emptied module, startup recovery, `/run-tests` | after the hold's release, or after testing that the module is registered |
| The trace recompile's wait on `prelude` | ignores the answer: an absent prelude is settled |

After *started*, a load can fail and be reset before the wait is recorded.
The wait then gets outcome 3 for a module that has just failed. The asker is
refused either way.

#### Rows, proofs and grade

**Rows** (`dev`). The tree is `a.cl` with `(mod b)` and the entry `a.b`. A
hook in the session thread, after the ancestors are established, and the
existing gap hook in the worker fix the order. Each wait is bounded.

7. **Ancestor first:** the session thread stops until `a` is blocked on `a.b`,
   then goes on. **Entry first:** `a`'s pass stops until `a.b` is queued. Each
   order runs with `a` holding `(a.b/f)`, an import of `f`, and a type of
   `a.b` in a parameter. All six compile and answer.
8. **Restored ancestor:** a warm start with `a` restored and the session
   thread stopped at the hook: `a` is published and not complete, and
   completes after `a.b`.
9. **Refused entry:** with no `(mod b)`, no table, and a file of `a` that does
   not parse, the entry ends `Failed`, no waiter is stranded, and the prompt
   opens locked with the report that change 1 states. Then the repair: a save
   of `a` that parses, after which the entry builds and the session unlocks.
10. **Platform:** with the install stopped after its insert, a module that
    imports an existing member waits and then answers, and one that names an
    absent member waits and then gets "has no member". A qualified reference
    to an existing member needs no wait: the table arrives whole, so it
    resolves at once and correctly. A module the search index defers on the platform is
    indexed, whether it is deferred before the install ends or just after.
11. **Reset:** with the reset stopped after the purge, a reader of the failed
    module is refused by its failure, and after the reset a new load of it
    keeps its table.
12. **Empty `user`:** after a retirement to a `user.cl` that does not compile,
    `user` is registered, terminal and empty; the session is locked; and a
    save that compiles releases it.

**Detection proofs.**

- Planted: the entry registered by the test-only operation after its
  ancestors. Row 7's three *ancestor first* legs fail with the fixed text and
  its three *entry first* legs pass, which is the negative leg. Row 8 fails:
  `a` completes early.
- With change 6 also undone, the import leg fails with "not found in module"
  instead, which shows that the predicate closes the older face.
- The old order in `retain` fails row 10, and the old order in the reset
  fails row 11. The blank insert fails row 12.

**The count.** `dev` reports how often the fixed text occurs over the full
run. The expected count is zero outside row 3 and the planted runs. A site the
tables above missed shows itself there only if its timing occurs, so the
count supports the tables and does not replace them. Row 7's plant proves
that the text is reached.

**For `qa`.** DE1 holds the shape end to end. The import in the second row of
the fault table is a second, older face: its leg belongs in DE1.

**Grade.**

- *Structural:* no ancestor loads, and no module's head is written, before the
  module is registered; no production caller queues an unregistered module;
  and an untracked table without a record is never read as ready or retried.
  The first two rest on `dev` showing that `Registration` has no constructor
  outside the scheduler, and that the test-only operations do not compile
  into the binary.
- *Measured:* rows 7 to 12, each with its planted order.
- *Asserted, and since falsified (§20.7):* that the first table lists every
  maker of a table, because the session's map accepts an insert from any code
  in the crate. *Falsifier:* an
  insert or `ensure_module_exists` call outside it, or the fixed text in any
  run outside row 3.

**Rejected.**

- *Register and queue the entry before its ancestors load.* The entry would
  compile before step 5 had judged it, and a refusal would have to undo it.
- *Let outcome 3 wait for a table with no registration.* A platform that lost
  its record would hang again, and the import would still read an empty table.
- *Insert a platform's table under the scheduler lock.* Any caller that holds
  a table guard when it asks the scheduler would then deadlock.

**Effects.** +0 public API; every item is crate-private in `src/`. No cache
step: no stored form changes meaning.

**As built**, read in source.

- The scheduler's operation is `install_ready`; a failed load's reset is
  `reset_failed`, on the session and on the scheduler; the emptied module's is
  `rebuild_empty`. The fixed text is `SchedulerError::NotLoaded`.
- `Registration` has a private field and is made only in the scheduler. The
  operations change 2 names are `#[cfg(test)]`. The first structural claim
  therefore holds.
- `retain` records the platform's interface before its table, both inside the
  claim. This is right: an importer's dependency record is keyed by the
  interface, and a table visible without one would leave that record
  unsettled.
- **Corrected by §20.7.** This build asked the scheduler twice in
  `fq_module_is_loaded`, so a failed module reset between the two read as
  *ready* (change 4 there). `review` also found a maker outside the first
  table, which falsified the asserted grade.

### 20.7 The agent's preamble edit, and a checked list of table makers

**Built in S130 Wave 3f, not yet accepted**; rows accepted by `qa` with its
amendments. The refusal stands. The user's direction (2026-12-17, [S130 user rulings](../../sprints/archive/sprint-130.md), Q-0066): the agent should do only what a user can do, so it stays with the current module and switches with `/mod`. Grade B for the edit and D for the double read (evidence delta [§13.33 and §13.34](../../tests/plan/s130-evidence-delta.md),
cell AG1). *Today* below means before this build.

**The fault, observed.** `set-preamble ghost …` on a module not yet loaded
makes an empty table for `ghost`. Nothing registered it, so every later import
of `ghost` is refused for the rest of the session. The agent also prints
"recorded ghost's preamble", and `ghost.cl` is unchanged, because the edit
regenerates only the current module's file.

#### What the edit should do

| Target | REPL specification | Today |
|---|---|---|
| the current module | written at the head of its file (§17.15.2) | does so |
| another loaded module | the same: the rule names *the module's* file and makes no exception | changes the table only, and reports "recorded": a false report |
| a module not loaded | **silent.** `/doc` loads its argument (§17.5.1), but no text says whether an edit does | the fault above |

**The user's question** has two answers, and both satisfy the import.

- **A. Refuse.** The agent records only the current module's preamble, and
  says so before it asks. The user enters the module with `/mod`, which loads
  it. Small, and it never reports a false record. It leaves the second row
  unsupported, so the specification would need to state the limit.
- **B. Load, then record in that module's own file.** This gives the second
  row as written. It needs a writer that replaces only the leading comment
  block: regeneration does not keep other comments (REPL §15 leaves them
  unspecified), and the user may never have edited that file at the prompt.
  It also needs a rule for library files and for a target that a failing
  ancestor holds.

**A is built**, whichever is chosen; B would replace `preamble_target`'s
refusal and no more. I recommend A for this sprint and B when someone wants
it.

#### The changes

1. **The refusal.** `run_document_edit` resolves a preamble's target straight
   after the lock refusals, before it shows or asks anything, with or without
   `--yes`. A target that is not the current module is refused: "cannot record
   `ghost`'s preamble: only the current module's can be recorded, and that is
   `user`; enter `ghost` with /mod first". Nothing changes in the session.
   The edit has no call that can make a table, and the tool's description to
   the model says *the current module*.
2. **No call makes a table it does not need.** The other production calls of
   `ensure_module_exists` on the session's map go: `set_current_module` in
   `worker.rs`, the cluster body, the turn, `begin`, `/type`, and `/time` with
   `/mem`. Each becomes a debug assertion that the table is there. Session
   construction keeps its one call. **Construction also records the root
   module `""` as loaded**: it holds the special forms, has a table in every
   session, and had no record. The run-time check of change 3 found it at
   once.
3. **The list is checked, not kept by hand.** Two checks, because each sees
   what the other cannot.
   - *A source census*, beside the parse census in `src/source_text/tests.rs`
     and on its walk. It lists every production function that calls
     `ensure_module_exists` or `install_module`, or calls `insert` or `entry`
     on a receiver whose name ends in `tables`, and compares the list with a
     fixed one. It joins a chain broken over lines, as `displace_table`'s is.
     It reads source, so it sees code no test runs and code
     behind any feature. A new maker fails it until its author adds it with
     what tracks the module.
   - *A run-time check*, in debug builds. After startup and after each line,
     the prompt loop stops with an error if the session map holds a module
     that is neither registered nor recorded as loaded. It sees a table made
     by another crate or through another name, at the line that made it and
     not at a later import. Removals happen only on the prompt's thread, so
     none is under way when it looks. It sits in the loop and not in the line
     handler, so unit fixtures that insert tables directly do not meet it.
4. **One readiness read.** A scheduler method answers under one lock:
   registered and ready for declaration, or untracked with the loaded record.
   `fq_module_is_loaded` asks it first and the map second. A table goes before
   its registration and its record, so the opposite order could find the table
   and then a record that outlived it. `ReadinessObservation` takes its answer
   from the same function, so "ready then" and "ready now" are one rule.
   `is_ready_for_declaration`, which answers *ready* for an untracked module,
   becomes test-only; only the signature barrier keeps that answer.

**The census's fixed list** is in
`every_maker_of_a_table_is_listed_with_what_tracks_its_module`
(`src/source_text/tests.rs`), and each entry there says what tracks the
module. They are of four kinds:

| Kind | Functions |
|---|---|
| session construction, before any worker runs | `seed_session_symbol_tables` (two), `bootstrap::ensure_module`, `preload_entry_slot_assignments` |
| under a claim or a hold | `publish_module_head`, `install_cached_table`, `displace_table`, and the session's insert in `src/platform.rs`'s `retain` |
| a caller's own map, with no scheduler | the other insert in `src/platform.rs`'s `retain` |
| a private copy that no load reads | in `worker.rs`, `instantiate_captured_demands` (two) and `plan_staging_commit_inner`; in `index_worker.rs`, `index_from_source` and `new` |

The design's own list, made by a search, lacked the two in `index_worker.rs`.
The census found them, which is the case for an executing list.

#### Can making a table require a `Registration`?

**Not within `src/`.** The session's map is a `DashMap`, which inserts through
a shared reference, and every pass, typecheck and the backend take that
reference. A wrapper in `src/` that lends it lends the insert too.

It can be made structural in one way: the binary owns the map, its one insert
takes a `Registration` or a named construction seed, and every other reader
gets a view with no insert. The view is a types item, so it changes the
signatures that take the map: about 20 lines in the `types`, `typecheck` and
`backend` baselines, some 110 mentions in `src/`'s production code and 85 in
the other crates', and the fixtures. `arch` would have to review it first. I
do not recommend it for this fault: changes 2 and 3 cost one small step, and
no fault has come from outside `src/`. The trigger is a maker that both checks
miss, or any other reason to change those signatures.

#### Rows, proofs and grade

**Rows** (`dev`), continuing §20.6's.

13. **The edit.** For a target with a file and no table, and for a loaded
    module that is not current, each with and without `--yes`: the refusal,
    no question asked, no table added, the other table's preamble unchanged,
    neither file changed, and no "recorded" printed. Twin: the current module
    is recorded, in its table and its file. AG1 holds the import end to end.
14. **The census** equals the list. Twin, on planted text: an insert, an
    `entry` on a broken chain and an `ensure_module_exists` in production code are found, and
    the same three inside a test are not.
15. **The run-time check**, on its predicate: a table inserted with no
    registration is named; a registered module, a platform and a seeded
    module are not. The check is compiled under `debug_assertions`: the suite's
    binary and every development build carry it, and the release binary does
    not.
16. **The readiness method**, one case each: registered and published;
    registered and in flight; registered and failed; untracked with the
    record; untracked without it. Only the first and fourth are ready. An
    observation taken in each state answers the same.
17. **The window.** With a failed module reset by a hook between
    `fq_module_is_loaded`'s two reads, the answer is *not loaded*, and the
    asker is refused because "module 'w' is not loaded", never by a name
    missing from it. The original failure cannot be named: the reset removed
    its record. That is right, and is what §20.6 says of a load reset before
    its waiter is recorded. The load that failed reports its own error, and
    the next reference loads the module afresh.

**Detection proofs.** With construction recording only the importable seeds, as
it did, row 15 fails: the root module is named after startup. This restores
the old behaviour. An `ensure_module_exists` planted in
`save_document_edit` fails row 14. (§22's step 1 removed
`save::apply_preamble_edit`, where it stood.) Removing change 1 as well fails
row 13 and stops AG1's session at the edit's own line, which proves the
run-time check in the loop. Restoring the two scheduler reads, with the hook
between them, fails row 17. Answering *ready* for an untracked module fails
row 16's fifth case.

**A hit at first run is a finding**, and is not added to the check as an
exception. There was one, the root module of change 2. It was repaired by
recording the module, so the check has no exception.

**Grade.**

- *Structural:* the readiness answer, since one function under one lock gives
  it; and that the edit makes no table, since it has no call that can.
- *Measured:* that no table stands without a registration or a record, by the
  census and the run-time check, each with its planted fault. The release
  binary has no run-time check, so there the grade rests on the census and on
  what the suite ran in debug builds.
- *Residual:* a maker that reaches the map under another name, or in another
  crate, on a path no test runs at the prompt. `--run` and `--link` have the
  census only. Typecheck's three calls are of this kind; each is for the
  module being compiled, which change 2 asserts has a table. *Falsifier:* the
  run-time check stops a session, or the fixed text appears outside its
  planted rows.

**Effects.** +0 public API; no cache step.

## 21. The linked executable stands beside the entry's source

**Built in S130 Wave 3f; rows accepted by `qa`, the build not yet accepted.**
Grade C (evidence delta
[§13.29 and §13.31](../../tests/plan/s130-evidence-delta.md), cell LA1).

**Required** (REPL §0.2.1.1): the executable takes the stem of the entry's
source file, in that file's directory. `--link a.b` reads `a/b.cl`, so it
must write `a/b`. It wrote `a.b` in the project root.

**The cause.** `derive_link_output_path` joined the project root and the module
*name*. That agrees with the rule only when the source is directly in the
project root.

**The change.** The function takes the entry's source file in place of the root
and the name, and answers that path with its `.cl` extension replaced by the
platform's executable extension, or by none. Its one caller,
`link_accepted_entry`, passes the file the session recorded when it resolved
and read the entry (`file_path` on the entry's typecheck product). It does not
resolve the module again, so the executable stands beside the file that was
compiled. No site looks at how the target was spelled.

| Target | Source | Executable |
|---|---|---|
| `a.b` | `a/b.cl` | `a/b` |
| `a/b` or `a/b.cl` (root `a/`, entry `b`) | `a/b.cl` | `a/b`, as now |
| `a.b.c` | `a/b/c.cl` | `a/b/c` |
| `dir/a.b` (root `dir/`) | `dir/a/b.cl` | `dir/a/b` |
| `mymod` | `mymod.cl` | `mymod`, as now |
| a directory | its `user.cl` | `user` in that directory, as now |
| an entry found only in a library directory | `lib/m.cl` | `lib/m`; before, the project root |

- **`-o`** still wins, verbatim.
- **An entry with no source file** cannot reach the link: a batch mode refuses
  it before it registers anything (REPL §0.5.5 rule 2). A missing record at
  the link is therefore an internal error that names the module. It is not
  replaced by a guess from the name.
- **A directory at the path** keeps its refusal. An entry `a.b` with children
  in `a/b/` now meets it and needs `-o`, as `app` beside `app/` does today.
- The `.cl` strip on the module name goes, because no name is read.

**Rows** (`dev`).

1. The derivation, over a source in the root, one and two levels down, and in
   another directory: the source's directory and stem, with the executable
   suffix. `-o`, absolute and relative, is returned unchanged.
2. A session linked by `a.b`, with no `-o`, writes `a/b` and leaves no `a.b`
   in the root. One opened on the root `a/` with the entry `b` writes the
   same path.
3. The same for `a.b.c`, and for an entry in a library directory, whose
   executable is beside the library's file.
4. With a directory `a/b/`, the link of `a.b` is refused, naming that path.

**Detection proof.** With the derivation from the root and the name restored,
row 2's first leg, row 3 and row 4 fail. Row 2's second leg passes, which is
the negative leg.

**Grade.** *Structural* that both spellings take one path: the derivation
receives only a source file. *Measured* by rows 2 and 3 that the file is the
one compiled.

**Effects.** +0 public API and no cache step. The executable moves for a
dotted entry and for one in a library directory; for `docs`, if a guide shows
either.

## 22. A save keeps the rest of the file (AG2, AG3)

**Step 1 built in S130 Wave 3f, with the correction `review` required (§22.2,
*The recorded text follows the edit*), and accepted. Step 2 is ready to build.** Found by binary `design` in source and reproduced by `qa` (evidence delta
[§13.34 and §13.35](../../tests/plan/s130-evidence-delta.md)). Step 1 needed
no ruling and is grade B; `qa` accepts its rows with three amendments, made
below. Step 2 carries out the user's ruling of 2026-12-17 (REPL [§15.4](../../repl/spec/15-session-persistence.md#154-regeneration-integrity) rules 4 and 5; [S130 user rulings](../../sprints/archive/sprint-130.md)); `qa`'s evidence for it is delta §13.50.

**The fault.** A save writes the whole file again from the session's table
([session persistence §1.2](session-persistence.md#12-stateless-generation)).
The table holds no comment between forms, no blank line and no order of
sections, so a hand-written file loses them. Each definition's own text,
with the comments inside it, survives already.

**In overview.** The session starts from the file's present text and changes
only the bytes of what changed. Two steps share that writer:

1. **An agent's document edit** changes one block of the file. It writes the
   file first and the session after.
2. **A definition at the prompt** changes the session first. The save then
   finds which forms of the file differ and replaces those.

### 22.1 What makes it possible

- **The file is the session's own text.** A save refuses to write when the
  file differs from what the session last loaded or wrote (the unseen-save
  check, [REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock)). So at
  every write, the text on disk is the text the table was built from or was
  last saved as.
- **Little is stored.** The save parses that text and gets each form's exact span. Step 1 names a form by the key its definition records under (`save::entry_keys`), as rehydration does. Step 2 adds one private field (§22.3). The spans the session stored at
  load are not used: they go stale at the first save.
  The extraction of an inline `(mod …)` body already edits its parent's file
  in this way (`extract_inline`, §35).
- **A reload or a rebuild carries nothing over.** It makes the file the
  source again, and the next save parses the new text.
- **The text is held, not read again** (§32, *One held text*). The save edits the
  text the session holds for the module, which is the file's as last read or written,
  with any change whose write failed. So a failed save heals, and a file that is gone
  can be written again with its comments.
- **The file changed on disk** since it was read: nothing is written, and the
  warning is today's. The watcher then reloads it.
- **No file yet:** the text a save would write is generated. A document edit is
  then made in that text (§22.2).

### 22.2 Step 1: a document edit

One pure function takes the file's text and the edit, and returns the new
text.

- **A preamble.** The leading comment block is replaced: its line count is
  that of the text `capture_module_preamble` returns. With no block, the new
  one goes at the first byte, with a blank line after it unless one is there.
  Clearing removes the block's lines and keeps the blank line below, so a
  comment beneath it does not become the preamble. The new preamble is an
  `Option`, and `None` clears.
- **No route clears one, and none is required.** Language §8.16.5 lets a tool
  *set or replace* a preamble, and REPL §17.3 and §17.15.1 define the agent's
  write in the same two words. "Clearing removes the block" (§8.16.5, REPL
  §17.5.2) says what the file must look like if a preamble is cleared. So the
  writer supports it, and `set-preamble` still refuses an empty text. A route
  would be a new capability for the user to ask for. It would be a tool of its
  own, about 30 lines and two rows, since an empty argument is more likely a
  malformed call than a request to delete documentation; and `spec` would first
  have to say what the agent shows and asks before it deletes.
- **A docstring.** The one form keyed by the function is found. Its docstring
  literal is replaced, or one is put after the name, with a space. Every
  other byte of the form stays, its comments included.
- **A check before the write.** The new text must parse to the old forms, with
  the named docstring alone changed, and must give back the new preamble. The
  bytes before and after the edited span must equal the old file's. If either
  fails, the edit is refused. The check finds the span itself, in the old
  text: the leading block's lines, or the one docstring literal or the point
  after the name. It does not take the span from the writer, which could
  otherwise report one wide enough to hide a lost comment.

**The order is what keeps the report honest.** Inside the module's bracket:
write the file, then set the field in the table, then record the file's
state and key, as a save does today. If the write fails, the bracket is
restored and nothing in the session has changed. So `/doc` agrees with the
disk without an undo.

- **Refused, not "recorded"**, naming the file: a failed write, a file changed
  unseen, or a file that cannot be parsed. The text is "user's preamble was
  not recorded: could not save user.cl: …", and "…'s docstring was not
  recorded: …" for a docstring. The middle phrase is one that AG3 accepts.
  A function with no form of its
  own in the file is refused too: one that a macro call made, or one whose
  last save failed.
- **A module whose file was already behind** stays marked so
  ([binary clean §4.3](s125-binary-clean.md)). The edit does not save the other
  changes, and the next definition does.
- **With no file on disk**, as after a first save that failed, the old text is
  the one a save would write now. The edit is made in it by the same writer,
  with the same check, and the result is the new file. So there is one rule,
  with or without a file: a function that a macro call made has no form of its
  own there and is refused, and any other keeps its comments. The new file
  holds everything the session holds, so the module then agrees with it. A
  module with an inline `(mod …)` body, or with an entry that has no recorded
  source, is refused. The first build set the docstring in the table and
  generated the file after. For a macro-made function that printed "recorded"
  over a file without the docstring, which REPL §17.15.4 forbids.
- **Files with an inline `(mod …)` body** can now take a document edit. A
  save of the whole file skips them, silently, to protect the body.

**As built**, read in source: the writer and its check are
`save::document_edit::edited_source`, pure over text; the order, the bracket
and the refusals are `save_document_edit` on the session. A docstring edit is
also refused when the file's form for the function is not the one the session
holds, docstring aside, which is how a failed save is recognised.

#### The recorded text follows the edit

**The fault**, found by `dev` and confirmed by `review` with controls, and
repaired. A docstring edit changed the file and the table's docstring, and
left the function's authored record with the old one. The next save found that
the two differed (`save::emit_decl_text`) and wrote the function from its
parsed form. Comments and layout inside the function were lost:

```clojure
(defn f "Old." [] ; KEEP-INNER
  1)
```

After `set-doc f New.` and then `(defn g [] 2)`, `KEEP-INNER` was gone. REPL
§17.15.2 requires an unrelated save to leave hand-written text verbatim, so
this belongs to step 1 and did not wait for the ruling.

**The change** (`EditedRecord`). In the step that sets the table's docstring, after the write
has succeeded, the function's record takes the same edit:

- its `source` becomes `edited_source` of *its own* text, the function the
  file's text goes through, with the record as a file of one form;
- its `sexp` becomes `documented` of its own form. Both must change. The save
  uses the text only if it parses to the form, so changing one alone loses the
  same comments.

Both are computed before the write. A record with no text, or whose text the
edit cannot be made in, keeps its text and takes the form; the save then writes
from the form. Position, origin, entry keys, macros used and
compiled pieces stay. A refused edit and a preamble edit change no record.

**Why not copy the new text out of the file.** The two can differ. If a save
failed after the user typed the same function again with a new comment, the
file's form equals the session's, so the edit is accepted, but only the record
has the new comment. Copying the file's text would lose it. Where the file is
up to date the two ways give the same bytes.

**What else reads the record.**

| Reader | After the change |
|---|---|
| the save | the function's text as the user wrote it, with the new docstring |
| `/source`, `/sexp`, `/info`, and the source the agent is sent | the new docstring. Before, they showed the old one while `/doc` showed the new |
| `/refs`, `/tests-for` | no change: they read symbols |
| the next `set-doc` of the function | compares the file with this form, docstring aside: no change |
| `/ast` | still the parse the function was compiled from, with its old docstring. Left: it reports the compiled definition |
| a macro's recompilation | none: only a function takes a docstring edit |

**A module already behind its file.** The function's own form must be in the
file, or the edit is refused and nothing changes. Otherwise the file and this
one record take the edit. The other records keep what the file lacks, the
module stays marked behind, and the next save writes them all, this function
with its comments.

Session persistence §11.3a had said that the stored form never changes. Its
reason was that the record equals the authored source. After an edit of the
file, the old record no longer does.

#### Which functions can be documented

**Every function that a save writes with one signature**, polymorphic and
constrained ones included. `docstring_target` asks the save's own rule
(`save::is_written_function`), so what can be documented and what a save
writes are one decision.

Before, `set-doc` refused a polymorphic function, with "only function
definitions persist a docstring across restart". **No text intended this.** REPL §17.15.4
refuses a symbol that is *not a user-defined function*, or whose docstring
would not survive a save. A polymorphic function is one, and its docstring
survives: the save writes the live docstring of every plain function.

**Where it comes from.** Sprint 94 accepted every `UserFn`, polymorphic ones
included. The Sprint 121 change of the callable model replaced that test, in
the agent's code, with "plain, and compiled to a concrete body"
(`992cb595`). A polymorphic function is a template, with no such body. The
types operation that sets the docstring accepts it, and says that it accepts
every state of a plain function. So this is a narrowing by translation, in
`docstring_target`, and older than S130.

**A function with several signatures is still refused**, as it was in Sprint
94. It is also user-defined, and the save keeps its docstring. Its repair
needs more: the types operation refuses an overloaded declaration, so that is a
public API change of meaning for `arch`. `qa` has reproduced the refusal and
graded it C (evidence delta §13.45, item 6).

### 22.3 Step 2: a definition at the prompt

The generator stops at a list: every entry the table holds, in order, each
with its form, its text and its record's facts. A second function, pure over
text, applies the list to the file's text. Everything the list does not name
stays.

#### How an entry finds its form in the file

The session compares, in this order:

| The file holds | What is written |
|---|---|
| the entry's own form, with the live docstring in place | nothing if the bytes are the same. If they differ and the entry's text is what the user typed, that text replaces the form (below) |
| for a named definition, a form that defines the name | the entry's text replaces that form's span |
| the form this entry **superseded** | the same. This finds an `impl` or a macro call typed again in another spelling, such as `(m/make 10)` for `(make 10)`, which no name finds |
| none of these | the entry is new, and is added |

**The superseded form** is the one new fact: a private field of
`Introspection`. `install_authored` is the only place that replaces a record's
form. If the new form differs, it stores the old one there, unless one is
stored already, so that after failed saves the field still names the form in
the file. A save that writes clears it for the module.

**The same definition typed again** replaces the saved form, also when only
its layout or its inner comments differ: just-entered source governs (REPL
[§15.2.1](../../repl/spec/15-session-persistence.md#1521-persistence-authority--restoration-governs-redefinition-wins),
[§15.6](../../repl/spec/15-session-persistence.md#156-redefinition)). An entry
nobody typed again holds the file's own bytes, so comparing bytes tells the
two apart. One guard: a text that the session rendered from the parsed form
never replaces an equal form. It was not typed, and it has no comments.

**The typed text must be recorded on every answer.** Today
`record_defining_turn_source` runs only when a unit answers with a definition.
In `(begin (defn f [] ; why` … `1) 5)`, or before a member that fails, `f` is
published and keeps a rendered text, so its comment is lost. `eval` already
keeps the turn's text and the list of what it installed. It records each one's
own slice from them once, before the save, and the per-unit call goes. This is
read in source and not run; row 13 has the leg.

#### What may leave the file

The draft removed any form that no entry held. **That rule was unsafe and is
replaced.** The session can fail to hold a form that the user wrote. Six kinds
were found in source:

- an import written twice; the generator drops the repeat;
- `(import [prelude [*]])`, which the generator filters;
- a second `(mod x)` or `(platform x)`; the table holds one `mod`, and the
  generator drops the repeated platform;
- a macro call that defines nothing;
- an `impl` whose label two records carry, so that neither is matched;
- any form whose record was lost, by a fault not yet known.

**The rule.** One form leaves the file in one case: a written definition whose
name a macro call has since taken over. The call's record must name that very
form as superseded. The call is written and the old form goes, or the next
load would refuse a second definition of the name.

**The invariant: a form leaves only because the session recorded which form
replaced it. That the session does not hold a form is never a reason.**

- *Structural:* the writer removes from a list made only of superseded forms.
  A form with no entry is in no list, so no path removes it.
- *Measured:* the check before the write finds every form that has gone, in
  the two texts, and refuses unless an entry records it as superseded, defines its name or has its form. SV5 and `qa`'s generator measure the same from outside.
- *Asserted:* that the six kinds are all there are. Nothing rests on it, since
  each is kept.

**The opposite fault is a form written twice.** If an entry came from the
file, which its position says, and is not found there, or if an entry would be
added while the file still defines one of its names, the save is refused with a
warning that names the entry. The file is kept. This should not happen; a report of it
is a defect in the records.

#### Structural forms

**They are only ever added, with one exception.** A typed `(mod- jj …)` over `(mod jj)`, or
the reverse, changes the file's head in place (§35, row 6h; Q-0099, ruled 2026-12-22). No other input at the prompt changes or removes an import, export, `mod` or `platform`, and an import of several
modules is never split. A `mod` is found by its name.

What is added is what the table lists and the file lacks. The file's
declarations are read with the extraction the compiler uses, and compared as
the generator renders them; a `mod` or `platform` by its name. The existing
section generators then render what is missing: one form for each import, and
one `(export …)` for the exports of that save.

| Where | Rule |
|---|---|
| an import or export that has an alias, where the place in the next lines would change what an alias refers to (§22.4, *A new import goes at the top*) | after the file's last form of its kind, wherever that is |
| any form, and one of its kind is among the structural forms that open the file | after the last of those. One further down is left where it is and does not draw the new one to it |
| otherwise | after the last form of an earlier section, in rule 4's order, among the structural forms that open the file |
| none there either | before the first form, and before the comment lines directly above it unless they are the preamble |

#### Definitions

- **A new one** goes at the end of the file, after any last comment, with a
  blank line before it unless one is there. A last line with no line break is
  given one first; otherwise the definition would join a comment.
- **Forms in the file keep their order**, with one exception, which exists
  today: a function redefined to use a later macro moves to just after it
  (`install_authored` already marks its position). It moves only when the
  macro's form stands later *in the text*. If the macro is itself new, both
  are added at the end.

#### What a comment belongs to

- *Inside a form*, it belongs to the form. Redefining the form replaces it
  with what the user typed.
- *Outside every form*, it belongs to the file, and is never removed. After a
  removal it may describe something that is gone; the user can delete a stale
  comment and cannot recover a lost one.
- *When a form moves*, the comment lines directly above it, with no blank line
  between, and the comment after it on its line move with it. The preamble
  never moves.
- *Typed at the prompt outside a definition*, it is not saved, also when it
  follows the definition on the same line. The text recorded for a definition
  is its own form, so nothing is built for this.

#### The bytes around an edit

- A form added after another goes at the end of its line if only blanks or a
  comment follow there, and directly after the form if another form does. Such
  a form may continue on later lines, and the end of the line would then be
  inside it.
- Separators use the line ending of the file's first line. The text of a
  definition is written as it was typed.
- A removed or moved form leaves its blank space behind. If a comment would
  then stand on the file's first line, an empty line is put before it, since
  it would otherwise be read as the module's preamble.
- A `begin` in an old file stays (REPL §15.4). Its members are forms of the
  file like any other: one that is redefined is replaced where it stands, and
  one that moves or goes leaves the wrapper, even if it is then empty. A save
  never writes a new `begin`.
- If the new text equals the old, the file is not written; the module's key is
  recorded as after a write.

#### The check before the write

It is given the old text, the new text and the list, and nothing from the
writer. It finds the forms that have gone and the forms that have arrived by
comparing the two texts form by form.

1. Each entry of the list stands in the new text once, and each function after
   the macros it uses. No top-level `begin` stands there that the old text lacked.
2. Each form that has gone was superseded, or a form that has arrived equals it
   or defines its name. Each form that has arrived is an entry's, or a
   structural form the file lacked.
3. With the forms gone and arrived cut out of each text, the old text is the
   new one less some blank space. No other byte may be lost, added or moved.
   The comments of a moved form are cut too, and compared where they land.
4. The preamble is the old one.

If one fails, the file is kept, the module is marked behind, and §28's error
says so. Writing the whole text from the table instead would lose the
comments silently, in the case least understood. `atomic_write` writes beside
the file and renames, so an interrupted write leaves the old file whole.

### 22.4 One writer, size, and the existing tests

**One function decides the text**: `saved_source`, given the list and the
file's text if there is one. With a file, it patches and checks. With none, it
returns the whole text from the table. `generate_module_source` becomes private to
`save`, so a third caller does not compile. **The census today** is two
callers: `write_backing_file`, always, and `write_document_edit`, when there
is no file. After the change the whole-file text is reached only when there is
no file, so there is no text to lose. With the held text (§32), "the file's text" is the held one, and the whole-file text
is for a module that never had a file. A reload's kept text (§23.8, §23.9) is the held
text too, so `keep_unsaved_texts` stops rendering one. A file that is not text, or does
not parse, is refused.

**No file holds an inline `(mod …)` body when it is saved.** §35 cuts a body from its parent's file when the file is read, and a typed body is
written to the child's file, so the save's guard (`save::inline_child`) and `extract_inline_bodies` are gone with §35. A parent's file that could
not be cut, because it may not be written, cannot be saved either. The patch compares a `mod` by its name (*Structural forms*).

| | |
|---|---|
| Size, estimated | 340 to 440 lines in a new submodule of `save`, the check included; about 50 in `save.rs`, `install_authored`, `write_backing_file` and `eval`; 18 module rows. One change-set |
| Public API, cache | +0, no step: no stored form changes, and the key is the regenerated one already |
| Risk | moderate: every save at the prompt. The check turns a wrong text into a file not saved, with a warning |
| Order | after §23's step 1, which edits `src/redefine.rs`. The two share no file |

**Existing tests, as read.** I searched the test sources for cells that begin
from a file they wrote and read its text after a save, and read those that
assert exact text, a count, an order or an absence. `test`'s list, made by
running, is the authority.

| Test | Effect | Why |
|---|---|---|
| `regeneration_writes_fully_recorded_module` (`src/session_v4/persistence_tests.rs`) | expects the file to lose `(defn gone [] 2)`; must now expect both forms | it asserts the unsafe rule: the session does not hold `gone`, and the save deletes it |
| `s125_ps3_inline_no_ghost_restore`, `s125_ps3_inline_module_no_ghost_restore` (`tests/generated_definition_persistence.rs`) | turn red: they assert that the definition is *not* in the file | **brought to `qa` by name.** Their subject, a definition missing from the file and so not restored, goes with the guard. `s125_ps3_write_failure_no_ghost_restore` still holds it |
| `a_regeneration_that_does_not_write_diverges_the_module` (`src/session_v4/authored_record_tests.rs`) | turns red | it uses the guard to prevent a write; it needs another cause, such as a write made to fail |
| `s126_meta_span_after_repl_backing_file_rewrite` (`tests/spec_09_macros.rs`), and the module rows over `META_SPAN_M` | **stay green and stop testing** | they need the save to move `(make)`. Today it does, by closing the blank lines. An appended definition no longer moves it, so a stale position and a fresh one agree. Each needs a turn that lengthens an earlier form, such as a redefinition of `make` |
| `persist_file_loaded_begin_spanning_sections_written_once` (`tests/repl_persist.rs`) | turns red: it asserts that the saved file has no `(begin` | the `begin` is now kept byte for byte. Its other assertions stand: each member once, and a cold restart that answers the same. The helper is shared with the cell that enters the `begin` at the prompt, which keeps the old assertion |

I expect no change in these, which looked at risk: the order cells
`s124_1005_*` and `s125_w7_r*`, which start with no file or assert order
only; and `mod_submodule_body_survives_source_regeneration`, which gets
stronger.

**Where this differs from `qa`'s cells** (delta §13.50, as amended in §13.51):

- **SV4:** an old file's `begin` *keeps* its wrapper. The cell says it loses
  it.
- **SV1:** the same definition in another layout *replaces* the form. The
  cell, as amended, says the file is untouched. Typed again with the same
  bytes, the file is untouched.
- **SV4 and SV5**, the split import and the second removal case: settled in
  §13.51.
- **SV2, SV3 and SV6 to SV8:** no difference. For SV8, the same turns again
  give the same file by this design, unless a turn is refused the second
  time, as a written definition of a name that a call now owns is.
- **The six conditions** are met as written. For condition 3, plant P9 below;
  for condition 4, the census above.

**The cases the text left open.** `spec` has answered two, and the design
above follows: an old `begin` is kept, and a definition typed again replaces
the saved form. The third is settled below.

**A new import goes at the top** ([Q-0074](../../sprints/questions/ruled/Q-0074-saving-imports-after-existing-aliases.md),
withdrawn: the order is defined). An import or export added at the prompt goes with its
section at the top (REPL §15.4 rule 4), also when the file has imports below definitions.
Only where that place would change what an alias refers to does it go after the last one of
its kind, by rule 1.

*What can change.* Language §8.11.2.1 reads import aliases in their written order, then
mounts in theirs, whatever the interleaving. So:

- A form with no alias gives no route and reads them all. Its place means nothing, and it
  always goes to the top.
- An import and an export never affect each other by their place. Each is compared with
  its own kind only.
- With no form of its kind below a definition, the two places give the same order, and
  there is nothing to ask.
- What is left is a form with an alias, over an older form with an alias below a
  definition. It can lose an alias it reads, or capture a path in the older one.

*The test.* Put the new form in the list at each place, resolve both lists with the
resolver that a load uses (`SpecResolver::of`, `src/imports.rs`), and compare what each
alias refers to. If they are equal, it goes to the top. It is pure, reads no other module,
and covers both directions. The second place is always right: a form that comes last reads
what the session gave it and changes none before it. Several new forms in one save are
placed one by one, in the order entered.

*Cost:* about 30 lines, part of them in `SpecResolver`, which shows its aliases' targets to
the save. Three legs in row 18. It is worth that: the smaller test, "has an alias, and an
alias stands below", saves some 15 lines and sends harmless imports below the definitions,
against rule 4.

**No place can cure an alias that captures an older path** (AL1, grade A; AL2, grade B;
evidence delta [§13.89](../../tests/plan/s130-evidence-delta.md)). It is not part of step 2,
and has a section of its own, §36.

#### As built (`cranelisp-src-e`)

*Built* 2026-12-18, rows 11 to 24, 26 to 28 and the restated 25; about 880 production lines, `src/save/patch.rs` about 616 of them, against
390 to 490. The estimate was low; that the excess is the module's matching and placement, and not something to remove, is not settled by
`design`, which has not read the module in full: `review` weighs it.

1. *`superseded` as the mark of a typed text: corrected.* The need is right: a typed `(defn b [] 2)` equal to its rendering must still
   replace the file's `(defn b []\n  2)`, and only a mark tells it from a rendered text. But the field has one meaning in the check of
   *What may leave the file*: the form a record names as replaced. Set on an unchanged replacement, it holds the live form itself, so a form
   equal to a live one may leave the file with nothing having replaced it. *Correction:* a second private field of `Introspection`, a
   mark of a text typed since the last write or read, set on every replacement at the prompt and cleared where `superseded` is;
   `superseded` is set only when the form differs, as designed. About 10 lines; no public line. Plant: the mark kept in `superseded`, with a
   leg where a duplicate of a live form would leave the file.
2. *Records filled from the file before each turn, not waiting for a table another thread holds: accepted.* A record skipped so falls the
   safe way: a save that needs the form it would have held is refused by the check, with its message, and is tried again after the next
   turn; no text is lost. *Asserted;* falsifier: a turn whose save says "nothing recorded what replaced it" while another thread held the
   table, with no later turn's save succeeding.
3. *P10 is restated* (row 25, above) and is to be built: the save made from the text as read before the cut, so the body comes back.

#### Takeovers that involve macros (`review` on `cranelisp-src-f2`)

A macro is a source-ordered checkpoint (§9.12.1): a form sees the last definition of a macro above it. A function is not ordered so,
which is why function takeovers hold. Three rules follow.

1. *A written `defmacro` that a call takes over stays if it stands before the call, and goes if it stands after it.* Standing before,
   the forms between may use it, and the call redefines it below them in source order, as the session did: the written definition is a
   written one, not a generated one, so §9.6.1 does not refuse the later call on reload. Standing after, it would redefine the call's
   generated macro, which §9.6.1 refuses on reload, so it goes, and every form below the call uses the generated one. The call is not
   moved: moving it up to the written form would put it before its own macro, which the check refuses. A written function or type that
   a call takes over goes, as today. Locus: the takeover in `src/save/patch.rs` (`entry.generated`), which removes every superseded
   member whatever its kind and place.
2. *"Defined twice" allows a macro redefined in source order.* A name may be defined by more than one form of the new text only when
   every definition but the last is a `defmacro`, each of those earlier ones stood in the old text or is a rule 1 survivor, and the
   last is the entry's own form or its call. Any other second definition is refused, as now. The count is per name and over the new
   text; it is not an absolute limit of one. Locus: the per-key count in `check`.
3. *A re-entry refused by §9.6.1 writes nothing.* The spec requires the backing file to stay unchanged while the macros checkpointed
   in the turn stay in effect. So the save of the turn is withheld: at the turn's end (the `installed_anything` branch in
   `src/eval.rs`), a turn answered with a §9.6.1 refusal does not save; and every save record the turn changed (text, typed mark,
   `superseded`) is refilled from the file, as `record_file_forms` fills it, overriding. The live macro then differs from its saved
   text until the user defines it again; a later save writes the file's text, so a restart keeps every name the file's call defines.
   A turn refused for another reason after a checkpoint is not changed by this: its macro is saved, as §9.12.1 commits it.

Rows 29 to 31 and plants P15 to P17 (§22.5). Each row restarts from the file and is run at one and four workers.

### 22.5 Rows, proofs and grade

**Step 1** (`dev`), on `qa`'s file of §13.34: a preamble, a blank line, a
comment, a definition with a trailing comment, a comment between forms, a
definition laid out by hand, and a last comment.

1. **AG2's row.** A preamble edit, and a docstring edit of each definition,
   one of which has a docstring already and a comment inside. The text before
   and after the edited block is byte-identical. The same holds for a file
   with no final newline, and for one with trailing spaces on its lines.
2. A preamble set on a file with none, whose first line is a form, and then
   blank. Cleared from a file with one: the rest is byte-identical, and the
   comment below the blank line is not read as a preamble. This is the only
   evidence for clearing, which nothing in the binary asks for yet.
3. Two edits in a row, then a reload: the table's preamble and docstrings are
   the file's, and the watcher reports no change for the session's own writes.
4. **AG3's row.** With the write made to fail, each edit reports that the file
   was not saved and names it, and does not say "recorded"; the table's field
   and the module's cache state are as before. The file changed unseen gives
   the same. The row first asserts that the write did fail.
5. A function made by a macro call, and one whose last save failed, are each
   refused, and the file is unchanged. With no file yet, a macro-made function
   is refused and no file appears; another function's edit makes the file, with
   its comment and the macro call in it.
6. A module already behind its file stays behind after a preamble edit, and
   the next definition saves both.
7. A file with an inline `(mod …)` body takes the edit, with the body intact.
8. The check, on planted text: a result with a lost form, a changed form, a
   wrong preamble, and one comment dropped outside the span are each refused.
   The correct result is accepted.
9. **The recorded text**, on a function with a docstring, one
   without, and one polymorphic, each with a comment and a
   hand-made line break inside. After `set-doc` and then another definition,
   the function's text in the file is byte-identical to its text just after
   the edit, and `/source` shows the new docstring and not the old. Three more
   legs: a module behind its file because of *another* definition; the same
   function typed again with a new comment while saves fail, whose comment is
   in the file after the edit and the next save; and a refused edit, after
   which `/source` is as before. Twins: the edit alone, the definition
   alone, and a preamble edit before the definition, each keep the comment.
10. **Which functions:** a polymorphic, a constrained and an ordinary function
    are each recorded and read back by a new session. A type, a constructor, a
    macro, a trait and its method are each refused, and the file is unchanged.

**Detection proofs.** With the whole-file save restored, row 1 fails for every
comment. With the table set before the write, row 4 fails. With clearing made
to take the blank line, row 2 fails. With the byte comparison removed, row 8's
dropped comment is accepted, so that leg fails. For row 9: with the record
left alone, every leg that saves after an edit loses its comment; with the
text changed and not the form, the same; with the text copied from the file,
the leg typed again while saves fail loses its new comment and the others
pass.

**What the plants do not show.** `qa` asks of each whether it restores the
behaviour that the change removed (§13.44). Three rows have only other faults
planted, so each is shown able to fail and not shown to catch an old defect:

| Row | What it guards | Why no plant restores old behaviour |
|---|---|---|
| 2 | where a new preamble goes, and what clearing leaves | clearing is new, and nothing reported the old place of a new preamble as wrong |
| 3 | the watcher is silent on the session's own writes | the old save recorded its writes too, so nothing was repaired here. Its plant drops the record |
| 8 | the check itself | there was no check |

**Row 8's form comparison is asserted, not measured.** Each lost or changed
form it plants also changes bytes outside the edited span, so the byte
comparison refuses those results by itself; only the reason given differs.
The form comparison alone holds one thing: that what stands *inside* the span
is the docstring asked for. *Falsifier:* a new text equal to the old one
outside the docstring's literal, with another string as the literal, that
`check` accepts. `dev` should add that leg to row 8, one line; the claim is
then measured.

**Step 2** (`dev`), each red first on the present save unless marked. Rows 11
to 23 are over `saved_source`, given a text and a list; 24 to 28 are over a
session. Each compares the whole text byte for byte.

11. **The ruling's file**, with `(defn three [] 3)`: REPL §15.4's own example.
12. The commented definition redefined: the comments above, beside and below
    stay, and the one inside is replaced. *Twin:* one that also took the
    comment above.
13. The same definition typed again: in another layout, with another comment
    inside, and with none, the typed text is there; with the same bytes,
    nothing changes. Over a session, the same through a `begin` that then
    answers a value, and through one whose later member fails. A rendered text
    with an equal form changes nothing.
14. **What the session does not hold:** one file with each of the first five
    kinds of §22.3, and a definition with no entry at all, then a new
    definition. All stay.
15. A macro call takes over a written name: the call is added, that form goes,
    and the comments and forms on both sides stay. *Twin:* the same with no
    superseded form recorded is refused, and the file is unchanged.
16. An `impl` and a macro call, each typed again in another spelling, are
    replaced in place and stand once.
17. A function redefined to use a later macro moves with its comment lines and
    its trailing comment; a neighbour's comment, one blank line away, does
    not. A function using an *earlier* macro stays. With the macro new as
    well, both are at the end, in order.
18. Structural forms, one leg for each line of the placement table and: with imports
    below a definition, (a) a plain import and one with an unrelated alias go to the top;
    (b) `(import [(a.child n) []])` over `(import [(m a) []])` goes after it, and so does
    `(import [(x a) []])` over `(import [(a.b c) []])`; (c) the same for two mounts, while a
    mount over an import below goes to the top. Each is reloaded, and each alias refers to
    what it did in the session; an
    import of two modules stays whole when one of them is imported again; a
    comment directly above the first form stays with it.
19. An added form beside a second form on one line, the second continuing
    below.
20. No final line break, after a form and after a comment; trailing blanks;
    tabs; CRLF; non-ASCII text before the edited form; an empty file; a file
    of one comment.
21. A removal and a move from the first line, each with a comment next: it is
    not read as the preamble. The preamble stays with a structural form added
    below it.
22. A `begin`, also nested, with comments between its members: a new
    definition leaves it byte-identical; a member redefined is replaced inside
    it; a member taken over by a macro call goes, and the rest stays.
23. **The check**, on planted texts: a lost form, a lost comment, a comment
    moved, a form twice, a form whose going nothing recorded, a function
    before its macro, a lost or added `begin`, and a changed preamble are each refused, for the reason
    each names. The right text is accepted.
24. A failed save, then another definition: both are written. The same for a
    call respelled while saves fail, which stands once.
25. A file that held an inline `(mod …)` body when it was read takes a definition: the saved file is the cut text (§35) with the definition
    added, every other byte kept, and the child's file is unchanged.
26. The same turns on a module compiled fresh and one restored from the cache
    and entered with `/mod` give the same file.
27. No file: the whole text, as today (green before). A file that exists and
    cannot be read is refused.
28. A save with nothing to change does not write the file, and leaves the
    module agreeing with it.
29. **A call takes over a written macro.** The file `(defmacro k [] '1) (defn first [] (k)) (defmacro mk [] '(defn g [] 2)) (mk)`;
    entered: `(begin (defmacro mk [] '(begin (defmacro k [] '3) (defn g [] 4))) (mk))`. The written `k` stays above `first`;
    restart answers `first` 1, `g` 4 and `(k)` 3, as the session did. *Leg:* the same with the written `k` and its user after the
    call: the written `k` goes, and restart answers `first` 3.
30. **A macro redefined in source order.** The file `(defmacro k [] '1) (defn first [] (k)) (defmacro k [] '2) (defn second [] (k))`;
    entered: `(defn fresh [] 7)`. Saved, every other byte kept; restart answers 1, 2 and 7. *Twin (unit):* `check` given a new text
    with a second `defn` of one name, or a second `defmacro` the old text lacked, refuses "defined twice".
31. **A refused re-entry.** The file `` (defmacro mk [] `(begin (defn f [] 3) (defn g [] 4))) (mk) ``; entered:
    `` (begin (defmacro mk [] `(defn g [] 2)) (mk)) ``. Refused with §9.6.1's diagnostic; the file is byte-identical; then
    `(defn fresh [] 7)` is saved with the file's `mk`; restart answers `f` 3, `g` 4 and `fresh` 7.

**Plants.** *Restores* says whether the plant brings back what the change
removed (delta §13.48).

| Plant | Red | Restores |
|---|---|---|
| P1: the whole text from the table, with or without a file | 11 to 14, 17, 18, 20, 22, 25 | yes |
| P2: a form that no entry holds is removed | 14 | yes: the same loss, through the new writer |
| P3: `superseded` is never recorded | 15 refuses, 16 and 24 refuse or write twice | no: new |
| P4: a rendered text may replace an equal form | 13, its last leg | yes |
| P5: an equal form is never replaced | 13, the layout and comment legs | no: today they are saved |
| P11: the typed text is recorded only when a unit answers with a definition | 13, the two `begin` legs | yes |
| P12: the `begin` wrapper is removed | 22 | yes |
| P6: a moved form leaves its comments | 17 | no: today they are lost |
| P7: a form is added at the end of the line always | 19 | no: new |
| P8: the first-line rule removed | 21 | no: new |
| P9: **the check removed**, with a writer that drops one comment | a session row: the bad text reaches the file. With the check back, the file is kept and the warning printed | no: there was no check |
| P10: the save made from the text as read before the cut, so the body comes back | 25 | no: new with §35 |
| P13: always at the top; and P14: always after the last | 18: (b) and (c); and (a) | no: new |
| P15: every superseded written form goes, whatever its kind and place (as built on `f2`) | 29: restart fails "undefined variable: k" | yes |
| P16: a name stands once, an absolute count (as built on `f2`) | 30: the save refused "`k` would be defined twice"; also 29 | yes |
| P17: the turn's records changed at the checkpoint and the save made whatever the answer (as built on `e` and `f2`) | 31: the file takes the new `mk`; restart lacks `f` | yes |

Each clause of the check has its own planted text in row 23, and the row
asserts the reason, so one clause cannot answer for another.

**Grade, step 2 as designed.** *Structural:* no form leaves for want of an
entry; one function decides a saved text. *Measured, once P1 to P14 have been seen red:* everything outside the touched forms survives, by the check on
every save. *Asserted:* an entry that the file holds is always found.
*Falsifier:* the warning that an entry from the file was not found there, in
any run of the suite or of `qa`'s generator.

**Grade, step 1 as built and accepted.** *Structural:* a report of
"recorded" follows only a write that succeeded: `run_document_edit` prints it
in one arm, on an `Ok` that `save_document_edit` returns only after the write. *Measured:* that the rest of the file survives, forms, comments and
blank lines alike, by the byte check on every write and its plant. The form
comparison beside it is asserted, as above.

Row 9 measures the same for the text inside a function past the *next* save.
*Structural:* what can be documented and what a save writes, one function
deciding both.

**For `docs`:** row 5's two refusals are new and visible, with or without a file. A polymorphic function can now be documented. With step 2, a save keeps hand-written text, a comment typed outside a definition is not saved, and a definition in a file with an inline `(mod …)` body is.

**FIXME 0423** is closed. It fixed where an extracted module is written and the
spacing of annotations (session persistence §10). It did not touch comments.

## 23. A replaced template replaces its instances (RG1)

**Step 1 is built in S130, its evidence accepted by `qa`. Step 2 is not built (§23.5).** Grade A, older than S130 (evidence delta
[§13.39](../../tests/plan/s130-evidence-delta.md), cell RG1). Authority: REPL
§18.7, and §18.1 for a generic callable: a same-type body edit "eagerly
rematerializes every existing concrete realization of that callable".

**In overview.** A generic definition is a template. Each type it is used
with gets an *instance*, a compiled body with its own slot. When the template
is replaced, its instances must be compiled again in the same turn, into the
same slots. The session does this for an ordinary `defn`. It skipped two kinds of instance: those of an implementation's method (step 1), and those that
another module holds (step 2).

### 23.1 The cause

*Before step 1.* Typecheck `design`'s lead is right. `capture_affected_mono_demands`
(`src/worker.rs`) asks `instance_rematerialization_policy`
(`src/redefine.rs`) about each instance whose template the turn replaces. The
policy answers only for the `Callable` declaration class, and
`declaration_class` gives that class to a plain function and an overload
family. An implementation's method has the origin `TraitMethod`, so it has no
class, the policy answers `None`, and its instance is skipped. The old
instance stays live at the key every later use asks for, and typecheck rightly
takes a live instance as settled.

**The controls**, on `cranelisp-build2-final`, 2026-12-17, prompt, no prelude.
RG1 itself and the answers of the third and fourth rows were the same later
that day on `cranelisp-src229`, which has §22's step 1 and typecheck's
§7.0.11:

| Control | Observed | What it shows |
|---|---|---|
| The compiled functions printed (`CRANELISP_CODEGEN_DUMP`): `(defn f [x] …)`, used at `Int`, redefined | the redefinition compiles the `Int` instance again | the ordinary path |
| the same with `(impl G (Box a) …)` | the re-entry compiles no instance of the method | the instance is skipped before codegen, not compiled and lost |
| `(impl P Int (defn pp [x y] 1))`, the method's `y` generic (declared `[self :b y]`), used at `String`, re-entered with 2 | **1** at `String`, 2 at `Bool` | the target is not the discriminator: **the method being a template is.** `qa`'s correct control has a target with no parameter and a method with none either |
| a method called by another instance of itself: `gg` on `(Box (Box Int))`, adding 10 at each level, re-entered to add 20 | 23 again; at a type one level deeper, **43** | one answer mixes both bodies: the new one at the outer level, the old below |
| an ordinary generic `defn` called from an implementation's instance, redefined | 2 | the calling instance is sound: it calls through a slot |

### 23.2 The rule

**When a turn replaces a template, every live instance of it is compiled
again from the new body, in the same candidate, into the slot it has. All of
it publishes, or none of it.** The template's kind does not matter.

**One path with the ordinary generic `defn`: yes, and it is sound.**

- *The facts are the same.* An instance of a method carries the same link to
  its template, its key and its slot as an instance of a function. Nothing
  after the policy reads the kind.
- *The type cannot change.* §18.7 refuses a re-`impl` that changes a method's
  type, with or without a caller, and typecheck will enforce it
  ([traits §3.5](../typecheck/traits.md#35-a-re-impl-keeps-every-methods-type)).
  So a method's instance always takes the same-type policy: same key, same
  slot, or the whole turn is refused. The caller-free type change, which an
  ordinary `defn` allows, never applies.

**The change (step 1).** An implementation's method gets a declaration class
of its own. The policy answers `SameLanguageType` for a pair of that class, and
compares no types itself. The redefinition guard treats the class as it treats
the method today; only its declaration-class and visibility checks now see it.
Nothing else changes: capture, typecheck's `instantiate_demands`, planning,
compilation and publication already handle it.

Until typecheck's §3.5 is built, a re-`impl` that changes a generic method's
type reaches this path. The existing same-type checks refuse the turn if an
instance was made, and name an internal key. A bound added to the target keeps
the key: the turn is refused if an instance does not meet the bound, and is
otherwise accepted, as it is today. §3.5 refuses it earlier, in the
user's terms. Either order of the two builds is safe.

**A second target reaches the same refusal.** One implementation is kept for a
trait and a type constructor, so at the prompt `(impl G (Box primitives/Int) …)`
replaces `(impl G (Box a) …)`. Observed on `cranelisp-src23`, after `(gg (Box
3))`:

```text
cannot rematerialize prior instance '(user/G.gg$user/Box [(user/Box
primitives/Int)] primitives/Int)': replacement key derivation failed:
expected 0 instance substitutions, got 1
```

*The outcome is right, and better than before.* The first implementation stays
whole and answers. With no use before it, the second still replaces the first
without a word, and `(gg (Box "s"))` is then a type error. That is cell CX1.

*The text is poor, and should stay for now.* It names an internal key and no
cause. Typecheck's
[§3.7](../typecheck/traits.md#37-one-target-for-a-trait-and-type-constructor-for-now)
refuses both cases earlier, at the `impl` form, naming both targets. This code
cannot say as much: it knows that an instance does not fit, and not whether the
target, the method's type or a bound changed. Once §3.5 and §3.7 are in, no
program should reach it, and it is an internal check whose detail helps.
**If §3.7 does not land in S130,** reword it for this class, about 10 lines and
one assertion: "cannot replace the implementation of `G` for `Box`: `gg` has
been used at `(Box primitives/Int)`, which the new implementation does not fit.
The earlier one is kept".

### 23.3 Every observer

| Observer | Why it is right after step 1 |
|---|---|
| A direct use at a type used before | it finds the instance, now new, at the same key |
| A definition made before or after | it calls through the instance's slot |
| The method held as a value, or partly applied | the value calls through the slot (§23.4) |
| A bounded generic caller, `(defn bc [:G x] (gg x))` | its own instance is not compiled again, and calls through the slot |
| A default inherited by the `impl` | the `impl` stages its own copy of the default under the method's key, so it is a template like a written one. Default to written and back are the same case |
| The trait from another module, the `impl` here | the method's template and its instances are in this module |
| An instance that calls another | both are captured, so both are compiled again, and each calls the other through its slot. Hiding the whole set from the check together is simpler and is not what makes it right (§23.6) |
| Re-entry inside `begin` | the whole turn is one candidate; a later member uses the new instance |
| A re-`impl` refused part way | nothing is published. A refusal by the check precedes compilation; one by compilation restores each slot's old word. Every old instance answers |
| A restart | it reads the saved text, and is right today |
| **Not changed:** a new `deftrait` with another default body, and no re-`impl` | old instances and new ones both keep the old default (§18.6). The turn replaces no method template |
| **Not fixed by step 1:** an instance held by another module | §23.5 |

### 23.4 A live value of the old body

- **A function value holds no body.** It calls through the instance's slot, so
  its next call reaches the new body. For the ordinary `defn` this is required
  and tested (§18.1). The slot does not move, so nothing holds a stale one.
- **A call already running** in the old body finishes in it.
- **What must stay mapped:** the old instance's compiled code, and the JIT
  unit it came from, until the session ends. The publication moves each
  displaced owner to the retention pool (`SharedState.retained_code`), as it
  does for a function. A closure the old body made can hold an address inside
  it, so no earlier point is provable.
- **The cost** is one old body for each instance at each re-entry. No slot is
  spent.

### 23.5 Step 2: instances held by another module

**Closed: nothing is built here.** The user ruled on 2026-12-17: one compiled
copy of each instance, as the first work of S131, and no notice
([Q-0069](../../sprints/questions/ruled/Q-0069-stale-code-in-other-modules.md), A;
[ACT-1148](../../sprints/actions/ACT-1148-one-compiled-copy-of-each-instance.md)).
The copy is held by no module
([§5.2](../arch/symbol-table-lifecycle.md#52-templates-and-instances)), which
removes what Route A would update. XM1 is carried red: until then another module
can run an old body until a restart. What follows is the record of the defect and
of the routes compared; its facts about holders still hold.

**Observed, and wider than RG1.** An instance belongs to the module that
*uses* the template. The capture reads only the module being edited. With
`m.cl` holding `(defn f [x] 1)`:

| Session | `(f 4)` back in `user` |
|---|---|
| `user` uses `(f 4)`; `/mod m`; `(defn f [x] 2)`; `/mod user` | **1**, also with `--no-cache`, in a new definition, and on the binary from before S130. `(f "s")`, not used before, is 2 |
| the same with a generic `impl` in `m` | **1** |
| `m`'s generic `g` calls `f`, `user` uses `g`, and `f` is redefined | **1**: `g`'s instance in `user` has an `f` instance beside it |
| `f` becomes a `String` function and then an `Int` one returning 3, with no caller defined | **1**: the first instance was never retired, and is found again |
| **Control:** the function has no type variable | 2 |
| **Control:** `user` never used it before | 2 |
| **Control:** the new body is saved to `m.cl` by an editor | 2: a reload rebuilds `user` |
| **Control:** a new session | 2 |

So [session transaction §10](session-transaction.md#10-no-reload-follows-a-redefinition)
is true only within one module.

Graded A by `qa`, cell XM1. **The rule is §23.2's**, read over every loaded module. §18.1 says "every
existing concrete realization", and makes no exception.

**Three ways to answer it.** All probes are on `cranelisp-src23`, 2026-12-17.

**What brings a holder forward today.**

| Act | Holder's next answer |
|---|---|
| `/mod` to the holder or away; a new definition in the holder; repeating the `import`; `touch m.cl` | old |
| Re-entering the holder's own definition | old: it finds the stale instance again |
| There is no `/reload` command | (the XM1 cell's `/reload m` line prints "unknown command"; the file watcher does that leg's work) |
| An outside save that changes the bytes of `m.cl` or of the holder's file, even by a comment | new |
| The same, when the holder has **no file** | **old.** `user` has none until the prompt saves something to it: `(m/f 4)` alone leaves it so |
| A restart | new |

**Route A: one publication over every holder (withdrawn).** The capture walks
every table. Each other holder gets a candidate of its own, which holds only
its affected instances, checked in a view where the edited module is already
new. The instances stay with
their holder.
Then two phases, because two tables' guards cannot be held at once (the map may
give both the same lock):

1. *Compile all.* A holder's candidate compiles against a copy of its table.
   The copy has its own blank slots, and the compiled code names the live ones
   by address, so this phase writes nothing live and needs no guard. A failure
   leaves every module as it was. (Today's path compiles straight into the live
   slots, under the guard. `dev` confirms the blank copy first; if it fails,
   the old words are put back after each compilation.)
2. *Publish all.* First each plan is applied to a fresh copy of its live table;
   any refusal ends the turn with nothing changed. Then each module publishes
   in turn: the words, the bindings and the retained owners. Every module's
   object generation is open from before the first until after the last, so no
   object is written half-changed.

*The open case, settled.* At the prompt one thread publishes, so a refusal
after the check in phase 2 is an internal error, and says so. It is *asserted*.
Its falsifier is a row that publishes to a holder between the check and the
publication.

A holder whose old key no longer applies after a permitted type change has that
instance retired, as the edited module does.

**Route B: publish as today, then rebuild the holders by the reload path.** The
code is small, about 80 to 120 lines, and it is not safe:

| Question | Answer |
|---|---|
| Live values and definitions in a holder | A function value calls through a slot, and the rebuild reuses the slots. Definitions come back **from the saved file**, so one whose save failed is lost: observed, `undefined variable: lost` |
| A file that does not load | The holder's table is empty, and **the session locks** after a redefinition that succeeded and is already saved. Observed through an outside save: a macro changed at the prompt earlier made the holder's file fail, though the holder itself was working |
| A holder that is not saved | It was skipped, and stayed stale, before §23.8 |
| The module the user is in | It is the edited one, and is not rebuilt: it does not depend on its holders. `user`, which they return to, usually is |
| A locked session | No conflict: it admits no redefinition |
| Top-level expressions of a holder's file | None: a file with one is refused at load |
| A holder of a holder | Covered, but by rebuilding every dependent in the session, holder or not |
| Other effects | A macro redefined earlier is expanded again: one redefinition of `f` took a caller from 11 to 22 where 12 is right. An outside edit not yet noticed comes in with it |

**A notice** naming the holders was the third alternative, and is ruled out. A
redefinition after `/mod m` nearly always finds `user` holding an instance, since
one prompt expression leaves one, so it would have asked for a restart in most
such sessions.

| | Route A | Route B |
|---|---|---|
| Size | 350 to 500 lines, mostly `src/worker.rs` | 80 to 120 lines |
| Risk | moderate: the publication every turn uses | **high**: lost definitions, a locked session, unrelated changes |
| XM1 | green | green for a holder with a file |
| REPL §18.1 | no change | three clauses go: one candidate, "no dependent is re-typechecked or recompiled", no report |

Of the two, A was the sound one, and B trades a stale answer for lost work. The
single instance makes both unnecessary.

**XM1 alone is stale, not unsafe.** After `g` is redefined to stop calling `h`,
`h` may take another type at the prompt, and `user`'s old `g` still calls it.
Observed: 6, the old answer. A retyped function takes a new slot, and the old
slot keeps the old body ([session transaction
§7](session-transaction.md#7-slot-versioning)). A reload reuses slots and gives
no such protection: that is §23.8.

### 23.6 Rows, proofs and grade

**Step 1** (`dev`; rows 1 to 3 at the module, beside
`ordinary_replacement_preparation_rematerializes_prior_instance`).

1. **The policy.** A pair of implementation methods answers
   `SameLanguageType`. Twins: a plain function's two answers are unchanged; a
   trait's own method declaration and a constructor answer nothing.
2. **The preparation.** `(impl G (Box a) …)` used at `Int` and `String`, then
   re-entered: both instances are in the candidate with the new body, at their
   keys and in their slots, and in the compile batch. The same for a method
   generic in another argument on the target `Int` (declared with a variable,
   `:b y`; a bare `y` is not generic), for an inherited default,
   and for a bounded target.
3. **The refusals.** A re-`impl` whose second method does not conform, and one
   whose compilation is made to fail after the instances are ready: the
   bindings, the slot words and the retention pool are as before, and the old
   instances answer. The next good re-`impl` works.
4. **RG1's observers** (§23.3's table), each 2 where it is 1 today, and each
   with a written method and with a default. A `begin` holding the re-`impl`
   and a later user of it.
5. **Two levels.** `gg` on `(Box (Box Int))` answers 43 after the re-entry,
   and the deeper type 63. Today they are 23 and 43.
6. **A changed default alone** leaves old and new instances at the old body.
7. **A held value.** A structure that holds the method, made before the
   re-`impl`, and whose call then answers from the new body. The retention
   pool grows by the number of instances.
8. **Counting.** A re-`impl` whose new body keeps its argument where the old
   one consumed it, at `String`: the session balances under the armed check,
   against a twin that keeps its mode.

   *What it can show:* that this re-entry balances. The backend counts
   uniformly and reads no mode (its only reader writes the cache), so a wrong
   mode cannot cause a miscount today. The row also asserts each body's mode,
   so that its legs stay the ones it names.

Beside these, `dev` added a refusal row: a re-`impl` that a live instance does
not fit, by its method's type or by a bound, leaves everything as it was.

**Detection proofs, as run** (30 module rows). Only the first restores the old
behaviour.

| Plant | Red |
|---|---|
| The method's class removed | rows 1 to 5, 7 and 8, and the refusal row. Row 6 holds, as it should; the ordinary `defn`'s rows pass |
| Only the first captured instance hidden from the check | rows 2, 3, 4, 5 and 7: the others are not built again |
| One slot's old word not restored after a failed compilation | row 3, and the ordinary path's own row |
| The instance keeps its argument while its callers give it up | row 8's count: 3 allocated, 2 freed |
| The old body's mode published for the new one | row 8's mode assertion, and the ordinary path's. No count fails |

**Two proofs in the design were wrong.**

- *Row 5: "only the instance asked for masked, and not its whole set".* With
  each instance hidden alone, all 30 rows pass, and the answers are 43 and 63.
  Every captured instance is compiled again anyway, and they call each other
  through slots, so settling on another's old binding finds the new body. The
  second plant above is row 5's proof.
- *Row 8: a wrong mode was expected to cause a miscount.* It cannot, as said
  there. The fourth plant proves the count.

**Grade.** *Structural:* a method's and a function's instances take one path, since one policy decides for both. *Measured* by rows 2 to 7: that the path is right for a method; and by row 8, that the count balances under today's uniform counting. If the backend comes to count by mode, row 8 must be proved again. That every live
instance is replaced *is known to be false across modules*, until ACT-1148; RG1's
cell must not be read as covering it.

### 23.7 Size, effects and order

| | Step 1 | Step 2 (§23.5, Route A, not built) |
|---|---|---|
| Size | as built: about 20 lines in `src/redefine.rs`; 9 rows in `src/worker/method_instances_tests.rs` | 350 to 500 lines, mostly `src/worker.rs`; about 12 rows |
| Risk | low: an existing path, with one more kind admitted | moderate: it divides the publication every turn uses |
| Public API | +0 | +0 |
| Cache | no step. A holder's object is written from its table, which now has the new body | no step. A holder's entry already misses when the template's file changes |

**Order.** Step 1 touches only `redefine.rs` and tests, and nothing in §20.7
or §22. It is a change-set of its own, so that it can be proved and withdrawn alone. Step 2
is not built (§23.5).

### 23.8 A reload skips a module with no file (memory safety)

**Built in S130**, with its corrections (*Found after the first build*, below).
`qa` accepts the evidence, with one end-to-end leg owed (evidence delta
[§13.55, §13.56, §13.60 and §13.61](../../tests/plan/s130-evidence-delta.md)).
Grade A, cell XM2. Authority: architecture
[§5.2](../arch/symbol-table-lifecycle.md#52-templates-and-instances).

**In overview.** A reload rebuilds every module that depends on the changed
file, and reuses the changed module's slots. It skips a dependent that has no
file, since there is nothing to read. The skipped module's old code then calls
a slot that holds a function of another type. The repair: rebuild it too, from
the text its save would have written.

**Observed** on `cranelisp-src23`, 2026-12-17. `m.cl` holds `(defn h [] 1)` and
a generic `g` that adds 5 to `(h)`. An editor then saves `h` as a `String`, and
`g` as its length plus 5.

| `user`'s state | After the save |
|---|---|
| no file; `(m/g 4)` was used | an address plus 5, where 43 is right. With `h` from `String` to `Int`, **the process aborts** (exit 134) |
| the same, with a broken save of `m.cl` in between | an address |
| the same, where `m`'s new source also brings in another module | an address |
| no file, because its save failed: `(defn k [] (primitives/add-i64 (m/h) 1))` | `(k)` gives an address, **with no instance involved**; so does a new function that calls `k` |
| **Control:** `user` has a file, even one that does not name `m` | 43 |

**XM1's `editor-save` leg is green, and agrees.** Its `user` has a file: the leg
begins with `(import [m [f]])`, and the prompt saves that to `user.cl` at once. So
the reload rebuilds `user`. With `(m/f 4)` in place of the import there is no
file, and the same edit of `f`'s own body leaves `(m/f 4)` at 1, where
`(m/f "s")` is 2 (both observed). With no type change the fault is a stale
answer, and only when the edited function is the generic one: a change to the
body of `h`, which `g` calls through a slot, is seen.

**What else is stale: the module's own compiled definitions.** There are two
ways to hold them with no file: the save failed (above), or the session has an
inline `(mod ii …)`, after which `user` is not saved at all (observed:
`(defn q [] 9)` is accepted, no `user.cl` is written, and nothing is said).
[Session transaction §7.3.3](session-transaction.md#733-slot-reuse-and-the-plan-invariant)
called the skip "safe only while that module holds no compiled definition".
That condition was too weak, since an instance is compiled code, and it was not
kept either.

**Retiring the instances is not enough.** It would serve a `user` that holds
only expressions. But three things can still refer to one:

| Referrer | If the instance is only retired |
|---|---|
| A definition whose save failed | it calls the old slot, whose old body calls `h`: unsafe. It can also call `h` directly, so it is unsafe with no instance at all |
| Another instance | safe only if every instance is retired together, over the whole chain of templates |
| A live function value | it calls through the slot. The prompt keeps no value from one turn to the next, so only a definition can hold one |

So the whole module must be replaced, which is what a reload does for every other.

**The design.**

1. *Admit it.* The plan no longer filters out a dependent recorded absent.
2. *Keep its text.* When the plan first admits it, and before anything is
   displaced, the session renders the module's source as a save would
   (`generate_module_source`) and keeps it. The rebuild reads this text in
   place of the file. `user` with only expressions gives an empty text, and so
   an empty table: nothing is lost, and the next use makes each instance again.
   No expression is evaluated again: a save's text leaves out the prompt's
   expressions, and only a turn at the prompt runs one (read in source).
   The inline `(mod ii …)` is rendered as `(mod ii)`; its body is already in
   the child's own file (observed).
3. *Hold the text until the module rebuilds.* A failed or waiting module has an
   empty table. Rendering it again would give an empty text, which would
   rebuild "successfully" and lose the definitions. So one kept text serves
   every attempt, and is dropped at success or when a file appears, whose text
   wins as today.
4. *The record stays absent*, so a file created later is still noticed.
5. *Success is silent.* `[updated: user.cl]` would name a file that does not
   exist.
6. *Failure locks the session, and names no file that does not exist.* If `k` no
   longer fits `h`, the session shows `k`'s error under `[errors: user]`, and
   refuses the next turn with:

   ```text
   Cannot evaluate: the session is locked while these files have errors:
     user (not saved to a file) — does not compile against the saved m.cl; save m.cl so that it does, or restart, which discards what was not saved
   ```

   The files named are every save since the module last compiled, so two unlucky
   saves give "m.cl and n.cl": the latest alone could be the wrong one to change
   (`dev`'s correction). Both ways out work:
   after the first, `k` returns from the kept text; after the second, `user`
   starts empty. Today's text, "`user.cl` — does not compile; fix it and save",
   would send the user to a file that is not there. This is a failure cause of
   its own beside the three in `session_lock_refusal` (`src/repl/mod.rs`). The
   error gives a position and no path; its heading and its message name the module.

   *A source that is not available* is a different failure, with a cause of its
   own: a definition has no recorded form, so there is no whole text to keep. It
   locks too, and its text does not say "does not compile":

   ```text
     user (not saved to a file) — its source is not available (no recorded source for k), so no save can bring it back; restart, which discards what was not saved
   ```

   *No retry can succeed, and none is claimed.* The table is displaced by the
   time the reason is known, so it cannot be rendered again. A later save of
   `m.cl` rebuilds `m`, meets the same reason, prints it again under
   `[errors: user]`, and leaves the lock with this same text. A restart clears it.
   So does a `user.cl` the user creates: its text wins, as in row 8. The text does
   not offer that, since it would name a file that does not exist.

   *An ancestor that fails* does not lock the session, and refuses turns by
   `held_remedy`'s text. For a module with no file that text becomes:

   ```text
     user (not saved to a file) — p.cl does not compile; save a version of p.cl that compiles, or restart, which discards what was not saved
   ```
7. *Cycles.* When a reload settles a module cycle by a fresh load
   (`reenter_cycle`), an entry with no file is rebuilt from its kept text, and
   that rebuild loads the members its text names. Loading them first and then
   rebuilding loaded each twice and reported an error twice (`dev`'s correction).
   **Then each member the old entry reached and the rebuild did not is loaded.**
   A `user` with only expressions has an empty text, so without this nothing
   loads the cycle and nothing reports it.
   - *What the entry reached is read once, before the reload's first rebuild*
     (a list §25.1 has since removed). Read when the cycle is settled, it can be too
     late: if the save that closes a cycle of three is rebuilt after `user`, the
     rebuild from the empty text has already dropped the references.
   - *The members are driven one at a time*, and none once a load of any member
     was attempted. Each member of a cycle reaches all the others, so one load
     attempts them all, and a second would report the cycle twice.

**What memory safety needs of this, and what only keeps work.** Needed: item 1, and
a rebuild that displaces the old code. Items 2, 3 and 6, with the two failure
causes and their texts, keep the *definitions* of a module with no file. An empty
rebuild would be as safe. They stay: REPL §14.2, step 4, requires the retained text
for a dependent with no backing file, and §14.9 for a deleted one.

**A module with a file that does not hold its source** is not in this repair. It
gives no wrong address, but it loses work: §23.9 and §28.

**Size and order.**

| | Lines | Rows | Risk |
|---|---|---|---|
| This repair | 95 to 140 (estimate), mostly `src/session_v4/lifecycle.rs` | 10 | low to moderate: one more member in an existing plan. No turn and no publication changes |

**It stands alone**, and stays needed when instances no longer live with their
users: `k` involves none. Public API +0; no cache step, since a
module with no file has no cache entry.

**Rows** (`dev`, at `src/session_v4/`). Each type change runs in both
directions, and asserts the answer and not only that the process lives.

1. A holder of one instance; 2. of a chain of two, from two modules.
3. A failed save: `k` is kept and right after a change that fits it.
4. The same with a change that does not fit: `k`'s error and the lock. The
   lock's text and the error name no `user.cl`, and name `m.cl`. Both ways out
   are taken: `m.cl` saved so that `k` fits, and `k` answers; and a restart. Two
   saves are both named. A source that is not available (one
   definition's record removed) gives its own text, with no "does not compile" and
   no `m.cl`. A second save of `m.cl`, one that `k` would fit, changes neither the
   text nor the lock. Then each way out, in its own leg: a restart answers a turn,
   and a created `user.cl` is loaded and answers. A
   `user` held by a failing ancestor names no `user.cl`, and answers once `p.cl`
   compiles.
5. A broken save of `m.cl` in between; the holder waits, then is right.
6. An inline `mod`: the definitions stay and the child answers. Since §23.9 `user`
   has a file from the `mod` on, so this is a control.
7. The cycle case, with an unsaved definition, each member loaded once; and with
   only expressions: the cycle is reported once and the session locks, whichever
   member's save closes it, and also when a cycle of three closes after `user`'s
   rebuild.
8. `user.cl` created afterwards is loaded, and its text wins.
9. No `[updated: …]` for a module with no file; one for each other.
10. Controls: a module with a file rebuilds from the file; an absent module
    that does not depend on the change is untouched; and, with no file, a change to
    `h`'s body alone answers with the new body (right today). Positive leg,
    with no file: a change to the generic's own body alone answers with the
    new body (the old one today).

`reload_plan_skips_a_dependent_recorded_absent` asserted the defect, and is
replaced by `reload_plan_selects_a_dependent_recorded_absent`. The rows are in
`src/session_v4/unsaved_reload_tests.rs`. `test`: one end-to-end cell in both directions, and one for the failed
save.

| Plant | Red |
|---|---|
| The filter put back | 1 to 7, and 10's positive leg |
| Instances retired, and the rest of the table kept | 3 and 4 |
| The text rendered again at each attempt | 4 and 5's kept definition |
| The absent state overwritten by the rebuild | 8 |
| The notice printed for a module with no file | 9 |
| The lock's text taken from the ordinary failure | 4's text |
| The unavailable source given the "does not compile" cause | 4's unavailable leg |
| The unreached members not loaded after the entry's rebuild | 7's expression legs (retires with §25.1) |
| The entry's references read when the cycle is settled | 7's cycle of three (retires with §25.1) |
| Every member driven | 7's expression legs: two reports (retires with §25.1) |

Row 5 therefore also holds an unsaved definition. Each plant runs alone, and its
output is kept.

**Grade.** *Measured*, by the rows and the first plant. It is not structural:
the plan is still a list that code selects, and nothing stops a later edit from
leaving a dependent out.
*Asserted* for a module with no path in the watcher's map. Every loaded source
module has one, and the entry is mapped at start; the falsifier is a loaded
module with an edge to a source module and no path.

**Found after the first build**, probed on `cranelisp-src238` and corrected in
`cranelisp-src238b`: a cycle reached by expressions alone printed nothing and did
not lock, against REPL §14.5 (item 7); the lock for a source that is not available
offered a save that cannot work (item 6, `review`); and the text for a failing
ancestor named a `user.cl` that does not exist (item 6).

### 23.9 A reload loses definitions the file does not hold (RL1 to RL4)

Grade B, evidence delta
[§13.57, §13.59 and §13.61](../../tests/plan/s130-evidence-delta.md). Two
change-sets. **The first, RL4 and RL3 with no file, is built** and its evidence
accepted by `qa`; RL5's small version is built too. **The second, for RL1 and RL2, was
closed.** The user ruled on 2026-12-17
([REPL §14.2](../../repl/spec/14-file-watching.md#142-eager-recompilation), step 4; [REPL §15.1](../../repl/spec/15-session-persistence.md#151-source-regeneration)):
"Q79: B, we don't want a big workaround for a rare transient error. There should be
a visible error message when the write fails though." So a dependent is recompiled
from its file, as today, and the failed save says so when it happens (§28). Since
Q-0081 the write is also tried again first (§32).

**Observed** on
`cranelisp-src23`, 2026-12-17. `user.cl` holds `(defn a [] (h))` and imports
`h` from `m`. Nothing but `m.cl` is saved outside, except in the last row.

| What happened before the reload | At the time | After the reload |
|---|---|---|
| The save of `(defn k [] 7)` failed | "Warning: failed to save …/user.cl: …", then the confirmation as usual | `[updated: user.cl]`, and **`k` is gone, with no word**: "undefined variable: k". The next save writes the file without it |
| The save of a new `(defn a [] 100)` failed | the same warning | **`a` is the old one again**, with no word |
| An inline `(mod ii …)`, then `(defn k [] 7)` | **no warning**, and the file does not get `k` | the same: `k` is gone |
| `user.cl` was deleted outside | nothing, as REPL §14.9 says | **the session locks**: "cannot read …/user.cl"; `k` is gone |
| **Control:** the save failed, and the next one worked, with no reload between | the warning | both definitions are in the file |
| The save of `k` failed, and the user then saves `user.cl` with `(defn e [] 8)` added | the warning | `e` answers, `k` is gone, with no word |

**What REPL requires of each.**

| Cell | Rule | State |
|---|---|---|
| RL4, the file deleted outside | §14.9: the session "MUST retain its live definitions" | settled (`spec`) |
| RL3, an inline `mod` first | §15.1, item 2: an accepted definition MUST be saved. The fault is the missing save. Once it is saved, the file is not behind, and a reload has nothing to lose | settled |
| RL1 and RL2, a failed save | §14.2, step 4: from its backing file. What was not saved goes | settled, and right today; the error is §28's |
| The user's own save of `user.cl` (last row) | §14.2, steps 2 and 3: "from its saved source alone" | settled, and right today |

**Change-set 1: RL4 and RL3.**

- *RL4.* A dependent whose file is missing, at the moment the plan first admits
  it, is rebuilt from the text a save would write. It is §23.8's path with a wider
  test: "no file on disk" in place of "recorded absent", for every loaded module
  and not only the prompt's. The record of the deleted file's content stays (RL5's small version changed this: it is recorded absent). If a definition no longer fits, §23.8's lock
  text serves. A module
  restored from the cache has no text recorded for each definition, and a save
  takes them from the file, which is gone. But the session still holds the whole
  text the module was loaded from (`Scheduler::source_text`; the restore hands it
  over for error positions). The missing records are filled from that, by the
  function a save already uses. So §14.9 is met for it too, at about 5 lines and
  no more memory. A module restored from the cache has no edit of its own: `/mod`
  recompiles it before it can take one.

  `/mod` has the same fault: entering a cached module whose file is deleted
  recompiles it, fails to read it and locks the session (observed). Its module is
  the plan's root but not a changed file, so the same test serves it.
- *RL3, with a file.* §22's step 2 already cures it: a save then patches the
  file's text, and the inline form stays where it is (row 25 there). Nothing is
  added here, and **the cell turns green with that step.**
- *RL3, with no file.* The save's inline guard goes for this case too. A module
  with no file has no inline text to protect. The child's own file is written
  before the parent is saved, so the whole text, with `(mod ii)`, loses nothing.
  Language §8.2.2 wants that form: after extraction the child is
  "indistinguishable from one created manually". Today the declaration itself is
  not saved, so after a restart `user.ii` is refused as undeclared (observed).
  The same holds for a file deleted since, so the test is "missing", as for RL4.

  *The declaration then drops its inline body* (`extract_inline_bodies`), because
  the file just written says `(mod ii)`. Otherwise the next save would find a file
  and a declaration with a body, and refuse. **It is done only when the whole text
  was written**, never for a file that still holds the inline form: that file's
  save returns at the guard, before this.

  *A documentation edit* with no file takes the same path: it makes the edit in
  the whole text and writes the file. It was refused before.

  *The guard stays until §35 for a module with a file* (then planned for §22's step 2). Until then such a
  save is written from the table, which would drop the authored body. That step
  patches the text, keeps the body (Q-0067, A) and removes both the guard and
  `extract_inline_bodies`.

**Owed: a file deleted while its module waits (RL5).** Grade B, evidence delta
[§13.62](../../tests/plan/s130-evidence-delta.md). `m.cl` is broken, `user.cl` is
deleted, `m.cl` is mended. The session locks on `user.cl`, "cannot read", and
putting the file back with the same content does not release it. Observed on
`cranelisp-src239` and, since it is older than S130, on `cranelisp-src23`.

*REPL decides it: the definitions come back.* This corrects an earlier reading
here, that a displaced module has no live definition to retain. A module that
waits has not failed: it "is then rebuilt" once its dependencies compile (§14.5),
and "backing-file deletion follows §14.9 instead of this failed-reload rule". So a
deletion may not turn a wait into a failure.

**The small version is built:** a rebuild that finds its file missing records
`Absent`, so any file that then appears is a change and is loaded. **The rest is §32,**
by the user's ruling on
[Q-0081](../../sprints/questions/ruled/Q-0081-file-deleted-while-the-session-is-locked.md):
the definitions come back in every state. The larger version that stood here is
replaced by §32's one held text.

Size: RL4 20 to 35 lines; RL3 about 10, and more removed. §23.8's row 6 changes
here: `user.cl` is then written at the inline `mod`.

| Row | Plant |
|---|---|
| 1. `user.cl` deleted, then `m.cl` saved: every definition answers, against the new `h`; the next definition writes the file whole. The same for a dependent that is not the prompt's module, loaded fresh and from the cache, holding a type, a trait, an `impl` and a macro beside its functions; and for `/mod` to the cached one | the wider test put back to "recorded absent"; for the cached legs, the records not filled from the held text |
| 2. The same where `k` no longer fits: its error, §23.8's lock text, and `k` back when `m.cl` is put right | the lock's text from the ordinary failure |
| 3. The deleted file restored unchanged, then changed: as built, only the change is loaded. **RL5's small version turned the first leg round:** the unchanged file is loaded too, with its notice. Control: a deleted file and no reload | as built, the record set to absent; after RL5, the record left as it was |
| 4. No file, an inline `mod`, then `k`: the file holds `(mod ii)` and `k`, and a restart answers both `(k)` and `(user.ii/c)`. The same for a file with an inline `mod` that is deleted, with two definitions after it, and for a documentation edit. Control: while the file is there, its inline form stays | the guard put back; for the second definition, the declaration's body kept |

**Grade.** *Measured*, by the rows.

## 24. A refused import of several modules keeps its first half (IM2)

**Built in S130**, and its evidence accepted by `qa`. Grade B, cell IM2, evidence delta
[§13.57, §13.59 and §13.61](../../tests/plan/s130-evidence-delta.md). Authority: REPL §15.4,
"all-or-nothing commit", and language §8.5.4 edge 5: the session continues "as if
that form had not happened".

**In overview.** `(import [a [a1] b [b1]])` is one form. If `b` is refused,
nothing of `a` may stay. Today `a`'s names are written before `b` is looked at.

**Cause.** `handle_import` (`src/process_form/dependency.rs`) loads and installs
one module at a time. `install_imports` (`src/imports.rs`) does too when given
several: "its batch is refused before any write" is true of one module's names.
The `export` form loads every module first, then checks all the names, then
writes. Its names are right. Its module alias is not: `install_export_mount` runs
before anything is loaded.

**Observed** on `cranelisp-src23`, 2026-12-17:

| Form | Refused for | Left behind |
|---|---|---|
| `(import [a [*] b [*]])`, both defining `x` | the clash | `a1` |
| `(import [a [a1] nope [*]])` | no such module | `a1` |
| `(import [a [a1] b [nosuch]])` | no such name | `a1` |
| `(import [(a al) [a1] b [nosuch]])` | the same | `a1`, **and the alias: `(al/a1)` answers** |
| `(import [a [a1] bad [*]])`, where `bad` has a type error or does not parse | `bad` | `a1` if `a` was loaded fresh. If `a` came from the cache, `(a1)` is undefined, **until `a` is loaded again: after `(a/a1)`, `(a1)` answers** |
| `(export [(a al) [a1] b [nosuch]])` | no such name | **the alias** |
| **Control:** `(import [a [a1 nosuch]])` | no such name | nothing |

**The cached path has the same cause.** The name and the alias are written in both.
What differs is whether `a` itself stays. When a load fails, the refused turn
discards every module it loaded since it last waited. A fresh `a` makes the turn
wait, so it is kept. A cached `a` is ready at once, so it is discarded with `bad`,
and the name left in `user` points at nothing until `a` is loaded again. Writing
nothing before every module is ready cures both. *For every cached leg:* `(a1)`
alone is undefined with the fault present, so the leg asks `(a/a1)` first, and
then `(a1)`.

**It can spoil the saved file.** The refused import is not saved, but a
definition that uses what it left is. After the third row, `(defn q [] (a1))` is
accepted and `user.cl` holds only that. The next start fails, "undefined variable:
a1", and the session is locked.

**The design.** One order for both forms: load all, check all, write all.

1. *Load.* `handle_import` drives every module first, as `handle_export` does. A
   module still loading ends the attempt with nothing written. Today the first
   module's names are written at each retry.
2. *Check.* `install_imports` collects every module's names and checks its
   alias, its names, and the overlap against the table and the modules before it
   in the form. Each is checked at its own place in the form, so the present
   messages and positions stay.
3. *Write* every alias, then every name. No refusal is possible here: an
   exposure is refused only when it names a missing declaration of the module
   itself, and the check asks that first.

An export's alias moves from before the load into its installer's write. `ModuleRoutes`' two alias methods only check (`check_import_alias`,
`check_export_mount`) and answer a `CheckedRoute`, whose `write` is the one way to
an alias; nothing else makes one, so no alias is written unchecked. A mount
targets the module its spec names, and the names come from the module the load
reached, as before.

*One visible change:* with two faults in one form, a missing or broken second
module is now reported before a clash in the first (row 8). That is chosen: a name
cannot be judged until every module is loaded.

*Files are not affected in what they accept:* a refused file fails whole, and its
table is discarded. The index worker calls `install_imports` with all the modules of a form at
once, and on a refusal discards its private tables, so it shows no difference
(row 9 covers its call).

**Size.** 60 to 90 lines changed in `src/imports.rs` and
`src/process_form/dependency.rs`; public API +0; no cache step. Risk: low to
moderate. Every import passes here, and the suite covers the accepting side.

| Row | Plant that turns it red |
|---|---|
| *Rows 1 to 5 run with the first module fresh and from the cache* | |
| 1. Each refusing row above: no name of either module, no alias, no lookup dependency, no recorded import | the names written module by module |
| 2. The alias alone, for an import and for an export | the alias written at its check |
| 3. A second module still loading: nothing is written until the retry | the load and the install put back in one loop |
| 4. A clash between the first and second module of one form, and one with a name held before: refused at the second module's position, with today's text | the overlap asked of the table alone |
| 5. A name `user` had from `a` before the refused form stays | a "repair" after the refusal. No function removes names from a table, so the plant renews `user`'s table, which is what such a repair would come to |
| 6. After a refusal, the same form put right is accepted, and its file holds one import for each module | none; it guards the others |
| 7. After a refusal, `(defn q [] (a1))` is refused and no file is written; the next start is clean | the names written module by module |
| 8. The first module clashes with a name `user` already holds, and the second is missing: the missing module is reported | the load and the install put back in one loop |
| 9. `install_imports` called with two modules at once, the second refused: no name and no alias is written | the names written module by module |
| 10. Controls: the valid form brings both; `(import [a [a1] a [a2]])`; an alias-only import; a null import | none |

*End to end* (`test`): IM2's four legs, the alias leg, and the restart after
`(defn q [] (a1))`.

**Grade.** *Measured*, by the rows. Rolling back after a refusal was rejected: it
must tell the form's names from those already there (row 5), and checking first
writes nothing to undo.

## 25. A save that closes a module cycle (CY1 to CY3)

Designed, nothing built. `qa` grades CY3 B, and CY1
and CY2 C, and accepts the rows below (evidence delta
[§13.63 and §13.64](../../tests/plan/s130-evidence-delta.md)). All are older than S130. Authority: REPL §14.5, and language §8.10.2, by
which the modules of a cycle are what cannot be compiled.

**Observed** on `cranelisp-src239`, 2026-12-17; rows 1 to 3 and the last are the
same on `cranelisp-src23`. `x.cl` imports `y`, and a save of `y.cl` then imports `x`.

| | Session | After the save |
|---|---|---|
| CY1 | `(x/g 4)` was asked; `user.cl` holds `(import [x []])`, or only `(defn q [] 1)` | "[updated: user.cl]", no report, no lock |
| CY2 | `user.cl` imports `g` from `x` | the report and the lock name `user.cl`. The same at a start; `--run` gives `user.cl:1:10` |
| **CY3** | the same, and **`y.cl` is then put right** | "[updated: y.cl]", and **still locked**, naming `user.cl`. A save of `x.cl` or of `user.cl` releases it. After a start on the cyclic files, the same |
| CY2 | `x` calls `y/yy` and `y` calls `x/g`, with no import between them | `y.cl` is named, and **`user.cl` too**, though it only waits. Mending `y.cl` releases all |
| CY3 | no `user.cl`; a cycle of three, `x`, `y`, `z`; `z.cl` is put right | still locked, naming `x.cl` |

### 25.1 CY1: the saved member is always attempted

It is §23.8's fault through a file. `reenter_cycle` unloads the cycle and trusts
what enters it from outside to load it again. A `user` with a file is rebuilt from
that file, and if the file loads nothing from the cycle, no one does. §23.8's
repair does not reach it, because it reads the references of an entry with no
file only. **The same repair should not be extended, but replaced by a simpler one:**

*After the re-entry, if no member of the cycle was attempted, the member whose
save started the reload is rebuilt* by the plan's own `reload_module`. That is
REPL §14.2, step 3: a changed file's module is recompiled, whoever uses it. It
fails on the cycle, is reported once, and locks.

- It names the file just saved. The other members stay unloaded and watched.
- It serves an entry with a file, with none, and one whose references went early,
  so the list of those references and the `driven` list are removed (built).
- A restart would not load the cycle and starts clean. That is not a difference to
  remove: a loaded module with any other error, which the entry's file no longer
  reaches, locks in the same way.

Size: about 15 lines added and 45 removed, in `src/session_v4/lifecycle.rs`. Risk:
low; §23.8's rows hold it.

**What retires with the code it replaces.** Five of §23.8's plants aim at code that
goes: the two for a cycle in its first set, and the three of its corrections (the
cycle driven twice, the unreached member not driven, the references read late).
Rows 1 and 2 below carry the plants in their place. Every row of §23.8 stays and
runs again, with the XM2 and the cycle cells, and the cycle leg at the prompt is
shown red once with the saved member not attempted. The other plants stand.

### 25.2 CY2 and CY3: the cycle belongs to its members

**What must be named.** A file of the cycle, never one that only uses it. §14.5 has
the refusal name "the failing file or files and the remedy"; a module that depends
on a failing one waits, and "is not reported or locked". So `user` waits, and:

```text
[errors: x.cl]
  module error in x.cl: at 9..15: circular dependency detected: x -> y -> x
Cannot evaluate: the session is locked while these files have errors:
  x.cl — is on the cycle x -> y -> x, which cannot compile; save x.cl or y.cl so that the cycle is gone
```

One member is reported, the one the load met first. The remedy names every member,
since a save of any can end the cycle.

**Cause.** `static_import_closure` walks the files before `user` loads anything,
finds `x -> y -> x`, and refuses `user`, which is not on it. `user` then records
one failure dependency, the cycle's first module. No member is loaded, so nothing
leads from a save of `y.cl` to `user`. At a start no member's file is watched either.

1. *The gate refuses only a module on the cycle.* If the module asking only reaches
   a cycle of written imports, the gate answers no closure and the load goes on. It
   drives `x`, whose own gate refuses it, at its own import. `user` is then refused
   by a failed dependency, and waits, in every mode. It needs no closure: its
   import fails before anything would use one. ~~A cycle that closes only through
   the implicit prelude edge is refused as today.~~ *Withdrawn 2026-12-18:* the
   exception guards no case, and goes (below, *As built*).
2. *A cycle failure carries its members.* The scheduler's `cycle_failure` mark
   becomes the cycle itself. Every member is recorded as a failure dependency, so a
   save of any selects the failed one, and then `user`; and every member's file is
   mapped for the watcher, as `watch_refused_module` does.
3. *A failure cause of its own*, `FailureCause::Cycle`, gives the lock text.
4. *The module outside waits in the qualified case too.* Read in source, not
   proved: `x`, refused by `y`, was reset before `user` is classified, so `user`'s
   chain of refusals looks broken and it stands failed. If so, the chain
   must read the reset modules' refusals as well. `dev` shows the cause by a control
   first. If it is another, this item and row 5 leave the change-set; the row is not
   patched to pass.

Size: 90 to 130 lines in `src/process_form/dependency.rs`,
`src/scheduler.rs`, `src/session_v4/lifecycle.rs` and `src/repl/mod.rs`. Public API +0; no cache step. **Risk:
moderate:** every load in every mode passes the gate. `--run` and `--link` then
report at `x.cl`, where they now report at `user.cl`. A change-set of
its own, the last of the `src/` work, accepted only on the evidence for both modes
in [§13.64](../../tests/plan/s130-evidence-delta.md):
before the build `test` lists every cell that asserts a cycle's text, file or
position there, and any other change of colour in the full run stops the work.

### 25.3 Rows and grade

| Row | Plant |
|---|---|
| 1. CY1: `user.cl` with a null import, and one that does not name `x`: one report, naming the saved `y.cl`, and the lock; `y.cl` put right, `(x/g 4)` answers. §23.8's row 7 unchanged but for the file named | the saved member not attempted |
| 2. An entry whose file loads the cycle: one report, not two | the saved member always attempted |
| 3. CY2: after the save and after a start, the report and the lock name `x.cl` and never `user.cl`, and the lock's text is asserted whole. The same for a `user` two imports away, and under `--run` and `--link`; each fresh and from the cache | the gate refuses a module outside the cycle |
| 4. CY3: the cycle mended by each member in turn, for two members and for three, after a save and after a start, each fresh and from the cache: the lock goes and `(k)` answers | one member recorded as failure dependency: the cycle of three. The files not mapped: after a start |
| 5. *Cause unproved (item 4).* The qualified cycle: `y.cl` alone is named | the chain read without the reset modules |
| 6. Controls: the prelude's cycle, from all three places, as today; a cycle that `user` is on names `user.cl`; no cycle, nothing re-entered; a diamond, two imports that reach one module, is no cycle; a module that imports itself | ~~the prelude's cycle let through~~ withdrawn with the exception (G6) |

**As built (h4): the prelude exception goes.** G6, which let the prelude's cycle through, stayed green on all 38
prelude-cycle cells, and the source says why: the case cannot reach the exception. `cycle_in` returns a cycle through
the prelude only for a typed turn whose module is on it; for any other compile it takes the closure again without the
edges to the prelude, and what that returns does not hold the prelude. So the gate's match never sees a cycle through
the prelude with the module off it, and the condition `!cycle.cycle.contains(&prelude)` is dead. The case it was meant
for, a module outside the prelude's cycle, is §38's: `inject_prelude_if_needed` refuses only the first offender
(`prelude_offence`), and every other module with the implicit import waits for the prelude as for a written import.
The reason item 1 gave, that a module does not wait on the prelude, predates §38 and is no longer true. *Removed:* the
condition, one line; no row replaces G6, since no input reaches it, and row 6's prelude controls stay as the evidence
that removing it changes nothing. *Structural* once removed: the gate has one rule for a module off the cycle.

Each plant runs alone, and its output is kept. The row *Settling a cycle: an import cycle* in
[REPL lifecycle](repl-lifecycle.md) still compares the session with a restart, and
both change together.

**Grade.** *Measured*, by the rows.

## 26. The settled-clause producer is removed

Designed, nothing built. `arch` ruled it on 2026-12-17
([row IN-1](../arch/interfaces.md#an-instance-is-private-row-in-1)), on typecheck's
argument that no program reaches it
([monomorphisation §3.6.1](../typecheck/monomorphisation.md#361-an-instance-is-not-a-name)).
The condition: a demand that would have reached the deleted half is refused as a
named internal state.

**In overview.** When a definition is replaced, its instances are demanded again.
`materialize_settled_overload_demands` (`src/worker.rs`) has two halves. One skips a
demand whose instance the check has already staged. The other builds an instance
from a clause that is already concrete. The second goes.

**What happens if it is only deleted,** read in source. The demand goes on to
typecheck's `instantiate_demands`, which finds no template, adds a warning
("declined stale monomorphisation demand") and continues. Then
`plan_demand_publication` finds no new instance, and the replacement's policy decides:

| Policy | Result |
|---|---|
| The type is the same | the turn is refused, as a type error in the user's program: "same-language-type replacement declined the prior realization" |
| The type changed, and nothing calls it | **the turn is accepted**, and the old instance is retired with only the warning |

So the refusal must stand before `instantiate_demands`, where the install was.

**The design.** The function becomes
`demands_already_staged(staging: &SessionSymbolTable, demands) -> Result<HashSet<Symbol>, CranelispError>`.
It writes nothing, so it takes the table by shared reference. For each demand with a
key:

1. its instance is staged already: the key is in the answer, as today;
2. the demand names a clause that is `Concrete` and was not made from a template: refused,

   ```text
   internal: the demand for instance `{key}` names clause {n} of `{owner}`, which is concrete and has no instances
   ```

3. anything else goes on to typecheck, as today.

Item 2 is a little wider than the old install, which also asked for an uncompiled
body and an equal key. The key is always equal, since both come from one scheme, and
a concrete clause with a key has no type argument whatever its body is: the same
impossible state. A generic clause replaced by a concrete one is not caught: its
argument count no longer fits, so it has no key. Nothing is published at that
point, so a refusal leaves the session as it was.

**Deleted:** everything from the body pattern to the insertion of the installed key:
the copied view, `install_instance`, the key comparison, `publish_body_ownership`
and `set_value_use`, with the doc comment's account of them. The binary then has one
producer, the macro clause's. About 80 lines removed and 15 added. Public API +0; no
cache step. Risk: low.

**Tests.** `same_type_backflow_concrete_arm_replacement_uses_staged_arm` is deleted.
In its place, `a_demand_for_an_instance_of_a_concrete_clause_is_refused` keeps its
hand-built prior instance and has two legs:

| Leg | Plant |
|---|---|
| The same type: the turn is refused with the text above, whole; the family, the prior instance and their slots are unchanged; `(call-rp4)` still answers 3 | the refusal removed: another text |
| The other clause's type changed, and no caller: refused in the same way | the refusal removed: **the turn is accepted** |

*Control,* by a program: `rp4` entered twice at the prompt, with a caller, is
accepted and answers through it.
`ordinary_overload_reorder_remaps_instances_before_atomic_publication`,
`caller_free_changed_overload_declines_removed_arm_instances` and the rows of §23.6
hold the half that stays.

**Grade.** *Asserted:* that no program reaches the refusal. Falsifier: the words
"internal: the demand for instance" in the output of any program. A check looks for
them and fails; nobody reads logs for them.

- *Where:* `tests/helpers/e2e.rs`, one function called wherever a child's output is
  collected: both places that make a `CrOutput`, the linked program's output
  included, and the two timeouts. So a test cannot forget it, whatever it asserts.
  The runner in `tests/helpers/marginal.rs` and the tests that start the binary
  themselves call the same function.
- *What it searches:* **stdout as well as stderr.** The prompt prints its errors on
  stdout, and the prompt is where a definition is replaced, so a search of stderr
  alone would miss the likeliest case.
- *The differential pass* calls the same search on every program, as a stop of its
  own that no label excuses. It shows little here: it runs `--run` only, where
  nothing is replaced. The full run carries the claim.
- *Proof that it detects,* in the same change-set: a program that prints the words,
  one leg on each stream, fails through the ordinary builder; another `internal:`
  text does not. The refusal's own row runs in process and prints nothing, so it
  needs no exemption. It asserts the text whole, so a change of wording turns it
  red; a comment there names the check.

## 27. A family's signatures cannot be changed at the prompt (FR1)

Designed, nothing built. Grade B (`qa`), cell FR1, older than S130 (evidence delta
[§13.66](../../tests/plan/s130-evidence-delta.md)). Authority: REPL §18.3.

**Cause: `src/`'s classifier, not the guard.** `classify_redefinition`
(`src/redefine.rs`) first asks whether the old definition had a slot, and answers
"new" if not. It asks with `callable_got_slot`, which reads only a function of one
signature. For a family it is always none. So a family is "new", `src/worker.rs`
turns that into `PreserveAbi`, and the table rightly refuses to preserve clauses that
do not pair. The comparison of signature sets that would answer "changed" stands
below that question and is never reached. `worker.rs` itself uses
`binding_first_slot`, which does read a family.

**Observed** on `cranelisp-src239`, 2026-12-17, with no caller. The pattern is the
cause's:

| Change | Result |
|---|---|
| One signature to a family | accepted |
| A concrete family to one signature, also by removing a clause | refused: "not in ChangeAbi for an ordinary/overloaded callable transition state" |
| A family with one generic and one concrete clause, the concrete one changed | refused, as in §13.66 |
| A family of generic clauses only, a clause added, used or not | accepted: it has no slot, so no decision is asked for |
| A concrete family with a caller outside | refused by §18.1's diagnostic, with both types and the caller's name; nothing changes |

**The design.** `classify_redefinition` asks whether *any* clause of the old
definition has a slot: `binding_first_slot`, the one question for both files. A family
then reaches the comparison: the same set keeps its slots, and another set is
`ChangeAbi`, which retires the whole old family and gives the new one fresh slots.
That is what the types crate already does and tests
(`overload_change_abi_shrink_retires_whole_prior_family`,
`cross_class_plain_overload_publication_conserves_slots_and_owners`).

- **Callers outside: no change.** `validate_guarded_redefinition` compares the sets and
  looks for callers before any decision is made, and it does not use the classifier.
- **Calls inside the family** do not block; the scan already folds them to one owner.
- **Instances** of a generic clause follow the caller-free policy, as for a generic
  family today.
- A macro's answer changes from "new" to "preserving", and both mean `PreserveAbi`.

**Size: about 5 lines in `src/redefine.rs` and `src/worker.rs`.** Public API +0; no
cache step. Risk: low. **It is small and local enough for S130.**

| Row | Plant |
|---|---|
| 1. The classifier: a concrete family against a changed, a grown, a shrunk and a one-signature replacement is "changed"; against a reordered one, "preserving"; a family of templates stays "new" | the old question put back: rows 1 to 3 |
| 2. At the prompt, no caller: a signature changed, added and removed, and a family made a plain function. The new one answers, a removed signature is refused, the file holds it, and a restart agrees | |
| 3. A family of a generic and a concrete clause, both used: the concrete one changed; the generic one still answers | |
| 4. A clause that calls its sibling: the change is accepted | the family's own edges counted as callers |
| 5. A caller outside, by call and as a value: §18.1's diagnostic, whole, and the old family answers | the caller check skipped |
| 6. Controls: a body changed, clauses reordered: the slots are kept and an old caller reaches the new body | every family answered "changed" |

**Grade.** *Measured*, by the rows. *Asserted* until built: that nothing after the
decision refuses a family. Falsifier: row 2. If it fails, `dev` returns it here
before adding to it.

**What is left here, in order.** §26, §27, §28, §29 with the preload's
deletion, §33, RL5's small version and §25.1 are built. `review` blocked §28 on §33's
subject, so it looks at both, with §35.

| | Item | Waits for |
|---|---|---|
| 1a | §35, MI1: an inline `mod` replaces the child's file. Built for a file that is read; part P, a typed form, as a save (Q-0087, ruled). §28 and §33 are released with it | nothing |
| 1b | §29, *A dotted entry's parent*: the parent does not record a child it only declares | nothing |
| 1c | §36, AL1 and AL2: an alias that would change an older path is refused | the user's answer to Q-0089 |
| 1g | §34, MC1: a macro that uses its own module's definitions is refused at the prompt. §29 is released with it | nothing (Q-0085 ruled C; the message's wording, Q-0098, open) |
| 1e | §38, PR1: the wait for the prelude. Before 1d, whose row 11 rests on it | nothing |
| 1f | §40, §35's file-read parts F and W, §42, §39 with §41, and §38's four corrections: built. Then §38's points 5 to 7, PR5, the aliases and the edges, as one change-set | nothing |
| 1d | §37, IB1: an implementation counts only when the asking module imports its writer, at any distance | the user's answer to Q-0093. The interface is approved for A (`arch`'s row IB-1). Typecheck and `src/` go in one change-set |
| 2 | §31: the prompt's wrapper and the macro clauses take names source cannot spell (XN1, XN2) | the types, typecheck and frontend sessions, in §31's order |
| 2b | Row GM-1: a generated `x#` name belongs to its expansion (HY1; [expansion scope §6](expansion-qualification-scope.md#6-row-gm-1-a-generated-name-belongs-to-its-expansion)) | 2. Built 2026-12-22 as ruled (Q-0091, Q-0096), with the frontend's half |
| 3 | §22's step 2, over the held text (§32, *One held text*). RL3 with a file and the guard are §35's now | 1a |
| 4 | §32: what is owed is written after every turn | 3. The notice's text waits for `spec` |
| 5 | §25.2, CY2 with CY3: the last of the `src/` work in S130 | 4 |

Each is a change-set of its own.

## 28. A failed save shows an error

Built; `review` blocked it on one finding, the withdrawal of a `mod`. §33 repairs that and is built.
§32 extends it: the write is tried again after every turn, the error is shown at each
try that fails, and its last clause becomes "until saved, a reload from an existing
backing file or a restart loses it." [REPL §15.1](../../repl/spec/15-session-persistence.md#151-source-regeneration) has the rule and the
text, from the user's ruling of 2026-12-17.

**Today.** `(defn k [] 7)` whose save fails prints its usual confirmation on standard
output. The reason goes to standard error, as a warning. REPL §5.1 already wants
errors on standard output, with the conversation.

**The design.** After the turn's own answer, on its own line of standard output and
before the next prompt, the text of REPL §15.1:

```text
:(Fn [] primitives/Int) user/k ; defn
Error: failed to save /home/me/p/user.cl: Permission denied (os error 13); the definition is not saved; a reload from the backing file or a restart loses it.
```

- The path is the file's own, as today's warning prints it. The error styling is
  `style::error_line`, which adds nothing when the output is not a terminal.
- What was accepted stays accepted, and the turn's output is shown.
- The words for what is not saved, and `it` or `them`, follow REPL §15.1 by the kind and
  number of the forms the turn installed, also those installed before a later form
  failed. `TurnRecord` already lists the definitions. It holds one mark for the
  declarations and gains their count.

*One route.* `write_backing_file` answers `Written`, `NothingToSave` or
`Failed(reason)` in place of `Written` or `NotWritten`, and prints nothing.
`regenerate_backing_file` keeps the failure in the session,
and each place that shows a turn's answer takes it and prints it: the prompt, and the agent's submission, which also returns it
to the model. (A form still open at the end of input is refused, so it installs
nothing. `/time` and `/mem` refuse a definition.) It is printed after an error too: a `begin` can install a member and
then stop; the words then cover that member. The next turn asserts in debug builds that no failure was left untold, so
a new caller of `eval` that forgets is found.

| A save that fails | Today | Then |
|---|---|---|
| The write: permission, a full disk, a missing directory | standard error | the error, with the system's reason |
| A definition with no recorded source | standard error | the error: "no recorded source for k" |
| The file changed on disk and is not yet read, or has no record | standard error | the error: "it changed on disk since the session last read it, and will be reloaded" |
| The file holds an inline `(mod ii …)` | **nothing** | the error: "it holds an inline (mod ii …), which this save would drop". It goes with the guard, at §22's step 2. Until then it is untrue for a `mod` typed at the prompt, whose file holds no such form: a save would drop nothing there. `dev` need not mend a text that goes |
| The session is locked when the turn ends, after something was installed | **nothing** | the error, with the lock's text as its reason. Whether a turn can reach this is not shown. §32 removes it |
| §22's check refuses the patched text (step 2) | not built | the error; the reason is the check's |
| `(mod ii …)` at the prompt: the child's own file | the turn is refused, with an error on standard output naming the file and the reason | unchanged. The write becomes `atomic_write`: today one that stops halfway leaves a cut file, which the next attempt takes as the child |
| `(mod ii)`, an import or an export: the parent's file | standard error | the error |
| An agent's docstring or preamble edit | shown on standard output and told to the model; nothing is changed, so nothing is lost | unchanged |

*Nothing to save* (an empty text) is not a failure and says nothing.

**Size.** 50 to 70 lines in `src/session_v4/lifecycle.rs`, `src/eval.rs`,
`src/main.rs` and `src/agent/pull.rs`. Public API +0 between crates; no cache step.
Risk: low.

| Row | Plant |
|---|---|
| 1. The write fails: the confirmation, then the error whole, on standard output and nothing on standard error; `(k)` answers; the next turn says nothing; a later save that works writes `k`. The same for a redefinition, an import and `(mod ii)`. By text, whole: two definitions, two declarations, and one of each | the reason sent to standard error; the plural taken from the definitions alone |
| 2. Each other reason in the table, by its text; the inline guard's leg goes at §22's step 2 | that reason answered as "nothing to save" |
| 3. A `begin` that installs one member and stops, with the write failing: both errors | the failure told only after an answer |
| 4. The agent's submission: shown, and in the result the model receives | the failure taken and not returned |
| 5. The child's own file cannot be written: the turn is refused, no `ii` is declared, and no cut file is left | the plain write |
| 6. Controls: a save that works, an expression, and an empty text say nothing | an error for every turn that is not "written" |

`test`'s end-to-end cell adds what REPL §14.2, step 4, says: after the error, `m.cl` is saved
and `k` is undefined, with a file that holds the rest.

**Grade.** *Measured*, by the rows and the assertion. The reasons cannot be dropped in
`write_backing_file`, since each return names one of three outcomes.

## 29. A start runs a definition the file does not have (MN1)

Built, in review. Released only together with §34 (evidence delta §13.86). Grade A, evidence delta
[§13.77](../../tests/plan/s130-evidence-delta.md). Older than S130: it crashes on
`cranelisp-before`.

**The cause.** An entry is always compiled from its file. First, so that each
definition keeps its slot, its stored table is installed
(`preload_entry_slot_assignments`, `src/session_v4/lifecycle.rs`). The compile then
replaces the bodies the file defines. A body that the file does not define again
stays in the table with a name, a type and a slot, and **no code in the slot**. A
call to it crashes. (The empty slot is read in source; the crash is observed.)

The preload accepts two keys: the hash of a text the session read, and the key of a
file the session wrote itself. Under the second, the stored table was built by the
prompt and not by reading that file. Reading it can give other names.

**No `$` is needed** (probed on `cranelisp-c36`):

| Program | Start with the cache | Without |
|---|---|---|
| `(defmacro mk …)` makes `(defn foo [] 7)`; `(mk)`; then `mk` is redefined to make `bar`. Nothing else | `(foo)`: **exit 139** | "undefined variable: foo" |
| The same, with `(defn main [] (pure (foo)))`, under `--run` | **exit 139** | refused: "undefined variable: foo" |
| The same, where `mk` is unchanged and the function that gives it the name is redefined | **exit 139** | not run |
| MN1's `q$r` | **exit 139** | "undefined variable: q$r" |
| **Control:** `q$r`, with the lost form put back into the file by hand | 7, twice | |
| **Control:** the name `qr`, its form taken out of the file and the stored key altered to match | **exit 139** | |
| **Control:** the first row and MN1, with only the written file's key made unrecognisable | "undefined variable", three starts running, with the preload used again from the second | |

So `is_internal_listing_name` is the cause of MN1's *lost form*, by its test for a
`$`, and not of the crash. The last control shows the repair.

The file in the first row is right: a saved macro call expands again at a start
(REPL §15.4, §18.8), so `foo` is gone by rule. Only the stored table disagrees.

**The repair.** The preload accepts only the key of a text that was read. This is
§7.6.5's own invariant, to which the preload was the one exception. One condition
goes, and the first start after a session that wrote the file compiles with fresh
slots, as without a cache. It writes a read-built entry, and the next start uses it.

- *What is lost:* slot numbers across that one start. No object can depend on them:
  every importer of a module with such a key is already missed (§7.6.5).
- *With it, a check:* in debug builds, after the entry's compile, every concrete
  function in its table has code. It turns any other route to this state into a
  failure with a name. That no other route reaches an empty slot is **measured in
  the suite**, which runs debug builds, **and only asserted for a release build**.

**Under either answer to Q-0084 this is the same,** and a start refuses such a
cache in both. What the answer decides is MN1's lost form:

| | In `src/` | Elsewhere |
|---|---|---|
| A, such a name is refused | nothing: no definition with a `$` reaches a save | the check on a definition's name, typecheck's or the reader's side |
| B, such a name is kept | `persistence` decides by what the entry is (`minted_from`, its origin) and not by its name, as it already does for the rest: about 10 lines, one row | the keys and the other readers of `$`, in typecheck and backend; not sized here |

**Size.** 5 lines, and about 10 for the check. Public API +0; no cache step: an old
entry with such a key is simply not used. Risk: low.

| Row | Plant |
|---|---|
| 1. `mk` redefined, as above: a start with the cache says "undefined variable: foo", as one without; the same through the helper function, and under `--run` and `--link` with `main` calling `foo` | the written file's key accepted again |
| 2. MN1's `q$r`: the same result with and without the cache. It holds until Q-0084's repair, which then replaces it | the same |
| 3. The second start after the session uses the preload, and each definition keeps the slot the first start gave it | the preload refused always |
| 4. The check fires on a table with a body that has no code; silent for every other row | the check removed |

*Existing tests that change:*
`a_regenerated_entry_is_numbered_afresh_and_relocates_from_its_file` asserted the
exception and is turned round; `importer_recorded_before_regeneration` (both in
`src/session_v4/persistence_tests.rs`) and one leg in `tests/cache.rs` need a start
between the session that writes `m.cl` and the one that expects its slots. Each still
asserts its own subject, that an importer relocates, and its comment says what is no
longer claimed: that slots are kept across the first start. The leg in
`tests/cache.rs` is `test`'s.

**Grade.** *Measured*, by the rows, and in the suite by the check. *Asserted* for a
release build: that a table built by reading the file holds nothing the file does not
give. Falsifier: the check, or an exit by a signal at a cached start.

### The preload goes

`dev` found no effect of the preload that a program can show: its test had to alter a
stored key by hand. I read why, and **it is deleted** (built 2026-12-17, in review). One
effect was missed here, on time only, and is repaired: *A dotted entry's parent*, below.

- It kept slot numbers, so that other modules' stored objects stay good. Since this
  section's repair it is used only when the file was read and not changed at the
  prompt. Compiling the same text again gives the same numbers.
- *If it ever did not,* an importer records its members' slots (§7.6.3 in
  [int](int.md#763-slot-layout-identity-act-1052)). It would be compiled again. That
  costs time and gives no wrong answer.
- It has caused four faults: S123's P15, §16, this one and §30. Each time it carried
  something the compile makes again.

*What goes,* in `src/`: `preload_entry_slot_assignments`, its two release functions,
the trace line and the tests of these. An entry then starts with an empty table, so it
holds only what its file gives. §16's and §30's repairs go with it. About 120 lines of
code and more of tests are removed; nothing is added.

*What stays* (`qa`, evidence delta §13.82): `debug_assert_every_body_has_code`, and row 4
above that shows it can fire. Row 4's table is now put in place by the test, since no
stored one is read. Row 3 above, the second start's slots, goes with the code.

| Row | Plant |
|---|---|
| 1. §29's rows 1 and 2, and §30's row 1 (CO1, four starts in each mode) | the preload put back, with its present test of the key: CO1 fails |
| 2. Five cached starts of an entry with many instances use no more slots than the first (R-5's cell, as it stands) | none of its own: each start has a new table |
| 3. A module that imports the entry, loaded by `/mod`, is restored from the cache at the third start | an object's key altered: it is compiled again, and answers |

**A dotted entry's parent** (found by `dev`). Since the deletion it is compiled at every
start. The answer is right, the time is lost, and it is repaired here.

With `--run a.b`, the parent `a` is loaded before the entry is checked, since it must
declare it. `a` records the key of each child it declares, with the child's slots. The
entry's table is still empty then, so its key agrees with nothing and `a` is compiled
from its file. The preload had filled in the slots. Probed (debug builds), third start: a
parent of 400 functions takes 1.36 s in place of 0.24 s; other modules are restored.

*The repair:* a module's record no longer names a child that it only declares. A `mod`
is containment and not a dependency (language §8.10.1), and compiles nothing of the child
into the parent. `ModuleEdges::of_declarations` (`src/cache/dependency_record.rs`) drops
its `children` part, and nothing takes its place:

- A parent that imports from its child, calls it or names its type still records it, by
  those uses. With a dotted entry such a parent is still compiled at each start, rightly.
- A module that uses an implementation written in the child records the child as its
  callee.
- A child whose file is changed, missing or wrong is met when the parent is restored,
  which drives each declared child.
- It also ends a needless compile of every parent when a child's file changes.
- An old manifest names more members than needed, and stays valid. No cache step.

*Not chosen:* to judge the parent by the entry's stored slots. The parent's stored code
would be used on the belief that the entry compiles to the same numbers, and a call could
reach the wrong function if it did not.

Size: about 10 lines. Two unit tests that assert the edge are turned round
(`src/cache/dependency_record/tests.rs`), and
`a_cached_starts_ancestor_completes_after_the_entry` asserts again that the parent is
restored.

| Row | Plant |
|---|---|
| D1. `--run a.b`, and the prompt on `a.b`, where `a` only declares `b`: at the second and third start `a` is restored, and answers | the child recorded |
| D2. The same where `a` calls `(a.b/f)`, imports it, or uses its type: `a` is compiled, and answers. `f` then moves to another slot, by a function put before it in `b`: still right | a child recorded by no use |
| D3. `user` imports `a`, which imports a name from its child `a.c`, and `a.c` has the implementation that `user` calls through a trait (the import is needed: §37). The implementation's body is changed, then the file is removed: the new answer, then the error of a fresh start | none of its own: the control of "by its uses" |
| D4. A child's file is changed, and the parent only declares it: the parent is restored and the child's new answer is given | the child recorded |

**Grade.** *Structural* for MN1, CO1 and lost slots. *Measured* by row 3 that a module
importing the entry is not compiled again. *Asserted* that a parent takes nothing from a child it only declares.
Falsifier: D3 and D4, or a restored parent that answers unlike a fresh one.

## 30. A cached start sees its imports before it loads them (CO1)

Grade B, evidence delta
[§13.79](../../tests/plan/s130-evidence-delta.md). Older than S130. The surface is
`src/`; typecheck's overlap check answers rightly from what it is given.

**The cause.** It is §29's preload again. The stored table it installs still holds
the names the entry imported, as it ended the last session. §16 made the preload drop
the list of import *forms*; the *names* stayed. The entry is then compiled from its
file, one import form at a time. At `(import [a [x]])` the overlap check asks what
else the entry calls `x`, and is told `b/x`. Module `b` is loaded by the next form, so
it has no declaration yet.

**Shown by controls** (`cranelisp-c36`):

| Program | Result |
|---|---|
| Two import forms, `--run`, from the cache | the internal error |
| The same, with only the entry's stored table deleted; `a` and `b` still from the cache | right |
| One form, `(import [a [x] b [x]])`, from the cache | right: both modules are loaded before the check |
| The two forms in a module that is not the entry, from the cache | right: such a module is restored whole and not compiled again |

**Why `--run` fails every time and the prompt every other time.** A failed `--run`
ends and leaves the stored table as it was, so the next run meets it again. A failed
start at the prompt opens locked, with the entry emptied; the cache then no longer
agrees with the file, and the stored table is deleted at exit. So the next start has
none and works, and writes one, and the start after that fails. Observed over five
starts: fail, work, fail, work, fail. (One form typed at the prompt is saved as two,
so the prompt meets it too.)

§29's repair moves this and does not cure it: the first start after a session that
wrote the file would work, and the next would fail.

**The repair is the deletion of the preload** (§29, *The preload goes*). The second
control above shows it: with no stored table the program is right. The repair first
designed, a new operation that removes the imported names (row CO-1), is not needed.

*Not chosen:* making the check skip a module that is not loaded. A real internal fault
would then pass in silence, and an overlap would depend on the order of loading.

| Row | Plant |
|---|---|
| 1. CO1's program in two forms: the first start and three more give the same answer, each start asserted and not the last alone, at the prompt and under `--run` and `--link`, by wildcard and by name; `b/x` overlapping `a/x` is refused by the ordinary text each time | the preload put back |

## 31. The compiler's own names can be typed (XN1)

Designed, nothing built. Grade A, evidence delta
[§13.78](../../tests/plan/s130-evidence-delta.md), item 3. Older than S130.

**Two names, one fault.** The compiler keeps functions of its own in a module's
table, and finds them again by name. Both names are legal in source.

| Name | What happens to a program that uses it (`cranelisp-c36`) |
|---|---|
| `__expr`, the wrapper of an expression at the prompt | the next expression replaces it; a caller then calls itself until the stack is gone (XN1). It is not saved |
| `__macro_…`, a macro's clause | `(defn __macro_f [] 1)`, `(defn u [] (primitives/add-i64 (__macro_f) 1))`, then `(defn __macro_f [] "s")`: **accepted, and `(u)` answers 281472494078753**, an address. **Control:** the name `mf` is refused, "blocking dependents: user/u". The redefinition check passes over every name that begins so |

The second is cell XN2, grade A (`qa`, evidence delta §13.80), older than S130 too. It
is the same class, and is repaired in the same change-set.

**The design.** Approved by `arch` as row XN-1
([interfaces](../arch/interfaces.md#the-compilers-own-names-and-the-entrys-preload-rows-xn-1-and-rc-1)).
The new names stand as keys for S130. What marks such a function as the compiler's is
still its spelling; a typed marker is carried to S131.

Both names take a form the reader cannot read as one symbol:

| Function | Name now | New name |
|---|---|---|
| the expression's wrapper | `__expr` | `(expression)` |
| clause 0 of macro `m` | `__macro_m_clause_0` | `(macro m 0)` |

Parentheses and blanks, and not a `$`: several places cut a name at a `$`. The names of compiled instances
already have this form, so the compiled code and the linker accept it.

*A macro cannot build such a name either.* It makes a symbol from any text, but a
definition's name must be one that source can spell (Q-0084, ruled A), and the frontend
checks that at every definition's head, whoever wrote the form
([binder heads §7](../frontend/binder-head-reject.md#7-a-definitions-name-is-one-that-source-can-spell)).
So **neither name may stand in a form**: each is set on a built definition, which passes
no head.

*One source for both.* They are written and read in three crates, by literals today,
so they move to `cranelisp-types`: `EXPRESSION_WRAPPER`,
`macro_clause_name(macro, index)` and `is_macro_clause_name(name)`.

| Reader or writer | Where |
|---|---|
| The wrapper, in `src/` | made in `src/process_form/form_dispatch.rs`; run in `src/pipeline.rs`; `/type` in `src/process_form/type_query.rs`; `src/eval.rs` (2); `src/redefine.rs` (3); `is_internal_listing_name` in `src/worker.rs`, for lists, saves and the agent; the slot layout in `src/cache/dependency_record.rs` |
| The wrapper, in typecheck | `crates/cranelisp-typecheck/src/program/finalize.rs` (2), its `ambiguity.rs` (2), `mono_collect.rs` (1) |
| A clause, written | `src/process_form/macro_clause.rs` alone: on each built clause, and as the key it declares |
| A clause, no longer named | `crates/cranelisp-frontend/src/defmacro.rs`: `synthesize_macro_clause_defn` writes the fixed name `macro-clause` at the head of every clause, and takes neither the macro's name nor the index |
| A clause, read | `src/redefine.rs`; `crates/cranelisp-typecheck/src/program/support.rs`, whose message wraps an error in a clause's body |
| Backend | none: its tests use a name of their own |

`__expr` and `__macro_f` are then ordinary names: kept, saved and checked. No language
rule changes.

*The cache.* Both names are stored (seen in the `.meta.json` of a module with one macro
and one expression). A table from before would hold `__expr` as if it were the
program's, with no code. `CACHE_SCHEMA_VERSION` (backend) is 50, and 44 in the last
commit: 50 covers this change while it is uncommitted, and otherwise it takes a step.
A cache that a binary of this sprint wrote at 50 must be deleted by hand.

**Who builds what, in order.** Each crate compiles after its own step, and its tests pass.

| | Session | Builds |
|---|---|---|
| 1 | types, by `arch` | XN-1's three names, with their tests. Only additions |
| 2 | typecheck `dev` | its six sites |
| 3 | frontend `dev` | the fixed name `macro-clause`, the check of a definition's name (binder heads §7), and the reader's half of row 4 |
| 4 | `src/` `dev` | every `src/` site above, after the preload is deleted. In `compile_macro_checkpoint`, right after `build_program_compat`, clause number `i` gets the name `macro_clause_name(macro, i)`, by its position, before anything is declared or checked. The site then declares no clause whose name `is_macro_clause_name` rejects: it refuses with an internal error, in every build and not by a debug assertion, because a program can write the name `macro-clause` itself (`arch`'s condition). It also declares each clause with the parameter name of the built clause, where it has the literal `__args__` today: two lines, rows CL1 to CL5 of [the frontend's design](../frontend/defmacro-synthesis.md#24-the-clauses-own-local-names), in either order with the frontend's part |

If 50 is committed before step 4, a backend session takes the step between 3 and 4.
*After step 3 the binary does not compile* until step 4: the function loses two
parameters. That is one changed line of the frontend's public API,
approved by `arch` in row XN-1. Between steps 2 and 3 it compiles and is wrong: `src/` still
writes the old names, which typecheck no longer knows. So the binary's tests and the suite run after
step 4 only, and steps 1 to 4 are committed together. Steps 2 and 3 may change places.

**Size.** About 20 lines in `cranelisp-types`, 10 in typecheck, 30 in the frontend with
the check, 35 in `src/`, and the literals in unit tests. Public API +3, and one changed. Risk: low to moderate, in
the number of places; a missed literal shows at once, since every expression and every
macro call goes through one.

| Row | Plant |
|---|---|
| 1. XN1's table: `(__expr 1)` is 2 and `(u)` is 6; an expression between them; the function saved, and answering after a restart. The prompt, `--run` and `--link` agree | the old wrapper name |
| 2. `__macro_f` with another type is refused, naming `u`; `(u)` still answers 2, the file is unchanged, and a restart loads it and answers. With the same type it is replaced and `u` follows. Beside a macro `m`, a function `__macro_m_clause_0` and `(m 3)` each answer | the old prefix test |
| 3. Neither new name appears in `/list`, `/exports`, a saved file or an error's text: an ambiguous expression and an error in a clause's body, whole | the filter asking for the old name |
| 4. `cranelisp-types`: the reader refuses each new name as one symbol, and `is_macro_clause_name` accepts what `macro_clause_name` makes and nothing source can spell. The reader's half is the frontend's test | a name without its parentheses |
| 5. A hundred expression turns, and a macro redefined with another type, use no new slot for the wrapper (as today) | the exemption asking for the old name |
| 6. A stored table of version 44, fixed in the test and holding both old names, is refused, and its module compiled from source | version 44 accepted |
| 7. A macro of two clauses answers by each; the table its clauses are checked in holds `(macro m 0)` and `(macro m 1)`, and no `macro-clause`; the module's own table holds none of the three. A program's own function `macro-clause` beside it answers (row DN6 of binder heads §7) | the two names exchanged |
| 8. A clause still named `macro-clause` is refused with the internal error before anything is declared: the table has no new key, and no macro is published. It holds with debug assertions off | the rename skipped, with the check in place: every `defmacro` gives the internal error. The check removed too: the row is red |

*Rows 7 and 8 since row GM-2 (built 2026-12-22):* the frontend gives each clause its key, no
form is headed `macro-clause`, and row 8's case cannot be made
([expansion scope §6.2](expansion-qualification-scope.md#62-the-clauses-second-argument)).

`src/AGENTS.md` names both; `dev` corrects it.

**Grade.** *Structural* that no program has either name, written or from a macro, once
step 3 is in: a name enters from a form only through a checked head. *Measured* that
every reader uses the one source, by the rows.

## 32. What is owed to a file is written after every turn (Q-0081)

Designed, nothing built. The user ruled on 2026-12-17: "Q81: files that are missing or
can't be opened are expected to be replaced from the repl state after the next cycle.
files that can't be written will cause an error at the repl, and should be written at
the next cycle, when hopefully the write problem is resolved by the user." The rule is
in REPL [§14.9](../../repl/spec/14-file-watching.md#149-backing-file-appearance-and-deletion),
§14.2 step 4 and [§15.1](../../repl/spec/15-session-persistence.md#151-source-regeneration).

**Observed** (coordinator, `cranelisp-c36`): after a failed write, an expression does not
try again; a deleted file comes back only at the next definition; a file with mode 000
locks the session.

### One held text

The session holds, for each loaded module, **the text of the module as it last
compiled, with what the prompt changed since.** One record per module:

| Field | Meaning |
|---|---|
| the text | set when a load or a rebuild succeeds, and by each turn that installs something (§22 step 2 edits it). A failed rebuild leaves it |
| what is owed | the definitions and declarations whose write has failed since the last one that worked. Empty: the file has the text |

For a module nobody edited it is the text it was loaded from, which the session keeps
already, so it costs no memory. A module that never compiled has none.

A write, a retry, a replaced file and the source of a rebuild whose file is gone are
then one thing: this text. `UnsavedText` keeps only the names of the saves that
displaced the module, for the lock's message.

*A text that could not be made* (§22's check refused it, or a definition has no recorded
source) is owed too, with that reason. It is made again at each try.

### The step

`settle_files` runs:

- **after every turn:** a definition, an expression, a slash command, an agent's turn, and
  a turn that was refused because the session is locked; and at the end of input or
  `/quit`, before the final persist. `eval` runs it itself, so its error follows its
  answer; the read loop runs it for a turn that did not reach `eval`. One turn tries once;
- **before a reload's plan runs,** so a definition is lost only while its write still
  fails (Q-0079).

For each module with a held text, in order of name:

| The file | What is done |
|---|---|
| is as recorded, and nothing is owed | nothing |
| is as recorded, and something is owed | the held text is written |
| is missing | the same, if the module is one the program uses (below) |
| cannot be opened | the same. The write renames a new file over the old, so the old file's mode does not stop it |
| differs from the record | nothing: the user's bytes win, and the watcher loads them. That load clears what is owed |

- **"Cannot be opened"** is two answers of the system: no permission, and a directory in
  its place. Like a missing file, such a file is no change for the watcher and does not
  lock. **A file that opens and is not text** is the user's
  save. It is a change and locks, as today, and its bytes stay. *Any other error*, such as
  too many open files, is no reason to write over a file: nothing is written, and
  today's rule holds.
- **"The program uses it":** the entry, the current module and what they reach; or the
  module has something owed. Without this, a file the user deleted *after* taking its
  import out would come back.
- **The lock does not stop it.** The lock protects a saved file that the session has not
  accepted. The last row above protects it, file by file: a module that failed
  on its own save has that save recorded and nothing owed. So the two refusals at the top
  of `regenerate_backing_file` go.
- *Cost:* one open for each such file, each turn. The graph is walked only when one is
  missing.

### A typed child's declaration (§35)

`dev` read this section against `declare_typed_children` (`src/session_v4/lifecycle.rs`), which writes only `(mod jj)` into
the parent's file when the session is locked or the parent stands failed or waits. Settled so:

1. *The declaration is a change the prompt made, so it joins the held text,* placed as §22's structural forms are. For a parent
   failed or waiting, the held text is the last text that compiled **with its declarations**. A deleted file comes back with
   `(mod jj)`, and the child stays declared.
2. *A declaration whose write fails is owed,* like a definition, and counted in the error's words. `declare_typed_children`
   stops writing on its own: it edits the held text and marks the declaration owed, and this section's step writes it, in the
   same turn. One writer remains.
3. *The lock.* This section governs, with one case from §35. A parent that **failed on its own save** has, as its file, a text the
   session has not accepted, and its record is that text. There, what is owed is applied to the file's bytes, by the same
   placement, and never the held text: the session writes only `(mod jj)` into the user's broken file, as §35 says, and the
   rest of that file stays. A file that does not parse takes nothing (§35, *After `review` of row 6h*). Only declarations can be owed there, since the lock refuses every other form. Every other parent,
   waiting or failed because it no longer fits, has its held text written whole, declarations included. For a parent whose file is
   as recorded, that is §35's result too: the turn's only change to it is the declaration.

Row 11 and plants (below).

### As built so far (`cranelisp-src-h-wip`)

`dev` stopped at about 290 code lines added against 145 to 190 (change-set read from g). Three points:

1. *A file the user changed unseen while something is owed: confirmed.* Nothing is written and the user's bytes win, as the table
   says. The error is shown on the turn that added to what is owed, since that turn's definition is not saved and silence would
   say it was. It is not shown on later turns. That is not an exception to *The error is shown again*: the watcher's load of the
   user's file clears what is owed before the next turn, so there is no later try. A load that fails leaves a module failed on
   its own save, and point 3 of *A typed child's declaration* governs it.
2. *A read error other than missing or unopenable, while something is owed: confirmed.* It is reported as a failed save, at each
   turn while it lasts, and nothing is written. That is "today's rule holds" read with *The error is shown again*: what is owed
   is not saved, and silence would say it was. With nothing owed it is silent, as built.
3. *The separate path for a failed or waiting module: fold it.* The design meant one writer with two ways of making the text.
   For a live module the text is §22's save from the held text and the table. For a failed or waiting one it is the held text, or
   the file's own bytes with the owed declarations. One step then compares with the bytes read, writes through
   `source_file::write`, marks the held text paid, and records the file. Only the record differs by state: as written for a live
   module and for a failed module's own save; as absent otherwise, so the poll loads it. Plant for the census: a second
   `source_file::write` call in `settle_file`.

*Size: corrected.* The estimate left out the declaration placement moved out of `declare_typed_children` (`with_declarations`),
the per-module held record with its own-save case, and the skip for a table another thread holds. After the fold, 230 to 270
code lines is the expected size, not a reason to trim further. `review` weighs what remains.

### What each state gives

| State when the file goes | After the next turn |
|---|---|
| Live | the file is back, comments included. Nothing else changes |
| Waiting for a broken module, or failed because it no longer fits a changed one | the file is back, with the definitions. It is rebuilt from it when the other module is mended. If that happens before any turn ends, it is rebuilt from the held text |
| Failed on its own save, and that file is then deleted | the last text that compiled is written, the poll loads it, and the lock goes |
| Never compiled since the start, and missing | nothing is held, so nothing is written. See below |
| Never compiled since the start, and cannot be opened | as today: it stays failed, naming the file, and the file is not touched. To open empty would let the next definition write over a file nobody has read |

**A module that never compiled, and whose file is gone.** The coordinator reads the ruling
so: the session opens, as for an absent file, and says that nothing was kept. For the
**entry** that is easy: it is rebuilt from an empty text, as a start without the file
does, once nothing it waits for is broken; that covers an entry that failed at the start
on its own fault too. It prints one notice, whose text is `spec`'s; proposed:

```text
[updated: user] user.cl is missing and never compiled; nothing was kept
```

*Any other module cannot be opened so,* and the reason is the language, not the code: a
module with no file does not exist, so whoever imports it is refused. The session stays
locked, and the lock names the missing file. It goes when the file is made, or when
nothing imports the module any more: a failed module with no held text, no file and
nobody that reaches it is dropped. That last part is new, about 5 lines; today only a
restart clears it. (Read in source, not run.)

A file written for a module that stands failed is left recorded as absent, and the next
poll compares every record. So it is loaded as a new file, by the ordinary path.

### When a failed module is tried again (V3, evidence delta §13.168)

*Grade B, older (same on g).* `user.cl` is saved importing `user.m`, which has no file, and the session locks, rightly. `m.cl` is
then made, and compiles; the lock stays on `user`, "does not compile; fix it and save", though `user.cl` needs no change. The
poll does see `m.cl` appear, but nothing maps that path to a module, so no root is planned.

**The rule.** A failed module is tried again when any of these is saved or appears:

1. its own file (today);
2. the file of a module it waits on, or of an ancestor that must declare it (today: `record_failure_dependencies`,
   `watch_refused_module`);
3. **a file it asked for and did not find** (new): the file of an import, export, mount or declared child that the module
   search answered with no file. The module is a root of the poll that sees the file, and the new module loads as its import.

A file nobody asked for that appears is no change: nothing is planned, as today. The parent saved again also releases, as today.

**How.** At `stand_failed`, beside `undeclared_cause`, a `missing_cause` reads the failed module's text as recorded, and resolves
each module it imports, exports, mounts or declares with `pipeline::resolve_module_file`. Each with no file gives its
`expected_module_file`: that path is mapped to the failed module, as `watch_refused_module` maps one, and recorded absent, so its
appearance in a folder already watched is a change the poll reports. The cause is computed in the binary from the text; the compile error's message is not
read, and no public line between crates changes. A module whose *own* file is missing (deleted, still imported) has the same
cause, naming its own file; §32 above already says such a lock goes when the file is made.

**The lock's text (C, fold in).** A new `FailureCause::Missing`, holding the missing file and, when another module asked for it,
the asker. Proposed words, `spec` to confirm:

```text
user.cl: imports user.m, whose file m.cl is missing; make it, or remove the import
m.cl: is missing and still imported by user.cl; make it, or remove the import
```

**Rows** (with `test`; each at one and four workers):

| Row | Plant |
|---|---|
| V3a. `user.cl` saved with `(import [m [h]])` and `(defn k [] (h))`, no `m.cl`: locked, with the first text above. `m.cl` made with `(defn h [] 2)`: at the next turn the lock goes and `k` answers 2; `user.cl` is byte-identical. Both restarts open | the path not mapped to the asker (today: locked on) |
| V3b. As V3a, `m.cl` made broken: the lock moves to `m.cl`, "does not compile". Mended: it goes | |
| V3c. Control: `n.cl`, which nothing asked for, appears while locked: no reload notice, the lock as before. And `user.cl` saved again releases (green before) | every new file taken as a root of every failed module |
| V3d. The C: `m.cl` deleted while imported: locked, with the second text; `test`'s cell `v2_deleted_dependency_still_imported` turns green. Made again: the lock goes | the missing cause folded back into "does not compile" |

**Estimate.** 40 to 60 lines in `src/session_v4/lifecycle.rs` (`missing_cause`, the mapping at `stand_failed`) and
`src/session_v4/types.rs` and `src/repl/mod.rs` (the cause and its text); public API +0; no cache step. Read in source, not run:
`poll_changes` takes a created file as a change against an absent record (`a_file_created_at_an_absent_record_is_a_change`), but
only for a folder the watcher watches. *Narrowed for REPL §14.1, which forbids watching a folder that holds no loaded source
file:* `missing_cause` adds no watch. It maps and records the asked-for path only; `watch_file` is not called for it, since
`watch_file` would watch the path's folder. So a file that appears in a folder already watched releases, and one in any other
folder, new or existing, is not seen: the user saves the parent again (V3c's control). That is a residual under §14.1 as it
reads. *Asserted;* V3a falsifies the first part, and a leg of V3a with `m` in a new folder (`(import [a.m [h]])`) shows the
second: locked until the parent is saved. Plant: `watch_file` called for the asked-for path, which watches that folder.

#### Revised after `review` on h5 (W1 to W6)

`review` (session 2867f0ee) found six faults in h5's V3, each at one and four workers. The rule above stands; what it is tried
against changes.

1. *Requests, per asker, kept current* (W1, W5). `asked_files` maps a path to **every** module asking for it, and each asker
   holds its own list of requests. At each `stand_failed`, the asker's list is **replaced** by the requests of the text that just
   failed; when the asker compiles, is unloaded or is dropped, its list is removed. A path whose last asker goes is unmapped, and
   its absent record removed unless something else recorded it. Every missing module of the text is a request, not only the
   first; the lock names the first.
2. *Every request the module search answers* (W2). A request is each module the loader resolves for the text: an import or
   export that loads (a mount with names among them), a declared child, and a qualified reference's module through the text's
   aliases, **a mount's alias included** (`mm/h` under `(export [(m mm) []])` asks for `m`). `asked_modules` reads them with a
   kind of its own, since `DeclaredEdges::ImportsAndExports` does not follow a qualified reference through a mount. Each request
   carries its form's kind, for point 5.

   *Corrected 2026-12-18, on `dev`'s question: the loader is right, and this point said otherwise.* A mount-only export,
   `(export [(m mm) []])` with no use of `mm`, loads nothing, and with `m.cl` missing it does not lock. Language §8.4.4 calls it
   "analogous to §8.3.6 Alias-Only Import", and §8.3.6 registers the alias without loading (cell
   `alias_only_import_registers_alias_without_loading`); its target is resolved when a qualified reference walks the mount
   (§8.6.6). So the mount alone is no request, and its use is, as a qualified reference. Not a defect; nothing goes to `qa` but
   the row's control below.
3. *Every place the resolver would look, within the watch scope* (W3). For a module anchored by an ancestor's file, that one
   path; for a searched one, **each tier's candidate**: the project root's, then each library folder's, in `tier_search`'s order.
   One function in `src/pipeline.rs` gives the list, and `tier_search` walks the same list, so the two cannot disagree. Each is
   mapped and recorded absent; none is watched (§14.1, as above), so an appearance counts in a folder already watched, such as
   a library folder that holds a loaded module. The retry resolves as the loader does: an earlier tier's file shadows a later one.
4. *The `/mod` path* (W4). `missing_cause` takes the failed text as an argument rather than reading the scheduler's, which the
   `/mod` load resets before the failure is recorded. Each `stand_failed` with `FailedSource` passes the text its attempt
   compiled; `/mod`'s path captures it before the reset.
5. *Words per form* (W6), implementation-defined under REPL §14.5. By the first request's kind:

   | Kind | The lock says | Remedy |
   |---|---|---|
   | import | imports `user.m`, whose file m.cl is missing | make it, or remove the import |
   | export | exports `user.m`, … | make it, or remove the export |
   | mount with names (a use through a mount: *qualified reference*, below) | mounts `user.m` as `mm`, … | make it, or remove the mount |
   | declared child | declares `(mod m)`, whose file m.cl is missing | make it, or remove the declaration |
   | qualified reference | refers to `user.m`, … | make it, or remove the reference |

   A missing module's own file keeps the second text above. The file named is the first candidate, the one a new user would make.

**Rows** (`review`'s programs; each at one and four workers, with both restarts answering as the session does):

| Row | Plant |
|---|---|
| W1. `a` and `b` each saved importing a missing `m`; `m.cl` made: both recompile, `(k)` answers 2, the lock goes | one asker per path (h5) |
| W2. `(export [(m mm) []])` with `(defn k [] (mm/h))`; `m.cl` made: the lock goes, `(k)` answers 2. The same for a qualified reference with no import. *Control:* the mount alone, with no use of `mm` and `m.cl` missing: no lock, and no request recorded | the gate's edge set used (the use through the mount omitted); a mount-only export taken as a request |
| W3. A library folder holding a loaded module; `m` missing; `m.cl` made in that library folder: the lock goes. Control: made in the project root while also in the library folder: the root's is loaded | the project root's candidate only |
| W4. `/mod a` with `a.cl` importing a missing `m`; `m.cl` made: the lock goes, `(k)` answers 2 | the text read from the scheduler after the reset |
| W5. `user.cl` saved importing missing `m`, then saved importing missing `n`; `m.cl` made: no report, no attempt; `n.cl` made: the lock goes | the asker's list added to, never replaced |
| W6. The lock's text whole for each kind in the table: export, mount, declared child, qualified reference, import | the import's words for every kind |

**Size.** About 60 to 90 lines over h5: the per-asker lists and their removal (about 30, in `src/session_v4/lifecycle.rs`), the
request reader with kinds (about 20, `src/process_form/dependency.rs`), the candidate list shared with `tier_search` (about 15,
`src/pipeline.rs`), the text passed in and `/mod`'s capture (about 10), the words (about 15, `src/repl/mod.rs`). Public API +0;
no cache step.

#### A failed module the save reaches (V4, evidence delta §13.170)

*Grade B, V3's family.* `sub` declares a child `c` with no file; `user` imports `sub.c`. At four workers `sub` can be the module
that stands failed, on its missing child. `c.cl` is made in a folder not watched and `user.cl` is saved: `user` is rebuilt, `sub`
is not tried, and the lock stays on sub.cl. The reload plan holds the saved module and what reaches it; `sub` is what the saved
module reaches, so nothing plans it.

**The rule: `qa`'s reading of REPL §14.5, confirmed and narrowed.** A save tries its own module, and before it, each module it
reaches that stands failed on a missing file **one of whose requests now resolves**. *Reaches* is over the requests of point 2
above and the ancestors that must declare a requested module (`record_failure_dependencies`' edges). A module failed for its own
text is not tried by another's save, as today: the same text fails the same way. A module whose requested file is still missing
is not tried either, so the lock and its words stay, with no new report. The plan adds each such module as a root, so the
dependency-first order rebuilds it before the saved module.

**D, which module the lock names, is not settled by this rule.** Which of `user` and `sub` meets the missing file first is the
loader's order at four workers. Both texts are true, and both remedies work under this rule: making c.cl and saving either file
releases. Making the choice fixed needs a rule of the loader's, not of the save; it goes to the user's list, as `qa` said.

| Row | Plant |
|---|---|
| V4a (forced, `dev`). `sub` put directly in the failed state, cause missing `c`, with `c.cl` present in a folder not watched; `user.cl` saved: the lock goes and `(k)` answers 2, at one and four workers. Red first on h6 | only the saved module tried |
| V4b. Control: the same with `c.cl` still missing: `sub` is not attempted (no report), the lock stays and names c.cl | every reached module that stands failed on a missing file tried |
| V4c. Control: `sub` failed on its own text and reached by the save: not attempted, the lock stays, "does not compile" | every reached module that stands failed tried |
| V4d (`test`). `qa`'s prompt leg: a start whose entry imports `sub`, so `sub` fails on its missing child; `c.cl` made; `user.cl` saved. Both restarts | |

The intermittent row then needs no count: green at every run, or the repair is not made.

**Size.** 25 to 40 lines in `src/session_v4/lifecycle.rs`: the walk of the roots' requests and declaring ancestors at the plan, the
filter on the cause and on a request that resolves, and the roots added. Public API +0; no cache step.

#### One source for requests (X1, X2: `review` on h6)

`review` (session f2e0a9f0) found two faults, proposed C, each at one and four workers. *X1:* `(a.mm/h)`, through `a`'s mount of
`m`, records `mm.cl`; the compile error rightly names `m`. h6's reader resolves the referring file's aliases and copies none of the
loader's walk through another module's mounts. *X2:* `user.cl` saved as the single byte `(` keeps the requests of its previous
text, so making `m.cl` tries it again and repeats the parse error. Removal lives in `missing_cause`, which a failure with no text
skips. Both have one cause: the requests are a second reading of the text beside the loader's.

**The loader's answer is the request.** *Single source of truth:* the module search already answers "no file" in one place,
`module_not_found` (`src/process_form/dependency.rs`), reached after `drive_through_mount` has substituted every mount, with the
module it actually asked for and its `Asker`. There, the module and the asker's kind are recorded on the attempt's failure record
in the scheduler, beside `record_attempt_failure`'s dependencies. `stand_failed` takes the asker's requests from that record (and
`/mod`'s path takes them before its reset, as point 4 took the text). `asked_modules`, the text reader, is removed; the W2 rule
falls out (a mount alone is never searched), and so does X1. For point 5's words, `Asker` gains the mount a reference went
through, which `drive_through_mount` knows.

*What changes:* only the requests the loader met are recorded, not every missing module of the text, since an attempt stops at its
first. That is enough: when the first file appears the asker is tried, and the next missing one is then met and recorded. W1's
row is unchanged; a two-missing leg is added below.

**Removal belongs to the attempt, not the cause.** Every failed attempt of a module **replaces** its requests with exactly those
its failure record holds, empty for a parse failure or any failure the search did not answer; every success clears them; this is
done at the one place a failure is recorded for the session (`stand_failed`, whatever the cause and whether or not there is a
text), before the cause is chosen. `missing_cause` then only reads the list. So no path that skips the cause can skip the removal
(X2's shape). V4's walk and its "a request now resolves" read the same list.

| Row | Plant |
|---|---|
| X1. `a.cl` `(export [(m mm) []])`; `user.cl` saved as `(defn k [] (a.mm/h))`, `m.cl` absent: the lock names m.cl in the mount's words; `m.cl` made: the lock goes with no save, `(k)` answers 2; both restarts | the requests read from the text (h6) |
| X2. `user.cl` saved importing missing `m`, then saved as `(`: the parse error; `m.cl` made: no report, no attempt; `n.cl` made: none | removal done only when a cause is chosen from a text |
| X3. Two missing modules in one text, `m` and `n`: `m.cl` made: tried, the lock moves to n.cl; `n.cl` made: released | — |
| W1 to W6 and V4a to V4c run again unchanged | |

*Structural* after the change: one producer of requests, the loader's search, and one place that sets them; a census that no
other function reads a text for requests is not needed, since the reader is deleted.

**Size.** About 35 to 50 lines added (the record in the scheduler and at `module_not_found`, the hand-over in `stand_failed` and
`/mod`, the mount on `Asker`) and 60 to 80 removed (`asked_modules` and its kinds), in `src/process_form/dependency.rs`,
`src/scheduler.rs` and `src/session_v4/lifecycle.rs`. Public API +0; no cache step.

#### The mount's words (on `dev`'s build of X1)

`drive_through_mount` does not keep the mount for `a.mm/h`: the asker's retry asks for `m` directly. The build's `mount_of` finds the
words by looking for an export mount that targets the missing module, which can be false: a plain reference to `m`, while another
module mounts `m`, would be told it mounts it. *Not confirmed.* The words must be true, and no record of the traversal is needed
to make them so:

- **A reference, through a mount or not, gets the reference's words:** "refers to `user.m`, whose file m.cl is missing; make it,
  or remove the reference". For `a.mm/h` that is true: it refers to `m`, and removing the reference is the remedy. This replaces
  point 5's "or a use through a mount", which asked for a fact the loader does not keep.
- **The mount's words only for a mount the asking form writes,** an export with an alias and names: the alias is taken from the
  form's own spec when its drive starts, carried on `Asker::Export`, not from an installed mount, so it does not depend on the
  mount being installed first (W6's failure).
- `mount_of` goes.

Rows: W6's use-through-mount leg now asserts the reference's words; a leg is added where `user.cl` refers to `m` plainly while
`a.cl` mounts `m`: the reference's words. Plant: `mount_of` kept. Size: about −10 lines against the build.

### The error is shown again

**Yes: at each try that fails.** REPL §15.1 asks for the retry after each turn and gives
the error for a write that fails. The ruling's words are that a file that cannot be
written "will cause an error", and that it is written "at the next cycle". Each cycle is
then a write, and a write that fails causes its error. Silence would mean that it was
saved. The cost is one line per turn until the user mends the cause.

- The words count **everything owed**, not only the last turn's: `(defn k …)` fails, then
  `(defn j …)`, then `1` gives "the definitions are not saved". A missing file that
  cannot be written owes every form of its text.
- Before a reload, the error comes first and `[updated: user.cl]` after it.
- When a try works, nothing is said.

### Read from the words

For `spec` to confirm. None changes the mechanism.

1. A file that a user deleted after taking its import out is not written again, though
   the module may still be loaded.
2. A file in a library directory is not replaced when it is missing. It is the
   library's, and may be in the middle of an update. One that the user edited through
   `/mod` is owed like any other.
3. A module that failed on its own save gets its last compiled text back, if the user
   deletes the broken file. REPL §14.4 forbids *running* old code beside a newer file;
   here the file and the session agree.

### What §22 step 2 gives, and the order

| | §22 step 2 | This section |
|---|---|---|
| Where the text comes from | all of it: the edited text, comments kept, inline bodies kept | the record is named here and built there: about 25 lines, in place of reading the file |
| A failed write heals | at the next definition in the same module | after any turn, for every module |
| A missing or unopenable file; the lock; the error's count; before a reload | nothing | all of it |

**Two change-sets, this one directly after.** Step 2 is already the largest change left,
and its risk is in the text; this one's risk is in *when* a file is written. Building this
first would write hand-made files back without their comments.

**Size.** 145 to 190 lines in `src/session_v4/lifecycle.rs`, `types.rs`, `src/watch.rs`,
`src/eval.rs` and `src/main.rs`, and about 60 removed. Public API +0 between crates; no
cache step. A file written from a held text that is its recorded one keeps its cache key;
an owed one takes the regenerated key, as a save does. Risk: moderate, since files are
now written with no definition made.

| Row | Plant |
|---|---|
| 1. The directory is made read-only; `k`, then `j`, then `1`, `/list` and a refused form: an error after each, with its count; the directory is made writable, and `1`: no error, and the file holds both. Each error's text is compared whole, its count included. The same for a declaration, for a module left by `/mod`, and at `/quit` | tried only after a definition; only the current module tried; the count taken from the last turn |
| 2. The write fails, the cause is mended, and `m.cl` is saved with no turn between: `k` answers. Still failing: the error, then the notice, and `k` is undefined | no try before the plan |
| 3. `user.cl` and `m.cl`, hand-written with comments, are deleted: after `1` both are back, byte for byte. With `k` added at the prompt first, `k` is in it and the comments stay | the whole text rendered from the table |
| 4. Mode 000: no lock, no notice, the file is replaced after `1`. A file that is not UTF-8: a lock, and its bytes stay, through three turns. A read that fails for another reason writes nothing | every read error replaced; none replaced |
| 5. Locked by `m.cl`: `user.cl` deleted, one refused turn: it is back. `m.cl` is mended: every definition answers. The same with no turn between; where `user` no longer fits; and with `user` failed on its own save, whose deletion gives the last text that compiled and the lock goes | the lock's refusal put back; the held text changed by a failed rebuild; the file recorded as loaded |
| 6. `m.cl` is saved broken, then three turns: its bytes stay. An unseen save of `user.cl` while something is owed: the user's bytes win, and nothing is owed after | the record not compared |
| 7. `user.cl` loses its import of `m`, then `m.cl` is deleted: it stays deleted. A library module's file is deleted: the same | every loaded module taken |
| 8. `user` waits since the start and its file is deleted: no file is written, and when `m.cl` is mended the session opens with the notice and `k` undefined. Twice: as told, and with `m.cl` saved broken once more first. The same for `user` failed at the start on its own fault, after one turn. With mode 000 in place of the deletion: the lock stays and the file keeps its mode and bytes. `m` never compiled and deleted: locked on `m.cl`, until `user.cl` is saved without the import | an empty text held for a module that never compiled; the entry left failed; the unopenable file taken as missing |
| 9. Two submissions of an agent in one turn, the first failing to save: told to the user and to the model, once each | tried twice in one turn |
| 10. Controls: an expression in a new directory makes no file; a turn with all files in place writes none (their times of change stay) | written each turn |
| 11. A typed `(mod jj …)` while `user` waits on a broken `m.cl`: `user.cl` gains `(mod jj)`; it is deleted, and after `1` it is back with `(mod jj)` and its comments. With the directory read-only first: the error counts the declaration, and once writable, after `1`, the file has it. With `user` failed on its own save: only `(mod jj)` is added to the broken file, every other byte kept; that file deleted gives the last text that compiled, with `(mod jj)` | the declaration kept out of the held text; a failed declaration reported only; the held text written over a file that failed on its own save |

*Existing tests that change:* `w4_removed_file_without_definition_control`
(`tests/repl_persist.rs`) asserts that the file stays absent, and is turned round;
`a_file_deleted_while_its_module_waits_is_not_taken_for_empty` is replaced by row 5; §22
step 1's refusal of an edit to a function whose last save failed goes, since the edit is
made in the held text and writes both. `test` lists the rest by running.

`qa` accepts this section with these rows (evidence delta §13.82); row 8 replaces the
earlier readings of §13.68 and §13.76.

**Grade.** *Measured*, by the rows. *Structural* that a file the session has not read is
not written over: the one writer compares the record first.

## 33. A refused `mod` leaves the declarations as they were (MD1)

Built 2026-12-17, in review. Grade B, evidence delta
[§13.81](../../tests/plan/s130-evidence-delta.md), item 2. Older than S130. With it goes
`review`'s finding on §28, which is that change-set's own.

**The cause.** A `mod` is declared when it is seen, before its child is loaded, because
the child may import from its parent. When the load is refused, the declaration stays.
Every later turn drives each declared child (`drive_submodules`), meets the same refusal
and answers with it, and the next save writes the form. §28 takes it back in one case
only: the child's own file could not be written.

**And there it takes too much** (`review`). It removes every declaration of that name, one
accepted earlier included: `(mod ii (defn c [] 3))` is accepted; the child's file is removed
and its directory made unwritable; `(mod ii (defn c [] 4))` is refused; the next save
then drops `(mod ii)` from `user.cl`.

**Every refusal, probed** on `cranelisp-src-mn1`, each followed by `1` and a definition:

| Refused form | After it |
|---|---|
| `(mod nofile)` | every turn fails; the form is saved |
| `(mod m)`, where `m.cl` does not compile | the same |
| `(mod ii (defn c [] (bad)))` | the same. The child's file stays on disk with the bad body, so **the corrected form, typed again, is ignored**: an existing file is taken as it is |
| `(import [nofile [x]])`; of a module that does not compile; of a name that is not there, with and without an alias | **nothing stays:** `1` answers, the alias is unknown, the file does not have the form |
| `(export [m [nope]])`, `(platform nope)` | nothing stays |
| `(begin (mod nofile) …)` | refused before it is declared; nothing stays |

So the fault is `mod`'s alone. An import is recorded only after it succeeded (§24 closed
the case of several modules), and needs no change; row 6 keeps it so.

**The design. A refused form leaves the declarations exactly as they were before it.**
The unit keeps the parent's `mod` list as it was before its first form. When it ends in
an error, each name it declared whose `mod` did not *complete* gets back what the list
had: the earlier declaration, body and place included, or none. The turn's record loses
it.

- *Complete* means that the drive of that child answered ready in this unit. So `(mod m)`
  beside another form that fails keeps `m`, as a completed form is kept. The test is not
  "the child is compiled": in `review`'s program it is, from before.
- A name that this unit did not declare is never touched.
- The earlier declaration is put back and not merely left, because a form seen again may
  have changed it.
- *The child's file* that the unit wrote from an inline body is deleted, if it still
  holds exactly that text. A file that was there before is the user's, and stays.
  *The directory* made for it stays, empty. No module is found by a directory, nothing is
  saved about it, and the corrected form uses it.
- One place: where the unit has ended in an error, after the walk and the child's drive
  (`withdraw_refused_children`, called in `src/eval.rs`). The withdrawal in
  `peel_structural_forms` is gone, since this covers it.
- *The files of nested children* are §35's.
- The child's failed load is discarded already (`refuse_turn_load`): `(mod m)` typed
  again after its file is mended works today.
- `--run`, `--link` and a reload are not changed: there a refused child fails its parent.

**Size.** About 40 lines in `src/eval.rs` and `src/process_form/`, 10 removed. Public API
+0; no cache step. Risk: low.

| Row | Plant |
|---|---|
| 1. `(mod nofile)` is refused; `1` answers; `k` is defined and saved; the file has no `(mod nofile)`; a restart is clean. The file is then made and the form typed again: accepted | the withdrawal removed |
| 2. The same where `m.cl` does not compile, and is mended | withdrawn only when the file is missing |
| 3. The inline form with a bad body: no child file is left, and the corrected form gives `(user.ii/c)`. With a file there before, it stays byte for byte | the file left; every child file deleted |
| 4. `(mod good)` accepted, then `(mod nofile)` refused: `good` stays declared, answers and is saved. The same with both on one line, and `(mod good)` typed again beside a form that fails | every declaration withdrawn |
| 5. `review`'s program: after the refusal `(user.ii/c)` is 3, the table's list equals the one before the turn, and the next save keeps `(mod ii)`. The same where `ii` came from the file | the name removed, as today |
| 6. Controls, over the other refusals in the table above: nothing stays. These are green today | none |
| 7. The agent's submission of `(mod nofile)`: refused, and the next one answers | the withdrawal made in the read loop |
| *Rows 1 and 2 run with the child fresh and from the cache* (`qa`, evidence delta §13.82) | |

**Grade.** *Measured*, by the rows.

### Files at any depth

Found by `review`: only the direct child's file is removed, so a nested child's file stays
from the refusal and the corrected form then reads it. §35 closes this: it makes every
file of a typed form in one place, and takes each back when the form is refused. §33 and
§28 are released with it.

## 34. The prompt accepts a macro that uses its own module (MC1)

**Ready for binary `dev`, 2026-12-18.** The user ruled
[Q-0085](../../sprints/questions/ruled/Q-0085-templates-that-name-the-modules-own-functions.md) "C": the June rule stands, and the prompt
refuses a macro that uses its own module's non-macro definitions while it expands, as a file does. `spec`'s wording is drafted and not yet
approved ([Q-0098](../../sprints/questions/next/Q-0098-wording-for-q0085.md)); this section depends on it only for the message, whose exact text the
specification leaves open. Checked against both:

- *Generated code is not refused.* The check walks the checked clause, where a template's names are data; row 3 keeps a template that names
  an own function accepted, before and after `m`. That is the draft's "code a macro produces may name own-module functions".
- *What is refused matches the draft's list:* own functions, constructors, field accessors and trait methods, by a reference, a dispatched
  target or a type (*The check*). Field accessors are own definitions reached by reference; row 2 gains a leg for one.
- *The message changes:* the draft names **the macro and the definition**, and the text below named only the definition. The checkpoint is
  the one compiler of clauses, for a file and the prompt alike, so it prefixes both with the macro, and row 1 still compares the two whole.
- *§29 is tied to it, as `qa` said:* §29 removed the cache's cover, so a session that accepted such a macro locks at its next start; this
  section stops the acceptance. They are released together.
- *MB1* (below) is confirmed a fault by the draft: earlier macros of the module may be used while a macro expands. It stays carried.

*As built* (`cranelisp-src-c`, about 150 lines):
- *§29's row* `a_start_with_the_cache_refuses_the_file_a_start_without_it_refuses` now writes its broken file directly, with a leg that the
  prompt refuses the macro. That fits the release together: the stored entry of a session-written broken file came only from the acceptance
  this section removes, and a cache that an older binary stored is not read (its build id differs), so no session can produce it now. §29's rule
  itself, slots only from a cache that reading the file made, is held by MN1's rows and does not depend on that origin.
- *An `impl`'s text* is the file's, with the same rest, and the rest names what the clause used: for `(sh a)` reaching an own `impl`,
  "… define `sh` in a dependency module (or import it)".
- *The two modes' words differ by kind* (`review`; `dev`, `cranelisp-src-d`): a file's text is typecheck's, at the first node that *fails*,
  where its own definitions do not exist yet; the prompt's is the walk's, at the first node that names one. So a file says `h` where the
  prompt says the full name, gives the advice for a function only, and calls a pattern "undefined variable". **Accepted, grade C, not made to
  agree.** To agree, a file's clause would have to be checked again against a table without its own definitions, which is the change
  "Not chosen" above: the access shared by three crates, through `arch`, for a message whose exact words the specification leaves open
  (Q-0098). Both refuse the same `defmacro`, before anything is published, and both begin with the macro's name.
  **Row 1 is restated:** in both modes the same macro is refused at its `defmacro` and the text begins "macro `m`:"; the prompt's text is
  the walk's as section 34 gives it, for each kind of the table, and the file's names what typecheck could not find. `test`'s cell keeps
  the prompt's texts. For `qa`: a difference of words only, not of outcome.

Designed, nothing built. Grade B, evidence delta
[§13.82](../../tests/plan/s130-evidence-delta.md), item 4; rows accepted in its §13.86. Found by binary `dev`.

```clojure
(import [macros [*]])
(defn h [x] :macros/Sexp x)
(defmacro m [a] (h a))
(m 3)                        ; 3 at the prompt, and the file is saved
```

The next start locks on `user.cl`: the same file does not compile.

*The acceptance is older than S130; the lock is new.* On `cranelisp-before` the prompt
accepts the same, `--run` refuses the saved file, and the next start at the prompt
**opens**: the cache hid the lock, and §29 removed that cover, rightly (confirmed by the
coordinator's runs). So a session that used to open now locks at its next start, which is a
regression of S130. `qa` does not carry it: §29 and this section are released together, or
neither is.

**The language decides it.** §9.3.4 forbids the call, gives this very case as its reason,
and calls the rule "uniform across the REPL and batch". A file is refused because the
function does not exist yet when the macro is compiled. At the prompt it does, and nothing
asks.

### What is refused, and when

**At the `defmacro`,** before anything is published. Never at an expansion: a macro that
was accepted uses nothing of its own module.

Observed today on `cranelisp-src-mn1`, where not said otherwise:

| Entered | Today | Then |
|---|---|---|
| `(defn h …)`, then `(defmacro m …)`, two turns | both accepted; the next start locks | `h` is accepted and saved. `m` is refused, and not saved |
| Both on one line, without `begin` | the same | the same: they are two forms, so `h` stays |
| `(begin (defn h …) (defmacro m …))` | refused, with the file's text | unchanged |
| `(defmacro m …)`, then `h` | `m` is refused, since there is no `h`; typed again after `h`, accepted | refused both times |
| `m` was accepted before, with another body | the new one is accepted | refused, and the old `m` stays live and in the file |
| `h` as a value, or by its full name `(user/h …)`, or generic | accepted | refused |
| a constructor, a pattern or a type of the module, in an annotation too | accepted; the next start locks | refused |
| an `impl` of the module, reached through a trait method, the trait its own or imported | accepted; the next start locks | refused |
| In a module entered by `/mod` | accepted, and that file is spoiled | refused |
| **Still accepted:** a helper, type or `impl` of an imported module; a parameter or a `let` that has the name of an own function; a macro of the module used inside a template | accepted | accepted |

A file that such a session has already saved stays as it is, and its start is locked as
today. The way out is the one the message names: move the helper to a module of its own.

### The check

After `check_forms` and before anything is staged, `compile_macro_checkpoint` walks each
checked clause. Every reference in it is already resolved to a full name, and every node
has its type. A clause is refused at the first node that names a definition of this module:

- a global reference, or the target a call was dispatched to;
- a type, anywhere in the node's own type. No type of this module can come from a
  dependency, so it was written here. This covers constructors' results, patterns,
  annotations and parameters;
- *one exception:* an instance is stored in the module that asked for it. It is judged by
  the template it was made from (`minted_from`), so an imported generic function is
  accepted (row IN6) and an own one is refused.

So shadowing, renaming and qualified names need no thought here: typecheck has answered
them. It is the only compiler of clauses, so the prompt, the agent and a `/mod` module all
pass it. In a file it never fires, since the name was not found before.

**The text** is the file's, at the place of the name:

```text
macro `m`: undefined variable: h — macro expansion may not reference same-module non-macro definitions; define `h` in a dependency module (or import it)
```

It already says how to repair it. For a type it begins "unknown type `Box`", with the same
rest; a file says only "unknown type". For an `impl` it is a file's "no impl of trait tr/Sh for type primitives/Int", with the same
rest. The
sentence is typecheck's private text; row 1 compares the two modes whole, so they cannot
drift apart unseen.

*Nothing here waits for §31.* The walk asks which module a reference names, and never how
the name is spelled, so it must not test for a clause's name. Such a test is not needed
either: a macro's own name is not a reference in a checked clause, and a body that types
another clause's name is refused with the rest. §31 later renames the clause in the same
file and changes nothing in the check.

*Not chosen:* to hide the module's definitions from typecheck while a clause is checked.
It would give each text by itself, but it is a change of the access that all three crates
share, for one caller.

### Who depends on it

**No program in the repository's teaching or library material does.**

| Where | Read |
|---|---|
| `stdlib/`, `examples/` | none can: each is compiled as a file, which refuses it already |
| `exemplar/` | has no `defmacro` |
| `user/` | [macros](../../user/guide/macros.md) teaches the rule, with its helper in a module of its own; the [syntax guide](../../user/guide/syntax-command.md) imports its helpers; every other macro is a template or a quote |
| `repl/demos/` | `twice` in the tour, and the macros of the archived demo, are templates over arithmetic. The demo library is a file |
| `repl/spec/` | its one typed macro uses `macros/SexpInt` |
| `tests/` | by a search for a macro whose body calls a function defined beside it: only MC1's own cell and the cell of the refusal in a file. `test` confirms by running |

REPL §18.4 says that calls inside a clause are stored and take part in the redefinition
check. That stays true, for a function of another module
(`macro_clause_blocker_is_reported_as_its_authored_parent`).

### Two neighbours, not changed

Both are the same at the prompt and in a file, so neither is MC1.

1. **MB1, grade C (`qa`), older than S130.** *A macro called in another macro's body:*
   `(defmacro k [a] a)`, `(defmacro m [a] (k a))` is refused in both, though language
   §9.2.5 allows it. An imported `k` is refused too. The text says that `k` is not a macro
   and should move to another module, where it is refused the same. Inside a template the
   call works.
   - *Cause:* the form walk (`src/process_form/form_walk.rs`) sends a `defmacro` to its
     checkpoint before the step that expands macros, so the body is checked as written.
   - *Repair, outlined only:* expand the clause bodies before the checkpoint. The expander
     already walks a `defmacro`, but it must also keep a parameter from being read as a
     macro of the same name. The saved source stays as typed, the restore of an earlier
     macro compiles the expanded form again, and a macro module that is not loaded yet is
     waited for.
   - *Size:* 40 to 80 lines, all in `src/`, estimated by reading. Public API +0. The wrong
     text then no longer appears for a macro.
   - *When:* after this section, never inside it. An expansion can put a call of an own
     function into a body, and this section's check is what refuses that. It accepts
     programs that are refused today, so it needs rows of its own. It can be carried to
     S131: nothing is lost or wrong, all modes agree, and a template is a way round.
2. *A template that names a function of its module:* ``(defmacro m [a] `(h ~a))``
   works in both and after a restart, also with `h` defined after `m`. The ruling and
   the draft allow it; §9.3.4's ban on it is the wording being corrected. **This section does not refuse it:** in the
   checked clause a template's name is data, not a reference, so the walk does not see it.

**Size.** 60 to 80 lines in `src/process_form/macro_clause.rs`, most of them the walk over
the checked form. Public API +0; no cache step. Risk: low to moderate: a refusal that is
too wide would stop a valid macro, so row 3 and the whole suite matter more than row 1.

| Row | Plant |
|---|---|
| 1. The program above: `h` is accepted, `m` refused naming `m` and `h`, beginning "macro `m`:" as `--run`'s does (the words may differ by kind, *As built*); `(m 3)` is then undefined; the file holds `h` and not `m`. Then two restarts, one with the cache and one with it removed: each is clean and `(h …)` answers | the check removed |
| 2. Each other "refused" line of the table, at its `defmacro`, with the text compared whole for a function, a type and an `impl`; also a field accessor of an own type, and an own trait's method on an imported type. Where there was an earlier `m`, it still answers and the file's bytes are unchanged | one leg each: the type not looked at; the dispatched target not looked at; an instance judged by the module that holds it, both ways |
| 3. Each "still accepted" line, and an imported generic helper used at a type of `macros`; a template that names a function of its module, defined before the macro and after it; and each again after a restart | an instance judged by the module that holds it: the imported generic is refused |
| 4. The helper moved to a module and imported: accepted at the prompt, by `--run` and by `--link`, with one value | none of its own: the twin of MC1 |
| 5. In a module entered by `/mod`, and from the agent: refused, and the file's bytes stay | the check made at the prompt's entry only |
| 6. A `user.cl` that an older session has spoiled: the start locks with the file's text, which names `h`, and the bytes stay | none: a control, green today |

Each plant is run alone, and its output kept.

**Grade.** *Measured*, by the rows. *Structural* that a later expansion cannot meet it: no
clause is published without passing the check.

## 35. An inline `mod` is ignored when the child has a file (MI1)

Built 2026-12-18 for a file that is read; part P, a typed form, redesigned 2026-12-18 on Q-0087 as ruled (*A typed form*), not built. Grade A, evidence delta
[§13.87](../../tests/plan/s130-evidence-delta.md). Older than S130. It also closes the
nested files of §33.

Language §8.2.2: "Re-entering the inline form overwrites the extracted file." The compiler
does the opposite, by a choice in `write_inline_mod_to_disk` ("prefer recognizing an
existing backing file"), and says nothing.

| Program, on `cranelisp-src-md1` | Language | Today |
|---|---|---|
| The prompt: `(mod jj (defn c [] 3))`, then the form with 4 | 4 | 3 |
| `--run` of a file with the form, over a child's file with 3 | 4 | 3, and the file is rewritten to `(mod jj)`: the typed body is gone |
| A nested form, refused, then corrected | the corrected text | the refused text of the inner child |
| `(mod- jj …)` under `--run` | the parent keeps `(mod- jj)` | `(mod jj)`: the child is private no longer |
| A comment inside the body | in the child's file | lost |
| Two inline forms of one name in a file | not said | the second is dropped |

### One extraction, on text

Today the body is written by each module's compile, on a worker, from the parsed forms.
It moves to one function over text, run before anything is compiled:

`extract_inline(text)` gives the same text with each `(mod name body…)` cut down to
`(mod name)`, its head kept as written, and for each a child: its name and the body's own
text, comments and layout included. A body is extracted in the same way, so the result
holds every child at any depth, and no file it makes holds an inline form. Two inline
forms of one name in one file are an error, and nothing is written.

It has two callers, and they differ in what a failure does.

| | A file is read | A form is typed |
|---|---|---|
| Where | where a source file's text is read to be compiled: the entry, a dependency, a reload's root. Every mode | the turn, on its own thread, before the unit |
| The parent | its file is rewritten, every other byte kept, and it is compiled from the new text | the unit sees `(mod jj)`; the save writes that |
| When the module then does not compile | the files stay. Nothing is lost: the parent names the child, and the child's file has the body | every file gets its old bytes back, or is removed if it had none |

*A file that is read is cut between its read and its parse:* `register_dep` for a
dependency or a child, under its load claim; `register_entry_module` for the entry;
`SavedText::read`'s callers for a reload's root. Every child's file, at every depth, is
written before the module has a table or is queued. The source hash is that of the text
compiled. Only a cache miss reads a file this way, and a hit needs none: the rewritten
text is what was cached.

*A parent's file that cannot be written* keeps its body, so its text never has the hash that was recorded: it and
the modules that import it are compiled at every start. **That is accepted.** It is slower and never wrong, and it needs a
read-only file that still holds an inline body, beside child files that exist or can be written. Cutting the file by hand ends it. To record the hash of
the uncut text would be cheap and is refused: a start from the cache would then accept a child's file edited since, and an
uncached one refuses it (row 13), so the cache would change the result. *Falsifier:* a library that ships such files and whose start time matters.

*This also cures a nested body in an imported module* (MI4, grade B). `p`, imported by the entry, holds
`(mod ii (mod jj (mod kk (defn c [] 4))))` and calls `(p.ii.jj.kk/c)`. The first load fails
with "module 'p.ii.jj.kk' … not found" and the second gives 4. Today each module's own
compile writes only its direct children, so `p` asks for `p.ii.jj.kk` before
`p/ii/jj/kk.cl` is there. `drive_through_mount` then loads `p.ii` and retries once; by then `p.ii.jj` may have a
table and not yet have written its child, and a loaded owner refuses. Two levels need
only the one retry. After the cut the file is there at the first question,
`drive_load` finds it, and `establish_ancestors` loads `p.ii` and `p.ii.jj` before it.
Where a third module names the path and nothing has read `p` yet, the same route loads
`p` first, and the retry finds the file.

*With one worker it is certain, not a matter of chance,* from three levels on, when the file that holds the inline body also
refers to its innermost module, by path or by import. Part F cures that case too: `p` is cut before it is parsed,
so its own first reference finds the file. Row 4's imported leg is that program. Checked 2026-12-18 on `cranelisp-src-pr1`
with each level already in its file, which is the state after the cut: 4 in all 20 starts, by path
and by import, with one worker and with four.

*With four workers* (evidence delta §13.116) the same gap shows as refusals in a share of fresh starts, since it
depends on how far `p.ii` and `p.ii.jj` have come. Parts F and W cure those **by construction**: every file is there before any
of the modules is queued. They do not wait for Q-0087. They take away only the usual cause of the panic and the
hang at the prompt, which are a fault of their own: §40. A parent at the prompt that keeps its inline
body is covered by part F: a file that is read is cut in every mode (row 11).

With part P, `handle_mod` writes no more, and `write_inline_mod_to_disk`,
`rewrite_parent_inline_mod`, and the file that `DeclaredChild` carries go. No table holds
an inline body any longer, so the save's guard (`inline_child`, `extract_inline_bodies`)
goes too, and a file with an inline `mod` is saved as every other file is. Until §22's
step 2 that save is written from the table. The background index extracts nothing.

### What is overwritten, and when

For each child of the result, outermost first:

| The child's file | Done |
|---|---|
| is missing | written |
| has exactly the body's text | left: nothing to write |
| has any other text, comments or layout included, or does not parse | **replaced** (Q-0087 rule 4, Q-0086 B; user's reading 2026-12-18) |
| was changed by the user and the session has not yet loaded that change (`unseen_save`) | replaced, as any file with other forms: Q-0086 B for a file that is read, and Q-0087's rule 3, reversed, for a typed form |
| cannot be written | nothing is changed, and the error names it (§42: every text is on the disk before the first file is replaced) |

A parent's file that cannot be written is accepted when no child's file was *replaced*, as
today, for a library that is read-only. Else it is an error, found before anything is changed (§42),
because the next start would replace the user's later changes.

Every file written is recorded as the session's own, so the watcher does not see it as a
save.

### A typed form (part P)

**Ruled by the user, 2026-12-18** ([Q-0087](../../sprints/questions/ruled/Q-0087-rules-for-an-inline-module-entered-again.md)): a typed
`(mod jj …)` is "exactly as if the module file was replaced with the forms in the mod expression". So the turn **writes the files and then lets the
save path take them** (REPL §14.2), and has no route of its own.

1. *Cut.* `extract_inline` runs over the text of each typed `mod` form, as over a file that is read: the unit sees `(mod jj)`, with its head as typed,
   and every child at every depth has its text. A `mod` in a `begin` is not cut; it is refused (below, *After `review`*). Two bodies of one name in one turn are a duplicate definition: the turn is refused, nothing written (rule 5).
2. *Write.* The children's files are written by `settle`'s child half (§42): every text prepared, the deepest published first, with §42's
   places. Each is **replaced** whatever it holds, edits not yet loaded and comments included (rules 3 and 4). The parent's file is not written by
   this step, and the turn's regeneration writes `(mod jj)` as for any form, *except when the form changes a declared child's visibility* (below). A file that cannot be written refuses the turn before any is replaced (§28). So does a parent's file that does not parse, declares the child twice or still holds its body (below).
3. *Reload.* A changed visibility is recorded on the parent's table first, and its child is then reloaded even if its text is the same (below). The turn runs the watcher's reload, `poll_and_reload`, at once. A loaded child's file now differs from its record, so it is a save:
   `retire_undeclared_children`, the plan over its dependents in order, `keep_unsaved_texts` for the prompt's forms, and the save's notices.
   A child or a dependent that fails stands failed and the session locks (REPL §14.5); a layout change asks for a restart (§14.8).
4. *Unit.* The turn's unit runs with `(mod jj)`. It records the declaration of a child that is new, and loads it from its file.

**A typed form that changes a child's visibility** ([Q-0099](../../sprints/questions/ruled/Q-0099-typed-mod-that-changes-visibility.md), ruled
2026-12-22; settled for the form without a body by the coordinator the same day). `(mod- jj …)` over `(mod jj)`, or the reverse, does what the
same edit of the parent's file does. With a body, the child's file takes it as above; without one, the child's file is not touched. In order:

1. *Prepare* the children's texts and the parent's file with that one head changed, every other byte kept. A failure refuses the form, with nothing changed.
2. *Publish* the children, then the parent's file last, as §42 moves a body. It cannot wait for the regeneration: step 4 may lock the
   session, and a locked session regenerates nothing, so the file would keep the old head. A held text of the parent takes the same change.
3. *Record* the new visibility on the parent's table, on the declaration that is there.
4. *Reload,* with the child as a root whether or not its text changed. Its dependents are then compiled against the new visibility.

*What agrees, whatever fails.* The parent's file and the recorded visibility are both old before the parent is published, and both new after
step 3; nothing between the two can fail. After that nothing is taken back:

| What fails | State |
|---|---|
| The parent's file, at its publish, after a child was written | the form is refused with the error, and both visibilities are the old one. A child whose file changed is still reloaded, so the loaded module is its file's |
| The child or a dependent, in the reload | both are the new one. Each loaded module is either compiled against it or stands failed, and the session locks. A restart reports the same modules |
| The unit, after the reload | its withdrawal (§33) gives back the declaration as it stood after step 3, never the older visibility |

*While the session is locked* such a form is a save, with a body or without, so it is admitted as one: `(mod jj)` typed back is how the prompt releases a lock that
`(mod- jj)` caused. *Where the parent stands failed,* and its file parses, its file's head changes, and its table's declaration too if it holds one; the parent stays failed until it is mended.

**After `review` of row 6h** (2026-12-22; five faults, reproduced at the prompt except the second's later silence, which is by reading). `qa` graded them in evidence delta §13.217, and points 5 to 7 answer its VC6, VC7 and RH1. **Built 2026-12-23** (`dev`), rows 6i to 6p in `src/session_v4/typed_mod_tests.rs`; the re-review found that all hold.

*1. The parent's file must say one plain thing about the child.* Before a typed `mod` with a body, or one that changes a visibility, writes anything, the
parent's file is read (`child_fault`). The form is refused, naming the file and saying to mend and save it first, when the file

- does not parse;
- declares that child more than once; or
- still holds that child's body inline.

A missing file is not refused: it is written from the held text. *A file that cannot be opened* (no permission) is judged by what the form needs from it. A change of visibility is refused: it lives only in
the parent's file. A form with a body is accepted when the session holds a text for the parent, which §32 then writes over the file, so nothing in the file can come back (a write that fails is shown as a failed save); and refused when it holds none (point 8). The third case covers a form that keeps the visibility too: `(mod jj (defn c [] 4))` over an uncut
`(mod jj (defn c [] 3))` loses the 4 in the same way, at the next read of `user.cl`. *The remedy is an edit:* the refusal says that the file "still holds the body of `jj`, where `(mod jj)` belongs", and a save with that
text is accepted. Saving `user.cl` with its bytes unchanged does nothing, since the poll compares content. A restart does cut the file, and writes the old body over `jj.cl`. Cutting the body in the same write was the alternative. It needs a second rule for a form without a body, whose child's file must then take the old one, so it is not taken.
"Changes a visibility" means that *any* declaration of the name differs from the typed one, not the first, so a file with both heads is refused and never silently accepted.
While locked, a form with no body over a file that does not parse is refused by the lock, which already names that file.

*What goes.* No typed form writes into a text that does not parse, so `readable_forms` (16 lines) and the append at the end in `with_declarations` (10) go. A declaration
still owed when the user saves such a text stays owed until it parses, and the text is left as it is. If the user saves a text that compiles without the owed declaration, that text wins
and the declaration is dropped, as §32 says of anything owed: the user's file clears it.

*2. Two heads for one child in one turn.* `split_at_save` also cuts at a `mod` whose name an earlier `mod` of the turn gives with the other head. That is
decided from the turn's text, so it holds for a child that is not declared yet. The second form is then compared after the first has declared the child.
Cutting at *every* `mod` would answer the same. This section said that it would part `(defn f [] (g)) (mod jj) (defn g [] 1)`; that was wrong. Each form of a turn is a
unit of its own, and that turn is refused with `g` undefined, with the `mod` or without it (run on the binary of 2026-12-23 00:20). What is left is how often the file is saved in a turn. The narrower cut stands as built.

*3. A `mod` in a `begin` is never cut.* `inline_forms` does not look into a `begin`. The form is refused as now, and nothing is written. A file had the same fault:
`user.cl` holding `(begin (mod jj (defn c [] 8)))` was refused, but it was cut, and `jj.cl` was overwritten with 8.

*4. A module that waits keeps its declarations.* The child was reported because its parent *waited*. `user` reaches `other`; `other` failed first, so `wait_unattempted`
gave `user` a fresh table with no declarations; then the child, a root, asked that table and was refused. *Control:* the same files and the same order with
`user` not reaching `other` report `other` alone; with `(other/w)` called in `user.cl` itself, a save of `jj.cl` shows the fault and leaves the session locked on `user.cl`, falsely.
*Repair:* `wait_unattempted` reads `submodules` from the table before it displaces it, and puts them on the fresh one. A module that waits is no root, so its saved
source has not changed and its declarations are still true. A table that never had them, after a failed start, stays without and is a root as in row 6e.
`settle_rebuild` had the same fault: point 9.

*5. A file the session writes counts as appearing* (VC6, evidence delta §13.217). `jj.cl` is missing at the start, so `user` stands failed and asks for it (§32, V3).
A typed body writes the file and records it as the session's own, so no poll sees it appear. *Repair:* the modules that ask for a written path
(`asked_files`, read by `typed_children_askers`) are reloaded as roots **after** the unit and its save. After, not with the children's
reload: another module may ask for `user.jj` before `user` declares it, and the unit is what declares it. The lock is then read, so a later `mod`
form of the turn is entered. A turn that has any other form beside it is still refused whole while locked (below), so `(mod jj (defn c [] 1)) (user.jj/c)` on one line releases nothing: the two are typed as two turns. It needs no watched folder. If the new body fails, the lock moves to `jj.cl`, as V3b.

*6. Every module of the parent's file changes* (VC7). `p.cl` and a link `q.cl` are two modules, and only the one typed into changed. The repair is small:
`record_visibility` runs for that module and for each that `same_place_modules` gives for its file, each with its own table, held text and cache key,
and each one's child joins the roots. The file is written once. The user need not be asked to carry it.

*7. A reload records the hash of what it compiled* (RH1, older). Confirmed by running it on the binary of 2026-12-22 22:35: after the save, `manifest.json` keeps the hash of the text
with 3 beside the object made from 4, and two cached runs then answered 4 over a file with 3. `rebuild_from_file` recorded nothing. *Repair:* it records the hash of the text
in `source`, after its table is displaced and before `release_rebuild`, under an open generation. One function, `SharedState::record_read_source`, takes the text compiled and serves
the entry's load, a dependency's load and the reload. The rule and the census of paths are in [int.md §7.6.5](int.md#765-a-regenerated-modules-key-r-meta-span).

**After the re-review** (2026-12-23). Points 1 to 7 hold. Three repairs, **built 2026-12-23** (`dev`): rows 6r and 6s in `src/session_v4/typed_mod_tests.rs`, row 6q there and in `src/session_v4/nice_worker.rs`.

*8. A parent the session holds no text for takes no body.* `user.cl` holds `(mod jj (defn c [] 3))` and cannot be opened at the start. A typed body was accepted, and a restart, once the file could be read,
put 3 back. *Repair:* in `changed_visibility`, the arm that accepts a file that cannot be opened also asks that the module is live or that its held text is there. Otherwise the form is
refused as "cannot be read", and no file is changed. The test is the text, not whether the file was ever read, because the text is what makes the loss impossible.
The two differ in one case: a parent that was read, never compiled, and then lost permission holds no text, and is refused too.

*9. A module refused for its ancestor keeps its declarations.* By source, `settle_rebuild` installs a fresh table and puts nothing back, as `wait_unattempted` did. *Shown by a run* on the binary of 2026-12-23 01:41:
`lib.cl` declares `(mod kid)` and is saved with a first use of `(p.q/f)`, where `p.cl` does not compile, and `lib/kid.cl` is saved with it, or alone afterwards. `kid.cl` is then reported too, "'lib' does not declare `(mod kid)`", and the
session **locks** on `lib.cl` with that false reason, where a refusal for an ancestor does not lock (load drive §2.3). With `p.cl` compiling, neither happens. *Repair:* `install_declaring_generation` gives a module a fresh table with
its declarations put back, and both callers use it. Here the declarations are those of the text just rebuilt.

*10. An entry leaves the disk before the files it names are replaced.* A session ended by a signal left the new object beside the old hash. The rule, the order and the cost are in
[int.md §7.6.5](int.md#765-a-regenerated-modules-key-r-meta-span). It is `CacheState::retire_entry` (`src/session_setup.rs`), called by `commit_meta`; the backend's cache API is not touched.
Each cached start now writes the manifest twice; `sprint` accepts that for S130, and a cheaper form is recorded there.

*Size of 8 to 10 in `src/`, as built:* 76 lines added, 21 removed, against an estimate of 44 and 7. Rows 6q to 6s.

*Size in `src/`, estimated:* about 85 lines added (1: 24; 2: 8; 3: 2; 4: 6; 5: 16; 6: 12; 7: 17) and 51 removed (1: 26; 3: 9; 7: 16). Rows 6i to 6p.

**What the turn does with a failure.**

| Case | Result |
|---|---|
| A loaded child, or a caller of it, does not compile | the files hold the typed text; `[errors: jj.cl]` or the caller's; the module stands failed and the session locks until a save compiles |
| A new child does not compile | the child's file holds the body; the parent declares it; the child stands failed with its error and the session locks until a save compiles, as after a save of a failing file. The turn's other forms are kept |
| A file cannot be written | that `mod` form is refused and its files are unchanged; the turn's other forms keep their results, those before it included (language §8.5.4 edge 5, per top-level form). `test`'s cell p8 is right |

**While the session is locked** (`qa`, §13.152). A typed `(mod jj …)` is a save of `jj.cl`, so it is admitted as one: REPL §14.5 says that
while locked "saves are still recompiled", and "a save of a module's own file is always attempted". A turn whose every top-level form is a `mod`
with a body, or one that changes a visibility, is therefore not a code turn: its files are written and the reload runs, and a rebuild that compiles releases the lock. A turn that
mixes such a form with any other form is refused whole as a code turn, as today. *Not* §14.5's save-route exception, which is for a rebuild whose
parent fails and does not lock: a typed body that fails locks.

**`(mod m)` with no body over a file that fails stays as §33 has it (MD1),** unless it changes the visibility of a declared `m`: the turn is refused, the declarations are as before, and nothing
locks. It writes no file, so it is not a save: it loads `m`, as an `import` does, and a failing load is an input-only refusal (REPL §14.5,
language §8.5.4 edge 5). With a body the file now holds the failing text, so the state says so by the lock; without one nothing on disk changed.

**Order within a mixed turn** (`dev`, PP1). At each `mod` form with a body, or that changes a visibility, in the turn's order: (a) the turn's own module is saved with the
forms before it, so that a child's failure cannot lose them; (b) the children's files are written; (c) the reload runs; (d) the turn goes on. So
a later form of the same turn sees the new body, as it would after a save, and a turn of `mod` forms alone is the same order with (a) empty. **There is one rule for every turn:** a turn of `mod` forms alone is run form by form too and abandoned at its first error, so in `(mod ii (bad)) (mod jj …)` no `jj.cl` is written. The places of §42 are compared within one form; a later form meets an earlier one's file as a file that is there.
Reloading after the whole turn, so that a later form sees the old body, is not acceptable: the form is a save at its place in the turn.

**The forms after a `mod` that locks** (the coordinator's reading of REPL §14.5, confirmed). From the lock on, each later form of the turn is a code
turn in a locked session and is refused; forms before it keep their results and their confirmations. For
`(defn a [] 1) (mod ii (defn c [] (bad))) (defn b [] 2)` the output is, in order: `a`'s confirmation as for any accepted definition; `[errors: ii.cl]`
with the type error; then, once for the rest of the turn, the lock's refusal (`session_lock_refusal`) preceded by the forms it refused:

```text
Not entered: b. Cannot evaluate: the session is locked while these files have errors:
  ii.cl does not compile; fix it and save a version that compiles
```

It names each refused definition by its name, and an expression as `an expression`. **A later `mod` form is not run either** (`qa`, §13.155; the
coordinator's ruling to `dev`): the turn is abandoned at its first error (REPL §17.1), and a failing `mod` is one, so a later form writes nothing.
The cut and the write therefore happen at the form's place in the turn, not before the turn's unit. The same after any other first error,
such as `(bad)`. Row 6d.

**A new child typed while locked** (`dev`, PP2). Not writing the turn's own module then loses the declaration: the next start does not
load `jj`, though its file holds the body. *Repair:* where the turn's module compiled, it is saved as always; its table is whole. Where it
stands failed, as after a failed start, its table is not the text, so, if its file parses, `(mod jj)` is added to its file's text, where §22's *Structural forms* places a new `mod` (one placement for both cases), by
the one writer with the text it read (§42), and nothing else of it is written. About 15 lines. Row 6c.

**A child saved after a failed start, two levels or more below a declaring ancestor** (`dev`, PP2 at depth three). *Cause, by reading:* the
child is loaded by two routes in one plan. `undeclaring_parents` adds each ancestor whose table does not declare the next level as a root,
and the child stays a root too. But an ancestor's rebuild loads its declared children itself (`drive_submodules`), so the child is attempted
by its own root and by its parent's drive, and the plan cannot order the two: the relation is a declaration, not a recorded edge, and the
tables are empty. Whichever runs first decides: the child's own attempt before its parent's table declares it is refused at step 5
("'user' does not declare `(mod ii)`"); the parent's drive before the child's failure from the start is reset fails by that failure.
Running the rest after the top only repeats the second route.

*Repair:* the standing failures from the start of the chain's modules are cleared (`reset_failed` over them) before the plan runs. As built
(`dev`, `cranelisp-src-x`) that alone gives the value in both forced orders: a child's own attempt then waits on its parent's table and
does not refuse. *Taking the lower members out of the roots is dropped:* no case needs it, and no plant could show it. `reload_roots` also
waits for no load in flight before it plans, as point 8 of §38 asks of a reload. Row 6e.

*The race left at four workers* (`dev`, 3 in 1,080 starts, shallowest first; by reading, not run). `establish_ancestors`
(`src/process_form/dependency.rs`) waits for an ancestor only when it has **no table**. An ancestor that has one is read at once, but a table
exists before its pass has recorded its `mod` forms: a rebuild installs a fresh one first, and a load seeds one. So `user`'s drive, or a
reference to `user.ii.jj.kk`, meets `user.ii.jj` in flight with an empty `submodules` and refuses: "'user.ii.jj' does not declare `(mod kk)`".
That is why the one-route change did not cure it: the refusal is the ancestor check's, whoever asks. *Repair:* when the table does not declare the
segment and the ancestor is registered and not yet published, wait for its load claim's end (`wait_load_claim_ended`, as the branch with no
table does), or for its publication when it is held for a rebuild, and only then decide. A parent publishes its declarations before it drives
its children, so the wait cannot be on the asker. *Asserted;* falsifier: a hang in row 6f. About 10 lines.
  *As built* (`ancestors_or_building`) it waits on every ancestor still building. It is to wait only on the one whose table does not declare the
  next segment and that has not yet recorded its `mod` forms: an ancestor that declares the segment, or one already typechecked, decides at
  once. That restores DL6 (§40) unchanged.

*A member read from a table not yet filled* (`dev`, 1 in 1,080: "module 'user.ii.jj.kk' has no member 'c'"; by reading, not run). The same
kind of fault at the member read. The gap verdict reads readiness before the tables ([int §6.3.2](int.md#632-the-gap-verdict-reads-readiness-before-the-tables)):
a module in flight is waited for, and a module that is **not registered** and has a table is read as installed. After 6e's clearing,
`kk` is not registered until its load registers it, and the load seeds its table first, so a reference in that interval reads an empty table.
*Repair:* the verdict counts an open load claim as in flight, so it waits for the claim's end (`wait_load_claim_ended`) and reads then. About 10
lines; the same kind of wait. If row 6g is not red first on `cranelisp-src-a`, this reading is wrong and the residual is carried by name.

**Two modules of one file** (PL2, grade A, evidence delta §13.156; `dev`'s point (a)). A folder linked to its parent's gives one file two
modules, `user.jj` and `user.aa.jj`. The watcher maps a file to one module, so a write of it reloads that one and the other keeps the old
definitions until a restart. *Decided: both are reloaded,* and the two are not refused: such a project loads today, by `--run` too, from files
alone, so a refusal at the typed form would not cure the load. `watcher_roots` takes, for a changed file, every loaded module whose file has the
same place (§42), and the turn's write records the file for each. About 15 lines. Row PL2.

**A declaration added to a file that stands failed** (`dev`'s point (b)): only `(mod jj)` and its line end are added, at §22's place for a new `mod`, with
one newline before it if the file does not end with one; no blank line. A save keeps every other byte (§22).

**What goes.** `handle_mod`'s write, `write_inline_mod_to_disk`, `rewrite_parent_inline_mod` and the file in `DeclaredChild`; the save's guard
(`inline_child`, `extract_inline_bodies`), since no table holds an inline body; and all of the taking back: `TypedFiles` with
`withdraw`, `set_aside`, `give_back`, `put_back`, the hard link and its fall-back, and the file half of `withdraw_refused_children`. The old step 1
(write what is owed first) goes too: the reload keeps the prompt's forms as for any save. §33's declaration half stays (MD1). The background index extracts nothing.

*Changed for a file that is read,* parts F and W as built: the child's file is compared by text and not by forms (row 2). A few lines in `extract_inline`'s caller. Rule 6 stands.

*Settled by the ruling's words* (the coordinator, 2026-12-18): a new child that fails is declared and stands failed ("updated and errored",
"exactly as if the module file was replaced"), and a file that is read is overwritten whenever its text differs. *A failed child that is new:*
the load drive accepts it as a declared module standing failed, where today a child's failure refuses the parent's unit: about 40 lines, in
`drive_submodules`' result for a typed turn. The body is written as typed (Q-0097, open, recommended "as typed"); a duplicate writes nothing.
*Rule 3:* the poll runs before every input, so an unloaded change is one saved in the moment before the turn, or one whose load failed; it is overwritten.

### What an older session left

Until now the prompt left the inline form in the parent's file. Such a file may stand
beside a child's file that was edited since, through `/mod` or an editor. It looks exactly
like a form entered again, so **the first start replaces the edited file** with the old
body. It can happen once for each such form, since the parent is then rewritten. No test
can tell the two apart.

**Ruled by the user, 2026-12-17: "Q86: B"**
([Q-0086](../../sprints/questions/ruled/Q-0086-inline-module-in-a-file-beside-an-edited-module-file.md)).
A body read from a file replaces the child's file when they differ, as language §8.2.2
says, in every mode. So the part of evidence delta §13.88 that waited, part W, no longer
waits: rows 1, 9b and 11. *What can be built now* is listed below. What the prompt
does, part P, follows [Q-0087](../../sprints/questions/ruled/Q-0087-rules-for-an-inline-module-entered-again.md),
which is open; that file also asks about two things of parts F and W: row 14, and that a
body which does not compile still moves.

### Before Q-0087 was ruled

Rows 1 to 4, 9b and 11 to 13 for a file that is read were built while the question was open. *Row 14* left a file with two bodies of one name uncut
(§42, WS14); by rule 5 it is now a duplicate definition. *Row F1*, the withdrawal's comparison with the cut text, goes with the withdrawal.
Evidence delta §13.132's "part P writes only after acceptance" and §13.137's "refused, with no file left" are superseded by rule 2.

### Size, order and rows

Parts F and W as built. Part P: about 110 lines added in `src/` and some 400 removed (the taking back, about 225; the old route and the guard, about 150; step 1); tests about 300. Public API +0, no
cache step; `ModDecl`'s inline body stays in the frontend's result, for `arch` to look at
later. Risk: moderate: it replaces files. It does not wait for §22's step 2 or §32, and
makes both smaller.

| Row | Plant |
|---|---|
| 1. The table's first two lines: 4, by `--run`, `--link` and at the prompt, at once and after a restart, with the cache and without; the child's bytes; the parent's `(mod jj)` with every other byte the same | the existing file preferred |
| 2. The same body again, exactly: the child's file is not written. With a comment or layout the user added to the child's file: replaced by the body as written, in every mode | always replaced; replaced only when the forms differ |
| 3. `(mod- jj …)` stays private, and a comment in a body is in the child's file, in every mode | the head written as `mod`; the body made from its forms |
| 4. Three levels, all new, then entered again with only the innermost changed: each file has its own text, none an inline form, and the new value answers. *Imported* (MI4, evidence delta §13.94): a driver imports `p`, whose body calls its innermost module, at depths one to four: the value at the **first** load and again, by `--run` and `--link`, and by an import at the prompt, with the cache and without. Also the driver calling the path without importing `p`, and `p` importing the innermost by name. With one worker and with `--priority-workers 4`, 60 fresh starts each: every one accepted. *Controls:* each level already in its file; `p` as the entry | the body of a body not extracted, **and** a dotted module's file not cut when it is read, so that each child's own compile writes the next level: the imported leg is red at depth three. The first alone reddens only the module test of `extract_inline`: each child's file is then cut as it is read, before that child is queued |
| 5. *A new child that fails,* also two inner children with the second wrong: each child's file holds its body; the parent declares it and its file has `(mod jj)`; `[errors: jj.cl]`; the session is locked until a save of the child compiles, and a restart reports the same | the files taken back; the parent's unit refused |
| 6. *A loaded child that fails:* the file holds the typed body; `[errors: jj.cl]`; the session is locked, and a save that compiles releases it; a restart reports the same | the old bytes put back |
| 6b. *Locked, then mended:* after row 6, the form typed again with a body that compiles is admitted, rebuilds `jj` and `u`, and releases the lock. The same with the first failure from a save of `jj.cl` by an editor. `(mod jj …)` typed beside `(defn z [] 1)` while locked: refused whole, `z` undefined. *Control (MD1):* `(mod m)` over a file holding `(bad)`: refused, the declaration as before, the session not locked | the form refused as a code turn; a mixed turn admitted |
| 6c. *Order and the lock.* `(mod jj (defn c [] 4)) (u)` in one turn over a loaded `jj` with 3: 4. `(defn a [] 1) (mod jj (defn c [] (nope)))`: `a` is in the parent's file and answers after the lock is released. A failed start of `user`, then `(mod kk (defn k [] 1))` typed: `user.cl` gains the line `(mod kk)`, no blank line, and keeps every other byte; a restart, once `user` is mended, loads `kk` | the reload after the turn; the parent not saved first; the declaration not written while its module stands failed; the file regenerated from the empty table |
| 6d. `(defn a [] 1) (mod ii (defn c [] (bad))) (defn b [] 2)`: `a`'s confirmation, `[errors: ii.cl]`, then "Not entered: b." with the lock's refusal; `a` is in `user.cl`, `b` is in no file and is undefined after the lock is released. With `(+ 1 2)` in place of `b`: "Not entered: an expression." With `(mod jj (defn d [] 1))` in place of `b`: "Not entered: jj.", and no `jj.cl`. After `(bad)` in place of the failing `mod`: no child file written | the later forms dropped without a word; `a`'s confirmation lost; the bodies cut and written before the unit |
| 6e. *A failed start, then a child three levels down.* `user.cl` holds `(mod ii)` and a bad form; the file of `user.ii` holds `(mod jj)`; the start fails. Typed in `user`: `(mod ii (mod jj (mod kk (defn k [] 1))))`, then `user.cl` mended by a save. The value of `(user.ii.jj.kk/k)` is 1, no error names a parent that does not declare its child, and each file has its text. *Deterministic, each order forced by a hook:* (i) the child's own attempt before its parent's drive, (ii) the parent's drive before the child's failure is cleared. Each is red at every run on `cranelisp-src-w`, and both give the value after the repair, which leaves only the drive's route | their failures not cleared; the wait before the plan left out |
| PL2. The folder of `user.aa` a link to `user`'s, both `user.jj` and `user.aa.jj` loaded, then `(mod jj (defn c [] 4))` typed, with a different text and with the same text as before: both answer 4 at once and after a restart; also after an editor's save of the file. *Typed in `user.aa`:* the child's folder is reached through the link and the file is `user.jj`'s, so §42's rule 2 holds: with another body the form is refused naming both modules and no file changes; with the same body it is taken | one module per file in `watcher_roots` |
| 9′. *Crate row, the unloaded change:* a hook changes the child's file after the turn's poll and before the writer reads it: the typed body replaces it. The same hook after the writer's read and before its rename: the form is refused with "it changed on disk", and the file keeps the hook's text | `unseen_save` asked; the writer's second look left out |
| 6f. *The ancestor in flight, forced.* A hook holds `user.ii.jj`'s pass after its table is installed and before its `mod` forms are recorded; meanwhile `user` evaluates `(user.ii.jj.kk/k)`; then the hook is released. Red at every run on `cranelisp-src-z` ("does not declare"); after the repair, 1, with no hang. The same holding `user.ii` | an ancestor with a table read without the wait |
| 6g. *A table seeded before its registration, forced.* A hook holds `user.ii.jj.kk`'s load after its table is seeded and before it is registered; `user` evaluates `(user.ii.jj.kk/c)`; the hook is released. Red at every run on `cranelisp-src-a` ("has no member"); after the repair, the value | an open load claim read as installed |
| 6h. *Privacy* ([Q-0099](../../sprints/questions/ruled/Q-0099-typed-mod-that-changes-visibility.md), ruled 2026-12-22). `(mod- jj (defn c [] 1))` typed over a parent whose file holds `(mod jj)`: the file's form becomes `(mod- jj)` in place, every other byte kept; then `(mod jj …)`: back. The same while the parent stands failed and its file parses. The same with no body, `(mod- jj)` then `(mod jj)`: the child's file keeps its bytes. *Dependents:* `other.cl` calls `(user.jj/c)`. After `(mod- jj …)`, `other` stands failed as a private submodule's user, the session is locked, `user.cl` says `(mod- jj)`, and a restart reports the same; `(mod jj …)` typed then releases the lock, and `(other/w)` answers. With a changed body, with the same body and with none. A module inside `user` that calls `jj` still answers. *Failures:* with `user.cl` not writable, each form is refused, `user.cl` and `other` are as before, and a restart agrees | a `mod` compared by name alone; the visibility recorded after the reload; the child reloaded only when its text changed; the parent's file left to the regeneration; `(mod jj)` refused as a code turn while locked |
| 6i. *The parent's file.* For each of `(defn k [] 7) )` above `(mod jj)`; both `(mod jj)` and `(mod- jj)`; and an uncut `(mod jj (defn c [] 3))` in a file that was read-only at the start and is writable now: `(mod- jj (defn c [] 4))` and `(mod jj (defn c [] 4))` typed are refused naming `user.cl`, and `user.cl` and `jj.cl` keep their bytes. The last two also with `(mod- jj)`. After the file is mended and saved (for the uncut one, `(mod jj)` in place of the form with the body), each form is accepted, and a restart gives 4. *Control:* a parent that parses and stands failed takes the form (row 6h) | the file's check skipped, once for each of the three cases; the first declaration compared alone |
| 6j. `jj.cl` exists, undeclared. `(mod jj) (mod- jj)` on one line: `user.cl` says `(mod- jj)`, and `other` may not call it. The reverse: `(mod jj)`. Three heads: the last. *No row for "cut at every `mod`":* it changes no answer (point 2), so it is not a fault to catch | the turn cut only against the session's declarations |
| 6k. `(begin (mod- jj (defn c [] 4)))` typed, and `(begin (mod jj (defn c [] 8)))` in a file that is read, by `--run` and by a save: refused as a `mod` in a `begin`; every file keeps its bytes and `(user.jj/c)` typed after the first gives 3. With two bodies in the `begin`: the same refusal | `inline_forms` looks into a `begin` |
| 6l. `user.jj` declares `kk`; `other.cl` calls `(user.jj.kk/d)`; `user` calls `(other/w)`, once in its file and once at its prompt. `(mod- jj)` typed, and `jj.cl` saved with `(mod- kk)`: `other` alone is reported, and the lock names `other.cl` alone. Put back: `(other/w)` gives 5. *Control:* the caller of `other` is a third module | the fresh table of a module that waits left without its declarations |
| 6m. A new child's declaration is owed to `user.cl`, and the user then saves a `user.cl` that does not parse: its bytes stay. Module test of `with_declarations` | the declaration appended at the end |
| 6n. (VC6) `user.cl` declares `jj`, with no `jj.cl`; the session is locked. `(mod jj (defn c [] 1))`, then `(user.jj/c)` as the next turn: released, and 1; a restart agrees. The same with no other file in the folder. *Another asker:* `user` compiled and not declaring `jj`, `other.cl` locked on asking for `user.jj`: the same form typed in `user` releases it. With a body that fails: the lock names `jj.cl` alone. *Control:* a typed new child nobody asks for reloads nothing | the askers not reloaded; reloaded before the unit (the second asker stays locked) |
| 6o. (VC7) `qa`'s program, `q.cl` a link to `p.cl`, each with its own `ch`: `(mod- ch)` typed under `/mod p`: `(op/w)` and `(oq/w)` are both refused, and a restart agrees; `(mod ch)` typed: both answer. A later definition in `q` keeps the head | the typed module alone recorded |
| 6p. (RH1) `qa`'s program: an editor's save of `lib.cl` during a session, quit, the old text put back: two cached runs, `--no-cache` and the prompt all give 3. *Module tests,* the manifest's hash is that of the text compiled: for the entry saved; for a dependent reloaded with it; for a saved file whose inline body was cut (the hash of the cut text); for `/mod` over a file changed since it was restored; and after a reload that fails, the manifest keeps its earlier entry, hash and object both | the recording removed at each of the three callers; the hash taken of the text before the cut |
| 6q. (Point 10) `lib.cl` 3, one start and a clean end. A second session: `lib.cl` saved as 4, and in a second leg `c` typed as 4 under `/mod lib`; its importer evaluated; the process ended by hangup, by terminate and by kill. `lib.cl` put back to 3: two cached starts and `--no-cache` all give 3. Left at 4: 4. A `--run` that fails a batch gate after it recompiled `lib` is a third leg. *Module tests:* a pass stopped after its `.meta`, and one stopped after its `.o`: the manifest **on disk** has no entry for the module; a flush at each point adds none. The manifest cannot be written: the earlier `.meta`, `.o` and entry stand, and the pass is stopped. A clean end keeps the entry of a module whose reload failed (6p). *Control:* a start removes no entry but that of its entry module, which every start compiles, and modules reloaded together share one write | the entry removed after the `.meta` is written; removed in memory alone; removed on disk alone (the flush at a pass's middle puts it back); the discarded manifest of another compiler left on disk |
| 6r. (Point 8) `user.cl` `(mod jj (defn c [] 3))`, mode 000 at the start: `(mod jj (defn c [] 4))` is refused naming `user.cl`; no `jj.cl` is written; made readable, a restart gives 3. *Control:* `user.cl` `(mod jj)`, read at the start, then mode 000: the form is accepted, `user.cl` is written from the held text, and a restart gives 4 | the held text not asked for; a live module's not counted |
| 6s. (Point 9) The program of point 9, `kid.cl` saved with `lib.cl` and alone after it: `lib.cl` alone is reported, the session is not locked, and `(k)` in a module that does not reach `lib` answers. `p.cl` mended: `(lib/l)` 9 and `(lib.kid/c)` 4. *Control:* `p.cl` compiles from the start | the declarations not put back in `settle_rebuild` |
| 7. A caller: `u` follows a new body. `c` becomes a `String` and `u` adds to it: `jj` is rebuilt, `u` stands failed with its error and the session locks. The same where the caller is in a third module, and where `u` takes any type: accepted. A removed `c`: its caller fails the same way | the reload not run in the turn; a failed dependent taken as a refused turn |
| 8. `(defn a [] 1) (mod jj (defn c [] 4))` on one line, over a loaded `jj` that the parent calls: `(a)` is 1 after the reload, and is in the parent's file after the turn. With the child's file not writable (cell p8): only the `mod` form is refused, `a` stays and is saved, and the child keeps its bytes | the parent not saved before the reload; the whole turn refused |
| 9. The child's file changed on disk and not yet loaded: the typed body replaces it and answers | `unseen_save` asked |
| 9b. *A file is read:* `jj` is loaded with 3; the parent is saved with the body 4 and the child's file with 8, before one poll. The answer is 4, the child's file holds the body, the parent holds `(mod jj)`, the session is not locked, the next poll finds nothing, and a restart agrees. The same with the child saved one poll earlier | `unseen_save` asked for a file that is read; the child's text read before the parent is cut |
| 10. The new text declares an inner child no longer: it is undeclared, and its file stays | the retirement left out |
| 11. A start at the prompt over an inline form: the parent has `(mod ii)`. The child is then changed through `/mod`, and a restart keeps the change | the parent not rewritten at the prompt |
| 12. A file imported in a turn, with an inline form and a body that does not compile: the turn is refused, the child's file has the body and the parent names it. Mended, it is accepted | files of a read file taken back |
| 13. A child's file that cannot be written, at the second of two: the first is as before. A parent's file that cannot be written: accepted where the child's has the body's text, an error where it would be replaced, and the child keeps its bytes | the parent not tried before the children are replaced (§42) |
| 14. Two inline forms of one name, in a file that is read and in one typed turn, both at the top level: a duplicate definition, and no file is changed | the first taken; the second dropped |

*Tests that assert the old way and change:* `write_inline_mod_prefers_existing_backing_file`
and the `handle_mod` rows (`src/process_form/tests.rs`,
`src/process_form/dependency.rs`); the controls that an inline form stays in the parent
(`src/session_v4/unsaved_reload_tests.rs`, `src/agent/document_edit_tests.rs`); §33's rows
for the files of a refused typed form, which now stay written; the guard's tests in
`src/save.rs`. RL3's cell with a file types the form, so it stays red until part P, and should turn green there.

**Grade.** *Measured*, by the rows. *Structural* that a body cannot be dropped without a
word: the parent's text is cut in the same step that makes the child's; and that a typed form takes the save's route, since it has no other.

## 36. A new alias changes what an older path refers to (AL1, AL2)

Sized for [Q-0089](../../sprints/questions/first/Q-0089-an-alias-that-changes-existing-paths.md),
which the user has not ruled. Nothing built. AL1 is grade A and AL2 grade B, evidence delta
[§13.89](../../tests/plan/s130-evidence-delta.md). Both are older than S130.

**The fault.** The session settles a path when its form is entered. A file reads every path
with all the module's aliases. So an alias entered later has no effect on older code until a
restart. Modules `a.b` and `x.b` each have `c`, which is 1 and 2. The alias is
`(import [(x a) []])`, entered last. Probed on `cranelisp-src-md1`:

| Entered before the alias | In the session | After a restart |
|---|---|---|
| `(import [a.b [c]])`, or `(export [(a.b n) []])` | 1 | **2** |
| `(defn k [] (a.b/c))`; the same with the alias as a mount, `(export [(x a) []])`; the same on one line with the alias | 1 | **2** |
| `:a.b/T` on a parameter; `(a.b/T n)` in a `match`; `(deftype P [:a.b/T p])` | the type of `a.b` | **the type of `x.b`** |
| `(defmacro m [] `` `(a.b/c) ``)` with `(defn k [] (m))`; also with a plain quote | 1 | **2** |
| `(defn k [] (m "a.b/c"))`, where `m` makes a symbol of the string | 1 | **2** |
| `(user/c)`, then the alias `(import [(x user) []])` | 7 | **the next start is locked** |
| `(mod a …)` and `(defn k [] (user.a/c))`, then `(import [(x.b a) []])` | 5 | **2** |
| *Controls:* the alias entered first; `(import [(a.b n) []])` before it; `(import [(a a) []])` | as after | as before |

### A: the alias is refused

**It walks the authored text**: the text a save would write now, which is what a restart
reads (`generate_module_source` after the records are filled, as a save does; after §22's
step 2, the held text). The checked code cannot serve. It holds full names and no
spelling, it lacks a template that was never used, and after a cached start there is none.

A unit that declares an alias the module does not have yet is checked before Pass 0 writes
anything, in `run_cluster_prologue`'s additive arm. A file's load is never checked: it
reads its paths and aliases together.

1. Each import and mount the module holds is resolved by a `SpecResolver` without the
   unit's routes and by one with them.
2. Each symbol of the parsed text that has a `/` is read by `substitute_module_alias`
   twice, over the module's aliases as they are and over a copy with the new ones. Every
   symbol counts: in bodies, types, annotations, patterns, templates and quoted data.
3. The first path with two different answers refuses the unit, and names the path and the
   form that holds it.

Both steps ask the compiler's own readers, so there is no second rule for what an alias
captures. The last row of the table before the controls needs that: the alias `a` takes the *second* part of
`user.a/c`, so a test of a path's first part would miss it. Where the text cannot be made,
because an entry has no record, the alias is refused with that reason: the save would fail
too.

**What it misses.**

- A name that a macro makes from a string or from parts. It stays as today: 1, then 2. Only
  B removes it.
- Nothing in another module: a private alias is not read from there, and a mount cannot
  have the name of a declared child.

**What it refuses without need.** A path in quoted data, which is never looked up; and a
path whose two spellings lead to one module through a mount that is not loaded yet.

**Size.** About 70 lines in `src/`, and 250 of tests. No public API, no cache step, no
change of a file's meaning. Risk: low: it only refuses. **It fits S130,** waits for no other
item but the answer, and closes AL1 and AL2 except for the first miss, which `qa` grades.
The 25 lines given before were for imports and mounts alone.

| Row | Plant |
|---|---|
| 1. Each line of the table above but the string's, with the alias as an import and as a mount: refused, naming the path and its form; the file's bytes, the aliases and `/imports` as before; the old value at once and after a restart, with the cache and without | one kind of position left out of the walk, each in turn; the refusal after Pass 0 |
| 2. No `x.b` (AL2): refused, and the next start is not locked | a comparison only of modules that exist |
| 3. The module restored from its cache, and nothing yet entered: the same refusal | the records not filled |
| 4. `(defn k [] (a.b/c)) (import [(x a) []])` on one line: `k` stays, the alias is refused | the text taken before the turn |
| 5. `(user.a/c)` beside the child `a`, and `(user/c)` | only a path's first part compared |
| 6. *Controls, accepted:* the three of the table; an alias `z`; the same alias entered again; a file with the path and the alias, under `--run`, `--link`, at a start and in a reload | refusing on spelling alone; the check in the replacing arm |
| 7. An import that also loads a module, which makes the unit wait and run again: accepted once, and the import recorded once | the second run taking its own alias as new |

### B: the alias is accepted, and the affected code is compiled again

There is no partial form worth having. Imports are settled into names, and generic
instances and callers in other modules follow from them, so "the affected code" is found
only by the reload's own plan. B is then: an alias turn is a save that the session makes
itself, with the module as root and its dependents after it, and with everything put back
if one does not compile. That is §35's route for a typed body (*A child that is loaded*),
used on the module the user is in.

- *Cost:* 70 to 100 lines in `src/` above §35's prompt half, or about 60 more with A's walk
  in front, so that only an alias which changes something compiles the module again. Tests
  about 350.
- *Waits* for §35's prompt half, and so for Q-0087.
- *It still refuses* an alias that changes a field's type, since a loaded type's structure
  cannot change (REPL §14.8). With A's walk in front, the string is missed as in A; without
  it nothing is missed, and every alias compiles the module again.
- *Risk:* moderate. It fits S130 only as the last item.

**Beside it, for `qa`.** In the line of `user.a/c`, the file itself gives 2 while the child
`a` exists with 5: the alias takes the child's full path, though
`(import [user.a [c]])` in the same file reads the child. Language §8.11.2.1 says that a
child is reached by its full path. A makes the prompt refuse this; a file that is written
so is not repaired by either answer.

**Grade.** *Asserted* until built. Falsifier: a form of row 1 whose value differs after a
restart.

## 37. A call sees every implementation that is loaded (IB1)

Grade B, evidence delta [§13.103](../../tests/plan/s130-evidence-delta.md). **The fault is typecheck's, and it is wider than a child and its parent.**

**Status: waits for [Q-0093](../../sprints/questions/first/Q-0093-which-modules-implementations-a-call-may-use.md); do not build.** This section is its
answer A. The interface is `arch`'s
[row IB-1](../arch/interfaces.md#a-check-is-told-its-modules-import-closure-row-ib-1), approved for
A. Under answer B the rule, both halves and the rows are written again; the cause and the table stand.

**Cause.** Every implementation is enrolled in one place, the table of its trait's home.
`impl_shell` (`crates/cranelisp-typecheck/src/checker.rs`) reads that table by trait and type
and never asks who wrote the implementation. Language §8.6.7 says that a call considers only
implementations in the transitive import closure of its module. Nothing in the compiler
applies that rule: what is found is what was published first.

- *Fresh, `--run a.b`:* `a` and `a.b` both wait for `t`. `a.b` is checked first, and its
  implementation is in `t` when `a` is checked.
- *From the cache:* `t` is restored at once, `a` does not wait, and `a.b` has published
  nothing.
- *Control:* with only `t` in the cache, and `a` and `a.b` never compiled, the first run is
  refused. So it is not the dependency that §29 omits. Before §29 the preload put the
  entry's implementation there first, which hid the difference.

**Observed** on `cranelisp-src-xn1`, 2026-12-17. `p` has the implementation, `q` has the call and
does not import `p`:

| Case | Result |
|---|---|
| `--run` of an entry that imports `p`, then `q`; six fresh, three from the cache | accepted, gives 6 |
| The same entry with the two imports exchanged; six fresh | refused |
| Prompt: `(q/k)` in a new session | refused |
| Prompt: `(p/z)`, then `(q/k)` | gives 6 |
| Prompt: `(p/z)`, then `(defn u [] (tt 4))` in `user` | accepted and saved. **The next start is locked:** `user.cl` does not compile, also with `--no-cache` |
| Prompt entered on `a.b`: `(a/k)` | refused as a circular dependency, since `a` has recorded `a.b` as its callee |

`/mod` uses the same check and has no guard of its own. The fifth row is the
worst: a definition that was accepted locks the session that has to load it.

**What else leaks: nothing found.** Types, macros, functions and private names are looked up
through the asking module's own names or by a written path, and both apply the access
rules. An implementation is the only thing found by key alone. Two reads of every loaded
implementation are right as they are: coherence (§7.3), and the check that a changed default
still fits its implementations. This was read, not probed.

**The rule.** An implementation counts for module `N` when its writer is `N`, the trait's home, the type's
home, or a module in `N`'s import closure. The first three need no walk: their tables are
settled before `N` can hold the trait's method and a value of the type.

The closure follows each `import` and `export` that names something, and the implicit
prelude. It does not follow:

- a `mod` declaration, which is no import;
- an import with an empty list, which loads nothing (§8.3.7);
- a path such as `(p/z)`. The rule says `import` declarations. So the third and fifth rows
  are refused until the module imports a name from `p`.

**Typecheck's half** is [traits §3.12](../typecheck/traits.md#312-an-implementation-counts-only-where-its-writer-is-imported),
which holds the rule and its rows. What the binary needs from it:

- `N` is the module being checked. `N`'s own source is judged by the set the binary passes, and so is
  an inherited default copied into an implementation of `N`.
- *An instance's body is not judged, with one exception.* `(f 3)` checks `f`'s body for `f`'s home,
  which need not import the implementation, and the use has judged `f`'s bounds. The exception is
  a bound on a value inside a generic body, `(defn f [z] (let [a :T z] 5))`: it is no bound of `f`, so
  no use judges it. It is judged when the instance is made, by `N`'s set.
- Coherence and publication do not judge.
- *The message* becomes "no impl of trait t/T for type Int in `q` or in what it imports", where `q` is `N`. It does
  not name the module to import: that one is known only if it is loaded, and one
  program would get two texts. `src/` has no copy of the old text. Expected texts in `tests/` and three pages of `user/`
  do (`qa`, `test` and `docs`).

**The binary's half.** Before each check it makes the set of modules in the import closure of the
module being checked, and passes it as `&ImportClosure` to `check_forms` and to `instantiate_demands`
(row IB-1). The argument is required in both. `instantiate_captured_demands` in `src/worker.rs`
passes the set already made for the pass, since the instances are that module's own. A refusal
there comes before anything is published, so the turn changes nothing.

- `import_edges` in `src/cache/dependency_record.rs` is `loading_spec_targets` and the prelude
  edge. `reload_edges` and `ModuleEdges::of_declarations`, which each hold a copy of that rule
  today, call it too. So the set and the cache's record follow the same imports.
- `import_closure` walks `import_edges` over the tables. It starts with the checked module's own
  table and fallback bit.
- It runs after the signature barrier, so every module reached by a written import has its
  imports in its table. *A member with no settled table is never read as having no
  imports*: the set would be too small and the verdict would again depend on order. The pass
  waits for it, as for any other gap. It applies the same path rule as
  `covered_set` (`through_mounts`).
- *The prelude is a member like any other*, once §38 is built.
- The callers of `check_forms` are the three checks in `src/worker.rs`, the macro clause and the index worker.
- The cost is one walk for each pass. `dev` measures a start with the standard library.

**A child of a module that the prelude imports** (row 11, second leg; `qa`'s question). The prelude
imports `m` and `w`; `m` opts out of the prelude and declares `c`; `c` keeps the implicit prelude and
calls `(tt 3)`; `w` has the implementation.

- **The right verdict is: accepted, 6, at every start.** The implicit prelude is an import (§8.8.1), so
  `w` is in `c`'s closure. It is no cycle: `m` declares `c` and does not depend on it.
- **The set alone does not reach it.** `c` is checked while the prelude is still loading, so `w` may have
  published nothing. Probed on `cranelisp-src-xn1`, six fresh starts each: refused every time when the prelude
  imports `m` first, accepted every time when it imports `w` first.
- *It is not only implementations.* In the same place an ordinary prelude name is "undefined variable",
  at each of five starts, also on `cranelisp-before`. So a valid program is refused, whatever the answer
  to Q-0093.
- **What it needs** is the wait of [§38](#38-a-module-waits-for-the-prelude-it-receives-pr1), a change-set of its own, built first.

**The cache's record.** It must hold**The cache's record.** It must hold the source key of every module the verdict could rest on.

- *The passed set:* the record is the closure over imports, exports, the prelude, callees and
  recorded look-ups, and the first three are `import_edges`. So it holds the whole set, and no second list is
  stored. `arch`'s two conditions: both walks take these edges from `import_edges` and from nowhere else, and
  a unit test that the record covers the set is shown to fail when one kind of edge (an import, an export, the prelude) is
  planted in the set's walk and not in the record's.
- *Modules reached only by a path: covered today.* Probed on `cranelisp-src-xn1`, manifest read: `k`
  calls `(tt (p/mk))` and imports only `t`; its record holds `p`, the type's home. Where the value
  comes through a second module, also by a path, the record holds both. With the implementation taken out of
  `p`, the cached start and the fresh start are refused with one text, in both shapes.
- *A removed import in the middle,* probed: `n` imports `p`, `p` imports `w`, `w` has the
  implementation. After `p` drops the import, `n` is refused from the cache and fresh.
- A module accepted by the old fault is covered by S130's own step of `CACHE_SCHEMA_VERSION`. Two
  uncommitted builds can share a cache key, so a probe of the new build starts with an empty
  cache.

*Not chosen:* to make `a` wait for, or run before, its child. It settles this one case and leaves
the other rows. *Not chosen:* a check in the binary after the typecheck: a bound without a call and
the choice between candidates leave no trace in the result.

**Size.** Binary: about 60 lines and the argument at six call sites, after §38.
Public API: typecheck +3 and 2 changed. Typecheck: 60 to 90 lines (§3.12). Risk: moderate, since
valid programs could be refused. A textual search found no implementation apart from
both its trait and its type in `stdlib/`, `examples/` or `exemplar/`. The tests were not
searched; `dev` counts the refusals over the whole suite before it is accepted.

| Row | Plant |
|---|---|
| 1. IB1's cell: `--run a.b` fresh, twice from the cache and with `--no-cache`, `--link`, and the prompt on `a.b`: refused, with one text | the judgement removed |
| 2. The entry that imports `p` and `q`, in both orders: refused, one text | the same; a repair of a parent and child only |
| 3. Prompt: `(p/z)`, then `(q/k)`, and the definition of `u`: refused. Nothing is saved, and a restart is not locked. Then `(import [p [z]])` and `u` again: accepted, and after a restart | a path counted as an import |
| 4. `/mod q` after `(p/z)`, with the call typed there: refused | |
| 5. The use is not a call: a generic function's bound, a bound in value position, a method chosen by its result type, and a bound on a value that only an instance decides: each refused, whichever of `p` and `q` is imported first | the judgement in `try_resolve_trait_method` only |
| 6. *Accepted:* `a` also imports a name from `a.b`; the writer two imports away; through an `export`; through the prelude | the direct imports only; exports not followed; the prelude edge left out |
| 7. *Accepted:* the writer is the type's home, and the value came by a path; only the method is imported (§7.11.2) | the type's home not admitted |
| 8. *Accepted:* `(f 3)` where `f`'s home imports only the trait, and the user imports the implementation; also `f` calling a second generic function | the judgement made of everything in an instance's body |
| 9. The import in the middle is removed: refused from the cache and fresh, with one text | the passed set's modules left out of the record |
| 10. `a` only declares `b`, or has `(import [a.b []])`: refused | a declared child or an empty import followed |
| 11. The implementation is in the prelude, or in a module only the prelude imports: accepted at every one of 20 fresh starts and from the cache. The declared child of a module that the prelude imports, with `m` imported before and after `w`: **accepted, gives 6**, at each of 20 fresh starts and from the cache; the same for a name of the prelude | the wait for the prelude left out: the second leg with `m` first |
| 12. The type's home is reached only by a path, directly and through a second module, and loses its implementation: the cached start refuses as the fresh one does. Passes today | the recorded look-ups left out of the record |
| 13. Prompt: `(defn f [z] 5)`, `(f 3)` used by a saved function, `p` loaded by a path; then `f` is entered again with `(let [a :T z] 5)`: refused, nothing changed, and a restart is not locked | the set not asked there |

**Grade.** *Asserted* until built; then *measured* by the rows, and *structural* for the
callers, by the required argument. Falsifiers: a program whose verdict changes with the
order of its imports; a valid use refused inside an instance; a bound that neither
the use nor the making of the instance judges.

**Returned.**

- `qa`: row 11's second leg is a fault of its own, older than S130, and needs a grade: a child of a module that the
  prelude imports cannot use the prelude.
- `qa`: rows 2 and 3 have the same cause as IB1 and need no child. The lock in row 3 is for `qa` to grade.
  §29's row D3 is corrected: without an import from `a.c` its call is now refused.
- `spec`, if Q-0093 is answered A: §5.11.1 and §7.11.1 item 3 say that an implementation is invisible *only* when the trait
  or the type is unreachable, and §7.11.2 (a) says that dispatch does not depend on it
  being visible. Read alone they admit an implementation whose writer nobody imports. They
  need the closure's condition on the writer.

## 38. A module waits for the prelude it receives (PR1)

Designed 2026-12-17, not built. It does not depend on Q-0093. Evidence delta
[§13.105 and §13.107](../../tests/plan/s130-evidence-delta.md): the first fault below is PR1, grade B; the second is
PR2, grade C. `qa` did not reproduce `dev`'s two varying results in 104 starts each.

**Two faults, one cause:** a module with the implicit prelude is checked against a prelude that is
still loading.

1. *A valid program is refused.* The prelude imports `m`, `m` declares `c`, and `c` uses a prelude name or an
   implementation the prelude brings: "undefined variable" (§37, row 11). It depends on
   where the prelude imports `m`. Where the prelude reaches `m` by a qualified call only, `dev` saw it in 2 of 24 starts.
2. *A real cycle is refused at a module that varies.* The prelude exports `x` or calls `x/one`, and `x`
   does not opt out. `dev`: `x` in 3 of 16 fresh starts, the prelude in the others. With a
   written import of the prelude in `x`, it is `x` in 29 of 32, and the prelude in 16 of 16
   when the entry imports `x` first.

**The deadlock that §6.12 feared is not real.** `dev` ran 768 starts with a written import of the prelude in the
child, and none hung: a module's publication does not wait for its declared children.

**The rule.** A module that receives the prelude, by the implicit import or a written one, first asks whether the
prelude is usable in this attempt. If it is, nothing changes. If it is not:

- **the module is the cycle's first offender:** it is refused, with
  "circular dependency detected: x -> prelude -> x";
- **otherwise it waits for the prelude,** as a written import does.

*The first offender* is the first module, in the order in which the prelude loads what it reaches, that
receives the prelude. The walk goes from the prelude's file depth first: each file's imports and
exports in source order, then its qualified references. It reads files and no session state.

**Why this gives one refusal.** The prelude's way to the first offender passes only modules that do not receive
the prelude, so nothing on it waits for the prelude, and the offender is always
reached. It is refused at the start of its pass, before it can publish. The prelude then fails by
it, and every other module that receives the prelude fails by the prelude. A later offender
that the entry imports first waits, and fails by the same refusal. So the text and the module are one for
every order of the entry's imports, and for both ways to receive the prelude. A written import adds its own position;
the implicit one has none and names the file.

**The place.** `inject_prelude_if_needed` (`src/process_form/dependency.rs`), which already loads the
prelude, refuses by a failed one, and runs before a module's own imports are read. Today it returns as soon as the
prelude has a table.

- `prelude_reach_cycle` becomes the walk above. It changes from breadth first to depth first and stops at the
  first file that receives the prelude. Its handling of aliases and pending qualifiers stays.
- A written import of the prelude asks the same function; its wait is the one it has.
- *Usable* means settled without failure, and not still to be rebuilt by the reload under way. In a
  reload, a module that is rebuilt before the prelude asks for the offender and does not wait.
- The walk at the failure exit goes, if its cells stay green: an offender no longer gets that far.
- The signature barrier is unchanged, so `static_closure_barrier_members_exclude_the_prelude` should stay as it is.
- The publication check stays. It still serves a turn at the prompt.

**A save ends as a restart does.**

| Save | Today | After |
|---|---|---|
| `x` drops its opt-out while the prelude reaches it | prelude failed, `x` compiled, after three rounds | `x` refused, naming the cycle; the prelude failed by it |
| The prelude is changed to export `x` or call it | the prelude failed, `x` compiled or failed by what it names | the same as the row above |
| The opt-out is restored | both compile | both compile |

The cells that `dev` lists as free to change may change only in this: which module is refused first, and that `x` is
not left compiled. **For `qa`:** §13.107's cell asks for a text naming the prelude. Under this rule the refused
module is `x`, and the text is the one above, which names both.

**Cost.** A walk is made only while the prelude is being compiled, failed, or about to be rebuilt; a prelude from
the cache makes none. The files it parses are those the prelude's compile parses. Every module that meets
the unsettled prelude would repeat it: in the standard library, the entry and some thirteen others. The
answer is therefore kept for the attempt of the prelude, and dropped when the prelude or a file it reaches is registered again.
`dev` measures an uncached start with the standard library, and drops the kept answer if it saves nothing.

**Size:** small, so it is proposed whole: about 70 lines, some 30 of them taken from the failure exit. No public
API, no cache step: a refused module is never stored. Risk: medium; every uncached start passes here.

*The least for PR1 alone,* if this fails: the wait without the first offender, about 15 lines. Fault 1 is cured.
Fault 2 stays refused at every start, at a module that varies, now chosen by the scheduler's own check for a circle of waits.

| Row | Plant |
|---|---|
| PR1a. `c` uses a prelude name, and an implementation the prelude imports; the prelude imports, exports, or only calls `m`, before and after its other imports: accepted with one value at 20 fresh starts, from the cache, by `--link`, and at the prompt | the wait left out |
| PR1b. The cycle by `export` and by `x/one`, implicit and written: `x` is refused, with the whole text, at 20 fresh starts; the entry imports the prelude first, only `x`, or `x` first, or is `x` | the refusal left to the circle of waits |
| PR1c. Two offenders: the prelude reaches `y`, and `y` reaches `x`; the entry opts out and imports `x` first, or `y`: `y` is named each time | each module asks only about itself |
| PR1d. The prelude imports `a`, then `y`; `a` opts out and imports the offender `z`: `z` is named | the walk breadth first |
| PR1e. The three saves of the table, each against a restart | the wait made in a reload for a prelude still to be rebuilt: the turn hangs or fails |
| PR1f. *Controls:* a prelude that fails by its own error, with and without an offender; no prelude file; the standard library's `test` children; the prompt's publication check | |

**Grade.** *No program hangs:* **asserted**, from `dev`'s runs and the scheduler's own check for a circle of waits.
Falsifier: a start that does not end. *One refusal for every order:* **asserted** from the argument above, then
**measured** by PR1b to PR1d. Falsifier: a program with a chain of export mounts, where a qualifier names its
module only late in the walk, so that the walk's order and the load's differ. It is then
still refused, with a text that may vary.

### Corrections after the build (2026-12-18)

Section 38 is built. Four points, designed, about 60 lines together.

1. *The walk is kept* (`review`). One answer is held beside the scheduler's state, made under its own lock, so that modules
   that ask at once wait for one walk. It is dropped when the prelude or any module is held for a rebuild or loaded
   anew after a failure. A fresh start makes one walk, whatever the number of modules. The growth with the square of
   the count that was there before is another matter. It is [ACT-1150](../../sprints/actions/ACT-1150-load-time-of-a-prelude-with-many-imports.md), a lead.
2. *A cycle that a macro writes* (`review`). The walk reads files, and a call that only an expansion writes is not
   in one. To expand in the walk would compile macros before the modules they need. So the walk misses it, and the circle of
   waits refuses, at whichever module closes it. **One module cannot be had at a reasonable cost; one cycle text can:**
   `CycleError::render`, which the circle of waits (`fail_on_wait_cycle_locked`) then uses too in place of its own copy, turns a cycle through the prelude so that it begins with the module that receives the
   prelude, `x -> prelude -> x`, whoever found it. *Promised then:* refused at every start, with that cycle text.
   Which of the two files the message is placed in may vary.
3. *A cycle through imports alone.* The static gate refuses it first, and names the **entry**, with `prelude -> x -> prelude`.
   This section first called that acceptable. **It is not, and that is withdrawn.** The entry is innocent, the prompt tells the user to fix
   `user.cl`, and the same program with `export` for `import` names `x`. The rule above already says `x`, and so do its
   table of saves and row PR1b. *Repair:* a cycle that passes through the prelude is not the gate's. When the gate meets one, it
   computes the closure again without the edges to the prelude, written or implicit, and refuses only if
   a cycle is left. The first offender is then refused as everywhere else. A program without a cycle takes the path it takes today.
   About 15 lines more.
   *Where:* `static_import_closure` computes two closures, over `dependencies` and over `imports`. Both are computed again
   without the edges to the prelude, and the reduced one is the answer.
4. *The place.* 0..0 is not acceptable: the message loses its line. The refusal stands at the form that
   imports the prelude, when one is written, else at the first form of the offender's file, which is where `(import [prelude []])` belongs. The location names the offender's file,
   as `inject_prelude_if_needed` has the module's forms but today gives neither.

5. *A typed turn that closes a cycle through the prelude* (PR5, grade B, evidence delta §13.140; found after the build). `/mod prelude`, then
   `(import [x [one]])`, where `x` receives the prelude: point 3 drops the edges to the prelude and finds no cycle, and `prelude_offence`, which reads
   files, cannot see a form that is in none. So nothing refuses it; the turn is saved, and the next start refuses `x`. The same where the turn is in a
   module that the prelude imports, `m`, and its import reaches the prelude again. *Repair:* on the path of a typed turn (`ModuleStrategy::Additive`),
   a cycle that holds the turn's own module is kept and refused, prelude or not; point 3's reduction applies to a compile from a file only. Also on
   that path the root's edges are its imports *and* its exports, as each walked file's are, so `(export [x [one]])` typed into the prelude is refused
   too. *By reading:* that export is accepted on both binaries today, since the root's exports were never the gate's edges.
   - *The turn that is refused* is the typed one, and nothing is loaded or saved. The text is `CycleError::render`'s, turned as point 2 says:
     "circular dependency detected: x -> prelude -> x", or `x -> prelude -> m -> x`; it stands at the typed form.
   - *A save of `prelude.cl` by an editor, a reload, and an `export` in the file* do not reach the hole, by reading: each is a compile from a file.
     The kept answer is dropped when the prelude is held for its rebuild (point 1). A loaded `x` that receives the prelude is then compiled again,
     and a new `x` is loaded, and `prelude_offence` finds it in the new file: `x` is refused with that text, and the prelude by its dependency.
   - *Size:* about 10 lines: the strategy passed to `static_import_closure`, one condition at the reduction, and the root's edge kind.

6. *The walk resolves a name without the file's aliases* (`review`, after the build; older than points 1 to 5). `written_prelude_form`
   (`src/process_form/dependency.rs`), which says whether a module receives the prelude by a written form, builds its `SpecResolver` from the file's
   `mod` forms alone. An alias spelled `prelude` for another module then counts as the prelude, and an alias for the prelude does not.
   - `x.cl`: `(import [(other prelude) []])`, `(import [prelude [pp]])`: valid, with no cycle, and refused at every start since §38 with
     `x -> prelude -> x`. The loader resolves `prelude` there to `other`.
   - `x.cl`: `(import [(prelude p) []])`, `(import [p [pp]])`: a true cycle, which the walk misses, so the circle of waits refuses it at
     whichever module closes it, the prelude with one worker.

   *Repair:* one function, `file_spec_resolver(sexps, module)`, gives the resolver of a file read from disk: `SpecResolver::of` over its `mod`,
   `import` and `export` declarations, the three lists that the loader gives the same constructor. `written_prelude_form`, the gate's walk and the
   offender's walk (`OffenderWalk::visit`) call it, and none builds its own; the two walks do so already, by copies. Whether a module receives the
   prelude by the implicit import stays as it is: the spelled name `prelude`, which is what the loader reads (`gets_prelude_fallback`).
   With it the first program gives 7, and the second refuses `x` with `x -> prelude -> x` at every start. *Size:* about 10 lines, with PR5.

7. *The gate's graph has fewer edges than the loader waits on* (`review`, on `cranelisp-src-pr5`). For each module it walks,
   `static_import_closure` takes its imports and its implicit prelude edge, and no more. The loader also waits on a module's **exports** and on the
   modules its **qualified symbols** name: run on `cranelisp-src-pr5`, two modules that call each other only by `a/f` and `b/h` are refused at a start with
   "b -> a -> b". So with `m` exporting `x`, or calling `x/one` with no import, `/mod prelude` then `(import [m …])` is accepted and saved, and the
   next start refuses `x` with `x -> prelude -> m -> x`. Both seen on `cranelisp-src-pr5`: the export by `review`, the qualified call by one probe of mine.

   *Repair:* one function gives a module's wait edges, from point 6's resolver: its imports and exports that load, the modules its written
   qualified symbols name (the walk's `WalkedQualifiers`, pending ones included as they resolve), the edges its live table records, and its
   implicit prelude edge. The gate's graph takes it for every module, the root included, and `completion_edges` becomes that set and one edge to each declared
   child. Declared children stay out of the gate's graph: a child may import its parent. Macro-written calls of a file not yet compiled stay out
   (point 2). *No other edge kind is missing,* by reading `completion_edges` and the loader's waits. *Size:* about 20 lines.
   *As built, and accepted:* the gate refuses a cycle of wait edges only where it holds a typed turn's own module. Any other cycle is the gate's only
   when imports and the prelude edge make it, as before; at a start a cycle of exports or qualified symbols is the loader's, which refuses the
   module that closes it (`b -> a -> b` stays). To refuse every one in the gate named another module and broke that control.
   - *The case left:* the search answers the first cycle it meets. If one that does not hold the turn's module is met first, one that does is not
     looked for. It can occur: an older cycle of qualified calls, `a` and `b`, that only the typed turn reaches. Then the turn is refused all the
     same, by reading: it waits on `a`, the loader refuses the cycle, and the failure reaches every module that waits on it. The text is that of
     `a` and `b`, and nothing is saved. When they are mended, the turn's own cycle is refused. So no repair; a leg in PR1l.

8. *A reload that starts while the start still compiles* (PR7, grade B, evidence delta §13.148). The kept answer is not stale: the walk runs under the
   answer's lock, and the drop takes the same lock. **From `dev`'s two traces of failing runs** (`pr7-trace-fail1.log`, `-fail2.log`): `x` fails
   with the cycle, which is the start's refusal, so the start returns; but `user`'s start pass, requeued after `x` failed, is still running. The
   reload begins, and only then does that pass fail `user` with "module 'x' failed: circular …".
   - *Why that text is the prelude's notice,* by reading, not shown: the prelude's rebuilt pass, at its publication check, waits on the modules that
     reach it ([int §6.11](int.md#611-module-cycles-at-publication)), `user` among them; `user` fails while it waits, and the prelude fails with its error.
   - *Why `x` has no notice:* the prelude now stands failed, and `x` reaches it, so `x` waits, and a waiting module has none (REPL §1.2). Its own pass
     that the trace shows does not change that.
   - In the 35 green runs `user` had failed before the reload, and a module that stands failed does not fail the prelude's check.

   *Repair:* `run_reload_passes` begins with `wait_no_load_in_flight`, as the settle does, so a reload plans from settled pools. It still repairs
   it: the green order is the one this wait forces. One line. A save within moments of a refused start does the same in a session, so it is not the fixture's alone.

The kept answer (point 1) is read by `prelude_offence`, which has two callers: `inject_prelude_if_needed`, and `fail_whole_source_attempt` in
`src/process_form.rs`. Checked against the tree after §35's build: points 1 to 4 hold as written.

**Change-sets.** Two: §39 with §41, and this one by itself. §39 and §41 touch different files and neither changes a fresh start's
compile. This one is on the path of every uncached start and changes which module is refused, so a red must point to it alone. They may be built in
either order.

| Row | Plant |
|---|---|
| PR1g. A prelude that imports 100 modules with a child each: one walk is counted. A save of one offender, then of its opt-out: the second answer is fresh | the answer not kept; the answer not dropped |
| PR1h. `review`'s macro program, 60 starts with four workers: refused, and the text holds `x -> prelude -> x` each time | the cycle not turned |
| PR1i. The cycle by imports alone, implicit and written, at `--run`, `--link`, the prompt and a save, from an entry that receives the prelude and from one that opts out: `x` is refused, with `x -> prelude -> x`, and the entry is not named as the fault. *Control:* two modules that import each other, with no prelude in the cycle, are refused as today | the gate left as it is |
| PR1j. The place: at the written import; at the first form, with its line shown | the synthetic span |
| PR1k. `review`'s two programs, with one worker and with four, 20 starts each, by `--run`, `--link` and at the prompt: the alias `prelude` for `other` gives 7; the alias `p` for the prelude refuses `x` with `x -> prelude -> x` each time. Also the second with the alias by an export mount, `(export [(prelude p) []])`. *Control:* the same programs with the module names written out, as today | the resolver from `mod` forms alone; from imports alone |
| PR1l. At the prompt, `/mod prelude`, then `(import [m [one]])`, where `m` opts out and (a) exports `x`, (b) calls `x/one` with no import, (c) imports `n`, which does either. Each is refused with `x -> prelude -> m -> x` (or through `n`), `prelude.cl` keeps its bytes, and the next start gives the value. At a start, the same files with the import written into `prelude.cl`: `x` refused with that text, 20 starts with four workers. *Controls:* two modules calling each other by qualified symbols, refused with `b -> a -> b` as today; a child that imports its parent is accepted. *The case left:* `m` also calls `a/f`, and `a` and `b` call each other: the turn is refused, `prelude.cl` keeps its bytes | exports left out of the walked edges; qualified symbols left out; a declared child taken as an edge |
| PR7. *Forced order.* A hook holds `user`'s start pass once it is requeued after `x` fails, before it reports. The start returns with `x`'s refusal. The test saves `prelude.cl` without the export, starts the reload on another thread, waits until the reload has begun, then releases the hook. The notices hold `[errors: x.cl]` with "undefined variable: nope", and none for `prelude.cl`. Red first on `cranelisp-src-ix1`. *Control:* the reload after the start has settled, as the row does today | the wait left out |
| PR5. At the prompt, uncached and cached: `/mod prelude`, then `(import [x [one]])`, then `(export [x [one]])`; and `/mod m`, with `m` imported by the prelude and opting out, then `(import [x [one]])`. Each is refused with the text above, `prelude.cl` and `m.cl` keep their bytes, and the next start gives the value. *Controls:* the editor's save of the same import into `prelude.cl`: `x` refused with `x -> prelude -> x`; a typed import of a module that opts out is accepted; at a start, PR1i as it is | the condition left out; the reduction made for a typed turn too; the root's exports left out |

## 39. A start from the cache loads everything a restored module reads (PR3)

Grade B, evidence delta [§13.109](../../tests/plan/s130-evidence-delta.md). Designed
2026-12-18, not built. Older than S130. Separate from §38: that is the fresh start, this the restored one.

**Cause.** When `c` is restored, `walk_restored_module` (`src/process_form/cache_restore.rs`) loads each module
that `c`'s object refers to. `register_cached_dependency` takes the prelude as already there, by its name.
That holds only if some compiled module received it first. The entry is always compiled, so it
holds unless the entry opts out. Then nobody loads the prelude, and `c`'s object finds no
table for it. There is a second gap beside it: `PreludeEdge::of` answers "no edge" while the session has no prelude table.

**Who can trigger it.** An entry that opts out, or at the prompt a `user` that does, where each other
*compiled* module opts out too. A module in the middle that opts out does no harm if the entry receives the prelude.

| `c`, restored, with the prelude unloaded | Observed |
|---|---|
| calls a prelude function | "unresolved symbol: __cranelisp_got_prelude" |
| is generic, or is a macro, and its body or template names one | "undefined variable: pp", placed in the *caller's* file |
| makes a value of a prelude type | "internal invariant violation (keying drift)", at the prompt |

**A second kind of module is missing the same way (LK1): one whose type is named by a path.** `c` holds
`(defn k [] (b/P 7))` and no import. The first start is right; each cached one fails with "keying drift", by `--run` and at the
prompt. No prelude is needed. A constructor is compiled in place, so it is no callee;
the path is recorded as a look-up, and [int §7.6.2](int.md#762-lookup-dependencies) says that a restore may ignore
look-ups because "the difference is not observable". It is.

**`--link`** writes no faulty executable: it refuses, in each case tried, since it loads the same
objects before it links. The first link is right.

**The repair.**

1. `register_cached_dependency` loses its test for the prelude. It is loaded as any other module, from
   the file that `resolve_prelude` names.
2. In the restore walk alone (where `cache_restore.rs` fills `CachedSpecs`), the prelude edge is present when the
   module receives the prelude, table or not. With no prelude file the walk skips it, as it skips any module without one. `PreludeEdge::of`
   and its other caller, in `macro_resolution.rs`, stay.
3. The walk also follows the look-ups that the module recorded: `CachedSpecs` holds `reference_edges` joined with
   `recorded_edges`. `reference_edges` itself does not change, since the covered trace set reads it. The two sentences in int §7.6.1 and §7.6.2 go with the build.

A restored module's record already holds the prelude and each looked-up module, so nothing is loaded that could be of
another version. A prelude in flight has a table or a claim, and the walk waits for a claim only.

**Size:** about 25 lines. No public API, no cache step. Risk: low to medium: a start from the cache loads more
modules, so `dev` measures one with the standard library. One change-set with §41.

| Row | Plant |
|---|---|
| PR3a. The table's three lines, and `c` importing `pp` by name: right at the first start, three cached ones and with `--no-cache`, by `--run`, `--link` with the executable run, and at the prompt | the name test put back; for lines two and three, the edge only where there is a table |
| PR3b. The prelude re-exports `pp` from `w` | the same |
| LK1 (was PR3c; B, evidence delta §13.122). `c` holds `(defn k [] (b/P 7))` and no import; the entry uses `(c/k)`: 4 at the first start and at three cached ones, in three modes, and no text with "keying drift". *Controls, right before and after:* the entry matches on `b/P` itself; `c` imports `b`; a parameter annotated with the type; a generic type. Also through a third module | the look-ups not followed |
| PR3d. *Controls:* the entry receives the prelude; an ordinary module in its place; no prelude file; the prelude changed between two starts | |

**Grade.** *Measured* by the rows. Falsifier: any program that is right at a fresh start and fails at the next.

## 40. A refused turn waits for its loads before it discards them (MI5, MI6)

Grade A, both; evidence delta [§13.116](../../tests/plan/s130-evidence-delta.md). Built 2026-12-18, row DL6 owed. Older than nested inline modules, which only make it likely.

**Cause, the same for both.** A turn loads `p`, and `p` fails, while other workers still compile `p.ii`, `p.ii.jj` and
`p.ii.jj.kk`. `refuse_turn_load` (`src/eval.rs`) resets and discards at once. `unload_modules` waits for each module of a list
it made at the start, one by one. In the meantime:

- *The panic:* a worker's pass drives its parent or child again, and registers a module the discard has just
  forgotten, or the discard takes the table of one that is queued. The worker then finds no table. The trace of such
  a start ends with "discard failed: … unloaded module 'p.ii.jj' kept its scheduler entry".
- *The hang:* `forget_module` removes a module and wakes nobody who waits for it. A module blocked on it stays
  blocked, and the discard waits for that one for ever. Seen in a debugger on `cranelisp-src-pr1`: the main
  thread stands in `wait_module_typecheck_settled`, under `discard_turn_loads`, and every priority worker is idle. One start was
  looked at; that the wait is for a module blocked on a forgotten one is by reading. DL2 proves it.

In 24 starts: 18 right, 3 refused, 1 refused with a panic, 1 with a panic and no answer, 1 with no answer alone.

**The panic does not cause the hang.** A worker's panic is caught and reported as the module's failure. The report is
ignored when the module was forgotten, so its waiters stay; that is the hang above, and needs no panic.

**A release build** has no assertion. The pass goes on without a table, and typecheck makes one for a module that nobody
registered (§20.7). The turn is refused or never answers; a hundred starts by the coordinator gave 44 and 16. By
reading, such a table could also refuse a later import of the module. The repair removes the state, and the assertion stays as its check.

**The repair: settle, then reset, then discard.** The settle exists: `wait_no_load_in_flight`. `settle_loads` calls it
before its own reset; the path of a failed wait does not.

- `reset_failed_load` calls it first, for a code turn and for `/mod` alike. Modules that wait for a failed one
  fail with it, and the others end their passes, so the wait ends as `settle_loads`' does.
- The set to discard is read after it, so it holds whatever a late pass registered.
- **Whether to discard is decided after it too.** A code turn that ends in an error discards every module it registered, if
  any module outside `held` stands failed *when the wait has ended*. It does not matter whether that module failed before the wait or
  during it, or whether its failure is the turn's error. `refuse_turn_load` therefore asks what the reset
  took, and not the failed set before it. If no such module stands failed, the new modules are sound and stay, as before.
  Else a child that compiled would stay loaded under a parent whose table the reset has removed.
- `forget_module` asserts, in a debug build, that nobody waits for the module.
- The first failure stays the one that is shown: the turn's own error, when it has one. It is shown when the slowest load has ended.

**Size:** about 15 lines. No public API, no cache step. Risk: low. First in the order, since it is the cure of two faults of
grade A, and §35 alone would only hide them.

| Row | Plant |
|---|---|
| DL1. A module test that holds one worker inside `p.ii`'s pass, lets `p` fail, and releases it after the turn begins to refuse: the turn answers, no module of it has a table or an entry, and the same input, mended, is accepted | the wait left out: it must hang or leave an entry |
| DL2. The same with the held module waiting for one that fails, and with one that loads a further module when released | the discard's list read before the wait |
| DL3. `/mod` to a module whose load fails while a sibling compiles | the wait only in a code turn |
| DL6. *A module that fails only during the wait.* (Holds with §35's row 6f as amended there: the turn waits on an ancestor only where its table does not declare the next segment and its `mod` forms are not yet recorded; `p` declares `ii` and `p.ii` is done, so the turn decides at once.) `p.cl`: `(mod ii)` and `(defn bad [] (nope))`. `p/ii.cl`: `(defn one [] 1)`. `p/ii/zz.cl`: `(defn c [] 5)`, which `p/ii.cl` does not declare. Typed: `(p.ii.zz/c)`. The test holds `p`'s pass until the turn waits in `reset_failed_load`, and `p.ii`'s is done. The error shown is the turn's own, "'p.ii' does not declare `(mod zz)`", and does not name `nope`. Neither `p` nor `p.ii` has a table, an entry, a watched file or a failure record. With `bad` mended, `(p.ii/one)` gives 1. *Control:* `p.cl` without `bad`, the same error: `p` and `p.ii` stay loaded | the old predicate, the failed set read before the wait: `p.ii` keeps its table. For the control: always discarded |
| DL5. *Sampled, and it survives §35:* the program of file modules below, at the prompt, 60 starts with four workers: no panic, and the second turn answers each time | the wait left out |
| DL4. `test`'s cells at three and four levels, four workers, 60 starts, before §35 is built: no panic, and each start answers | |

*DL5's program,* with no inline module. The refusal is right; what follows it is what is tested.

| File | Text |
|---|---|
| `p.cl` | `(mod ii)` and `(defn main [] (p.ii.jj.kk/c))` |
| `p/ii.cl` | `(mod k0)` to `(mod k5)`, then `(mod jj)` |
| `p/ii/k0.cl` to `p/ii/k5.cl` | `(defn a0 [] 0)` |
| `p/ii/jj.cl` | `(mod zz)` and `(defn j0 [] 0)`; it declares no `kk` |
| `p/ii/jj/zz.cl` | `(defn z0 [] 0)` |

Typed: `(p/main)`, then `(primitives/add-i64 40 2)`. Required: the first names `p.ii.jj.kk`, the second gives 42. On `cranelisp-src-pr1`
in 60 starts each: 35 with a panic; and, without `k0` to `k5`, 9 with a panic and 9 whose second turn did not answer within a second. So both forms are run. It was seen with one worker too, less often. *The cell reads the second answer, not the exit:*
a module that was dropped while the index waited for it delays the exit by the index's period of grace.

DL1 to DL3 force the bad order once, so they do not depend on chance. They answer `qa`'s question in §13.119, item 4, for these rows.

**Grade.** *Measured*. Falsifier: a turn that does not answer, or the message "kept its scheduler entry" in a trace.

## 41. The background index gives a module its prelude (IX3)

Grade C, evidence delta [§13.119](../../tests/plan/s130-evidence-delta.md). Designed 2026-12-18 by reading; built 2026-12-18 with §39.

**Cause.** The index checks a module that is not loaded against private tables. `index_from_source`
(`src/session_v4/index_worker.rs`) first provides each module that its imports and exports name. The implicit prelude is
written nowhere, so it is not provided; and the bit that says "this module receives the prelude" is copied from
the session, which has none for a module it has not loaded. A prelude name is then undefined.

**The repair.** For a module that receives the prelude (`gets_prelude_fallback` over its own imports and exports), set the
private bit and provide the prelude with the named modules, when there is a prelude file. If the prelude is
still compiling, the module is deferred as for any other. If the prelude is being indexed itself, it is not provided
again: a real cycle is the compile's to report, and the index says nothing.

*As built, and kept:* a prelude that has no file, that cannot itself be indexed, or that reaches the module is left out without a note, and the module is checked
without it. No note is right. The prelude's own fault is its compile's to report, at the start, in the place the user reads. The module loses only rows: if it uses a prelude name, its own
check fails and is noted under `CRANELISP_MODULE_TRACE` as any module that cannot be indexed, and search does not offer it. A second note for the
prelude would say once more what the start has said.

*The note "could not index", for any module* (IX1's refused leg), is written under `CRANELISP_MODULE_TRACE` only, and that is right. REPL §17.19 allows such a note and does not ask
for it, and a library with a broken module would print it at every start. The cell sets the variable; its rows stay out of `/search` either way.

*IX2: a program's `__x` is offered.* The index tests a name as `/list` does, by one predicate, and no longer by `starts_with("__")`. The compiler's
own functions are named so that source cannot spell them (§31): `is_internal_listing_name` (`src/worker.rs`) holds the expression's wrapper and
`$`; it gains `cranelisp_types::is_macro_clause_name`, so `/list` and the index leave out the same names. An instance is left out by its
`minted_from`, as now. *By reading,* no other definition that the compiler makes begins with `__`. Two lines removed, one added.
*Plant:* the clause test left out, and `(macro m 0)` offered.

In `index_from_source`: before the loop over `named`, and not through `named`, because `provide` answers an error for a module that has no
file and for one in `visiting`, and here both mean "nothing to do".

**Size:** about 15 lines. No public API, no cache step. Risk: low: more modules are indexed from source when the prelude is not loaded.

| Row | Plant |
|---|---|
| IX3a. PR3's program at the prompt without a cache: nothing is written to the error stream, and `/search pp` and a search for the child's definition find both | the bit not set; the prelude not provided |
| IX3b. The module opts out and uses a prelude name: the note stays | the bit set for every module |
| IX3c. The prelude reaches the module: no hang and no note of a cycle | the prelude provided while it is being indexed |

### The index does not finish (IX4)

Grade D, evidence delta [§13.134](../../tests/plan/s130-evidence-delta.md). At its end a prompt waits up to 3 s for the index.

**Cause.** A module that the index meets while it is being compiled is left, to be counted when its compile ends: `on_module_published` or
`on_module_failed`. The workers call the second for the module whose own pass failed. The scheduler also fails every module that *waits* for it
(`cascade_failure_locked`), and for those nobody calls it. Such a module stays counted as pending until the session ends. A cycle is one case: one
member is refused and the others fail by it. A declared child is not needed.

*Seen* on `cranelisp-src-s42`, in 2 of some 900 short sessions, as it needs the index to look in the time between. In the one whose trace was kept, `Q` imports `P`, and `P` does not compile: the trace has `P` failed, `Q` failed by it, the index's note for
`P`, its pass over `z` and `P.c`, and nothing for `Q`. The cell's own cycle was not slow in 250 sessions here, so that it is this cause there too is by reading.

**The repair.** The index asks, and no longer depends on being told.

1. A module met in flight is held on *itself*, in the table that holds modules on a dependency (`defer_on`).
2. When the list is empty, `run_one_index_task` returns to it each held module whose dependency is in flight no longer: published, failed, *or not
   registered*. `dependency_settled` answers the last as settled; a refused turn's modules are such, and are then indexed from their files.
3. The wait at the end wakes the workers already, so they look once more then, and a wake missed before costs nothing.
4. When that wait gives up, it says so under `CRANELISP_MODULE_TRACE`, with the modules still pending.

**Size:** about 30 lines, in the same file as IX3 but for point 4. No public API, no cache step. Risk: low. With §39 and IX3 in their change-set.

| Row | Plant |
|---|---|
| IX4a. A module test: the index meets `Q` while it waits for `P`, then `P` fails. After one more look nothing is pending. The same where the turn's modules are discarded before that look, and for a cycle of three | the module not held; the held ones not asked about |
| IX4b. *Controls:* while `P` is still compiling `Q` stays pending, and the worker parks and does not spin; a published module has its rows once | "in flight" taken for settled |
| IX4c. `test`'s cell: the end of the session does not say that it gave up | |

## 42. No save loses text

Built 2026-12-18 (`src/source_file.rs`, `src/inline_mod.rs`), rows WS12 to WS14 owed. Found by `review` in §35 as built; the coordinator reproduced all three. Grades and conditions:
evidence delta [§13.130, §13.131, §13.134 and §13.135](../../tests/plan/s130-evidence-delta.md).

| Finding | Cause | Older than §35 |
|---|---|---|
| FW1. On a full disk a child's old text is cut short | `restore` (`src/inline_mod.rs`) puts back with a plain write, which empties the file first | the same kind: `rewrite_parent_inline_mod` writes the parent so |
| FW2. Two starts at once: bodies are in no file | one start fails and removes child files, which the other has found and cut the parent by | no |
| FW3. A file or link named `user.cl.tmp` is overwritten or followed | `atomic_write` (`src/save.rs`) uses that fixed name | yes, at every save |
| FW4. A child's file is a link to its parent: the parent is replaced. Found in this section as built | a child is written through a link | no, and new here |
| FW5. A file with a name of 248 bytes cannot be saved | the prepared name is longer than the file system allows | no, and new here |

**Can the compiler itself leave a file of that name?** (`qa`'s question; answered by reading, not run.)

- *By a kill, yes, and it does no harm.* It holds a new text that had not reached its file, and the file still holds the old one. The next save empties
  it and goes on. The loader does not read it.
- *While it runs, yes, and it does harm.* Two sessions that save one file use the same name. The second empties the file that the
  first has just written; the first then renames it onto `user.cl`, which is empty or partial until the second has written all of it. If the second is
  stopped there, or its disk is full, the old text of `user.cl` is gone. So **FW3 is an A** (§13.131), as long as WS3's leg for two saves reddens under the fixed name. It needs no strange file, only two sessions on one project.

**The rule.** At every moment, and after any failure or kill, each body is whole in at least one file that the project
reads. No file that the session did not make is changed, except the source file being saved or cut, and a child's file that Q-0086 B lets
the body replace.

### One way to write a source file

`atomic_write` becomes two steps, *prepare* and *publish*, and stays as the two together.

- *Prepare* writes the whole text to a new file beside the target and flushes it to disk. Its name holds the process's number and a
  counter, as the cache's writes have. It is opened only if nothing has that name, so no file and no link is ever opened; if the name is taken, the next number is used. It takes the target's mode.
- *Publish* renames it onto the target. A target that already holds exactly that text counts as published: another start wrote it, and there is nothing to add. Dropped without that, it removes its own file.
- *Publish* is given the text the writer read before. It reads the target once more, and if that differs it does not publish. A save
  at the prompt then ends as an unseen save does today: "it changed on disk …".
- *A link is followed only for a file whose text was read and is now saved or cut:* a save, a document edit, the parent of a move. It is written where
  the link points and stays a link; a link to nothing is an error. **A child's file that a body is written to is never followed** (FW4): see *Two names for one file*.
- The prepared name starts with at most the first 100 bytes of the target's name, cut between characters (FW5).

*Its steps are named,* in one enumeration that the test hook also takes: look, create, write, flush, mode, look again, rename, flush the directory. Each step
runs through one function, so none can be added without a name.

*Putting back writes nothing.* A refused typed form must give a child's file its old bytes (`TypedFiles::withdraw`). Their copy is *prepared* when the
form is typed, before anything is replaced; if that fails, the form is refused. Putting back gives the copy the target's name by a **hard link** and then
removes the copy's own name. It needs no room, and where a second process has written a file by now it changes nothing, while a rename would replace that file.
*A file system without hard links* (a FAT disk, some network ones) answers the link with "not supported" or "not permitted". Putting back then looks, and renames
if no file is there; the gap is the last instant of *What does not hold*. Without this, every refused form over an older file would leave the
old text under the prepared name there. As built the error names that file; **the fall-back is owed,** row WS14. If even that
fails, the turn's error says so and names the file that has the old text. Today it is silent.

Every writer of project source uses it: a save at the prompt, a document edit, the typed form's child file, the cut (§35), what is put back after a refused
form (`TypedFiles::withdraw`), `rewrite_parent_inline_mod`, and the first `Cranelisp.toml`. **No plain write to a source file is left.**

### Moving the bodies

`settle` does this, and puts nothing back:

1. Read each child's file and decide: write, leave or replace.
2. **Prepare every text,** the children's and the cut parent's. If one fails, stop: nothing has changed. One exception, as
   today: the parent alone cannot be written for want of permission, or on a read-only file system, and no child is to be *replaced*. Then the children are published
   and the parent keeps its body.
3. Publish the children, the deepest first. Flush their directories to disk.
4. Look again at each child's file that step 1 *left*: it is still there with the same text. Then **publish the parent last.**

*If a look finds a file changed or gone,* the prepared files are dropped and the
whole starts again from the parent's file as it is now. After three times it is an error, "changed while it was read".

Until step 4 the parent holds every body. After it, every child's file is there, and nobody removes one. So there is nothing to put back, and
`OldBytes` goes.

### Two names for one file

The file of `user.aa` was a link to `user.cl`, which has `(mod aa …)`: the body was written through the link, over the parent (FW4). A link in the folder part does the same, and
did before this section. *Run on both binaries:* with the folder `user` a link to `.` and `(mod user (defn c [] 4))`, `cranelisp-src-s42` leaves only the body in `user.cl`, and
`cranelisp-src-s35` leaves only the cut parent, with `c` in no file. With the folder of `user.aa` a link to `.`, a body `bb` there replaces the file of `user.bb`, on both. Two rules:

1. **A child's file is replaced by its name, and a link is never followed.** The name becomes a file of its own, and what the link pointed to is left as it
   is. It counts as already holding the text only if it is a file and not a link. This is for a move and for a typed form. A child's file that step 1 *leaves* may stay a link, since step 4 looks at it again.
2. **One place takes one text.** A link in the *folder* part can still lead to a file that has another name. The *place* of a file is its folder with every link
   resolved, and its name. If the folder does not exist yet, the part that exists is resolved. For the parent and its ancestors the last link is resolved too, as they are read through it. Before anything
   is prepared, the move or the typed form is refused, with every file as it was, if
   - a child's place is that of its parent or of an ancestor; or
   - two children with different texts have one place; or
   - a child's folder is reached through a link below the project's or the library's folder, and a file with other forms is there. A file with the same text is accepted; every module it backs is reloaded (*Two modules of one file*, below). Q-0086 B lets a body replace its own
     child's older file, and through such a link it cannot be told whose the file is. *Also where the child's own name there is a link,* though
     what it points to would be kept: the link can be another module's file. Run on `cranelisp-src-s35`, with shape (h) of WS12 and the file of `user.bb` a link: the link
     is replaced, `user.bb` has the body of `user.aa.bb`, and the next start fails. To tell the cases apart needs the file of every module of the project. So a harmless shape is refused too.

   The error names both modules, or the module and the file.

A hard link needs no rule: the rename replaces one name and leaves the other. *Not covered:* a file system that takes `AA.cl` and `aa.cl` for one name. Two such
children find each other's text at the publish; after three times the start is refused with the parent whole.

*Taking back:* where the older child's file was a link, its copy is the link's target path. The link is made again by its name, which fails if a file is there, as the hard link does.

### A refused typed form takes back only what is its own (WS10)

*Goes with part P* (§35, *A typed form*): under Q-0087 as ruled no typed form's file is taken back, so this section, its limit and rows WS7, WS10 and WS14's link legs go when part P is built.

`TypedFiles::withdraw` removes the child's file of a refused form, or gives it its old bytes. A second process may
by then have found that file and cut its parent by it. This is repaired here and does not wait for part P or Q-0087: it changes §33's step,
which is built, and no rule of the question.

When the form is typed, the parent's file is read and its text kept. At the refusal, for all files of the form together:

1. *Read the parent's file. Keep every file of the form* if the parent holds the child's form **with a body**, or if its text has
   changed since the form was typed and it declares the child. A file that is there and cannot be read or parsed counts the same.
2. Otherwise rename each file that still has the form's text to a prepared name beside it.
3. *Ask step 1's question again.* If it now says keep, give each file its name back, by a link as above. Else give the old copies theirs and remove the rest.

*Why this is enough.* A second process cuts by the child's file only if it read a parent with the body in it, and it looks at the child's file
afterwards. If it saw the file before step 2, the parent had the body, or was cut since, before step 3 reads it: the files go back. If it looks after step 2, the file
is gone, and it writes its own (step 1 or 4 of the move). In step 3 a file goes back only where none has been written since.

*Why not only "the parent declares the child":* a child that was accepted earlier, with its file removed by hand, is declared too. Its
refused body would then stay and the corrected form would be ignored, the fault that §33 cured.

When files are kept, the turn is refused as before, and the watcher loads the changed parent before the next input.

### What holds

| Event | Result |
|---|---|
| Full disk | found in step 2, before any file is changed. The error names the file. It needs room for all texts at once |
| A kill or an error between any two steps | before step 3 nothing has changed. In step 3 some child files hold their bodies and the parent still holds all. After step 4 it is done |
| Loss of power | the same, since the texts and the children's directories are flushed before the parent |
| Two starts, the same files | both publish the same texts, or the second finds the parent cut and starts again without a body to move. None removes a file |
| Two starts, with a save of the user between them | the older one finds a changed file and starts again from the new one |

**What is left over.** *A child's file beside an uncut parent* does no harm: the next start finds the same text, leaves it, and
cuts the parent. If the user edits the child's file before that, the parent's body replaces the edit. That is Q-0086 B, and the
error of the failed start says that the body is still in the parent. *A prepared file after a kill* is named
`user.cl.<number>.<number>.tmp`, a long name cut. Neither the loader, the watcher nor the index reads it. It is not removed later, since it could be another running session's.

**What does not hold.**

- *Another program writes a file in the instant between the last look and the rename:* that write is lost. No file system call
  closes this without a lock that editors do not take. *Asserted* to need a save within well under a millisecond; the prompt's save has had the same gap
  ([repl lifecycle](repl-lifecycle.md)). Falsifier: WS3 or WS4 failing when the other's write is placed before the last look.
- *A parent that may not be written* keeps its body and no message is shown, as today: the value is right and no text is lost. `qa`'s condition asks for a
  message whenever the new state is not reached; this is its one exception, accepted in §13.131, since a read-only library would give it at every start. *Its edges:* the error is
  "permission denied" or "read-only file system"; it is the parent's own; no child is to be replaced. Every other error, a full disk among them, stops the whole before anything is changed.
- *A kill within `withdraw`, from the moment the first file is set aside until the last is given back,* while a second process has cut its parent by the same body
  before the last was set aside: that body is then whole only in the file with the prepared name. With nested children the span covers every file of the
  form, and not one step as first said here. WS10 measures it: 6 legs for one child, 39 for a nested one with an older file. Nothing is lost, but the project does not read it.
- *Two saves at the prompt of two sessions:* if one lands between the other's last look and its rename, its definition is not in the file and nobody is told. It is the
  first limit above, seen from inside: 10 of WS3's 64 pairs. In the others the file is whole and the session whose definition is missing says so.
- *Two bodies of one name in one file* (§35, row 14). The old route takes the first and cuts both, so the second body is in no file. **That breaks the rule,** and the
  answer to Q-0087's rule 5 is not needed to stop it: `rewrite_parent_inline_mod` leaves a parent with two bodies of one name uncut. The program is accepted with the same
  value as today, and no text goes. Owed, row WS14.

**Size, as built.** 842 lines added outside the tests and some 235 removed; 200 were planned. The plan was wrong: it counted neither what taking back needs, nor the
comments. By part, in lines of code without comments: the writer about 175, the move 130, the taking back 225, the test hook 90, and the callers 60.

- *The writer, the move and the hook are the true size.* Each step has its name, its error and its place in WS0.
- *The taking back goes with part P of §35,* by Q-0087 as ruled: a typed form's file stays written when it fails, so nothing is taken back.
  `TypedFiles`, `set_aside`, `give_back`, `put_back`, the hard link and the second limit above go, with the rows WS7 and WS10.
- Nothing else can go; `review` found the same. WS12 to WS14 add about 80 lines.

No public API, no cache step. **Risk:** medium: every save goes through it.

| Row | Plant |
|---|---|
| WS0. *The steps are counted.* The trace of `settle` over two children, one nested and one replacing an older file, and of one save, is compared with a written list. WS1 to WS3 take their steps from that trace, and not from a number of their own | a step added |
| WS1. *A kill at each step.* The hook ends the work there with nothing cleaned up, and a new start follows. The test asserts that it ran as many legs as WS0 counts steps | the parent published first |
| WS2. *An error at each step:* once as a full disk, once as a write of half the bytes; each as many legs as WS0 counts. A failure before the first rename leaves every file's bytes. *Room for all but the last text:* nothing has changed, no prepared file is left, and the error names the file | a child published before the last prepare; a plain write in place of prepare |
| WS3. *Two sessions,* each held by the hook: for every pair of steps, the second runs whole while the first is held, and each is held while the other passes one step. Both end. The test prints the number of pairs and asserts that it is the square of WS0's count for the extraction. Also for two saves at the prompt, with the square of a save's count | child files removed after a failure, as built; the fixed name |
| WS4. *The user saves in between.* At each step before a last look the hook changes the parent's body, or the child's file. The end state is that of a start over the changed files | the second look left out |
| WS5. *Names.* `user.cl.tmp` exists as a file, and as a link to `notes.txt`: both are as before. The same with the next name that prepare will use taken. A file left by a kill is never loaded. Each writer listed above | the fixed name; opened without "only if new" |
| WS6. `user.cl` is a link, and has mode 0600: after a cut and after a save it is still a link and has that mode | the rename onto the link; the mode not taken |
| WS7. *Putting back fails* at each of its steps, after a refused typed form: the old bytes are whole, in the child's file or in the file that the error names | the old file written again |
| WS8. *Whole program,* for `test`: the limit on file size with a child above it, a parent above it, and both, by `--run`, `--link` and at the prompt: the hash of each file is as before, and the error is shown | |
| WS9. *Census, a standing test:* it reads `src/` at every run and finds no plain write, `File::create` or `remove_file` on a source path outside the one writer and `withdraw`. Other writers, such as the cache's and the linker's, are in a written list with their reason | one put back: the test names its place |
| WS10. *A refused typed form and a second process.* The hook holds the refusal at each step of `withdraw`. There the user saves the parent with the same form, and a whole second start runs; also with the save and the start's read before the form is typed. One child, and one nested. The body is whole in one file the project reads, and a start gives the value. *Controls:* no second process: no file is left, and the corrected form is accepted; the same where the parent declares the child and its file was removed by hand; a file that was there has its old bytes | the guard left out; the question asked once only; for the controls, "declares" alone |
| WS11. *The edges of the exception.* The parent alone not writable, the child missing: the value, no message, and the same by a cached start and an uncached one. The same with a child to be replaced; with the disk full at the parent's text; with the child not writable: an error, and no file changed | every error of the parent's taken for the exception |
| WS12. *Owed (FW4).* By `--run`, `--link` and at the prompt. *The child's file is a link* (a) to its parent, (b) to a sibling's file, with the sibling a body too and with the sibling a file alone, (c) two children to one file, (d) to a file outside the project: the values are right, each child has its own file, and what a link pointed to has its bytes. *The folder is a link:* (e) `user` to `.`, with `(mod user …)`; (f) the folder of `user.aa` to `..`, with `(mod user …)` in the file of `user.aa`; (g) the folder of `user.aa` to `.`, with `(mod jj …)` in both `user` and `user.aa`; (h) the same with `(mod bb …)` in `user.aa` and a file of `user.bb`. (i) `user.cl` is a link to the file of `user.aa`, with `(mod aa …)`. From (e) on it is refused and every file has its bytes, also in (e) and (h) with the last name a link. *At the prompt, (g) typed as two forms,* `(mod jj …)` then `(mod aa (mod jj …))`: the first is taken and writes its file; the second is refused naming both modules, the first's file keeps its text, and the turn ends there; with equal texts both are taken, and `user.jj` and `user.aa.jj` both answer the new value at once and after a restart (PL2); (g) with equal texts gives the value. *Controls:* a hard link to the parent; a linked `user.cl` stays a link at a save and at a cut; a linked folder whose child has no file yet; the project's own folder reached through a link; a refused typed form over a linked file gives the link back | each alone: the child's link followed; a link taken as holding the text; each of rule 2's three points left out; places compared as written |
| WS13. *Owed (FW5).* A source file whose name has 248 bytes, and one of 255, with a two-byte character at the cut: a save and a move | the whole name kept; the cut inside a character |
| WS14. *Owed.* The hook makes the link fail as unsupported: after a refused form the old text has its own name again, and where a second process wrote a file that one stays. *The rename fails too* (`qa`'s leg, §13.134): the error names the file that has the old text, that text is whole, and no other file is changed; the child's own file is then missing, since it was set aside. Two bodies of one name, by `--run`, `--link` and at the prompt: both bodies are in the parent after it, and the value is that of today | the fall-back left out; the fall-back without its look; the parent cut |

*After every leg of WS1 to WS4, WS10 and WS12* one function asserts all of this: each file holds its old text whole or its new text whole; each definition that was in a file is in one the
project reads; a new start gives the old value or the new; a message was shown if the new state was not reached. A leg never passes on the message alone. Each is seen red on
`cranelisp-src-s35` first where it can be: the hook does not exist there, so WS1 to WS4, WS7 and WS10 are red by their plants, and WS5, WS6 and WS8 by the old binary. WS12 and WS13 are red first on `cranelisp-src-s42`, but for the legs of WS12 that its plants show. `review`'s program for FW1 is run on the new one.

*Controls:* the cells of MI1 to MI4, row 13 of §35, and the coordinator's eleven shapes of file, all as before.

*Tests that change:* those that force a failed write with a directory named `user.cl.tmp` or `ii.cl.tmp`
(`src/session_v4/save_error_tests.rs`, `src/session_v4/nice_worker.rs`, `src/agent/pull.rs`). They use the hook of WS2. §35's row 13 stays, and its put back is gone.

**Grade.** *Structural* that no body leaves the parent before its file is there, since one function holds the order. *Measured* by WS0 to WS14.

## 43. An undecided value is refused before any compile (EV1)

*Site ruling, 2026-12-19,* for typecheck's `CheckResult::undecided_value` (row UV-1; design/typecheck/traits.md §7.0.9; evidence
delta §13.186 item 4.5). Not built here; `dev` carries the field (14 lines).

**The read goes in the shared compile entry,** at the top of `compile_and_publish_processed_without_notify`
(`src/worker.rs`), before `compile_and_publish_prepared`: with `processed.undecided_value` set, it returns the §3.11 ambiguity
`TypeError` at that span and compiles nothing. Every compile of a processed cluster passes there: `process_cluster_once`, the eval
driver through `compile_and_publish_processed`, the macro-clause and background-worker paths. `process_cluster_once`, `dev`'s
working site, is one of those five callers, and `codegen_and_execute` runs after the compile, which is why it was too late. One
gate makes "an undecided wrapper is never compiled" *structural* for every present and later caller, at the cost of one branch per
compile. Prepare passes and `/type` return before any compile and never reach it, as before.

**Rows.** `dev`'s red row, `(e 3)` and `(e2)` refused at the call with §3.11's text, and an annotated call evaluates; each at the
prompt and under `--run`. Plant: the read moved to `codegen_and_execute` (the internal error returns). Size: about 10 lines
moved from `dev`'s site to the entry; public API +0.

