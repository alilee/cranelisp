# The single module-load drive, declarations before the child, and the definition/export gate (S127)

> **Owner:** `design`(int). **Readers:** `dev`(`src/`), who builds it;
> `arch`, for the returns in §7; `qa`, for the falsifiers.
> **Status:** designed 2026-12-05, brought into line with the rows of
> 2026-12-07 (S127 Phase 3), including SM-1's condition at every answer
> (§2.5) and AC-1's derived ancestors (§5), and with the user's route
> rulings of 2026-12-07 (S127-Q3, the save route and the retired active
> module; §2.3, §2.5, §2.6). Built in S127 (`cc59af49`); checked against
> source 2026-12-12. One part is not built: step 1 of §2.5 says the
> declaration phase reads each root's saved file once and the rebuild uses
> that text. In source, the rebuild reads the file a second time.
> **Authority:** rows SM-1
> ([declarations before the child](../arch/interfaces.md#declarations-before-the-child-row-sm-1)),
> AC-1 ([the access rule](../arch/interfaces.md#the-access-rule-row-ac-1)),
> OV-1 ([overlap at registration](../arch/interfaces.md#overlap-at-registration-row-ov-1))
> and NL-1 ([the compilation nesting limit](../arch/interfaces.md#the-compilation-nesting-limit-row-nl-1));
> [spec chapter 8](../../spec/08-modules.md) §8.1.1, §8.2.3, §8.5.4, §8.6.4,
> §8.7.3, §8.10.1; [REPL §14.2 and §14.5](../../repl/spec/14-file-watching.md);
> [S127-Q3](../../spec/appendix-d-open-questions.md#s127-q3-repl-lock-after-an-on-demand-load-fails).

Private to `src/`. No public API, schema or ABI change beyond rows SM-1,
AC-1 and OV-1, which `arch` owns.

**In overview.** Every route that needs a module loaded calls one drive
(§1). Before the drive creates a dotted source module's table, it loads each
ancestor without waiting on it and refuses the module unless every ancestor
has a source and declares the next segment (§2.1). An ancestor's failure
fails the attempt that loaded it in every mode. Batch modes and REPL startup
already see it through the whole-world wait. Each in-session REPL attempt
gains a settle that reaches it, and the route decides what follows (§2.3):
a code turn is refused as that input only and leaves nothing behind, `/mod`
locks the session, and a save's rebuild is reported failed without locking.
A save that removes a loaded child's declaration retires the child, so the
condition holds at every answer and not only at load; a retired active
module hands the prompt to the entry module, or to `user`, created empty if
need be, when the retired module is the entry (§2.5). One unload operation
serves retirement and the two settle outcomes that drop modules (§2.6).
Condition 48's gate stays at the two int writers
that complete a definition/export pair (§3). The installer records the
modules it installs from as lookup dependencies. The binary derives their
ancestors, which selection and cache validity read and ordering and the
cycle checks do not (§5). §6 holds the binary's side of NL-1's limit: its threads, and the two
walks that count before the gate. §4 holds the corpus measurements.

**Open questions.** None. The user ruled on both returns of 2026-12-07:
a retired dotted entry hands the prompt to `user` (§2.5), and a `begin`
input is refused per form (§2.3, *What stays*).

## 1. The load drive

### 1.1 Rule

Every route that needs a module loaded calls one drive in
`src/process_form/dependency.rs` (`drive_load`, with the asker as a
parameter). Before S127 the sequence was written four times, in
`handle_import`, `drive_module_dep`, `handle_export` and the declared-child
enrolment:

1. refuse a module that stands failed with a table, or that the session
   holds as an ancestor failure (§2.3, *The save route*), whose table was
   purged. It is refused by its recorded error and not loaded again; a save
   of its file is what attempts it again;
2. answer **ready** when the module is ready for the asker (§1.2). Only a
   module that passed step 5 has a table, and §2.5 removes the table of one
   whose declaration a save removes, so a ready answer never skips step 5's
   condition;
3. wait on a module in flight with a table;
4. resolve the module file. A path that names no file is no source module:
   it is reached through its mount owner
   ([int §6.13](int.md#613-import-and-export-entries-and-export-mounts-s124)),
   which loads through this drive, or reported not found;
5. **establish the ancestors** of a dotted source module, refusing it when
   one has no source or does not declare the next segment (§2.1);
6. record the file for the watcher;
7. try the cache, else load from source under one claim
   ([int §7.1](int.md#71-cache-hit-flow-inside-register_module));
8. record the asker's wait on the module.

Each caller keeps only its own work: `import` and `export` install from a
ready table, the gap path retries its cluster, and `(mod …)` joins its
parent's completion. No caller repeats a step.

- **Principles.** [Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md):
  the asker is a parameter, never an early branch whose arms redo the same
  work ([FIXME 0939](../arch/fixmes/0939-arch-principle-11-early-branch-duplication-acid-test.md)).
  [Principle 07](../arch/principles/07-single-source-of-truth.md): one copy
  of the sequence and of the subtree predicate.
- **Loading is not access** (SM-1 item 4). The drive decides whether a
  module exists and loads it for any asker. It carries no privacy check. A
  private submodule is refused when the reference is resolved, by row AC-1's
  rule 1.
- **Step 4 before step 5.** Item 2 governs a source module only. Whether a
  path is one is decided by the module search, so the search runs first. A
  mounted path and a synthetic `platform.<name>` name no file and take no
  ancestor step (SM-1 item 5).

### 1.2 The asker

The asker is one parameter, a closed set of values. It fixes three things:

| Asker | Ready means | Wait recorded in step 8 | Diagnostic noun |
|---|---|---|---|
| `import`, `export` | ready for declaration: terminal, or the current generation has published ([int §6.11](int.md#611-module-cycles-at-publication), *Declaration readiness*) | the whole-module dependency edge (`block_dep`) | imported by, re-exported by |
| A qualified reference's gap, `/mod`, a platform declaration | loaded (`fq_module_is_loaded`) | the dependency edge; on a ready module the pool path's block-then-unblock requeue | referenced by |
| `(mod name)`, after the parent publishes | completion: terminal typecheck ([int §6.11](int.md#611-module-cycles-at-publication), *Route independence*, rule 1) | the wait on the child's completion (`await_in_flight_child`) | declared by |

- The eval path never blocks its entry (Invariant SW,
  [signature-body prepass](signature-body-prepass.md#invariant-sw--single-writer-single-orchestrator-per-module)).
  Step 8 records the cycle-check edge only, as `block_dep` does today.
- Step 4's mount route serves every asker. A path means the same module
  whichever form names it
  ([Principle 24](../arch/principles/24-resolve-once.md)). In source,
  `drive_load` sends a path that names no file through
  `drive_through_mount` for every asker, `import` and `export` included.
- A missing file and the two refusals of step 5 are reported with the
  asker's noun and span, located as a missing file is today. The wording
  table above is the only per-asker text; the refusals' words are `dev`'s.

### 1.3 What it deletes

Deleted in S127 (`cc59af49`; checked 2026-12-12):

- The load sequences in `handle_import`, `handle_export` and the
  declared-child enrolment, which is now `drive_submodules` over the drive
  and keeps only `(mod …)`'s own work: the inline-body write and the alias.
- `path_in_subtree` in `dependency.rs`. The mount step's self-owner test
  reads `ModuleFullPath::is_in_subtree_of`.
- The interim private-submodule import check, deleted with row AC-1's
  change-set. Row AC-1's access rule refuses a private submodule where the
  reference is resolved
  ([the access rule](../arch/interfaces.md#the-access-rule-row-ac-1)); its
  former design document is retired.
- `CompilerSession::introduce_module` in `src/session_v4/lifecycle.rs`. It
  installs a cached table or creates a blank one outside the drive, and
  nothing in `src/` or `tests/` calls it (read 2026-12-07).

## 2. Declarations before the child

### 2.1 The readiness condition

Row SM-1 is the condition. Its interior here:

1. **Complete on sight** (item 1). Every write that makes a module's table
   visible writes the module's whole `mod` and `mod-` list from the source
   it read, before any form of the module can block. The list is
   `mod_declarations` over the parsed forms. Spec §8.2.6 places `mod` forms
   at the top level, before macro expansion, so the list is exact. Pass 0
   no longer appends; it records only declarations the table does not hold,
   so a REPL turn still adds its own. The writes:
   - **A dependency's fresh load:** in `register_dep`, beside the module
     preamble, before the module is queued.
   - **The entry:** in `register_module_with_source`, beside its preamble.
   - **A whole-file rebuild:** on the fresh table, from the text the plan's
     declaration phase read (§2.5), before the module is registered again
     ([session transaction §7.3.1](session-transaction.md#731-the-whole-file-rebuild)).
     A fresh table with an empty list would make a child that loads during
     the rebuild undeclared, which step 5 now refuses.
   - **Cache restore:** already writes the persisted list.
   - **A REPL turn:** records its cluster's `mod` forms, the set
     `cluster_declared_children` already computes, before any form of the
     turn can block.
   - **Inline `(mod name form+)`:** the inline form is a `mod` form of the
     parsed source, so the parent's list holds it from registration. The
     extraction writes the child's file before the child loads.
2. **Ancestors first, and only declared children** (item 2). Step 5 takes
   the proper prefixes of a dotted source module's path, shortest first. For
   each prefix:
   1. the module search must find a source for it; otherwise the module is
      refused (spec §8.1.1: a child file alone is not a module);
   2. if it has no table, it is loaded through the same drive with no asker
      wait. The registration makes its table visible, with its whole list,
      before the call returns;
   3. its list must declare the next segment, by `mod` or `mod-`; otherwise
      the module is refused.

   The module's own table is created only after every prefix passes.
   - **A refusal registers nothing.** The refused path is not a module, so
     nothing stands failed and no table is purged. The asker's own attempt
     fails with the refusal. A `/mod` that names such a path treats it as a
     name that is no module (REPL §3.9; spec §8.1.1: a child file alone is
     not a module): it reports the refusal, naming the parent and the
     missing declaration, leaves the active module unchanged and the
     session unlocked, and registers and watches nothing. A later save of
     the child's file therefore reports nothing (REPL §14.1). Ruled
     2026-12-08; this matches the wave 3 build.
   - **No edge.** An ancestor load records no dependency edge and no wait.
     The asker's attempt does not wait on the ancestor's typecheck or
     publication. A module that the parent imports can therefore refer to
     the parent's child while the parent is blocked on it, and no wait on
     the parent arises that could be read as a cycle (§2.4). Spec §8.10.1
     holds: a `mod` declaration is no dependency edge.
   - **Prefix order.** A prefix's own load establishes its own ancestors
     first. So `a.b.c` makes `a` visible, then `a.b`, then `a.b.c`.
   - **An ancestor whose source cannot be read or parsed.** It leaves no
     table and no declarations, so the child's standing is unknown and the
     load fails closed. The ancestor is recorded failed and the asker is
     refused by that failure (`fail_before_registration`, with the asker as
     loader).
   - **What a refusal that stands failed reports.** Only a module the
     session already holds can stand failed with this refusal: the entry
     at startup, and a loaded module whose rebuild or reload is refused
     here (`rebuild_from_file`, §2.2; a retired child's dependents, §2.5).
     A path refused before it registers stands failed nowhere (above). Such
     a module stands failed with the cause *undeclared*, not failed source. The fix is
     never in the module's own file, so the record names the file whose
     save can clear it and a remedy that says what to write
     ([REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock), *State*):
     - the ancestor has a source but does not declare the next segment: the
       ancestor's file, with "declare `(mod <segment>)` in it". Its save
       selects the refused module through the derived ancestors (§5);
     - the ancestor has no source: the module's own file, with "create the
       ancestor's file declaring `(mod <segment>)`, then save this file".
       Creating a file triggers nothing (REPL §14.1), so the module's own
       save is what attempts it again.

     The `[errors: <file>]` notification still names the refused module's
     own file, and its diagnostic names the ancestor and the missing
     declaration. So a refused dotted entry `text.str` with no `text.cl`
     is reported as `str.cl` but asks for `text.cl`, never for "a version
     of `str.cl` that compiles".
   - **The refusal's kind.** A refusal by an ancestor, at this step or by
     the settle (§2.3), is recorded as an *ancestor refusal*, beside the
     dependency refusal the scheduler already records
     ([REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock),
     *Dependency refusal*). The kind is typed; the routes of §2.3 read it,
     and nothing reads error text.
3. **The ancestor is compiled** (item 3). Its registration queues it like
   any load, so it and its declared children compile. A failure in it fails
   the attempt that loaded it (§2.3), although that attempt holds no edge
   to it.
4. **A level with no table** (item 5). After step 5, a source module's
   ancestors all have tables. A missing table at a level that row AC-1's
   rule 1 reads is therefore a prefix with no source, which only a module
   with no source of its own has: the synthetic `platform.<name>` of spec
   §8.9. The drive's order is the only thing that tells it from an unloaded
   module ([SM-1](../arch/interfaces.md#declarations-before-the-child-row-sm-1),
   *The three questions*).

### 2.2 Every route to a table

| Route | How it meets item 2 |
|---|---|
| `import`, `export`, qualified reference, `/mod`, `(mod name)` | Through the drive |
| Cache restore of a module the drive asked for | Step 7 runs after step 5 |
| The restore walk's transitive imports (`register_transitive_cached_imports`) | Each restored module goes through step 5 before its table is decoded |
| A save that rebuilds a module from its own file (`rebuild_from_file` in `src/session_v4/lifecycle.rs`) | Breach found in the wave 3 review (2026-12-08, [arch, SM-1 item 2](../arch/interfaces.md#declarations-before-the-child-row-sm-1)): it installs a fresh table for a dotted module and queues its compile with no ancestor step, so a refused child's own save compiled it and cleared its failure. Closed through step 5 (`establish_ancestors`) before the table is installed: the save of a child whose parent is absent or does not declare it is refused again, with the *undeclared* cause (§2.1) |
| A cache restore's load of a writer's unloaded foreign trait home (`src/process_form/cache_restore.rs`, the direct `try_cache_hit_load`) | Breach found in the same review: it could publish a dotted home's table before its parent's, and the later dependency walk skips a table that exists. Closed by loading the home through the drive, so step 5 runs before step 7's cache hit, as for any restored module |
| A platform declaration | Through the drive. A platform module names no file, so step 5 does not apply, and its list is empty, which is complete |
| The entry module, `user`, and the eval thread's own module (`ensure_module_exists` in `lifecycle.rs`, `eval.rs` and `/type`) | A dotted entry takes step 5 first, under its own load claim ([the S130 band §20.6](s130-src-defects.md#206-no-table-without-a-load-follow-up)). A single-segment name has no ancestor. The eval thread's module already has a table: `/mod` creates no module (REPL §3.9) |
| `CompilerSession::introduce_module` | Deleted (§1.3) |
| The background index worker | Out of scope. Its tables are private to it and never visible to the session (R13). Row AC-1 decides its reader |
| A save that removes the declaration | The child's table is removed, never kept (§2.5) |

**Falsifier for the census:** a `SymbolTables` insert, an `install_module`
call or an `ensure_module_exists` call for a dotted module that is not
preceded by step 5; or, after a reload plan, a table for a dotted source
module whose parent's table does not declare it. `review` greps for the
three calls. A route found outside this table returns to `arch` (SM-1,
*Returns*).

### 2.3 A failed ancestor fails the attempt

SM-1 declines the resolver-reported ancestor, which would put a wait on the
parent. The design reads the declarations by registering the parent, which
takes no wait. It does not peel the parent's file into some other carrier,
because then two carriers would answer "what did this module declare".

Because no wait reaches the ancestor, its failure has to be reached another
way. Read in source on 2026-12-07:

| Mode | What reaches a failed ancestor | Without the settle |
|---|---|---|
| `--run`, `--test` child, `--link` | The ancestor is a registered module. Startup's whole-world wait (`register_module_with_source` → `wait_inmem_complete_blocking`) reports a `Failed` module that nothing refused, which is the ancestor ([error cascade §3](step9-error-cascade.md#3-batch-propagation)). `main.rs` exits 1 at `startup?` before `trampoline`, `run_tests` or `link_by_name` | Holds |
| REPL startup | The same wait. The failed load's record makes the ancestor stand failed and locks the session ([REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock), *Startup*) | Holds |
| REPL code turn, `/mod`, reload | Each waits on its own target only. `wait_execution_ready` waits for loads in flight but refuses only a failed **cached** load, so an expression turn would run after a fresh ancestor failed. A definition turn, a `/mod` load and a rebuild would succeed and leave a `Failed` module the failed set does not account for | Does not hold: the settle below |

**The settle.** One step, before the attempt goes on:

1. wait until no load is in flight. This is `wait_execution_ready`'s wait,
   whose termination argument already covers the eval thread: its own module
   never leaves a terminal pool, so no load waits on it;
2. find the modules standing `Failed` that were not `Failed` at the route's
   reference point. Each route already holds that set: `held` in the eval
   loop and in `load_module_by_reference`, `failed_before` in
   `reload_module`.

The settle reads the scheduler after every load has ended, so it judges
settled state ([Principle 26](../arch/principles/26-record-from-settled-state.md)).
Every module a route loads lies on one of its waits, except an ancestor and
what only an ancestor waits on. A failure on a wait fails the attempt there,
before the settle. So what the settle finds is ancestors and their
dependencies.

**What follows is the route's** (spec §8.5.4 edge 5; REPL §14.2 step 4,
§14.5; S127-Q3):

| Route | Settle site | On a finding |
|---|---|---|
| Code turn: an expression, definition or structural turn, reaching a module by `import`, `export`, a qualified reference or a macro head | The eval thread's dependency wait, after its target is ready (`register_dep_for_eval`) | Refuse the turn with edge 5's chained diagnostic, discard what it loaded (below), record nothing. The session stays unlocked |
| `/mod`, the test child's load | `load_module_by_reference`, after its target wait | The failed load's record: the ancestor stands failed, its file is named and the session locks (REPL §14.5, the `/mod` trigger) |
| Reload | `reload_module`, after the rebuilt module's own outcome | The save route below: reported, not locked |

#### The code turn: refused as that input only

- **Site: the wait, not the end of the turn.** A turn writes live state that
  names a module it loaded before it ends: Pass 0 installs an `import` or
  `export` into the live table, and a macro checkpoint publishes
  ([s117 §1.1.2](s117-conformance-recovery.md)). Settling where the turn's
  wait returns refuses the reference before any such write names the failing
  subtree. Every load a code turn starts reaches that wait: Pass 0's peel,
  a qualified reference's gap and a macro head each return their dependency
  to the eval loop, which waits on it, and step 5's ancestor loads start
  inside that drive call. The turn's start is its first reference point:
  reloads run between turns, and an earlier turn's waits settled before it
  ended. Under `/time` and `/mem` the settle is part of
  the window, as the wait already is.
- **Discard.** A refused code turn unloads (§2.6) every module registered
  since the last passing settle, deepest first. Nothing published or
  installed names those modules, so nothing dangles. The set holds the
  failed ancestor, any loaded child of it, which SM-1 forbids from keeping
  a table without its parent, and any module that reaches either. Taking
  the whole set, not only the failed modules, leaves the session holding no
  table, watch or scheduler entry the refused input created, which is what
  "as if the input had not happened" requires. A retry compiles them again
  or restores them from the cache.
- **The requested module's own failure** takes the same discard: the wait
  fails instead of the settle, and the set since the last passing settle is
  unloaded the same way. This replaces, for a code turn, the failed load's
  record's reset and purge
  ([REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock)), which kept
  a compiled dependency of the failed module loaded. `/mod` and startup keep
  that record.
- **A module already held as failed** is refused at step 1 by its recorded
  error and registers nothing, so there is nothing to discard.
- **What stays.** A form an earlier settle passed keeps what it wrote. A
  multi-form line is evaluated as a sequence of single forms when the
  agent does not take it
  ([REPL §17](../../repl/spec/17-embedded-agent.md), the form-count
  classifier), so each form is its own input and this is exact for it.
- **A `begin` is refused per form** (spec §8.5.4 edge 5, §5.13.2; ruled
  by `design`(int) 2026-12-08, restated whole after the fifth review). A
  `begin` holds no module-phase declaration (§5.13.2 refuses one).

  **Terms.** A *member* is a form written directly in the `begin`. A *form*
  is a top-level form the turn processes: a member, or a top-level form a
  macro call's output holds, at any depth of nested calls and nested
  `begin`s (§9.6 makes emitted forms top-level forms). Every form carries
  its *origin*: its member, which for an emitted form is the written call
  that began its expansion, and the macro-head modules the expansion used
  ([int §7.6.2](int.md#762-lookup-dependencies)). Publication reads the
  origin, so a generated definition is recorded as generated, §9.6.1's
  guard sees its call, persistence writes the member as one authored entry
  ([s125 §4.2](s125-binary-clean.md);
  `a_begin_macro_member_is_its_own_entry`), and the edges are published.
  The innermost emitting call is not recorded: §9.6.1 and persistence both
  key on the authored entry, which is the member, and nothing reads a
  nested call (confirmed against the wave 3 build, 2026-12-08).
  `(wrap-def g (p.c/f))`, which emits `(defn g [] (p.c/f))`, therefore
  refuses the cluster under the refusal rule below: the refused form is a
  definition.

  **The walk** is §2.7's, the one every mode uses, with the in-place gap
  policy. It visits the forms in source order, depth first:
  when a call expands, its output's forms are walked, in order, before the
  next form after the call. Each form takes three steps, and the walk moves
  to the next form only after the last:
  1. **Expand** it. A call is replaced by its output, which the walk then
     enters. A qualified macro head whose module is not loaded starts a
     load, and the walk waits for it and settles (macro resolution stops
     at it, `src/process_form/macro_resolution.rs`).
  2. **Discover** its loads, once it is fully expanded and is not a call:
     every module its qualified symbols name, in any position, types
     included, through the drive, then wait and settle. The enumeration is
     the attempt failure exit's
     ([REPL lifecycle §1.2.1](repl-lifecycle.md#121-failure-dependencies),
     *Qualified symbols*): through the alias carrier, quoted data shielded
     by `quote_head`. Qualified spellings always name their module (spec
     §8.6.1), and resolution still reads the loaded tables by key, so this
     derives no identity ([Principle 24](../arch/principles/24-resolve-once.md)).
  3. **Checkpoint** it, if it is a `defmacro`, written or generated
     (§9.12.1). Its compile checks its clauses before it publishes, so a
     load its clauses need is found there, and it publishes nothing when
     refused.

  So nothing publishes until every earlier form has expanded and
  discovered its loads: `(begin :p.c/T 1 (defmacro later …))` with `p`
  failing refuses the annotation before `later` is expanded. A macro is
  visible only from the form after its checkpoint (§9.3.4): in
  `(begin (primitives/add-i64 (m) 1) (make-m))`, `(m)` expands while `m`
  is not a macro and is never expanded again.

  **Waiting is in place.** A wait in steps 1 or 2 suspends the walk where it
  stands. Whether the eval thread blocks there or unwinds and resumes is
  `dev`'s choice; the resumed walk must equal one that blocked:
  - the state kept is the whole walk: the completed forms with their
    origins, and the current form's partial expansion at every depth,
    including output of a call nested inside another call's output;
  - no call whose output the state holds is invoked again, and a second or
    later gap resumes the latest state, losing no output produced since the
    first.

  Blocking in place satisfies both by construction and is preferred where
  no table guard or check-state lock is held across the wait (the settle's
  precondition).

  Inside one form, the output of calls in expression positions is the
  exception (§2.7, *Re-running expression calls*). A `begin` blocks, so it
  keeps that output too, but nothing observable depends on keeping it.

  **A refusal** in any step ends the walk. Let `k` be the member that holds
  the refused form. Members after `k`, and forms of `k` after the refused
  one, are not processed. Which rule applies depends on the refused form:
  - **A definition, written or emitted at any depth:** the cluster is
    refused, and no non-macro definition of the `begin` publishes
    (§5.13.2's atomicity, which edge 5 keeps). No expression runs.
  - **An expression, written or emitted, or a call whose head or arguments
    were refused before it produced output:** member `k` is refused whole,
    including any definition it emitted. The definitions of members before
    `k` form the cluster, which publishes atomically, then their
    expressions run in source order, then `k`'s refusal is reported. So
    `(begin (defmacro seven …) (defn h [] 1) (seven) (p.c/f))` with `p`
    failing keeps `seven` and `h`, shows 7 and refuses `(p.c/f)`; and
    `(begin (defn h [] 1) (make-g))`, where `make-g` emits `(inner)` and
    `inner` emits `(defn g [] (p.c/f))`, refuses the cluster, because the
    refused form is a definition however deep it was emitted.
  - **A `defmacro`'s checkpoint:** that macro publishes nothing; it is
    refused as a definition is, under §9.12.1, and earlier checkpoints stay.

  In every case the checkpoints of forms before the refused one stay, and
  the discard unloads only what was registered since the last passing
  settle.

  **A refusal found after the walk** takes the same rule, by the refused
  form's position in the walk: the cluster's check and each expression's
  check are prepared, unpublished, before anything non-macro publishes, so
  the first refused form is known first; a checkpoint after it is
  withdrawn, and such a refusal discards no load
  ([S130 band §11](s130-src-defects.md#11-a-begin-stops-at-its-first-failed-member-ruling-8)).

  **Without a refusal**, the walk ends; the cluster of every definition is
  checked, compiled and published atomically; then each expression runs in
  source order as its own unit. The answer is the last expression's.
  Publishing definitions before an expression written ahead of them is not
  observable: a non-macro definition has no effect at run time, every
  expression has been prepared against the cluster before it publishes,
  expressions keep their order, and expansion, which can run code, stays in
  source order.

  **After the walk, nothing loads.** Discovery has driven every module the
  forms name, so the cluster's check and each expression's check meet no
  new load. A load met there is a discovery defect: in the cluster's check
  it refuses the cluster, which is safe because nothing has published; in
  an expression's check after publication it refuses that expression.

  **The space this closes:** expansion before or after a checkpoint, at any
  nesting depth, through any number of gaps; loads found by expansion, by
  discovery, by a checkpoint's compile or not at all; refusal of a
  definition, an expression, a call or a checkpoint, written or emitted.

  **No spec question.** §9.3.4 holds by the source-ordered walk; §5.13.2 by
  the atomic cluster; edge 5 by refusing member `k` and keeping what
  members before it produced; edge 1 already makes a qualified type in an
  annotation a load, so finding it in discovery changes no outcome the spec
  defines. Two consequences follow from those rules, for the user's
  information: an expression written before a refused definition does not
  run, and nothing after the refused form is processed.

  **What can be carried instead.** If the walk's full resumption costs more
  than this sprint holds, the part to carry is resumption at depth: the
  nested-call gap and the repeated gap. Their cells stay red, and the
  generated-definition identity at depth is unmet until then. Per-form
  discovery before the next form, and the refusal rule, are cheap and are
  not carried.
  - **Falsifiers:** `begin_successful_definition_survives_later_refusal`
    with `h` absent; `begin_refusal_is_per_form` with `g` published or
    `seven` absent; `(begin :p.c/T 1 (defmacro later …))` publishing
    `later`; `(begin (defn h [] 1) :p.c/T 1 (defn g [] 2))` publishing
    `g`; the `make-g` → `inner` chain publishing `h` or invoking `inner`
    twice when the load succeeds; a second gap losing output produced
    after the first; `(m)` in the `make-m` example expanding as a macro; a
    generated definition that a later written one redefines without
    §9.6.1's refusal.
- **Grade:** measured, by condition 52's code-turn cells. **Falsifiers:** a
  code turn that installs or publishes while a module it loaded stands
  newly `Failed`; after a refused code turn, a table, watcher mapping or
  scheduler entry the turn created, or a locked session.

#### `/mod`: the lock stays

`/mod` and the test child's load run the failed load's record over what the
settle finds, as they do over a failure on their wait: the ancestor stands
failed, its file is named, and the session locks.

- **`/mod` does not switch** (REPL §3.9). A load that meets a failed
  ancestor is a failed load: spec §8.5.4 edge 5 fails the referencing form
  when an indirectly loaded parent fails, even though the target compiled.
  So `/mod` reports the ancestor's chained failure, leaves the active
  module unchanged and locks, as for any failed `/mod` load. The
  ancestor's compiling save releases the lock. (Decided 2026-12-08 against
  the wave 3 build, which switched; `qa`'s cell follows §3.9.)
- **The target is unloaded with its failed parent.** The failed load's
  record purges the ancestor's never-compiled table, and it also unloads
  (§2.6) each module the load registered in a failed ancestor's subtree,
  the compiled target included, as the save route does. No child keeps a
  table under a purged parent, so §2.2's census needs no exception. The
  ancestor stands failed with its file watched; a later `/mod p.c` after
  its fix loads the target again. A module held as an
ancestor failure that `/mod` reaches is refused at step 1 and recorded the
same way, so it moves to the failed set. **Falsifier:** after `/mod`, an
unlocked session while the scheduler holds a `Failed` module that neither
set nor a waiting chain accounts for.

#### The save route: reported, not locked

A reload's attempt of module `X` can newly leave `Failed` two kinds of
module. Those `X` reaches over the attempt's dependency edges, its waits and
dependency refusals, are what `X` failed against, and they are classified
as today. Those it does not reach are **ancestor failures**: exactly what
the settle finds when `X` itself rebuilt, and separated by the same
criterion when `X` failed. The criterion reads recorded edges, so the split
does not depend on the order the loads finished in.

- **`X` rebuilt, refused by the settle.** `X` has published by then; a
  worker cannot hold its publication for every load to end, because §2.4's
  example would then deadlock (`P` imports `z`, and `z`'s rebuild waits for
  `P`). So `reload_module` runs the rebuild prologue again
  ([session transaction §7.3.1](session-transaction.md#731-the-whole-file-rebuild)):
  the published generation's owners go to the retention pool and its names
  stop resolving, so its definitions are unavailable as REPL §14.5 requires.
  The scheduler holds `X` `Failed` with an ancestor refusal naming the
  ancestor. `X` notifies `[errors: <file>]` with edge 5's chained diagnostic,
  which names the ancestor and its error.
- **`X` failed for another cause.** `X` stands failed or waits as today and
  the session locks; the ancestor failures found beside it are still
  classified as below.
- **The ancestor failures** join the session's ancestor-failure set, not the
  failed set
  ([REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock), *State*).
  Each is purged as a never-compiled table is and keeps its watcher mapping,
  so its own save attempts it again. Each module the attempt newly
  registered in an ancestor failure's subtree is unloaded (§2.6), so no
  child keeps a table under a purged parent.
- **`X`'s dependents** wait on `X` through the executor's waiting rule. A
  waiting chain may now end at an ancestor failure.
- **No lock.** The failed set is unchanged, so the session stays unlocked.
  Admission refuses a code turn that reaches `X`, a module waiting on it or
  an ancestor failure, and admits every other
  ([REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock), *Turn
  admission*).
- **Release.** `X`'s failure dependencies hold the child it asked for, whose
  derived ancestors selection reads (§5), so the ancestor's compiling save
  rebuilds `X`, then its dependents. A save of `X` that drops the reference
  rebuilds it, and the ancestor failure that nothing now reaches is
  unloaded.
- **Cache.** The cache writer may have written `X`'s refused generation
  before the refusal. Its record names the child, and the cache closure
  reads the child's derived ancestors (§5), so a restart restores it only
  once the ancestor's entry validates. **Falsifier:** a restart that
  restores `X` while the ancestor still fails.
- **Grade:** measured, by condition 52's save cells. **Falsifiers:** after
  the save, `X`'s definitions callable, a module of `X`'s subtree or the
  ancestor's subtree holding a table under a purged parent, or a locked
  session; a save that newly loads a failing module `X` imports, rather
  than an ancestor, that does not lock (the control).

**The consequence is visible**, and the user ruled it (Q-B, 2026-12-05;
the routes, S127-Q3, 2026-12-07). A reference to `p.c` from a program that
never loaded `p` compiles `p` and its declared children. A typecheck
failure in `p` is reported in a program that uses nothing of `p` and fails
a batch build. In the REPL it refuses the turn, locks after `/mod`, and
fails a save's rebuild without locking. In the corpus every dotted module's
parent is loaded anyway (§4.2).

### 2.4 Cycles

- No ancestor load is a wait, so step 5 adds nothing to the wait graph, the
  static closure, the completion graph or the publication check.
- The settle is no edge either. It runs on the eval thread, where the
  turn's dependency wait, `load_module_by_reference` or `reload_module`
  returns, and waits on loads that never wait on the eval thread's module.
- `(mod name)`'s drive of a child that another route already loaded or has
  in flight still joins the child's completion. That is *Route
  independence* rule 1, unchanged. The parent's wait on its child is the
  only edge a declaration contributes, and it was already in the completion
  graph.
- **Example from the review** (§2.1): `P` imports `z`, and `z` writes
  `(P.c/f)`. `P` is registered before it reaches its import of `z`, so its
  table already holds `c`. `z`'s drive of `P.c` finds `P`'s table at step
  5, and loads `P.c` without a wait on `P`. No `z -> P` edge forms. At the
  REPL, with `z` as the eval module, the settle waits for `P`, which waits
  only on `z`'s declaration readiness, and the eval module always has it.
- **Falsifier:** that program, under `--run` and in the REPL, reports a
  circular dependency or hangs, or `CRANELISP_SCHEDULER_TRACE` shows a wait
  on `P` recorded by `z`.
- **Ancestors stay out of the publication check and the completion graph**
  for this section to hold. The binary derives them for selection and the
  cache closure only (§5).

### 2.5 A child whose declaration a save removes

Row SM-1 item 2 holds at every answer, not only at load (REPL §14.2 step 3,
spec §8.1.1). When a parent's saved source no longer declares a loaded
child, the child stops being a module, as it would be at a restart from the
saved files. The session **retires** it.

**When: the plan's declaration phase.** The reload executor
([REPL lifecycle §1.2](repl-lifecycle.md#12-poll-and-reload), *One
executor*) establishes the saved declarations of its roots before it
rebuilds any member:

1. It reads and parses each root's saved file once. The root's rebuild
   consumes that text and does not read the file again, so the recorded
   source state names the text the plan used. The carrier is one
   saved-text value per root (read result, recorded state, parse result),
   made in this phase and moved into the root's attempt
   ([S130 band §2](s130-src-defects.md#2-one-text-per-plan-root-l-1)).
   **Not built** (checked 2026-12-13; L-1, condition 65):
   `retire_undeclared_children` reads each root's file for its `mod` list,
   and the rebuild reads the file again in `read_saved_source`, which also
   records the source state. A save that lands between the two reads can
   make the `mod` list and the rebuilt body come from different texts.
2. For each root, it writes the saved `mod` and `mod-` list onto the root's
   live table, SM-1 item 1's carrier. A `mod` that became `mod-` is visible
   to every later reader at once.
3. It retires every loaded module in the subtree of a child that the saved
   list no longer names. A root whose file cannot be read or parsed
   establishes no list, so every loaded module in its proper subtree is
   retired: its children's standing is unknown, and SM-1 item 2 fails it
   closed. The root's own rebuild then fails at the read or parse, as today.

The phase runs first because plan order comes from pre-plan edges, and an
ancestor is not an ordering edge (§5). A member that reads a root's
declarations can be rebuilt before the root. With every root's list in
place before any rebuild, it reads the saved list whatever the order.

**What retirement does.** It unloads each retired module, deepest first
(§2.6). A retired module is not a module, so nothing of it stands failed. A
lock it alone held releases when the plan ends (REPL §14.5). The cache entry
on disk stays: step 5 runs before step 7, so a later load reaches it only
through a declaring parent.

**After retirement.**

- The drive finds no table for the path, so step 2 cannot answer it ready.
  Step 5 refuses it while the parent does not declare it.
- `(p.c/f)` in a later turn is refused as a path that is no module (§2.1).
  Nothing registers.
- A save of the retired child's own file is a file the session has not
  loaded (REPL §14.1) and does nothing.
- A save that restores the declaration loads the child again through the
  parent's `(mod c)`, as at a restart.

**The active module** (REPL §14.2). The plan's outcome names the modules it
retired. When the REPL's current module is among them, because its own
declaration or an ancestor's went, the REPL makes the entry module current
and prints a warning that names the retired module and the entry module.
When the retired module is the entry itself, the destination is `user`
(below).
The warning follows the plan's notifications and precedes the next prompt;
its wording is `dev`'s.

- The switch is applied wherever a plan's notifications are printed: the
  watcher poll, the pre-turn poll and a `/sh` turn's own save
  ([REPL lifecycle §1.2](repl-lifecycle.md#12-poll-and-reload)). The pre-turn
  poll runs before the turn reads its module, so a turn admitted after an
  idle save already runs in the entry module.
- **A retired dotted entry hands the prompt to `user`** (REPL §14.2). The
  entry is retired like any other module. When it was the current module,
  the destination is `user`, not the entry, and the REPL prints a
  diagnostic naming the retired entry and `user`. `user` is reached in
  this order:
  1. **Loaded:** the session holds a table for `user`. Switch to it, as
     `/mod` step 2 does, whatever its standing; admission governs its turns
     (REPL lifecycle §1.3.1).
  2. **File-backed:** module-file resolution finds `user.cl`. Load it as
     `/mod`'s step 4 does, through the drive and the eval thread's wait, and
     switch. A load that fails runs the failed load's record, as `/mod`'s
     does, and locks; the switch still happens, onto the empty table that
     startup recovery's step 3 gives a failed entry
     ([REPL lifecycle §1.3.1](repl-lifecycle.md#131-session-lock),
     *Startup*), so the prompt has a module whose own save releases it.
  3. **Absent:** create an empty `user`, below.

  **Creating the empty `user`.** This is the only site that creates a
  module that names no loaded or file-backed source (REPL §14.2, §3.9).
  It uses the registration that startup recovery uses for an entry that
  did not compile, not a blank table insert (§2.2's census):
  - register `user` with empty source as an increment, which installs its
    table and session environment. The empty source declares no opt-out,
    so the implicit prelude import applies (spec §8.8.1);
  - give it the backing path that module-file resolution names for `user`,
    the project root's `user.cl`, recorded absent
    ([REPL lifecycle §1.2](repl-lifecycle.md#12-poll-and-reload), *Absent
    is a recorded state*). A first definition writes that file, as for an
    entry whose file does not exist (REPL §15.1), and a file created there
    first is loaded, not overwritten;
  - wait for its in-memory outcome and then its terminal pool, so `user` is
    eval-owned before the next prompt, as recovery waits for the entry;
  - make it current, then print the diagnostic.

  `user` is single-segment, so step 5 does not apply and §2.2's falsifier
  is not met. `/mod user` still never creates it (REPL §3.9): `/mod`'s
  flow has no create step, and the fallback calls the registration
  directly, not through `/mod`.
- **Bare `/mod` after the entry is retired** names the entry's path, which
  step 5 now refuses as no module. `/mod` reports it and leaves the current
  module unchanged (§2.1), as for any name that is no module.
- **Falsifiers:** after a save that retires the current module, a prompt or
  code turn in the retired module, or no warning; after a save that keeps
  the declaration, a switch (the control); a `user` module created by any
  other event, including `/mod user` and a dotted-entry start.

**Dependents.** Each module that reaches a retired module over reload edges,
and is not already a later member of the plan, joins the plan's follow-on
roots. That is the set the order check already feeds (REPL lifecycle §1.2,
*Order check*).

- Its rebuild reaches the retired path through the drive. Step 5 refuses it,
  so it fails as a restart from the saved files fails it. It locks the
  session as a dependent's failure does, naming its own file (REPL §14.2
  step 4, §14.5).
- Its failure dependencies hold the retired module, whose ancestors
  selection reads (§5). The save that restores the declaration therefore
  selects it again.
- A REPL module whose file is missing is rebuilt from the session's own text (S130;
  REPL lifecycle §1.2, *Reload set*).

The follow-on is the one route for retirement's dependents. It does not
wait for row AC-1, which this design is built ahead of, and it reaches a
dependent that holds only a callee edge to the child.

**Grade.** Measured. `qa`'s cells allocate it, and these are leads:

- `arch`'s falsifier: `p` declares `(mod c)`, a turn evaluates `(p.c/f)`, a
  save of `p.cl` removes the declaration, and `(p.c/f)` still evaluates.
  The control is a save that keeps the declaration, after which it
  evaluates.
- A file module that calls `p.c/f` fails on that save and names its own
  file. A save that restores the declaration rebuilds both.
- A save of `p.cl` that does not parse leaves no table under `p`.

The `dev` unit is the retirement selection as a pure step: from the loaded
paths, the root and its saved list or none, it returns the retired set.
Without the declaration phase, a planted plan whose reader sorts before its
root reads the old list.
**Falsifiers:** the census falsifier of §2.2; a member of a plan that reads
a root's pre-save declaration list.

### 2.6 Unloading a module

One session operation removes a loaded module from the session. Its callers
are retirement (§2.5), a refused code turn's discard (§2.3) and the save
route's unloading of a purged ancestor's subtree and of an ancestor failure
nothing reaches any longer (§2.3).

For each module, deepest first:

- it waits for the module's in-flight pass to settle, as `reload_module`
  does. After a settle nothing is in flight, and the wait returns at once;
- it displaces the module's generation, as the whole-file rebuild's prologue
  does ([session transaction §7.3.1](session-transaction.md#731-the-whole-file-rebuild)).
  The compiled owners go to the retention pool, the slots are no longer
  reachable by name, and introspection no longer shows the module;
- it removes the table, the scheduler entry, membership of the failed set
  and of the ancestor-failure set, the session's failure-dependency record,
  the file-to-module mapping and the recorded source state.

Deepest first keeps SM-1's condition at every step: no child outlives its
parent's table. No live name of an unloaded module survives its caller: a
retired module's dependents are rebuilt, fail or wait in the same plan, and
each runs the rebuild prologue (§2.5); a refused turn's modules were
registered after the last passing settle, so nothing the turn wrote names
them; and a purged ancestor's subtree was registered by the refused attempt,
whose generation the save route displaces. One operation keeps one answer to
"what does removing a module remove"
([Principle 07](../arch/principles/07-single-source-of-truth.md)).
**Falsifier:** once the plan or turn ends, a live table, import binding or
published owner that names an unloaded module.

### 2.7 One walk of a form and its calls' output

Spec §9.6 makes a call's output top-level forms, and §9.3.4 with §9.12.1
makes a generated `defmacro` available to the forms after it. Every mode
needs the same answer, so one walk produces it for every written form: a
file's top-level form under `--run`, `--link`, a load or a rebuild; a REPL
turn's bare form; and a `begin` member. The walk is
`src/process_form/form_walk.rs`. It replaced the two paths that the S127
wave 3 build had: the `begin` walk and a bare-call splice
(`splice_call_output`). The splice took only an all-definition output that
held a `defmacro`, so mixed or nested output expanded whole on the bare
path, with the checkpoint after the forms that needed it (`qa` §19.15
case (a)). That was the same work done on two paths
([Principle 11](../arch/principles/11-single-pipeline-mode-parameters.md);
FIXME 0939). §2.3's `begin` rules are this walk's refusal and publication
rules for a REPL turn.

**The walk state is a work list**, not a call stack. It holds two kinds of
item, in source order:
- a *form*, carrying its origin: its written form and, for an emitted form,
  the expansion it came from (`OriginatedForm` with its `Expansion`);
- an *entry end*, marking where one call's output ends.

The walk takes the front item. A form takes §2.3's three steps: expand,
discover, checkpoint. Expansion at a top-level position replaces one call
by its output, one call at a time. The walk pushes the output's forms back
onto the front of the list, followed by the call's entry end, and then
continues. Calls in expression positions inside a form still expand
recursively, as they do now (int §6.8). They produce no top-level forms.

Successive and nested splices are therefore iterative. A splice costs the
size of its output. Nothing clones the rest of the list, and no frame stays
on the stack for each spliced sibling. This answers review finding 3 on
2026-12-08: quadratic copying and unbounded recursion over sibling calls.

**One gap rule, two policies.** A gap in step 1 or 2 hands the list to the
caller's policy, as `drive_load` takes its `Asker`:
- **in place:** a REPL `begin` (`begin_split::walk_begin`). The compile
  thread drives the load, waits, settles and continues the same list;
- **yield:** every other form, a bare REPL turn's included. The cluster
  pass returns the list as the continuation, and the driver resumes it
  after the wait. For a bare turn, the driver is the eval thread, as
  before.

The bare turn does not need to wait in place. The list is the whole state,
so a yielded walk resumes exactly as a blocked one would (§2.3). The split
is the built one, confirmed 2026-12-08.

The list is the whole state in both. No call whose output is already in the
list is invoked again, so resumption equals blocking (§2.3, *Waiting is in
place*). The current `pending` expansion and `resumed_call_output` become an
ordinary list state.

**Re-running expression calls** (reconciled 2026-12-08, review of the
walk). What the list holds is never re-run: the written forms, each spliced
top-level output and each entry's state. A form's expression-position
expansion is not in the list. A yield in the middle of it discards the
partial output and expands the form again after the wait. In
`(primitives/add-i64 (first) (q/mac))` with `q` unloaded, `first` therefore
runs twice under yield and once in a `begin`.

That is not observable. A macro body performs no IO and returns a `Sexp`
(spec §9.2.5), so a call with the same input and the same macro table
produces the same output. Auto-gensym names (§9.8.1) can differ between
the two runs, but only the second run's output is kept, and no form
compares names across them. The macro table is the same at the retry:
- the wait loads only a module the walking module does not yet have;
- the cycle gate keeps that load from depending on the walking module;
- no other turn or rebuild of a loaded module is admitted while the walk
  is open (REPL lifecycle §1.3.1, *Turn admission*).

The cost is re-running at most one prefix per distinct module the form
waits on. Spec §9 does not require expansion to run exactly once. It
requires a fixed point (§9.3.3) and no IO, so there is no spec question.

**Falsifier:** a retried form whose expansion differs from the one-pass
expansion apart from gensym names, or a macro definition replaced between
a yield and its retry.

**Origin is decided once.** An emitted form carries its written form and
the outermost call's `Expansion` (§2.3, *Terms*). The entry end carries
that `Expansion` and settles it.

**Checkpoints are never held, and §9.6.1 is decided once.** The current
paths decide a re-entry's shrinkage from the keys of the output's direct
forms. When those keys are incomplete, they hold the checkpoints until the
end. Holding is the defect in review finding 1. The redefined `factory`
emits `a = 33` and then `(mk-f)`, and `mk-f` emits `f`. Because the
checkpoint of `a` is held, `f` expands against the old `a`, and the entry
then passes, so `(f)` is 11 while `(a)` is 33. Direct keys cannot decide
shrinkage before a nested call expands, and a nested call can need an
earlier checkpoint. So the order is:

1. **Entering a call** takes its position, the live entry's position when
   it re-enters one. When the output's forms are all definitions, it holds
   no call, so its key set is already complete and §9.6.1's guard runs
   here, before anything publishes. That is the current `decided` case,
   kept.
2. **A checkpoint publishes when it is reached**, through the ordinary
   path, so the forms after it expand against it (§9.3.4). It is never
   held.
3. **At the entry end**, the key set is complete, nested calls included,
   and the guard runs if it has not already run. If it passes, the entry
   owns the set. If it shrinks, the re-entry is refused. Its non-macro
   definitions have not published, because they publish with the cluster.
   What happens to the macros it has already checkpointed waits on the
   user's ruling below.
4. **A refusal before the entry end** ends the walk under §2.3. §9.12.1
   keeps the checkpoints that succeeded. The entry owns its previous key
   set joined with the names it checkpointed, so a refusal never shrinks
   an entry's key set.

**Awaiting a user ruling: the macros of a refused shrinking re-entry.** A
shrink can be found only at the entry end, after the checkpoints before it
have published. §9.6.1 requires the live definitions to stay unchanged.
§9.12.1 says a published checkpoint is not undone by a later failure. The
binary cannot honour §9.6.1 for macros without undoing them, and undoing
needs two things:
- an operation in `cranelisp-types` that withdraws a macro family, which
  is an inter-crate public-API change for `arch`;
- a restore that recompiles the old `defmacro`, because a redefinition
  reuses the symbol's slots and so a copy of the old record restores
  nothing.

The recommended ruling, (B), needs neither. The options are put to the user
in [§7](#7-returns-and-handoffs).

The design stated earlier on 2026-12-08 kept an undo log at this point, with
provisional checkpoints replayed on refusal. It is withdrawn. Measurement
falsified it inside the design window: `dev` found no withdrawal operation
and no restorable copy.

- **Case (b) is settled** (`qa` §19.15). Because checkpoints are never held,
  the later forms of a shrinking output expand against the new macros.
  When the output expands without a refusal, the diagnostic reported is
  §9.6.1's. When a form's own refusal comes first, that diagnostic is
  reported instead, because the shrinkage is still undecided. An
  all-definition output is still decided at entry (step 1).

**Consumers.** The walk ends in one of two consumers, and the walk does not
know which:
- the REPL turn's partition (`partition_expanded`): §2.3's cluster, then
  the expressions;
- the module cluster: a file's forms join its one cluster, as now.

**As built (`dev`, 2026-12-08).** Deleted:
- the bare-call splice and its flag: `splice_call_output`,
  `RegularFormResult::Spliced`, `ExpandOutcome::Splits`, `splits_at_output`
  and `output_checkpoints_before_a_later_form`;
- Pass 2's clone-and-recurse;
- the held checkpoints: `holds` and `staged`;
- `pending_call_output` and `resumed_call_output`;
- the per-form drivers: `process_regular_form`, `process_expanded_form`,
  `process_literal_begin`, `process_begin_members` and `pass2_checkpoint`.

The decomposition ([Principle 06](../arch/principles/06-complexity-has-a-budget.md);
review finding 4) is three modules under `src/process_form/`:
- `form_walk.rs` holds the work list, the step loop, the gap policy, the
  checkpoint step and `build_walked_form`. `build_walked_form` builds one
  fully expanded form and re-anchors its errors;
- `entry.rs` holds a call's entry: `enter`, `settle` and `own_refused`,
  which are position, the guard and ownership (steps 1 to 4);
- `begin_split.rs` holds the in-place policy, `walk_begin`,
  `partition_expanded` and `RefusalKind`.

**Cost on the ordinary path.** No extra traversal. Today a top-level call
expands its output recursively in one call. The walk expands the same
nodes once each, one top-level call at a time, and adds one list push per
emitted form and one entry end per call. Under the yield policy,
discovery is the gap, as now. The removed suffix clone makes a file of `n`
sibling calls linear where the splice was quadratic.

**Measure** inside the build's change-set, single-shot, wall time, with
statistics off ([Assurance](../../AGENTS.md#assurance--how-we-know-something-holds)):
- `--run` of the exemplar, and a startup that loads the default prelude,
  before and after. A change beyond noise, a few per cent, is a finding;
- a generated module of `n` sibling calls to one macro whose output is an
  empty `(begin)`. A module has 1,024 GOT slots and a `factory` call takes
  at least two, so the fixture defines nothing. `(begin 1)` could not be
  used, because a file refuses a second top-level expression ("illegal
  redefinition of `__expr`"). **Measured by `dev` on 2026-12-08:** between
  `n` = 16,000 and 64,000 the time ratio was 4.2, which is linear, not 16,
  and the stack was not exhausted.

- **Grade:** structural for one path: the splice and the hold no longer
  exist to diverge. Measured for the order, by the cells in §7.
  **Falsifiers:**
  - any of `qa` §19.15's case (a) cells red under `--run`, `--link` or the
    REPL;
  - review finding 1's fixture with `(f)` not 33;
  - a retried form whose expansion differs from one pass, gensyms aside;
  - its shrinking twin (the redefined `factory` emits `a = 33` and
    `(mk-g)`) not refused, or `f` absent after the refusal. What `(a)`
    yields follows the ruling: 33 under (B), 11 under (A);
  - the 64,000-call module exhausting the stack or scaling quadratically.

## 3. The definition/export gate (condition 48)

### 3.1 Placement

Spec §8.6.4's restriction is one predicate over one module `M`. For a local
name `f`, `M` holds a definition whose canonical name is `M/f`, under any
visibility. It also holds a public exposure under `f` whose terminal is
another declaration. Terminal identity is compared after chains are followed
(§8.6.4, *Terminal identity*). An export whose terminal is `M`'s own
definition is therefore not refused.

The predicate is evaluated at the two int writers that can complete the
pair. These are the routes that already validate a whole candidate batch for
the export-closure gate, before any mutation
([int §6.7](int.md#67-public-candidate-exposure--the-export-closure-gate)):

| Writer | Compares |
|---|---|
| Export installation (`install_exports`, Pass 0, a live write) | each new public foreign exposure against `M`'s live definitions |
| Publication: the final cluster check and a macro checkpoint (`commit_staging_to_live` and the prepared publication) | each staged definition against `M`'s live and staged public foreign exposures |

- **Order independence.** Whichever form comes second, its writer sees the
  first. In a file, exports install in Pass 0, so publication refuses.
  Across REPL inputs, the later input's writer refuses. This answers wrong
  implementation 4 of condition 48.
- **Macro-generated definitions** reach publication like any other, so they
  are covered.
- **Location.** The refusal is a compile error of `M`, at the span of the
  form the refusing writer installs: the export spec, or the definition. It
  is never located at a reference to `M/f`. It rejects the whole batch, as
  the closure gate does. This answers wrong implementations 1 and 2.
- **One predicate, two call sites.** Both writers call one function in
  `src/imports.rs`. Neither carries its own copy.
- **Beside the overlap rule.** Row OV-1 keeps this rule separate, because it
  refuses the pair whatever the types, and keeps it here. The export writer
  also asks OV-1's typecheck predicate before it writes, and typecheck asks
  it again at the end of a cluster's inference, before publication. A batch
  refused by either rule writes nothing. Which rule a pair refused by both
  reports depends on which writer refuses first. Spec states no content for
  either diagnostic, and `qa` has put that to `spec`, so the design fixes
  none.
- **Grade:** measured, by condition 48's cells. It is not structural,
  because the table can still represent the pair, and OV-1 adds no refusal
  to `SymbolTable::expose_candidate`.

## 4. Measurements

### 4.1 Condition 48's refusals in the corpus: zero

**No module in `stdlib/`, `examples/` or `exemplar/` would be refused,
under either reading of member spellings.** Measured 2026-12-05 on the
debug binary built at 12:42 that day, in a scratch directory.

Method:

1. Every `(export …)` form in the 120 `.cl` files was extracted with
   balanced parentheses. 8 modules export, all by named entries. No glob is
   used, so the exported spellings are exact:
   - `stdlib`: `seq`, `core`, `core.trace`, `prelude`, `fn.option`,
     `fn.result`, `collections.pair`;
   - `examples/lib`: `prelude`.

   The exemplar exports nothing.
2. Each module's own bindings were listed through the binary: `/mod M`, then
   `/list`, with `CRANELISP_LIB` set to the module's library. A planted
   fixture confirmed that `/list` shows private and macro-generated
   definitions (`defn-`, and `def`'s generated pair) and constructors as
   `Type.Ctor`.
   - `seq`, `core`, both `prelude`s and `fn.option` define nothing.
   - `core.trace`, `fn.result` and `collections.pair` define only
     functions, and none of them shares a spelling with that module's
     export list.
   - None of the three defines a type or trait, so it has no derived member
     spelling.
3. `/exports` on `core.trace` and `collections.pair` confirmed each
   spelling appears once.

A module with no export cannot be refused, so the corpus count is 0 of 120.
Test fixtures under `tests/` are not part of the count. The suite run with
the gate is their census.

### 4.2 The SM-1 corpus: no refusal

Re-measured 2026-12-07 with a script over the `.cl` files, taking each
library directory and each example project as its own root:

- `stdlib/`: 66 modules, 52 dotted. Every prefix of each has a source, and
  each declares the next segment by `mod` or `mod-`.
- The example projects: 5 dotted modules, in `examples/25-modules/` and
  `examples/26-method-import/`, each declared by its parent's `mod`. This
  was re-counted on 2026-12-10 after `training` renumbered and redesigned
  the examples; the 2026-12-07 count was 7. `main.math.bridge` is declared
  by `main/math.cl`, and every other dotted module by its project's
  `main.cl`.
  `examples/lib/` and `exemplar/` have no dotted module.

So, in the corpus:

- step 5 refuses nothing;
- step 5 loads only modules that some route already loads.

Test fixtures are not counted. A fixture that writes `a/b.cl` without
`a.cl`, or without `(mod b)` in it, is refused once step 5 is built. That is
a lead for `qa`'s census before the build.

### 4.3 The startup cost of loading parents first

§4.2 counted refusals; it did not count loads. `dev` measured startup in
wave 3 (2026-12-08, debug build): the modules registered at startup rose
from 30 to 53, adding about 1 s.

- **Cause.** Step 5 registers each ancestor of a dotted module, and a
  parent completes only when every child it declares completes
  ([int §6.11](int.md#611-module-cycles-at-publication), *Route
  independence*, rule 1; `drive_submodules`). So one reference to
  `collections.vec` now compiles `collections` and every sibling it
  declares, including the `.test` children and `testing.runner`, which
  the batch gate refuses to run. Before S127 the reference loaded
  `collections.vec` alone.
- **The lever is the user's.** Whether a `mod` declaration loads its child
  eagerly decides whether rule 1 holds, and with it whether a failing
  sibling fails the program. The user is deciding it.
  - **Eager (today's rule).** The cost is the spec's consequence. Within
    int: a warm cache restores the siblings, so the cost falls on a cold
    or `--no-cache` start; no int change removes it without dropping rule
    1.
  - **Not eager.** Int drops rule 1's wait for a child no route asked for:
    a parent completes with its own cluster, and a declared child loads
    when something asks for it, through the drive. Step 5 is unchanged,
    because the parent's declaration list is written at registration. The
    startup count returns to the modules a program reaches plus their
    ancestors.
- **Not taken:** reading an ancestor's declarations without compiling it.
  Row SM-1 item 3 and spec §8.1.1 require the parent compiled, and a second
  carrier of "what did this module declare" is the shape §2.3 declines.
- **Falsifier for the measurement:** a startup on the same build and
  cache state whose registered count differs from 53, or whose added time
  is not mostly the siblings' compiles under `CRANELISP_SCHEDULER_TRACE`.

### 4.4 Generated definition chains and module capacity

`qa`'s wave 3 adequacy review (evidence delta §19.18) probed the built
binary.

**The quadratic term has not been located.** A module of sibling calls,
each emitting a macro and a function, took:

| Calls | Generated | The same forms written |
|---|---|---|
| 100 | 4.1 s | 0.4 s |
| 200 | 14.1 s | 1.0 s |

When the calls double, generated time grows 3.4 times and written time 2.5
times. The walk's splice is linear (§2.7: 4.2 times across 16,000 to 64,000
empty outputs). The written forms are superlinear too, so part of the term
is older than the walk and lies in per-checkpoint work, which both columns
share.

Inspection of what S127 added to the walk:
- `entry::settle` scans only the entry's own range of kept forms and
  staged records, so it costs the size of its output;
- `entry::own` scans every live record only for a re-entry. For a first
  entry it touches only the names the entry checkpointed;
- `entry::live_macro_call_entry` scans every live introspection record, in
  every module, once per call entry. That is `O(R)` per call and
  `O(n·R)` per file, where `R` is the number of live records.

`live_macro_call_entry` is quadratic in form, but each record visit is a
map step and a comparison. At 200 calls and a prelude of some thousands of
records, that is under a million visits, which is milliseconds and not
seconds. It is not the 10-second term. By inspection, the candidates for
that term are per-checkpoint work that grows with the module, such as a
table or generation snapshot, or a relink at each checkpoint compile, and
per-generated-definition work in recording and positions.

A mechanism asserted without a profile is not a grade
([Assurance](../../AGENTS.md#assurance--how-we-know-something-holds)), so
the term stays unattributed until a profile shows the mechanism.

- **Recommendation: an action, not a fix this sprint.** Nothing measured
  places the term in S127's walk, appendix C sets no bound, and the wave's
  outcome does not depend on it. The action carries:
  - **Owner:** `dev`(`src/`).
  - **First act:** one profile of the 200-call fixture, which may move the
    owner to `dev` of the crate the profile names.
  - **Cheap structural repair, whatever the profile shows:**
    `live_macro_call_entry` reads a per-module index from call to entry,
    not the whole map.
  - **Falsifier, at order-of-magnitude precision and single-shot:** when
    the calls double, generated time grows by at most the written ratio,
    and at 200 calls generated time is within twice written time.
- **The 1,024-definition capacity.** It is older than S127: the backend's
  `GOT_TABLE_SIZE` is fixed per module (`cranelisp-types` `pipeline.rs`).
  - **The capacity itself** is a usability finding. Spec and appendix C
    state no limit. Whether a module may be bounded, and at what size,
    goes to the user through `spec`, carried with the action above.
  - **The diagnostic** is a defect. A typed exhaustion already exists
    (`SlotMintError::Exhausted`), and typecheck maps it to a codegen
    diagnostic (`got_exhausted_error`). Even so, a file of 1,100 `defn`s
    reports a type error at its first form, so the type or the location is
    lost on the way to the report. Under `sprint`'s defect rule, `qa`
    attributes it and `test` commits the red cell: a located diagnostic
    naming the module capacity at the first definition past it, under
    `--run` and the REPL. The failing cell is the record, and it needs no
    action. Its design, including the part that needs `cranelisp-types`
    and `cranelisp-typecheck`, is
    [S130 band §5](s130-src-defects.md#5-the-module-capacity-diagnostic).

## 5. Lookup dependencies and failure records (row AC-1)

Row AC-1 makes every proper ancestor of an asked module an input to the
asker's acceptance. An ancestor outside the asker's line decides reach
(rule 1), and every ancestor decides whether the module exists (SM-1 item
2). A cached asker must lose its acceptance, and a refused or accepted one
must be recompiled, when an ancestor changes `mod` to `mod-` or back, or
drops the declaration.

**Types records the asked module; the binary derives its ancestors.** A
lookup dependency keeps one meaning for every reader: the module asked
about. One crate-private function in `src/cache/dependency_record.rs`,
beside the edge filter, gives the proper ancestors of a module, other than
the reading table's own module and filtered as every other edge is.
Ancestors are a function of the path, so nothing stores them
([Principle 07](../arch/principles/07-single-source-of-truth.md)). No
public or persisted shape changes. Row AC-1's `CACHE_SCHEMA_VERSION` step
applies for its acceptance change, not for this.

**Two readers take the ancestors, and the rest must not.**

| Int consumer | Reads the ancestors | How |
|---|---|---|
| Reload selection ([REPL lifecycle §1.2](repl-lifecycle.md#12-poll-and-reload), *Reload set*) | yes | Reachability steps from each lookup dependency and each failure dependency to its derived ancestors, so a save of an ancestor that changes a declaration selects the asker |
| The cache closure (`ModuleEdges::of_table`, [int §7.6](int.md#76-dependency-record-and-validity)) | yes | `of_table` adds the derived ancestors of the table's lookup dependencies, so a cached asker misses when an ancestor's source changes |
| Reload order | no | §2.5's declaration phase makes order irrelevant to which list a member reads |
| The publication cycle check ([int §6.11](int.md#611-module-cycles-at-publication)) and the completion graph | no | an ancestor is no dependency (spec §8.10.1; SM-1 item 3; §2.4) |

- **Where the split falls in source.** `recorded_edges` and `reload_edges`
  stay the asked modules only: the completion graph reads the first, and
  reload order and the publication cycle check read the second.
  `reload_edge_graph` in `src/session_v4/lifecycle.rs` builds one graph.
  Selection adds the ancestor step on top of it (`with_derived_ancestors`),
  and order uses the graph as it is. Checked 2026-12-12.
- **Selection over-approximates, which [REPL lifecycle
  §1.2.1](repl-lifecycle.md#121-failure-dependencies) tolerates.** An
  ancestor rebuilt because something it depends on changed still selects
  the asker, though its declarations did not change. An extra module costs
  a recompile.
- **Why not stored.** `arch`'s first delta stored ancestors in the one
  lookup set. The edge functions above cannot tell a stored ancestor from
  an asked module, so it refused an acyclic program as circular: `p.cl`
  holds `(mod c) (mod d) (import [p.c [f]])`, and `p/c.cl` defines `f` as a
  call of `p.d/g`. `p.c` would record `p`, `p` imports `p.c`, and whichever
  publishes second finds `p.c -> p -> p.c`, under `--run` and in the REPL.
  The completion graph, which also holds an edge from each parent to each
  child it declares, would have met the same cycle for every child that
  asks a module elsewhere in its parent's subtree; in `stdlib/`,
  `collections.parallel`, `collections.parallel.test` and
  `testing.runner.test`. `arch` declined storage on 2026-12-07
  ([the access rule](../arch/interfaces.md#the-access-rule-row-ac-1)).

**Who records.**

- **Successful compiles: the installer records.** `src/imports.rs` records
  each module it installs from through `SymbolTable::record_lookup_dependency`.
  That is the module `exposed_terminals` or `check_module_reachable` was
  asked about, after alias substitution. It records on the table it writes,
  in the same write as the exposures, after the batch has passed its gates.
  Typecheck records qualified references, and int records macro heads at
  publication ([int §7.6.2](int.md#762-lookup-dependencies)), unchanged. No
  producer records an ancestor.
- **Failed attempts: the failure exit records the asked modules.** A
  refused accessor publishes nothing, so no lookup dependency is recorded.
  The attempt failure exit (`fail_whole_source_attempt`,
  [REPL lifecycle §1.2.1](repl-lifecycle.md#121-failure-dependencies))
  records the attempt's dependencies, as today, and selection reads their
  ancestors through the same derivation.
  - `PrivateSubmodule::declared_in` is a proper ancestor of the refused
    module, which is an import target, an export target or a qualified
    symbol's module of the attempt. A save of the declaring module therefore
    selects the refused accessor (REPL §14.2 step 4), whichever route
    refused it: the installer, typecheck's qualified arm or macro-head
    recognition.
  - The rule reads no error. `declared_in` does not survive typecheck's
    projection of `ResolveError` into `CranelispError`, and one rule for
    every route keeps one decision.
  - It also covers §2.1's refusals and §2.5's dependents: a save that adds
    the missing `mod` selects the refused asker. An increment records
    nothing, as today.
  - **Residual:** a prefix with no source has no file the watcher maps, so
    creating that file does not by itself re-attempt the refused module. Its
    own save does.

**Grade and falsifiers.** Asserted with named falsifiers, as row AC-1
grades it; `dev`'s module tests in `src/cache/dependency_record.rs` make
the split measured at the seam: for a table that asked `p.d`, `of_table`
holds `p` and `recorded_edges` and `reload_edges` do not.

- a cached accessor that keeps its acceptance after an ancestor changes
  `mod` to `mod-` (row AC-1's, condition 49's cached cell);
- a module refused by rule 1 that a save of the declaring module, changing
  `mod-` to `mod`, leaves failed;
- the planted program above refused as circular, or its two modules forming
  one component in a reload plan.

## 6. The nesting limit on the binary's side (row NL-1)

Row NL-1 bounds nesting at 512 against the stack of the threads that run the
compile walks. The threads that run the reader, the expand loop and the AST
build, with the measurement on the main thread and the decision it forces,
are in [binary concurrency §2.11](concurrency-architecture.md#211-the-stack-a-compile-walk-runs-on-s127-defect-1067-not-in-source),
*Who runs the reader, the expand loop and the AST build*.

### 6.1 The two walks that count before the gate

The frontend's interior
([frontend §4](../frontend/frontend.md#4-the-compilation-nesting-limit),
[quasiquote fold §8](../frontend/quasiquote-fold.md#8-nesting)) makes three
assumptions about the binary. Read against `src/expander.rs`,
`src/marshal.rs` and `src/process_form.rs` on 2026-12-07:

- **One unit: confirmed.**
  - **The macro-result conversion** (`Unmarshal::read` in `src/marshal.rs`)
    recurses once for a list, a vector and each half of an annotated form,
    and iterates over a list's elements. Its recursion is the unit, from the
    result's root at level 1. It refuses a result deeper than the limit,
    before the result reaches any other walk. That bound also covers the
    walks that run on a converted result before the expand loop's re-entry:
    the qualification walk of a foreign macro's output, and the release of a
    refused partial result.
  - **The expand loop** (`expand_scoped` and the quasiquote shield
    `shield_qq`) recurses once for a list, a vector and an annotated form's
    subject. It holds an annotation verbatim and does not descend into it,
    so it needs no count there; the conversion or the reader has bounded
    the annotation already. It carries a nesting level beside its existing
    expansion `depth`, which counts expansions against spec §9.3.3's limit
    and is a different quantity. A re-expanded result takes the level of
    the call it replaces, not one more, because it stands in the call's
    place. The loop refuses a node whose level passes the limit.
  - A result at level 1 of the conversion replaces a call at level 1 or
    deeper, so the conversion never refuses a form the expand loop would
    admit.
- **Location: confirmed for both walks, with two build sites to repair.**
  - The expand loop refuses at the innermost written node on its path, else
    at the call span it already carries for nested expansions (`origin_span`,
    the user's written call). The conversion refuses at the call span it is
    given, which is the same written call. Both name a written form without
    re-anchoring.
  - **The gate's refusal on a form a macro wrote whole** carries an empty
    span. Int's build-site re-anchoring relocates it
    ([macro-route re-anchoring §2](macro-diagnostic-reanchoring.md#2-seam)),
    because §3 of that document treats an empty span as synthetic. The two
    build sites that already re-anchor are the walk's build of each form,
    `build_walked_form` (`process_form/form_walk.rs`, §2.7), and `/type`'s
    (`process_form/type_query.rs`).
  - **A build site over expansion output that does not re-anchor today.**
    The prefix that was built before a `defmacro` produced by an expansion
    no longer exists, because the walk builds each form alone (§2.7). What
    remains is `macro_clause`'s build of the clauses of a `defmacro` a macro
    wrote. It holds the authored origin form, so it routes its build error
    through the same transform, `reanchor_expansion_diagnostic`. This
    repairs every frontend error at that site, the nesting refusal
    among them. Without it, NL-1's falsifier fires: an empty span after
    re-anchoring
    ([AST builder §9.3](../frontend/ast-builder.md#93-where-a-refusal-is-located)).
  - The other build routes (regeneration's entry keys, the agent's
    validation, the index worker) build written text or discard the error.
- **Wording: confirmed, with a residual.** Each of the two walks words its
  refusal from `COMPILATION_NESTING_LIMIT`. The message names the nesting
  limit and its value, and it is a compile error located as above. It must
  not read as the existing "macro expansion depth limit" message. The text
  is `dev`'s. The residual is two texts for one limit, one in the frontend
  and one in the binary. `qa`'s cells assert the shared content, the
  limit's name and value, on a refusal from each walk. A public constructor
  in the frontend would remove the second text. It is a public addition
  that NL-1 declined, and it is not proposed.

**The macro call's span on an expansion root: declined.** Giving the root of
an expansion the written call's span would let the gate's innermost-written
rule name the call without re-anchoring. It is not adopted:

- re-anchoring is still needed for every node below the root, so it would
  be a second, partial mechanism for one fact
  ([Principle 07](../arch/principles/07-single-source-of-truth.md));
- an error located at the root would read as native to the origin form, so
  the re-anchoring would no longer append "in expansion of";
- the finalize attribution keys on a synthetic start value naming one node
  ([re-anchoring §2.2](macro-diagnostic-reanchoring.md#22-attribution-in-a-multi-form-cluster)).
  A written span on a root would make a second node start where the call
  starts.

Trigger to reconsider: a build route over expansion output that holds no
authored origin to re-anchor to.

**Not the binary's to release.** A macro result the conversion refuses past
the limit is still a runtime value, and releasing it is intrinsics' work at
any depth: `consume_sexp` and `consume_slist` must use stack independent of
the value's nesting, and the binary interprets no tag and walks no field to
release a value (`arch`, 2026-12-08;
[bounded contexts](../arch/bounded-contexts.md#known-architectural-constraints),
*A refused result is released by intrinsics, at any depth*; Principle 07).
- **The temporary releaser is gone.** Wave 3 had added
  `release_without_recursion` to `src/marshal.rs` as a stopgap. That made a
  second releaser in the binary, which the constraint forbids. The
  intrinsics release is now one iterative walk
  (`crates/cranelisp-intrinsics/src/drop.rs`), and `src/marshal.rs` passes
  a refused result to `consume_sexp`. Checked 2026-12-12.
- **Falsifier:** a macro that builds a deeply nested result and ends the
  process rather than being refused; or any release walk in `src/`.

## 7. Returns and handoffs

- **To `arch`, disposed:** row AC-1's ancestors. `arch` took the
  recommendation on 2026-12-07: types records only the asked module, and
  the binary derives ancestors for selection and the cache closure (§5).
- **To `arch`, disposed:** row SM-1's returns.
  - A session can no longer evaluate through a child whose declaration a
    save removed: §2.5 retires it, inside the binary, with no public change.
  - No mode runs a program whose ancestor failed, once §2.3's settle is
    built. Without it, an in-session REPL turn would (§2.3, table). The
    settle is interior and adds no public API.
- **To `arch`, for information:** the S127-Q3 routes are interior to
  `src/`. The settle's sites, the ancestor refusal's kind, the
  ancestor-failure set, admission's reach test, the unload operation and
  the `user` fallback change no inter-crate public API, no persisted shape and no cache
  schema; no `public-api.txt` line is expected.
- **To `arch`, NL-1:** the binary's three assumptions hold, and no return
  condition is met (§6.1). Two build sites need the existing re-anchoring,
  an interior repair.
- **To `arch`, disposed:** the cache obligation now covers emission that
  behaves differently or meets the runtime differently
  ([public-API discipline](../arch/AGENTS.md#public-api-discipline));
  [int §7.3](int.md#73-cache-schema-versioning-decision-34) cites it.
- **To `spec`, disposed 2026-12-07:** the retired dotted entry goes to
  `user` (§2.5), and the `begin` refusal is per form (§2.3). A note for
  information: REPL §14.5's "unrelated code turns" is realised by module
  reach. A turn is related when its module, or a module it asks for,
  reaches the failed rebuild, a module waiting on it or the failed ancestor
  over dependency edges. So when the entry imports the rebuilt module,
  every code turn in the entry is refused until the ancestor compiles;
  turns in other modules run.
- **To `dev`(`src/`), wave 3 (2026-12-08).** Delivered in S127
  (`cc59af49`), apart from §2.5 step 1's single read.
  - Re-fixture the restart leg of
    `helper_save_dropping_its_prelude_opt_out_is_refused_as_a_cycle` to
    start on an entry file holding `(import [x [one]])`
    ([int §6.12](int.md#612-the-implicit-prelude-dependency), *Restart
    parity*); if that startup refuses `x`, return it here.
  - Build §2.3's three-step `begin`: expansion with checkpoints, the
    cluster's publication, then each expression as its own unit, with a
    refusal attributed to the form whose processing started the load.
  - Build §2.1's *undeclared* cause and its awaited file and remedy, in
    place of failed source for a step-5 refusal.
  - `handle_mod` (`src/repl/commands.rs`): drop the switch when only an
    ancestor failed, and have the failed load's record unload the load's
    registrations in a failed ancestor's subtree (§2.3, `/mod`).
  - `src/worker/tests.rs` cites the retired `private-submodule-import.md`
    §2 in a comment; cite row AC-1's access rule or drop it.
- **To `arch` and `sprint`, links to the retired document.**
  `design/arch/interfaces.md` (row AC-1, *Texts that follow the row*) links
  `private-submodule-import.md`, which retires with the check as that row
  says, and the repository's standing-documents declaration lists it in
  the int collection.
- **To `dev`(`src/`), the converged walk (2026-12-08):** build §2.7 now,
  except the shrink branch of step 3. That covers the work list, the
  iterative splices, the never-held checkpoints, the gap policies, the
  deletions, the decomposition and the measurements. None of it depends
  on the ruling. Until the ruling, a shrink found at the entry end refuses
  the re-entry and keeps the macros it has already checkpointed. That is
  ruling (B)'s behaviour, and the shrinking-twin cell will show whether it
  conforms. The build closes `qa` §19.15 case (a) and review findings 1, 3
  and 4. It changes no inter-crate public API, because every item it names
  is private to `src/`. Ruling (A) would change the public API, through
  `arch` first.
- **To the user, through `sprint`: the macros of a refused shrinking
  re-entry (§2.7).**
  - *Problem.* After `factory` is redefined, re-entering `(factory)` can
    emit a generated macro, then a nested call that emits more
    definitions. The macro has to be available to the forms after it
    (§9.3.4, §9.12.1). Whether the re-entry drops a name the first entry
    defined (§9.6.1) is known only once the nested call has expanded,
    which is after the macro has published. §9.6.1 then requires the live
    definitions to be unchanged, and §9.12.1 says the published checkpoint
    is not undone.
  - *(A) Keep §9.6.1 for macros.* The refusal withdraws each macro the
    call published, or recompiles its old definition. This needs a new
    `cranelisp-types` lifecycle operation to withdraw a macro family,
    approved by `arch`, and a recompile of every restored macro. The
    rule is unchanged for the user. The cost is a public-API change, one
    more lifecycle path, and the one exception to §9.12.1.
  - *(B) Recommended: the checkpoint rule governs macros.* A refused
    shrinking re-entry publishes none of its non-macro definitions and
    leaves the backing file unchanged. A macro it checkpointed before the
    shrink was found stays published, as after any later failure
    (§9.12.1). The diagnostic names the dropped definitions and the macros
    kept. This needs no new mechanism, and one rule governs every
    checkpoint. The cost: after the refusal, a macro can be new while a
    function it would have rebuilt is old. `(a)` yields 33 and `(f)` 11.
    §9.12.1 already allows that state, because definitions keep the
    expansion they were built with until they are rechecked. It arises
    only when the output holds a nested call. An all-definition output is
    decided before anything publishes. §9.6.1's "live definitions"
    sentence gains "other than macros already checkpointed (§9.12.1)".
  - *(C) Decide before any checkpoint.* Refuse a re-entry whose direct
    output omits a name the entry owns. This is not workable. A name
    first defined through a nested call is never in the direct output, so
    an identical re-entry of such a call would always be refused.
- **To `spec`, after the ruling:** §9.6.1's wording under (B), or under
  (A) a note in §9.12.1 that a checkpoint inside a re-entered call commits
  with its entry.
- **To `qa`, §2.7's cells:** review finding 1's fixture, where `(f)` and
  `(a)` both yield 33; its shrinking twin, refused with `f` live and `(a)`
  following the ruling; case (b), expecting §9.6.1's diagnostic; and the
  case (a) cells under `--run` and `--link` as well as the REPL. The
  sibling-call scaling is `dev`'s measurement, not a cell.
- **To `qa`:** the falsifiers of §2.2, §2.3, §2.4, §2.5, §2.6, §5 and §6.1;
  the leads of §2.5's grade; the fixture lead of §4.2; the deep-release
  falsifier of §6.1. Two route cells for §2.2's closed breaches: a save of a
  dotted child whose parent does not declare it stays refused, naming the
  parent; a cached run whose writer restores a dotted foreign trait home
  loads the home's parent first. Condition 52 needs, for the routes as ruled:
  - **Code turn, both routes, both failures.** `(import [p.c [f]])` and
    `(p.c/f)` with `p` failing to typecheck, `p` declaring `c` and `c`
    compiling; and `(import [b [x]])` and `(b/x)` with `b` failing. Each is
    refused with edge 5's chained diagnostic naming the failed module; the
    session is unlocked; a following expression evaluates and a following
    definition is accepted and written once. After the refusal no module of
    the turn is loaded: `/sig p.c/f` reports no such module, and a save of
    `p.cl` or `c.cl` prints nothing. Fixing `p` and repeating the turn
    succeeds. Controls: the same turns with `p` compiling.
  - **The requested module's compiled dependency is discarded.** `b`
    imports `d`, which compiles, and `b` fails: after the refused turn, a
    save of `d.cl` prints nothing. This is the change from the failed
    load's record and needs its own cell.
  - **`/mod` keeps the lock.** `/mod p.c` with `p` failing locks, naming
    `p.cl` (the retained cells).
  - **Save route.** A save of `x.cl` that adds `(p.c/f)`, with `p` not
    loaded and failing: `[errors: x.cl]` naming `p`; the session is
    unlocked; an expression and a definition in a module that does not
    reach `x` are accepted; a turn calling `x`'s function, and any code
    turn in a module importing `x`, is refused naming the files; `x.cl` is
    not regenerated. `p`'s compiling save prints `[updated: p.cl]` and then
    `[updated: x.cl]`, and the call works. A later save of another module
    that imports `p` locks, naming `p.cl`. A save of `x.cl` dropping the
    reference rebuilds `x`, after which a save of `p.cl` prints nothing.
    Control: a save adding an import of a failing non-parent module locks,
    as `watch_save_newly_loading_failing_module_names_it_until_its_own_save_compiles`
    asserts.
  - **Retired active module.** After `/mod p.c`, a save of `p.cl` removing
    `(mod c)` warns, naming `p.c` and the entry module; the prompt and the
    next code turn are in the entry module. Also through the pre-turn poll,
    an idle save followed by a turn. Control: a save keeping the
    declaration leaves `p.c` current.
  - **Retired dotted entry.** Started on `a/b.cl`, a save of `a.cl`
    removing `(mod b)` prints a diagnostic naming `a.b` and `user`; the
    prompt and the next code turn are in `user`. Three cells, one per
    destination: a `user` already loaded keeps its definitions; a
    file-backed `user.cl` is loaded and its definitions callable; with
    neither, `user` is empty, `/list` shows nothing, a definition is
    accepted and creates `user.cl` once. Negatives: `/mod user` in a
    dotted-entry session with no `user.cl` reports no such module and
    creates nothing, and a dotted-entry start creates no `user`. A failing
    `user.cl` at the switch locks, naming it, with `user` current.
  - **`begin` per form**, over legal forms. A `begin` whose first form is a
    `defmacro` and whose later form refers to `p.c/f` with `p` failing:
    the later form is refused, the macro stays callable, the cluster's
    definitions are absent and the session is unlocked. `qa`'s cell is
    `begin_refusal_is_per_form` with its control
    ([evidence delta §15.5](../../tests/plan/s127-evidence-delta.md)).
  - **`begin` with a macro-call member.** `(begin (defmacro seven …) (defn h [] 1) (seven) (p.c/f))`
    with `p` failing: `seven` and `h` stay callable, 7 is shown and
    `(p.c/f)` is refused. With `(defn g [] (p.c/f))` in place of the last
    member, neither `h` nor `g` publishes and `seven` stays.
  - **Walk order and depth.** `(begin :p.c/T 1 (defmacro later …))` with
    `p` failing leaves `later` unpublished; the `make-g` → `inner` chain
    refuses the cluster, and with `p` compiling invokes `inner` once; a
    call whose nested output meets two gaps keeps all its output.
  - **Generated forms in a `begin`.** `(begin (primitives/add-i64 (m) 1) (make-m))`
    does not expand `(m)` as a macro; a definition a call in a `begin`
    generates is refused redefinition by a later written one (§9.6.1) and
    is persisted as the call.
  - **`/mod` onto an undeclared child.** `/mod x.y` with `x` not declaring
    `y`: the refusal names `x`, the active module is unchanged, the session
    is unlocked, and a save of `x/y.cl` reports nothing. The cell
    `refused_child_save_stays_refused` belongs on a registered module's
    route instead: a dotted entry whose parent does not declare it, whose
    own save stays refused and locked until the parent declares it.
  - **Undeclared refusal's report.** A REPL started on the dotted entry
    `text.str`, whose parent has no source file: `[errors: str.cl]` names `text`, and the lock's refusal
    asks for `text.cl`, never for a compiling `str.cl`. With `text.cl`
    present but not declaring `str`, the refusal names `text.cl`, and its
    save adding `(mod str)` releases the lock.
  - **`/mod` onto a target whose ancestor failed** reports the ancestor,
    locks and leaves the active module unchanged, as REPL §3.9 states; no
    table remains under the parent. Control: the same `/mod` with the
    parent compiling switches.
  - `dev`'s module rows: the ancestor/dependency classification of newly
    failed modules as a pure step over recorded edges, both orders; the
    discard set since the last passing settle; the refusal kind's record
    and clearing; admission's reach test over a planted graph; the unload
    operation's removals, deepest first; the destination choice for a
    retired entry as a pure step over loaded, file-backed and absent
    `user`; the created `user`'s registration (table, prelude bit, backing
    path recorded absent, eval-owned).

  The evidence delta's §11 cites the former §3.2 of this document for a
  gate in `cranelisp-types`; row OV-1 keeps the gate in int (§3.1).
