# Sprint 130: Settle the language, clear the defects

**Status**: CLOSED 2026-12-23 (Phase 7)

**Goal**: Every open language question is ruled, and every known defect is
fixed or left as a named minor residual the user accepts, so the suite is green
or red only on accepted residuals.

**Audit**: suspended by user direction (2026-12-13). The rotation resumes at
S131 with `cranelisp-backend`, last assessed at S110.

**Working history**: the full plan, with its dispatch log and close list, is
[the plan at `e25b9a92`](https://github.com/alilee/cranelisp/blob/e25b9a92/sprints/SPRINT.md).

## Outcome (2026-12-23)

**The settling target is met in part.** Most language questions are ruled and
built. Two known defects of grade A and seven of grade B were not fixed; the
user carried each by name. Six of the nine existed before the sprint. The sprint
made the other three, and one effect of a fourth.

- **Run of record** ([evidence delta §13.219](../../tests/plan/s130-evidence-delta.md)):
  11,982 run, 11,965 passed, 17 failed, 1 ignored, no time limit reached. Every
  failure is a known row. Five cells written after the run, all red, make 22
  known reds.
- **Built:**
  - *Names in macros.* A template's names mean what they mean where the macro is
    written. `x#` is one name for each macro call, and an error outside the body
    of a `defmacro`.
  - *Modules.* A typed `(mod m …)` acts as an edit of the file, and `mod` or
    `mod-` changes the module's visibility. A refused form writes nothing. A
    child installs no short name; an ambiguous path is refused.
  - *Saving.* A save changes only the form that was added, changed or removed.
    A stored object never stands beside the hash of another text, also when a
    session or a `--run` ends by a signal. Killing a session in the middle of an
    edit gave a wrong restart 27 times in 60 before, and 0 in 280 after.
  - *Types.* Bounds on a method's own variable, on an `impl`'s target and inside
    function types; associated types fixed by an implementation; the checks of
    trait defaults; verdicts that depended on the order of definitions, removed.
  - *Library.* `Result` and `race` moved out of the compiler; the tracing
    module is `core.tracing`.
  - *Diagnostics and display.* Error positions count characters; traits and
    bounds read as they are written.
- **Public API**, as compared by `arch` ([interfaces](../../design/arch/interfaces.md)):
  no line outside the approved batches. `CACHE_SCHEMA_VERSION` is 50.
- **User-facing.** Example 40, and seven lessons brought up to date; the guides to
  macros, modules and tracing; `14-macros.demo` new and `11-live-reload.demo`
  extended. All 43 demos play to the end.

### Carried to Sprint 131

| Row | Grade | Age | What it is |
|---|---|---|---|
| AL1, AL2 | A, B | older | a new import alias changes what older code means, or locks the next start; Q-0089 |
| XM1 | A | older | after a generic function is redefined, other modules keep running their old copies; [ACT-1148](../actions/ACT-1148-one-compiled-copy-of-each-instance.md) |
| IB1 | B | older | the order of imports decides whether an implementation is found; Q-0093 |
| LV2, LV4, LV5 | B | S130 | valid calls to a function of several forms, refused in a file or locking the next start |
| LV3 | B | older | the same, in one contrived program |
| OB1 | B | older; its lock S130 | a requirement on an argument's type is lost at such a call |

- **Accepted by the user by name:** AL1, AL2, IB1, LV2 to LV5 and OB1 on
  2026-12-23 ("yes to all"); XM1 earlier.
- **C and D, each with a failing test, shown to the user:** AD1, TC1, LO1, MB1,
  CX2, VC8, GS20 and the lock's advice on a missing file (C); HK1, MX1 and TN1
  (D). G1 (C) was carried by the user. AD1, TC1 and TN1 were made by S130.
- **No failing test holds these:** 12 rules without a cell (delta §13.219,
  item 9); three grades in typecheck that rest on reading the source (BC-c, the
  removed loops, unfiltered scope names); the span-only sort.
- **PP2 closed by count,** 0 red in 3,690 starts under load. It is counted once
  more at the S131 close; one red start reopens it as a B.

### Actions and records

- **Closed:** ACT-0972 (no change to the rest marker is wanted), 0985, 0995, 1112,
  1119, 1127, 1134 and 1151, with ACT-0967, 1022, 1123, 1135 and 1139 earlier;
  FIXME 0889 and 0929.
- **Filed:** ACT-1146 to ACT-1155.
- **Retired:** the S129 architecture review, its links pinned to `0c1e874f`.
- **Owed text:** the language still places `Result` in `primitives`
  ([ACT-1117](../actions/ACT-1117-move-result-from-primitives-to-the-library.md)),
  and Appendix D still shows S130-Q4 as open.
- **Role allocation:** every subordinate role runs on `claude-opus-5-6`, `arch` and
  `qa` at high effort and the others at medium (user, 2026-12-22). `.agents` is at
  `66fe787`.

### Lessons

- **The scope was too wide.** The sprint took every module and every open
  question at once, and it ran for ten days with about 1,140 dispatches. Repairs
  in one module exposed the next module's defects, and the end moved with each.
  Take one module or one cause for each sprint.
- **Freeze the code early, and say what may break the freeze.** `sprint` said
  that no more code would change, and then admitted four more repairs. The end
  came only when the rule was plain: anything new gets a failing test and goes
  to the next sprint; a loss or a wrong value goes to the user first.
- **Discuss a defect that resists repair as a requirement.** AD1's repair was
  built and withdrawn. One ruling on what a default may infer (Q-0106) then made
  most of that machinery unnecessary. The same holds for `x#` (Q-0091).
- **Keep a build from before the sprint.** It settled, again and again, whether a
  defect was new, and it corrected `sprint` several times. A claim about a
  defect's age needs that run, and not memory.
- **Measure with a control.** The count that closed PP2 was worth nothing until
  an older build, in the same setup, showed the fault 20 times.
- **Questions need the user's time.** Far too many stood open at once, some with
  a recommendation that did not survive the user's reading. At most five are
  open now, each complete in its own file.
- **Never write a ruling's consequences as settled.** `sprint` let `spec` write
  rules that followed from a ruling without asking; they had to go back.
- **Temporary files belong in `./tmp`.** A reboot cleared `/tmp` with reports
  still in it. The move to disk then made each sync 10 ms and set off time
  limits, until the tests ran with no-op syncs.
- **Replay the demos before the last run.** The replay found TN1, a visible
  change that no test read, after the code was frozen.

## Phase approvals

| Transition | Checkpoint presented | User approval | State |
|---|---|---|---|
| Start → Phase 1 | `/sprint frame the next sprint. make sure we have taken all the changes in the submodules upstreams.` | 2026-12-13 | approved |
| Phase 1 → Phase 2 | Scope below; Phase 2: `arch` reviews the public-API batches the scope implies; decisions ACT-1135 and ACT-0967 | 2026-12-13, "include 1135, untrack settings.local.json, approved to phase 2" | approved |
| Phase 2 → Phase 3 | Review signed off; rows IV-1 (escalated), EL-1, LH-1, CE-1 approved, DG-1 and R18-1 held; decisions D1–D5 (review §7); Phase 3: `spec` frames the language batch, `qa` opens the evidence delta and intake, `design` per surface, `arch` fixes IV-1's lines and measures R18-1 | 2026-12-13, "approved to advance"; decisions below | approved |
| Phase 3 → Phase 4 | All S130 designs and rows (MP-1 family, MH-1/MH-1b, U1, queue model, IV-1, R18-1, CE-1); evidence delta: 84 cells (76 red), expected Wave 1 red 98, exit bar 14; residuals a–d accepted; G1 carried; open: Q-0058, Q-0003, narrow questions | 2026-12-14, "move to phase 4 when ready"; entered 2026-12-15 after the last Phase 3 design landed | approved |
| Phase 4 → Phase 5 | Wave plan (waves 0–5, gate on 3e); totals 84 cells / 76 red, Wave 1 red 98, exit bar 14; no external operations beyond local builds and tests | 2026-12-15, "yes" | approved |
| Phase 5 → Phase 6a | Public-API table confirmed (types +63/−25, typecheck +1, others +0); grade C residual accepted (a `begin` that fails at a full slot table leaves its redefined macro live, reported); Phase 6a (`docs`, `training`). `sprint` correction after approval: the checkpoint listed Q-0062 B (spans count Unicode scalars) as settled, but Wave 3f was never dispatched — probe 2026-12-16: `(begin "é" missing)` prints `12..19`, ruled `11..18`; disclosed to the user and built under the existing ruling and wave plan | 2026-12-16, "accepted, confirmed and approved" | approved |
| Phase 6a → Phase 6b | Full run clean; AL1, AL2, IB1, LV2 to LV5 and OB1 carried to S131 by name; local commit without push; Q-0105 A and Q-0107 A; at close, `./tmp` and `~/.cache/s130` are deleted | user, 2026-12-23, "yes to all" | approved |
| Phase 6b → Phase 7 | 6b delivered: the approved specification text, guide, demos (43 of 43 play); every listed defect has or gets a failing test. Close operations: record, archive, roadmap, local commits; delete `./tmp`'s contents and `~/.cache/s130`; adopt the role allocation in `.agents`; push `main` and `.agents` | user, 2026-12-23, "yes to all, close the sprint and push both" | approved |

## Direction (user, 2026-12-13)

"We definitely need a sequence of waves or sprints to get to green as a
priority. We need to drive out high-severity defects so that there are only a
manageable number of minor issues outstanding. Let's suspend audit but take a
multi-module, multi-wave sprint which focuses on settling language questions
and resolving defects across modules." `--release` and LLVM are not in Phase H's
current work.

This departs from the single-focus-module pattern of S124–S129. Source-touching
work stays serial (root `AGENTS.md` §Testing), so modules are taken in waves.

## Scope

### Settling target

1. **Language questions ruled.** `spec` frames each for the user in one batch;
   each is ruled or deferred with a rationale, and every ruling is scheduled
   into a wave the moment it is recorded (METHOD §2.2).
   - ACT-0985: may a trait method constrain a variable other than `Self`
     (S127-Q2 decision 4)?
   - ACT-1128: does a module have a definition cap, and at what size?
   - ACT-1119: may a type be exported without its constructor?
   - ACT-1120: a primitive that orders strings by scalar value?
   - ACT-1009 (S125-Q11): what does restoring a module's last known good state
     restore?
   - ACT-0972: the rest marker's language-visible representation.
   - S129 residuals: the second face of L-7 (a mixed `begin` that succeeds
     echoes no definition), and §5.13.2's unobserved second clause.
2. **Rulings already given, built.**
   - ACT-0995: `(mod q)` after `(import [q])` is refused as ambiguous.
   - ACT-1117: `Result` leaves `primitives` for the library.
   - ACT-1112: `race` becomes a library definition over `select`, after the
     equivalence is measured.
   - ACT-1134: the impl-fixed trait variable (10 cells).
3. **Every failing test fixed**, or graded C/D and accepted by the user by
   name as a residual:
   - typecheck: the overloaded-call result (2 cells);
   - `src/`: L-1 (B), L-7 (C), ACT-1127 (C), the module-capacity diagnostic
     (2 cells, D, with item 1's cap ruling);
   - backend: a long list's release exhausts the stack (2 cells, B);
   - platform: L-3 (C).
4. **Defect intake reproduced, graded and resolved.** `qa` attributes each
   lead with a control; A and B are fixed in the sprint, C and D are fixed or
   put to the user.
   - ACT-1132: scheduler records keyed by module, not registration.
   - ACT-1123: a dotted member through a re-exporting module.
   - ACT-1022: a match-arm push leaks two allocations.
   - FIXME 0889: the 46 unfreed allocations of a prelude session.
   - FIXME 0800: a `def`-bound function cannot be applied.
   - FIXME 0915: a codegen diagnostic names a mangled subject.
   - FIXME 0929: R18's one remaining fabricated concrete default.
   - ACT-1139: a rebuilt platform does not invalidate the cache.
   - The two S128 carries with no recorded grade.
5. **Typecheck large error results**
   (ACT-1135, closed and deleted 2026-12-16), by the
   user's S127 ruling, confirmed 2026-12-13: clippy reports no
   `result_large_err` on the crate, or each remaining one is accepted with a
   reason.
6. **Standing conditions.** The public-API diff is exactly the approved
   batches; ACT-1142 rides any batch that alters the `SymbolTable` signatures.

**Exit bar.** No open A or B defect. Every remaining red, and every residual no
test holds, is C or D and listed by name with the user's acceptance.

### Shape (organised in Phase 4)

- Rulings and intake first, sprint-wide: `spec` frames the batch; `qa`
  reproduces and grades the leads; `test` writes the cells the rulings decide.
- Then one module per wave, serially, ordered by severity and dependency:
  backend (B) and typecheck (12 cells) first, then `src/`, platform, the
  library moves, and `stdlib/`.

### Exclusions

- **Product features, not language questions:** `/learn` (ACT-0951), full
  `/search` (ACT-0952), broader test discovery (ACT-0988), the deadlock
  diagnostic (ACT-1118), the display protocol (FIXME 0050).
- **Economy and maintenance, not defects:** ACT-1138, 1098, 1122 (typecheck
  economy); ACT-1126, 1131, 1133, 1093, 1115, 1144, 1145; ACT-1032, 1058;
  FIXMEs 0463, 0785, 0939.
- **Release and Phase H release scoping:** ACT-1140, 1143, 1121, 0992; the
  performance backlog.
- **Architecture assessments and cross-consumer work:** ACT-0953, 0959, 0971,
  0960, 0962, 0991.

### External operations

None. Roles commit locally at close; no push.

## Architecture review (Phase 2)

`arch`'s review: [s130-architecture-review.md](../s130-architecture-review.md).

### User decisions on review §7 (2026-12-13, verbatim)

- **D1, row IV-1:** "build". The exact lines return at the Phase 3 → 4
  checkpoint.
- **D2, ACT-1128:** "agreed - there could be a cycle/process over which slots
  are re-used". No "no cap" in S130. Slot reuse is a lead for `spec`'s
  framing of the cap question, not a ruling.
- **D3, row EL-1:** "fix in types".
- **D4, ACT-0972, FIXME 0915, FIXME 0929:** "leaning toward fixing root cause
  but will review after investigation". Decided at the Phase 3 → 4 checkpoint,
  after `qa`'s trigger finding (0915) and `arch`'s measurement (0929).
- **D5, ACT-1142:** "carry"; it does not ride S130.

### User rulings on the S130 language batch (2026-12-13, verbatim)

| Item | Ruling | Consequence scheduled |
|---|---|---|
| 1. ACT-0985 (S127-Q2 decision 4) | "A" | Permit a bound on a caller-chosen method variable. `spec` transcribes; `design`(typecheck) designs IV-1 with it; `qa` allocates the rigidity cells |
| 2. ACT-1128 (S130-Q1) | "the issue here is a MUST requirement: at least 1024 callable symbols per module, and a statement of limits for each implementation where the 1024 would be declared against the requirement. 1024 is fine for now." | `spec` writes the MUST and the implementation-limit statement; `arch` assesses whether retired-slot tombstones and generated callables keep this implementation at or above the floor; row MC-1 counts against it |
| 3. ACT-1119 (S130-Q2) | "I need concrete examples for this" | Open; examples given 2026-12-13 |
| 4. ACT-1120 (S130-Q3) | "A - we need future spec sections for string and numeric primitive types." | Whole-string scalar ordering primitive in S130; `spec` proposes name and result contract; the sections are [ACT-1146](../actions/ACT-1146-string-and-numeric-primitive-type-sections.md) |
| 5. ACT-1009 (S125-Q11) | "this is a low priority feature to defer for now" | Deferred; ACT-1009 stays open, out of S130 |
| 6. ACT-0972 (S130-Q4) | "what is the B alternative? show example" | Open; example given 2026-12-13 |
| 7. L-7 echo (S130-Q5) | "A" | A successful mixed input confirms each definition, then shows its result. `spec` transcribes REPL §1.3; `design`(int) folds into the L-7 record |
| 8. §5.13.2 (S130-Q6) | "yes" | The all-failure stop rule stands; `qa` allocates the second clause's cell |

### User rulings on open questions

- **Q-0013** (2026-12-13), verbatim: "Q13 A". Trait bounds are accepted on type variables inside function types, with the same vocabulary as on parameters (alternative A). `spec` transcribes the ruling into the specification and retires the file; cells B1–B3 join the `test` dispatch (57 cells; expected Wave 1 red 74 at that point, 75 after the R18-1 census re-point, +1 if Q-0003 is ruled).
- **Q-0012** (2026-12-13), user statement verbatim: "for q12, this is part of generic traits. anything that isn't the implementing type or concrete (ie. is generic) is going to cause monomorphisation for that type on call, in that position. is this question, what is the type of `holds?` ? the answer is it's a generic: `(Fn holds? [Self :Shape other] Bool)`". Withdrawn as decided by the settled mechanism: `arch` confirmed the model (spec §7.1, §3.9.2; per-call instances in the monomorphisation design) and decided alternative A under the public-API gate with a checked constructor (`design/arch/interfaces.md`, row IV-1). The exact lines are reported at the Phase 3 → 4 checkpoint.
- **Q-0007** (2026-12-13), verbatim: "Q7 B". The codegen diagnostic's internal names (FIXME 0915) are left unfixed in S130; no program produces one. Transcribed by `arch` (FIXME 0915 carried on its trigger, grade D proposed); backend and binary steps exclude CE-1.
- **Q-0008** (2026-12-13), verbatim: "Q8 A". Compiler-written constructors and accessors carry their real types; the Int filler (FIXME 0929) is removed: row R18-1 is approved and built in the types, typecheck and binary steps. Transcribed by `arch` (FIXME 0929 stays open on the test-only walk, for `qa`).
- **Q-0051** (2026-12-13), verbatim: "Q51 C". A path that can mean both a declared child and a top-level module is refused as ambiguous in imports, exports, qualified references and `super`; the shorthand stands where only one module matches. Unsized at ruling: `spec` transcribes; `arch` sizes across the binary, typecheck and frontend; `qa` revises Q-0050 and the evidence.
- **Q-0006** (2026-12-13), verbatim: "Q6 1. fix 2. fix 3. fix". All three defects are fixed this sprint and none is carried: the stale cache after a platform rebuild (ACT-1139), the impl-fixed trait form (IV-1) and the refused overloaded call. Transcribed by `qa` (grades A, B, C; the third blocks close by ruling); question deleted.
- **Q-0017** (2026-12-13), verbatim: "Q17 1. fix 2. fix 3. fix 4. fix 5. fix 6. fix 7. fix". All seven intake defects are fixed this sprint and none is carried: the `begin` stop, the ignored impl-parameter type, the unchecked impl target bound, the `fn` parameter bound, the REPL display of a nested bound, `self` as a type variable, and clause overlap (O1/O2). Transcribed by `qa` (grades held: five C, two D, each not carriable); question deleted.
- **Q-0050** withdrawn 2026-12-13 by `sprint` as decided by "Q51 C" (alternative C's text: "The later-declaration refusal should cover earlier dotted imports too when the new child makes them ambiguous"; spec §8.11.2.1 MUST). `qa` deletes the file.
- **Proposed grades outside any question** (fixed by default, no carry proposed, so no ruling sought): the resolver hang on a noncolliding dotted import (C, cell C6, design with MP-1); the unbuilt Q51 C refusal (C); `self` outside a trait (D, delta §3.16).
- **Q-0020** (2026-12-13), verbatim: "Q20 A". The stale default body after a trait is redeclared is graded A and fixed this sprint (exit bar 13 fixes). `qa` transcribes and retires the question.
- **Q-0010** (2026-12-13), verbatim: "Q10 1. we should cancel previous attempts somehow so that only one can be in flight. 2. defer". (1) The replaced-attempt race is not accepted as a residual: the binary design changes so that only one compile attempt per module can be in flight (a replaced attempt is cancelled); `design`(binary) designs it after MP-1, `arch` reviews any boundary effect. (2) The capacity-drift risk is deferred: carried as an action at close. `qa` transcribes and retires the question.
- **Q-0011** (2026-12-13), verbatim: "Q11 - close all". All three non-reproducing records are closed: the constructor through a re-exporting module, the `match`-arm two-allocation leak, and the 46 unfreed allocations after a stdlib session. `qa` transcribes and retires the question.
- **Q51 C clarified** (2026-12-13), user verbatim on Q-0052: "q52 - this the wrong interpretation of illegal. the (mod q) conflicts with root q and is therefore ambiguous and illegal." The `(mod q)` declaration itself is refused when a top-level `q` exists; the transcription that allowed the declaration and refused only uses is superseded. Q-0052 withdrawn as moot. `spec` re-transcribes; `arch` re-sizes MP-1; designs and evidence follow.
- **Q-0055** (2026-12-13), verbatim: "A". Moot under the clarification (`spec`, Appendix D); file deleted.
- `qa` refolded the delta (done). Pending for `spec` after the breadth answer: one or two diagnostics in §8.11.2.1; a child named `platform` capturing a platform path; Q-0053 B's effect on the late-declaration clause; drop Appendix D S130-Q11's link to Q-0050, then delete Q-0050; confirm REPL §14.5 does not lock on a failed `/doc` or `/exports` load.
- **Cancellation evidence** (ACT-1132): the user asked "what is the cancellation fix? Is that a question?" Explained; `sprint` treats the module-only evidence as closing the item unless the user asks for a test pause hook.
- **Q51 replaced by D** (2026-12-14). User on breadth, verbatim: "I'm re-thinking and maybe we just go to child module name shadows project modules, which shadow library modules. whichever way, there is a chance that some interaction between the repl and the filesystem could frustrate name clarity and module consistency. what's the simple answer here?" `sprint` recommended alternative D (no implicit child shorthand; every written path starts at the top level; children by full path or an explicit alias; `super` stays). User, verbatim: "D". Supersedes "Q51 C" and its clarification, the 27 November refusal of `(mod q)` after `(import [q])` and the no-bypass rule. Moot: Q-0050, Q-0053, Q-0056, the breadth question, row MP-1's declaration check and record fact. `spec` re-transcribes; `arch` re-sizes; designs and evidence follow.
- **Q-0054** (2026-12-14). User, verbatim: "for Q54, when exactly would cancellation arise? I'm thinking of a queue, that on enqueue, unstarted instances of an earlier version are purged, and started instances are allowed to finish (error or not) but would be eventually replaced. terminating in-flight typechecking/compiling seems excessively complex for the rarity. if pulling an earlier instance from the queue, then no need to notify the user. however, if a superceded compile completes with errors, then perhaps those errors should be suppressed in favour of the later version." `sprint` explained cancellation arises only inside one reload (an ancestor step queues the module the rebuild replaces). User ruling, verbatim: "A, queue model". No notice for a superseded attempt; its result and diagnostics are suppressed. Q-0010 item 1's mechanism becomes: an unstarted attempt is purged when taken from the queue; a started attempt runs to its end and its publication is refused; the replacement waits for it to finish. The two mid-pass cancellation points are dropped. `spec` transcribes; binary `design` revises §1.5; `qa` re-derives cells K1–K6.
- **Q-0001** (2026-12-14). User asked, verbatim: "Q1: what is the meaning of a private type that is returned? does this make an opaque type? (deftype- Grid [:Int cell]) (defn make-grid [x] (Grid x)) (defn get-grid [g] (cell g))". `sprint` probed the debug build: outside `grid`, `make-grid`/`get-grid` work and the grid passes between them; `Grid.cell` and the constructor are refused; writing `:grid/Grid` is refused; the REPL displays `:grid/Grid (Grid 7)`. `sprint` offered alternative C: `deftype-` means opaque — the type's name may be written anywhere, its constructors, field readers and matching stay private to its module and subtree; no new syntax. User ruling, verbatim: "Q1 C - no need for opaque presentation" (values keep their ordinary display). `spec` transcribes; `arch` sizes; the build is not added to S130 unless the user adds it.
- **Opaque-type build** (2026-12-14). `sprint` asked whether to carry the Q-0001 C build or add it to S130 (`qa` delta §9.3, cell G1). User, verbatim: "carry". G1 stays red at close as a named C carry; the build is not in S130.
- **U1, the self-alias order** (2026-12-14), verbatim: "U1. fix". Condition 98 / cell U1 joins the S130 fixes; typecheck `design` designs it first.
- **Q-0057** (2026-12-14). User framing, verbatim: "I think the question here turns on whether, in principle, macros generate symbols for compilation, or whether they assemble named closures." `sprint` set out symbols (A) vs closures (B) and the then-current hybrid in the expander's qualify module (deleted in Wave 3e). User ruling, verbatim: "Q57. B". Names a macro author writes in a template bind where the macro is defined; caller-supplied arguments and deliberately introduced names take the caller's context. `spec` transcribes (including §9.8); `arch` and binary `design` size and design; whether bare-symbol caller preference changes follows from the transcription.
- **MH-1 carrier** (2026-12-14). `sprint` put option A (refuse in S130: caller-alias redirect, several candidates, inner-macro later declaration; type positions read from the caller silently; typed carrier carried) against option B (design the typed carrier now: each template symbol carries its referring module through `Sexp`, the syntax tree, typecheck and the cache; closes the first three, not the later-declaration case). User, verbatim: "B". `arch` sizes and designs the carrier in S130; binary, frontend and typecheck `design` follow; residual 5 (caller binder) withdrawn by `spec`'s reading (§9.8, §4.3).
- **J11, the later-sibling hold** (2026-12-15). `sprint` put building the designed hold (resolve a spliced group only once fully expanded) with the stamping change-set against accepting J11 red at close. User, verbatim: "build the hold". The hold is built unconditionally in change-set B, not only if census counter C7 counts; binary `design` and `qa` update.
- **Model substitution** (2026-12-15). After `qa`'s Fable model hit its usage limit (resets 2026-12-18 08:00 Melbourne), user, verbatim: "use Opus instead of Fable for all roles as needed to keep moving." Roles allocated `claude-fable-5-2` run on `claude-opus-5-5` while the limit holds; each such dispatch is logged with the substituted model.
- **Model substitution ended** (2026-12-16), verbatim: "we can bring back fable now". From here each role runs on its shared allocation again; a further Fable limit is escalated before any new substitution.
- **Role allocation changed** (2026-12-22), verbatim: "change the fable models to opus 5.6 with high effort and move all the rest to opus 5.6 with medium effort." `arch` and `qa` (and the package's `ux`) run on `claude-opus-5-6` at high; every other subordinate role on `claude-opus-5-6` at medium. The change is made in the shared package and the local adapters.
- **Q-0059** (2026-12-15). User, verbatim: "Q59 - I'm not happy with this example: (impl Show (Opt a) (defn show [o] (match o [(Som v) v Non 0]))) ;; Accepted: the body may infer a as Int. this claims to be an implementation of Show for (Opt a) but it only works for (Opt Int). I think that should be an error." `sprint`'s reading, stated to the user: an impl's target variables are held abstract in its method bodies whether bare or constrained — a body that narrows one is refused (so alternative A, extended to bare variables); parameters' existing rule (spec §3.3 row 2) is unchanged. `spec` transcribes; typecheck `design` folds it into the caller-binding correction before `dev` builds.
- **Q-0058** (2026-12-15). User asked, verbatim: "Q58: can the FQ name be shown since it is bound?" `sprint` answered: yes — `/expand` asks the resolver what a template name means in its defining module and prints the full path (e.g. `(h/seven)`); a name with several candidates (chosen later by argument types) or an unloaded defining module falls back to the spelling with a `; read in module m` comment; saved source keeps what was written. User ruling, verbatim: "Q58 C". `spec` transcribes; binary `design` adds it to the Wave 3e stamping step.
- **Q-0018** (2026-12-15). User asked, verbatim: "Q18: how does that compare to how a defn with trait constraint is presented?" `sprint` compared: a constrained `defn` shows its bounds inline in its type; a trait has no type, so the head is declaration detail; recommended A, optionally with the head fully qualified. User ruling, verbatim: "Q18: A" (alternative A as written in the question: `:user/Lookup ; deftrait (Lookup [a])`, docstring after with ` - `; the qualified-head tweak was not chosen). `spec` transcribes; the binary already prints this; `docs` updates the `user/errors/trait-impl-diagnostics.md` sample.
- **Q-0060** (2026-12-15), verbatim: "Q60: core.tracing". The stdlib display module is renamed `core.tracing` (alternative A). The language rule stands: module names and aliases are binders, and §2.9 refuses reserved words there. `spec` transcribed Appendix D Q-0060 and updated spec references; module-name/alias coverage is marked uncovered and the question file deleted. `dev`(`stdlib/`) renames with frontend enforcement in one change-set; `docs` updates `user/guide/tracing.md`.
- **Q-0061** (2026-12-15), verbatim: "Q61: A". "Imports, then mounts" is the language rule for how one route's target reads against another: import aliases in written order, then export mounts in written order; a target reads only earlier routes in that sequence. `spec` transcribed §8.11.2.1 and Appendix D Q-0061, marked the new obligation uncovered and deleted the question file. Binary design §6.9.7 agrees; `qa`/`test` reassess evidence.
- **Q-0062** (2026-12-15), verbatim: "Q62: B". REPL numeric spans count Unicode scalar values (zero-based, exclusive end); the REPL converts its internal byte locations before presenting a span. `spec` transcribes; binary `design` sizes the conversion; `qa` allocates a non-ASCII cell.
- **Q-0063 withdrawn as a language question; default idle timeout removed** (2026-12-16). User, verbatim: "Q63: why is this a language feature? wouldn't the program write a race or the platform provide a timeout if bailing out of the io was a requirement?" `sprint` agreed and proposed: withdraw Q-0063 (no new language rule); remove the runtime's default no-progress timeout, so a program waiting on pending input or output keeps waiting; keep the safety net as an opt-in debugging aid the tests use. Asked whether in S130 or later; user, verbatim: "yes do this sprint."
- **Q-0014** (2026-12-16), verbatim: "Q14: A is right. the example syntax in B is wrong though: second (allowed) example should be `impl Ready (Wrap :(Lookup a) t)` :Lookup is not valid." A ruled: an applied bound is allowed on an impl's target. The second sentence conflicts with spec §3.9.2 and §7.8, which since S127-Q2 permit a bare `:Lookup s` with the element type inferred; `sprint` asked the user to confirm that a bare bound is now refused for a trait with a declared element parameter. Answered in the next entry.
- **Bare requirement on a trait declared with a parameter is refused; Q-0005 follows** (2026-12-16). After Q-0014, `sprint` showed that spec §3.9.2 and §7.8 (S127-Q2) and the compiler accept a bare `:Lookup s`; user asked, verbatim: "do we do the same with :Functor?" `sprint` answered and proposed one rule: a trait whose head declares a parameter cannot be used bare as a bound. `(Lookup [a])`: write `:(Lookup a) s` or `:(Lookup Int) s`. `(Functor f)`: no written form; the requirement is inferred (`:(Functor f) x` stays refused). `:Display x` unchanged. `impl` heads unchanged, e.g. `(impl Lookup IntBox …)`. Consequence stated: Q-0005 is settled as A, the REPL prints `:(user/Lookup a) b`. A written bound on a constructor variable stays without a spelling (Q-0016 open). User ruling, verbatim: "yes, refuse both bare forms this sprint".
- **Q-0065** (2026-12-16), verbatim: "Q65: platform is an illegal name for a module". None of the offered alternatives: the clash cannot arise, because no source module may be named `platform`. `sprint` reads: `(mod platform)` is already refused as a reserved word; a file-derived `platform.cl`, top-level or the entry file, is now refused too, so no source module lies under `platform.`. Consequences for `spec`, `arch`, `design` and `qa` to confirm: PX1, the `platform/a_b` clash and the same-name crash become refused programs; band §7.4 is not built; GS-1 continues for what remains, root names such as `platform-x` against a platform named `hx`. Names such as `platform_x` stay legal.
- **Q-0064** (2026-12-16), verbatim: "Q64: B for now." A missing entry file keeps today's placeholder position, `1:1` and `0..0`; no build. "For now" leaves the question free to be raised again. `spec` transcribes after its Q-0065 session, which is editing the same tree.
- **Q-0066** (2026-12-17), direction, verbatim: "agent should only do what user can do, so should change modules and add the doc's. how would a user do the same thing though?" Not yet closed: the user asked how a user does it, and today no prompt command does. `sprint` answered with a proposal (a user command the agent shares, and the agent given `/mod`); the verdict waits for the reply. **Ruled** 2026-12-17, verbatim: "Q66: using the repl commands is the way the user would get that effect. we need a principle that the agent only uses tools available to the user - agent is a teaching tool and works by driving the repl for the user." The agent works on the current module and uses `/mod` as a user does; the principle goes into REPL §17. `sprint` plans the shared commands and the agent's `/mod` for S131, and withdraws the automatic return to the starting module: the agent returns with `/mod`, visibly.
- **Q-0067** (2026-12-17), verbatim: "Q67: A". A save at the prompt changes only the form added, changed or removed and keeps everything else in the file as written, built in S130; a comment typed at the prompt outside a definition is not saved, as today; the fixed order and the splitting of imports apply only to forms added in the session.
- **Q-0068** (2026-12-17), comment, verbatim: "there is a bigger problem with the example zz with add-i64. The default member fn narrows the trait to only be implemented for Int. I'm not sure a default fn definition should be able to be qualified like that. could you have multiple defaults with different type constraints? ie. a Reportable trait that is defines present for Display and non-Display types? Should the default fn definitions be required to be total?" Not a ruling yet. `sprint` proposed: a default may not fix its trait's implementing type (the Q-0059 principle applied to defaults), may still need another trait, and one default per method. If accepted, Q-0070 falls away and Q-0068 keeps only a default edit that adds a trait need. **Follow-up the same day,** verbatim: "I think the Int scenario is just a special case of "defined for Display" - being "defined for Int". If you want to support your type, and it's not Int, then you have to write the impl. Should a deftrait allow multiple defaults?" `sprint` withdrew its proposal: a default may fix its implementing type, as today, so Q-0068 and Q-0070 both stand. Answer given on several defaults: no, recommended; an overloaded helper already selects by concrete type. Waits for the user. **Ruled** 2026-12-17, verbatim: "q68 a a70 b". A: a trait edit whose new default a loaded inheriting `impl` could not inherit is refused, in S130. One default per method stays, as today. Designed as medium, not small, so `sprint` asks again about the schedule only: Q-0080.
- **Q-0070** (2026-12-17), verbatim: "q68 a a70 b". B: an override need not meet the default body's argument requirements, but keeps the result type the default fixes; a generic caller may rely on it.
- **Q-0069** (2026-12-17), comment, verbatim: "Q69: this is an interesting defect - it implies a serious issue with the implementation because there should only be one code pointer for a callable function at one location in the GOT for that module. How can two exist at once?" Not a ruling. `sprint` reproduced it with a concrete twin that is right, and answered: one slot per compiled function holds; a generic function has no compiled code of its own, and each using module holds its own instance, which a redefinition elsewhere does not reach. `arch` asked whether that ownership should stand. **Direction the same day,** verbatim: "The Q69 conclusion is probably wrong - we don't want duplicated monomorphisations sprinkled over modules. we already put trait implementations in the deftrait module. why is this different?" `sprint` measured three instances compiled twice in a three-module program, and found that the trait's module holds an implementation's record and not its code. `arch` asked to reopen placement with "no duplicated instances" as the direction. The crash repair (§23.8) goes on. **Ruled** the same day, verbatim: "Q69: A, no notice needed." One compiled copy of each instance, held by no module, opens S131 with its design and a measured prototype. S130 carries cell XM1 (grade A) by name, red, with no notice; §23.5 is not built in any form.
- **Q-0080** (2026-12-17), verbatim: "Q80: A". The check of Q-0068 A is built in S130 (cell RT2, traits §3.10, row WI-1).
- **Q-0071** (2026-12-17), verbatim: "Q71: A". An `impl` head may differ from the declared head in the spelling of the bound constructor variable; the trait and the head's shape must still match. `spec` changes language §5.4.4, §7.3 and §7.3.4.
- **Q-0078** (2026-12-17), verbatim: "Q78: A". A bound required while checking an implementation's bodies, directly or through their helpers, may determine its associated type; an unrelated caller may not.
- **Q-0079** (2026-12-17), verbatim: "Q79: B, we don't want a big workaround for a rare transient error. There should be a visible error message when the write fails though." A dependent is recompiled from its file. RL1 and RL2 are not built; a failed write shows a visible error.
- **Q-0076** (2026-12-17), verbatim: "Q76: A". An override of a default that returns `self` returns the implementing type.
- **Q-0081** (2026-12-17), verbatim: "Q81: files that are missing or can't be opened are expected to be replaced from the repl state after the next cycle. files that can't be written will cause an error at the repl, and should be written at the next cycle, when hopefully the write problem is resolved by the user." A cycle is read as one prompt turn. The session's definitions are kept and the file is written after the next turn; a failed write is tried again each turn.
- **Q-0082** (2026-12-17), verbatim: "Q82: it seems that E is ambiguous, and R even more so. I think the trait should be able to unambiguously determine the types, either by inference or type annotation." Read as: a trait whose default leaves a method's result undetermined is refused at its declaration, and an annotation or a trait parameter repairs it; `E`, whose result is its own parameter, stays legal, confirmed the same day, verbatim: "keep E legal".
- **Q-0074** (2026-12-17), verbatim: "Q74: the output order is defined I thought - mods, imports, exports, defstypes, traits, macros and then defns, or something like that." Withdrawn: the defined order decides it. A new import goes with the imports at the top; only where that would change what an import refers to does it go after the last one.
- **Q-0084** (2026-12-17), verbatim: "Q84: A". A definition's name must be one that source can spell, written or from a macro.
- **Q-0085** (2026-12-17), verbatim: "Q85: I thought this was specified clearly too. The answer is: must be compiled before macro called - needs clarification in the spec as to what this implies about top level form ordering and cache miss processing." The text contradicts itself: language §5.5 gives a macro "all functions and macros defined before them", §9.3.4 and §9.12 forbid its own module's functions (since Sprint 76). The exact rule goes back to the user before `spec` writes it; section 34 of the binary design, built on the ban, is held.
- **Q-0086** (2026-12-17), verbatim: "Q86: B". An inline module body read from a file replaces the module's own file when they differ, as language §8.2.2 says; no text change.
- **Q-0087** (2026-12-18), verbatim: "Q87: the behaviour is exactly as if the module file was replaced with the forms in the mod expression. 1. new form should prevail - question about changing types and the impact on compiled callers. 2. child module file should be updated and be errored. this would leave existing callers of that module calling on orphaned functions. how do we treat removed fns when recompiling? we might need to bite off on cascading recompilation or bring it forward. 3. typing at the repl would have assimilated previous file changes and so then would take precedence over any backing file changes. 4. mod form overwrites file backing. 5. duplicate definition is error in file typechecking for all forms. 6. correct." Reading and routing in the question's verdict.
- **Q-0085 ruled 2026-12-18**, verbatim: "C". The June 2026 rule stands: while it expands, a macro may call only functions of modules typechecked before its own, and macros (its own module's included); its own module's functions are refused at the prompt as in a file. §5.5 is corrected to match (wording to the user first); section 34 of the binary design (the prompt's refusal) is unheld; MC1 is repaired by it; A stays open as a later relaxation.
- **Q-0088 item 1 answered 2026-12-18**, verbatim: "agreed, I think it isn't :(Fn [Int-or-String] Int). I think it's overloaded and consequently makes (size self) ambiguous for the default in the trait." Read by `sprint`: an overloaded call in a default whose clause would be chosen by `self`'s type is ambiguous and refused at the `deftrait`, whatever the clauses return (item 2 follows); a clause fixed by arity is not ambiguous. §7.1.5 changes, wording to the user first.  **Item 2 answered 2026-12-18**, verbatim: "same - refuse as ambiguous."  **Items 3 to 10 answered 2026-12-18**, verbatim: "3. refuse - annotation repairs it / 4. refuse / 5. refuse / 6. refuse / 7. the issue is that util stays loaded. not unloading when nothing references causes this case. could we unload? / 8. agreed / 9. agreed / 10. agreed". Items 1 to 6 and 8 to 10 settled. **Item 7 answered 2026-12-18**, verbatim: "agree with item 7." Unloading goes to `arch` for S131 (ACT-1152). The annotated-default case is open.
- **Missed step, 2026-12-17:** `sprint` had `spec` write consequences of Q-0081 and Q-0082 without the user approving each, against `spec/AGENTS.md`. They are put to the user as Q-0088; the rules for inline modules, not yet written, as Q-0087.
- **Residuals** (2026-12-14), verbatim: "Residuals accepted". Accepted by name: (a) ACT-1132 held by module rows K1–K6 only; (b) a rebuild's unbounded wait behind a superseded pass; (c) the test-only lenient walk and its 21 fixture locations (§6.16); (d) the capacity-statement drift (§6.11, action at close).
- **Phase 3 → 4** (2026-12-14), verbatim: "move to phase 4 when ready". Approval to enter Phase 4 once the outstanding Phase 3 items land: U1 design, Q-0057 transcription and design, and `qa`'s final pass.
- **Q-0099** (2026-12-22), verbatim: "The long term fix is to have a repl undo stack and a recursive recompile based on callers. non-compiling modules should be fixed through definitions in the repl or file-editing before executing another expression. The interim is - any existing caller can remain in its current compiled state if the old GOT pointer is maintained, but calling code will have the old behaviour until the caller is recompiled (ie. due to its own repl or file edit). This would support redefinitions that change the type or reduce visibility." S130 builds the typed `mod-` only (row 6h of the binary design); the rest is ACT-1155, S131.
- **Q-0105 A and Q-0107 A** (2026-12-23), verbatim: "yes to all", to a list that asked for both by option A. `spec` writes the text.
- **Q-0106** (2026-12-22), verbatim: "type inference for a default should be local to the trait default function, not across, and should be unambiguous. The types should be self, associated or another type by simple inference using external reference points. If it can't be determined from that the deftrait is in error." Reading and table in the question file. Settles Q-0104: a stated type is enough. Built in S131.
- **Q-0091 and Q-0096** (2026-12-22), verbatim: "D". `x#` is allowed only directly in a macro's body, not inside a `defn` or a `fn`; templates stay legal everywhere. The final name is made in one substitution from a value that identifies the macro call, so the mark and the renaming step go. `design` confirms the size first; then `spec` (§1.4.6, §9.4.4, §9.8.1), `qa` (HY1, HY2), `arch` (row GM-1 withdrawn).
- **Q-0088 closed; Q-0102 and Q-0103 withdrawn** (2026-12-22). Q-0088's ten items were answered; its open case is Q-0104. Q-0102: §7.3.6 decides it, carried on its failing test. Q-0103: §7.1.5 and Q-0068 decide it; the unannotated refusal is a defect that S130 introduced (`sprint` had recorded it as older). User, verbatim: "these questions are helpful workflow but they are not exploring the issue sufficiently and giving bad recommendations." `sprint`'s request to take every recommendation at once is withdrawn; each remaining question is re-explored under the guide's new section first.

## User decisions on the capacity floor (2026-12-13, verbatim)

`arch`'s assessment: [review §2.2](../s130-architecture-review.md#22-act-1128-the-module-definition-cap).

| Item | Decision | Consequence scheduled |
|---|---|---|
| The declared limit | "define the requirement as 1024 callable so it is including the factor" | The floor counts callables as the implementation spends slots (each arity, macro clause, constructor, accessor, impl method and instance), so 1,024 slots conforms. `spec` rewrites Appendix C §C.8 with the counting table |
| Row TS-1, retired slots not persisted | "build now" | In S130: tombstones are not written to the cache, so a restart returns capacity as a save does. Public API +0, `CACHE_SCHEMA_VERSION` +1; reverses the S100 deferral of backlog item 0466 |
| The in-session residual | "agreed - no tracking/recompiling yet" | Accepted: inside one REPL session, each type-changing redefinition or macro clause-count change spends a slot until save or restart |
