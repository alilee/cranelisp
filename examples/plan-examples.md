# Examples Plan — Learning Sequence Design

`training` owns this plan: what each example teaches, the rules the sequence
follows, and the open gaps between the sequence and the language. The files on
disk are the sequence of record. `tests/examples.rs` (owned by `test`) pins
their exits. [`AGENTS.md`](AGENTS.md) holds the operating rules and the
verification gate. [`lib/README.md`](lib/README.md) holds the library rules.
Where this plan and `spec/` disagree, the spec governs and this plan is repaired.

A dated observation is evidence of that date. Undated statements describe the
current tree.

## 1. Design principles

1. **One new capability per example**, in the simplest program that makes it
   clear.
2. **Cumulative.** An example uses only what earlier examples taught, plus
   library modules whose earning lesson precedes it.
3. **Comments explain the capability**, not the syntax. The code and its
   results teach the syntax.
4. **Boundaries are taught, not only happy paths.** Where a boundary can run,
   it runs as a sub-test. Where it cannot, the comment quotes a verified
   diagnostic or describes a spec-stated contract.

## 2. The sequence

The numbered files form the sequence, with two directory projects:
`16-modules/` and `37-method-import/`. "Builds on" names the pedagogical
prerequisites. Sub-test helpers are named `check-`, because `test-` names a
test function (38).

| # | Capability taught | Builds on |
|---|---|---|
| 01 | Integer literals, arithmetic, grouping and wrapping overflow | — |
| 02 | Boolean literals and comparison operators | 01 |
| 03 | Local names with `let`: sequential and nested bindings | 01 |
| 04 | Named functions with `defn`; `if` as an expression | 02, 03 |
| 05 | Self-recursion and tail calls | 04 |
| 06 | Nullary ADTs (`deftype` enums) and `match` | 04 |
| 07 | Let-polymorphism, including one definition used at several types | 04 |
| 08 | Float literals, monomorphic primitives, infinity and NaN | 01, 02 |
| 09 | Unicode scalar strings, concatenation, start/length slicing and empty-string boundary results | 04 |
| 10 | Product and sum types with typed fields; generated `Type.field` accessors exercised | 06 |
| 11 | Pattern matching that binds constructor fields; chaining `div-i64` through `Option` | 10 |
| 12 | Anonymous functions (`fn`) and capture | 04 |
| 13 | Functions as arguments and results; composition | 12 |
| 14 | `Vec` operations returning `Option`, failed bounds and pure updates; primitives as values; scalar `split` and `join` | 09, 11, 13 |
| 15 | Library-defined traits, ordinary operator names, dispatch, constrained polymorphism, default methods; `Num` versus Float-only `Fractional` | 10, 11 |
| 16 | Multi-file programs: `mod`, specific-name `import`, qualified references | 04 |
| 17 | User-defined traits and `Display` | 15 |
| 18 | `defmacro`, quasiquote and unquote, multi-clause macros, intentional capture versus auto-gensym, declaration boundaries | 04 |
| 19 | Threading pipelines with `->` and `->>`, including an Option-consuming step | 11, 15, 18 |
| 20 | Implementing traits for user ADTs; constrained impls and finite re-entry at nested payload types | 07, 10, 15, 17 |
| 21 | Opaque IO: `pure` lifts values, `bind` sequences actions, evaluation performs no effect; derived combinators, console output, repeated execution and a recursive countdown | 04, 12 |
| 22 | Testable IO through the `test-capture` platform | 21 |
| 24 | Scripted nonempty input with `read-line`; transformation, multiple reads and exhaustion | 21, 22 |
| 24a | Scripted input parsed to `Option`, division, absence propagated through helpers, response chosen at the IO boundary | 11, 21, 24 |
| 25 | Auto-currying: of a `defn`, a local closure, a trait operator and `bind` taken as a function value; first library import (`operators`) | 12, 13, 15, 21 |
| 26 | The higher-kinded `Functor` trait, for `Option` and for `IO` | 15, 10, 21 |
| 27 | Lazy sequences, optional lookup and folding collected vectors until absence | 11–14 |
| 28 | Lenient evaluation: independent `let` bindings spark in parallel | 03 |
| 28a | `trace` as returned data: root fields, formatted results and `SList` traversal; commented REPL body-selection exercise | 10, 11, 18, 28 |
| 29 | The `:Type` annotation model (capstone), including spaced `: Int` | 04, 10, 15 |
| 30 | A general parallel `par-map` over a `Functor` through apply-argument sparking | 26, 28 |
| 31 | Bitwise integer primitives as bitmask set operations | 01, 02 |
| 32 | Explicit-control concurrency: `sleep`, `race`, `select`, inline timeout pattern; a completed `None` wins over noncompletion | 21, 24a |
| 33 | Forward references within one compilation cluster; duplicate `defn` rejection | 04, 15 |
| 34 | A poll-shape platform leaf that suspends and resumes on the host reactor | 21 |
| 35 | Same-named constructors across types: dotted `Type.Ctor` in value and pattern position; `.` is never part of a binder | 06, 10 |
| 36 | Multi-signature `defn`: arity dispatch, type dispatch, defaults by overload | 05, 06, 10, 14, 25 |
| 37 | Method-import dispatch: calling a trait method needs only the method in scope; declaring an impl through a qualified trait reference | 15, 16 |
| 38 | Program tests: `test-` functions of type `(Fn [] (Option String))`, the `--test` report and exit status; a mistyped test is warned, not run | 02, 09, 11 |

### 2.1 Entry constraints

These notes prevent plausible but wrong edits.

- **11.** 10 constructs an `Option` by hand; 11 imports `primitives/Option`
  because that is the type `div-i64` returns. Integer division handles
  expected failure as a value, including the `Int.MIN / -1` boundary.
- **21 and 22.** 21 is the complete IO introduction with console output. 22 adds the `test-capture` platform; 24 returns to
  `stdio` for scripted input. Do not
  re-teach 21's primitives in 22.
- **29.** 29 is a capstone. `:Type` appears from 04 onward. 29 names the one
  model and shows annotations doing inference work: constraining function
  typing and disambiguating an expression.
- **30.** The per-element leaf is a tail-recursive accumulator. The top-level
  divide-and-conquer is the only intended parallelism.
- **32.** Each `race` and `select` branch is a named helper because that reads
  more clearly. The timeout pattern is written inline because stdlib `timeout`
  is outside the free-standing boundary. `(select [])` never completes and
  remains cancellable. Failures are typed values: a race chooses the first
  completed value even if it is `None`, not the first successful value.
- **33.** Batch definition ordering is the lesson. Live replacement across
  separate REPL inputs is a different operation, owned by the REPL and user
  guides.
- **34.** A self-driving timer leaf (`async-read` from the `async-demo`
  platform) teaches the poll-shape mechanism without a socket.
  `examples/lib/platforms/` has no `async-demo` link, so 34 needs
  `CRANELISP_PLATFORM_PATH`. If `async-demo`'s effect changes, 34 and
  `tests/concurrency_reactor.rs` change together.
- **36.** The `:(Vec Int)` clause requires `(import [primitives [Vec]])`
  because the examples prelude re-exports the vec functions but not the type.
  The element type must be concrete: `:Vec` and `:(Vec a)` are rejected.
- **37.** The two main impls live in `main/traits.cl`, because a bare
  `(impl Describe …)` needs `Describe` in scope. The entry module imports
  the methods only; its own impl names `main.traits/Describe`.
- **38.** Its dependency position is after 11. It was appended as 38 by a
  user-approved exception to the no-append rule (2026-09-30); the regroup
  (§4.5 step 5) moves it. `main` counts passing tests so the `--run` harness
  still verifies it; under `--test` it reports four `ok` lines and exits 0.

## 3. The examples-local library

[`lib/README.md`](lib/README.md) states the rules and the current contents.
The candidate modules below are unscheduled direction, not commitments. None
may land before its earning lesson exists.

| Candidate | Provides | Earned by | Relieves |
|---|---|---|---|
| `show.cl` | `Display`/`show` for primitive types | 17 | re-declaration in 20 |
| `option.cl` | `Option` with eliminators written using `match` | 10, 11 | inline `Option` declarations |
| `hof.cl` | `compose`, `flip`, `apply-twice` | 13 | — |
| `seq.cl` | `map`/`filter`/`fold` over `Vec` by explicit recursion | 13, 14 | — |
| `thread.cl` | `->` / `->>` | 19 | later examples that want pipelines |


When a module lands, the files that stop re-declaring its contents change
their exit codes. Batch those changes, because `test` reconciles
`tests/examples.rs` in the same change-set.

## 4. Standing assessment

The current whole-sequence assessment and delivered bounded work are in
[§4.9](#49-s126-phase-6b-teaching-completion). Earlier dated observations below retain
their original evidence scope.

S125 W4 (2026-11-26) inspects the opaque-IO lesson and its prerequisites:
01 introduces `primitives/pure` as a built-in lift; the repeated `main`
recipe uses it without implying a constructor. 21 teaches the opaque boundary
(no construction through constructors or pattern matching), the distinction
between evaluation and IO execution, and composition through `pure` and
`bind`. 22–26 and 32 use that same vocabulary. The examples-local prelude
re-exports the primitive directly; no library definition or stdlib dependency
is introduced. Names, pinned exits and expected console output are unchanged.
`cargo nextest run --test examples --no-fail-fast` passed all seven tests:
all entries reached their documented exits in `--run` and linked execution,
21's output order matched, and 38 reported four passes under `--test`.
This lane does not establish the cold/warm replay matrix recorded for S124.
The broader coverage, ordering and readability gaps below remain unscheduled;
this bounded migration does not complete the sequence redesign.

The `training` contract asks this whole-sequence question every increment.
S124 (2026-11-20) re-read the sequence and local library against the delivered
language. After the bounded Phase 6b edits, at `9d18061d`, all 38 entries
matched `tests/examples.rs` in cold and warm `--run` and linked execution:
**152/152 exits matched**. 38 also reported four `ok` lines under `--test`,
exit 0. No filenames, pinned exits or console output changed. These are
teaching-material replays, not independent acceptance tests.

The replay used the private-copy environment in
[`AGENTS.md`](AGENTS.md#verification), with no stdlib path and the existing
debug compiler binary; no Cargo command ran. The source checkpoint began
at `3c5e41ca`; binary provenance was supplied by the dispatch, not established
by rebuilding. Focused probes rejected a rest name followed by another
parameter, a bracket rest parameter and an integer-valued macro body; their
valid rest and syntax-returning controls each returned 42. A focused root-result
probe found "42" under both `--run` and linked execution (exit 41); 21 retained
its seven-line transcript and exit 250. Dated probes below retain their dates
where their specific scenario was not repeated.

**Verdict.** Every entry runs, but the sequence is not comprehensive or yet
the best learning order. The early core progression works; the tail follows
delivery order and interleaves subjects. 01 orients the reader to the IO lift;
18 contrasts deliberate capture with private generated bindings; 20 teaches
nested constrained implementations; 25 uses `bind` as a partially applied
function value; 28 and 30 explain strict evaluation during tracing. These
repairs improve negative-space teaching and readability without completing
the redesign below.

The stdlib's new collection instances, `derive`, `vec-flatten` and `par-*`
changes do not enter this free-standing sequence. They belong to stdlib
learning material. [28a](28a-trace.cl) teaches the trace root and child data
specified in [§4.12](../spec/04-expressions.md#412-trace-expression).
The former S124-Q13 blocker is resolved; it does not hold this lesson.

### 4.1 Coverage gaps

| Gap | Spec | Evidence | Notes |
|---|---|---|---|
| **A2** Generated `Type.field` accessors as the idiomatic single-field read. 10 runs them; later examples still wrap single-field matches. The boundary to teach is that accessors are minted for product fields only, while sum-constructor payload labels mint none | §5.2.6 | S126: 10 exercises Point.x and Point.y; spec settled S121 | Remaining corpus-wide style pass, not one beat |
| **A4** Module visibility and the import/export surface: private `-` forms and the private-import rejection, `export`/re-export, glob, member, alias and renamed imports, `super`, shadowing and conflict | §8.3–§8.7 | scan 2026-09-22: no `defn-`, `(export`, or `[*]` in any example | Grow `16-modules/` |
| **A5** The remaining string surface, after parsing has joined the input arc | App A.3, §12.1.2 | S126: 09 teaches scalar length/indexing, substring and replace; 14 teaches split/join; 24a teaches parsing and propagation; trim and case conversion remain untaught | Extend the string/input arc |
| **B1** Pattern-matching negative space: nested, literal and or-patterns, guards; exhaustiveness as a compile-time rejection | §6.5–§6.6 | S115 | Comment-grade plus the boundaries example |
| **B5** Strict left-to-right evaluation, named as the contrast for 27, 28 and 30 | §12.4.1 | S115 | Prose beat |
| **B6** Detached strands, launch-and-continue, cancellation and draining | §10.12.7, §12.7.9 | 32 teaches structured races and their values, without a detached-strand lesson | Check delivered behaviour and evidence before teaching the detached lifecycle |
| **B7** Docstrings in all six positions | §5.2.5, §5.12, §7.1.2, §9.2.4 | S115 | — |
| **B7a** Reader surface: string escapes, comma as whitespace, `'form`, `#(… %1)` | §1.2–§1.5 | S124 scan: no string-escape or shorthand-lambda lesson; auto-gensym is taught in 18 | — |
| **B8** Sexp and macro surface: nested quasiquote, `begin` expansion, zero-argument macros, SList helpers. 19 explains the rest marker and `~@` in one note only | §9 | S115 | — |
| **B10** Explicit trait constraints; operators as values beyond 25's partial | §7.6, §7.8.2 | S115 | — |
| **C2** Network poll shape (accept, read, send) | — | [FIXME 0463](../design/arch/fixmes/0463-examples-network-poll-shape-example.md) (open; trigger unmet, S125) | 34 teaches the timer mechanism; the network lesson needs a self-driving socket platform or an examples-harness client driver |

**0463 disposition — S125 hygiene (2026-11-27): keep, trigger unmet.**
Opened this plan, [34](34-async-io-leaf.cl),
[32](32-concurrency-combinators.cl), [the examples harness](../tests/examples.rs),
[the web platform](../exemplar/platforms/web/src/lib.rs) and
[`poll-pool`](../platforms/poll-pool/src/lib.rs). The opaque-IO migration
uses `pure`/`bind`; it adds no socket lesson. Web still supplies
`accept-conn`/`read-conn`/`send-conn` without a client-connect leaf; a source
search under `platforms/` found no socket bind/connect implementation.
Two filing details are stale: the harness now checks linked execution too,
but neither execution path drives a client with a readiness deadline and
cleanup; `poll-pool` also has pipe-backed cancellation fixtures, not just
timers, but no sockets. Recheck at each `training` pass. Resume when either
enabling path in the filing is delivered; `sprint` routes platform placement
to `arch` and platform `dev`, or harness work to `qa`/`test`, before scheduling
the lesson. This is a teaching gap, not a compiler defect; no example work is
scheduled into S125 Phase 6 by this disposition.

Out of scope by the library ruling: the stdlib prelude vocabulary (`do`,
`cond`, `derive`, `List`, `Map`, `Set` and similar) belongs to the stdlib docs.

### 4.2 Order

The early core has a designed progression. 01 introduces the built-in `pure`
function as the entry-point recipe before the full opaque-IO lesson at 21. 21–38 were
appended in delivery order, so position does not signal difficulty. For
example, 31 needs only 01–02, and
25–27 sit inside the IO arc. Two specific defects:

- 29's capstone content is a prerequisite for 11, 26, 35, 36 and 37. A short
  "annotations pin types" beat after 10 would let 29 stay the capstone.
- 15, 17 and 19 each declare traits from scratch without saying why. The
  library (§3) removes the repetition.

A defensible regrouping: core (01–14, with 38 after 11), traits (15, 17, 20), modules (16, A4),
macros (18, 19), functions as data (12, 13, 25–27), IO (21, 22, 24, 34),
concurrency (28, 30, 32), language mechanics (29, 33, 35–37), errors (A1).
Renumbering renames the files `tests/examples.rs` pins, so it is a separate
change co-planned with `test`, and it comes after the content gaps close.

### 4.3 Negative space

Boundary teaching is concentrated in 11, 18, 20, 29 (the strongest boundary
writing), 32, 33, 35 and 36. 24a makes a fallible-input boundary its subject. A
runnable example cannot contain a type error, so compile-time boundaries can
only be comments, and comments go stale unobserved. S115 found six false
comment claims, all corrected then. S124 adds verified macro-declaration
refusals and a running capture-versus-gensym contrast in 18. Operation failures
are values: 11 matches the `Option` from division, and 14 handles invalid
indices without termination. 09 runs empty-string boundaries and separates
scalars from graphemes; 27 replaces a missing-element sentinel with `Option`.
Process resource failures remain separate and cannot be demonstrated as
sub-tests that continue in the same process. A later compile-time boundaries example should gather §6.6's prohibitions,
exhaustiveness, the binder rules, the annotation traps and ambiguity.
S123 checked ACT-1017 at its source filing: both its failed-dependency
location and duplicate-prefix faces are resolved. S124 re-read ACT-1036's
source filing: the non-IO `main` location is corrected; the remaining case
is a macro-produced function restored from cache that references
`discover-tests`. That residual does not block the
ordinary boundary lesson. Re-probe any diagnostic before quoting it.

### 4.4 Readability

- **Every `main` is written for the harness.** Each file ends in a nested
  `add-i64` staircase: 30 levels in 15 and 22 in 20 (S115).
- **Most exits are checksums, not pass counts.** The conventional pass count
  in `AGENTS.md` holds in only a few files, such as 08, 31–34, 36 and 37. Several sub-tests contribute 0 on success, 02 and 20 among
  them. In 20 the signal is inverted: a regression would raise the total.
- **Boilerplate.** The repeated two-line entry-point explanation in 24 files
  (S125 scan) names `pure` as a built-in function and explains the low-byte exit.
  01 supplies the initial recipe; 21 supplies the complete IO model.
- **Weakest files.** 20 spends most of its length on monomorphic manual
  implementations before its constrained example. 15 is long and repeats
  setup. More than half of 19 builds the threading macros before using them;
  its pipeline and insertion-point comments are now correct. 27 implements
  a lazy library rather than using one.
- **Library recap.** The prelude summary now states its purpose without a
  primitive count; `operators.cl` distinguishes its explicit `Ord` methods
  from 15's defaults. The earning rule and free-standing boundary remain.
- **IO drivers.** 21 still uses a long value checksum; 24 now uses four
  pass counts with scripted input. Retiring 23 removes repeated sequencing
  material; 21 retains the recursive countdown application. 34 describes
  its bind chains as sequential and makes no timing claim.
- **House style.** 29, 33 and 37 show the standard to bring the rest to.

### 4.5 Direction

The broader sequence work below is unscheduled. `sprint` schedules it and the
user approves the phase. Each step should leave the sequence green:

1. A1, then the A2 corpus pass.
2. A4 and A5, which are independent of each other.
3. The boundaries example, which needs A1, with B1, B4–B5 and B7, building
   on 18's hygiene lesson.
4. The library candidates, each alongside its earning lesson (§3).
5. Regroup and renumber, normalise every `main` to an honest pass count, and
   replace the repeated boilerplate with one note. Do this last, with `test`.
   Decide with `qa` and `test` whether sub-test checks become test functions
   run under `--test` (38) instead of a checksum `main`.

**Anti-goal:** do not close gaps by appending files 38, 39 and so on.

### 4.6 Pending example edits

Each item needs an authorized example edit. Include it in the next change to
the file it names.

- **37: no-impl diagnostic comment.** Calling `describe` on a type without
  an impl is rejected with `no impl of trait main.traits/Describe for type
  main/Hex` (probe 2026-09-30). Re-probe the full diagnostic before quoting
  it; ACT-1036 concerns a different refusal and does not block this edit.
- **Not a beat: a non-`Int` program result.** It is legal and exits 0
  ([spec §10.6.1](../spec/10-io.md)), so an example whose
  `main` does not return `Int` cannot verify itself.

### 4.7 S125 delivered teaching scope

**2026-11-27, Phase 6b.** The user approved T125-1–6, including the IO
reorganization. The [closed sprint record](../sprints/archive/sprint-125.md) and
[evidence delta §27.5](../tests/plan/s125-evidence-delta.md#275-training-what-test-reconciles-in-testsexamplesrs)
record coordination and harness obligations; this section records the current
teaching scope.

| Item | Delivered material |
|---|---|
| T125-1 | 18 adds a commented `/type` exercise: an expression macro yields `:primitives/Int`; inspecting a definition is refused and leaves its name undefined. |
| T125-2 | 18 adds generated-name ownership: direct replacement refused, identical-call re-entry accepted, shrinking re-entry refused with the sibling preserved. It distinguishes saved authored source from expansion and restores the original macro before the restart exercise. 33 qualifies its live-replacement note. |
| T125-3 | 16 distinguishes child declaration from import dependency and explains that an empty import loads and resolves nothing (§8.3.7). No interactive late-child support is claimed; ACT-0995 remains outside this lesson. |
| T125-4 | 17 calls 15's traits user declarations. 34 names and describes its equal-delay pair as sequential suspend/resume, with no overlap or timing assertion; exit stays 4. |
| T125-5 | 23 is retired; its countdown is merged into 21. 24 is shortened to nonempty scripted input, transformation, multiple reads and exhaustion through `stdio`. 22 explains the transition. No later entry is renumbered. |
| T125-6 | 18 explains private-macro visibility across module boundaries by reference to §9.3.4. Q2/Q3/Q6 executable lessons remain held for S126 delivery and evidence; requirements alone do not establish running refusals. |

**IO reconciliation for `test`.** Remove only `23-io-sequence.cl` (178)
from `expected_exits()` and update its nearby 21/23 comment. 21 remains
`21-hello-io.cl`, exit **250**: its existing 506 sum plus countdown's 0,
modulo 256. Append `3`, `2`, `1`, `go!` to the existing seven stdout lines
in `hello_io_example_prints_its_lines_in_order`, preserving exact order and
multiplicity. The transcript is now eleven lines. 23's discard,
accumulation, conditional, mapping and helper concepts already occur in 21;
its separate three-print sequence, positive/negative printing pair and
printed-addition application are no longer separate worked checks. The
countdown's four lines are retained in the pinned transcript.

24 keeps `24-io-echo.cl`. Supply stdin **`Ada\nLove\nlace\nhello\n`**,
then EOF, in both run and linked harness paths. Exit **4 = 1 + 1 + 1 + 1**:
greeting input, combined lines, nonempty response, exhausted response.
Exact stdout is `hello, Ada\nLovelace\nyou said: hello\nno input received\n`.
With closed stdin, exit **1 = 0 + 0 + 0 + 1** and stdout is
`hello, \n\nno input received\nno input received\n` (the trailing space
on the first line matters). Replace the stale closed-stdin exit-20 comment;
retain a closed-input replay alongside the scripted lesson. Its input comes
from a pipe, not the `test-capture` C host utilities, which Cranelisp cannot
call. No other entry identity or exit changes.

**Link handoff for `docs`.** In `user/getting-started.md`, replace the link
to retired `23-io-sequence.cl` with `21-hello-io.cl` and describe the
sequencing/countdown lesson there, consolidating duplicate links if helpful.
The existing link to 21 stays valid.

**Replay evidence (2026-11-27).** Built the compiler and link prerequisites;
no Cargo tests ran. The only build notice was the existing `nix v0.28.0`
future-incompatibility warning. In an isolated copy with no stdlib path,
all **37 entries × four cells = 148/148** matched their derived or retained
exits, with empty stderr. Cold and warm caches were replayed in `--run` and
linked execution. 21's eleven-line transcript and 24's scripted transcript
matched exactly in every cell; 24's closed-input control matched exit 1 and
its exact transcript in all four cells. 38 under `--test` reported four
`ok` lines and exited 0. These are material replays, not independent acceptance
evidence. The replay compiler SHA-256 was
`778e40917b7091f8c3d4cdaf5c75bbfc7b6cd2d10b272561711eb7d581de23a5`.

- **T125-1/2:** fresh-session exercises produced the stated types, refusals
  and preserved values. Saved source contained only the authored macro in
  the inspection exercise; in the ownership exercise it contained the
  restored macro and one generating call, with no expanded or refused
  function definitions. Restart returned 1 and 2; inspection still left
  `hidden` undefined. The three existing invalid macro declarations in 18
  were re-probed and refused.
- **T125-3:** a null import of a nonexistent module loaded nothing and the
  program returned 42; 16 retained exit 47 in all four cells.
- **T125-4:** 17 retained exit 176; 34 retained exit 4, in all four cells.
  No time or thread-count measurement is asserted.
- **T125-5:** the complete matrix, exact transcripts and closed-input
  controls above cover the changed material. No compiler defect emerged.
- **T125-6:** an outside expansion referencing a private macro was refused
  naming `helper`; the public-macro control returned 42.

The root document-checker invocation exits 1 for findings outside `examples/`;
filtering its findings by source under `examples/` yields **zero**. The
outstanding link to retired 23 belongs to the `docs` handoff above.
`git diff --check -- examples` is clean. Temporary replay files were removed.
Next invoke `test` for the same-change-set harness reconciliation and `docs`
for the retired link, through `sprint`.

**Standing answer.** The affected IO arc now progresses from deferred
composition and console output (21), to captured output (22), to scripted
input and exhaustion (24). 18 adds interactive exploration without mixing
commands into batch code. The whole sequence remains incomplete and is not
yet the best learning order: §§4.1–4.6 retain the broader coverage, order,
boundary and readability gaps. The checksum driver in 21 remains a reading
cost; the bounded merge does not redesign all drivers. No additional scope
is silently scheduled.


### 4.8 S126 robust operations and Unicode

**2026-12-02, Phase 5 Wave 3.** The whole-sequence pass checked the numbered
lessons and local library for obsolete division, unchecked indexing, panic
teaching, byte-oriented strings and substring argument order. All executable
changes stay within `examples/`, use primitives only and keep names and
pinned exits. No example is retired or renumbered.

| Material | What it now teaches |
|---|---|
| 01, 05 | Division waits until constructor matching in 11. 01 uses arithmetic grouping instead; 05 uses subtraction-based Euclid for nonnegative inputs. |
| 09 | Unicode scalar length, including a combining-mark grapheme; `char-at` returns a whole scalar or empty string; `substring` takes start and length and clamps; empty-search `replace` inserts between scalars only. |
| 11 | `div-i64` is the sole integer division primitive; `Some` carries a truncating quotient, while zero divisors and `Int.MIN / -1` return `None`. Matching chains operations and chooses a fallback. |
| 14 | `vec-get` and `vec-set` return `Option`, including when passed as values. Invalid bounds return `None`; updates preserve the original. Chained updates match each result. `split` on an empty separator yields scalars without empty ends; nonempty separators preserve empty pieces, and `join` reconstructs the input. |
| 15, `lib/operators.cl`, `lib/README.md` | `Num` has `+ - *`; `/` belongs to `Fractional` with a Float implementation only. These are examples-local declarations following the reference prelude's division split. Integer division still uses the primitive and its Option. |
| 19 | A threading step can change the flowing type to `Option`; the next step explicitly chooses how to consume it. |
| 27 | A collected-vector fold stops at `None`; lazy lookup also returns `Option`, with running empty-sequence and negative-index cases instead of an integer sentinel. |
| 30 | Midpoint division matches its Option; a missing leaf contributes zero, and an empty interval has no leaf. Parallel recursion keeps its two independent arguments. |
| 32 | Empty `select` never completes and remains cancellable. Races choose completion, including a failure value, rather than searching for success. |
| 38 | Tests inspect optional division and give a reason for unexpected absence. Typed operation failures and interrupted test processes are separate concepts. |

There were no `char-at` loops or executable `substring` calls before this
change. All new substring calls use `(s from n)`. 14 shows splitting once
for scalar traversal. 29's `(/ a b)` occurs only in a quoted reader diagnostic
about whitespace around a bare slash; it makes no integer-division claim.
The examples-local prelude still contains re-exports only.

**Verification (2026-12-02).** The opening foreground
`cargo nextest run --test examples --no-fail-fast` reproduced the three
reported REDs: ten entries failed in each umbrella run/link cell, and 38
failed to typecheck in test mode. After the edits, the same target passed
**8/8 tests**, including all three reported cells. The final
private-copy material replay matched **37 entries × four cells = 148/148**
documented exits with empty stderr: cold/warm caches in `--run` and linked
execution, with scripted input for 24. 38 under `--test` reported exactly
four `ok` lines and exited 0. No stdlib path was supplied. These are material
consistency checks, not independent language acceptance evidence.
`git diff --check -- examples` is clean. The root document checker exits 1
with 509 finding lines, all outside `examples/` as source; no owned source
findings remain. Those repository findings remain for their owners.

**Standing answer.** The affected progression now teaches absence before
fallible arithmetic and vector operations, and does not teach runtime panics
as operation failure handling. Scalar strings are executable material rather
than byte-oriented prose. The sequence remains incomplete and is not yet the
best learning order: §§4.1–4.6 retain the broader gaps, including module and
reader boundaries, dedicated tracing, late appended subjects and checksum
rather than pass-count drivers. The new boundary checks guard the existing
checksums without expanding the harness's exit table. Those drivers remain
a reading cost for the future coordinated redesign.

**Handoffs.** No new usability action or compiler-defect reproduction was
needed. The current §7.7.1 spec example still places `/` in `Num` and shows
integer `(/ 7 2)` returning `3`; `sprint` should route reconciliation with the
approved reference-prelude split to `spec`. No spec prose was edited here.
Next invoke `test` through `sprint` for independent language evidence and the
Wave 3 coordinator gate; these runs establish teaching-material consistency.


### 4.9 S126 Phase 6b teaching completion

**2026-12-03.** The approved ranks 1–6 and bounded inspection exercise add
material beside its prerequisites rather than extending the late tail.

| Material | Teaching outcome |
|---|---|
| 01, 08, 38 | Wrapping integer arithmetic, IEEE infinity/NaN and typed operation failures are distinct from process faults. A terminated process cannot continue through an Option handler. |
| 04, 10, 29 | The early annotation explanation precedes typed fields; 10 runs generated product accessors. 29 remains the capstone and distinguishes valid constrained polymorphism from an ambiguous nullary method. |
| 11, 24a | 11 names its local zero-fallback policy. 24a reads scripted input, parses it, divides and carries None through helper calls before choosing a response. It intentionally merges parse and division failure; distinct reasons would need another sum type. |
| 15, 21 | Operator names get their meaning from local trait declarations. The recursive sum has work after recursion; sum-io eagerly builds its recursive tree on the ordinary stack; the countdown constructs the next step in the executed print continuation. |
| 28a | Trace is data, with a synthetic root, formatted arguments/results and linked-list children. Its commented REPL exercise inspects one body, lists multiple bodies by type, selects the Int instance and refuses macros. |
| 32 | A completed None wins a race against an empty select; noncompletion is not a typed failure value. |

**Harness handoff to `test`.** Add `24a-typed-failure.cl` with exit 3 and
stdin `4\nnot-a-number\n0\n`; closed stdin exits 2. Its scripted stdout is
`quotient: 30`, `no quotient`, `no quotient`, each newline-terminated; closed
stdin prints `no quotient` three times. Add `28a-trace.cl` with exit 5 and
closed stdin. Change 01's exit 69 → 68, 08's 10 → 13 and 32's 6 → 7.
No renames, removals or other exit changes. 10 and 29 retain exits 9 and 120.

**Standing answer.** The affected arc now moves from local optional results
to propagation and an outer response policy; numeric boundaries and process
faults have separate explanations. Tracing now has executable data traversal
and a verified inspection workflow. The whole sequence remains incomplete:
module visibility, reader/macro boundaries, later subject ordering, remaining
accessor style and checksum drivers are still the gaps in §§4.1–4.6. This
bounded phase does not undertake that redesign or add library definitions.


**Verification.** The final foreground `cargo nextest run --test examples
--no-fail-fast` run has six passing cells and two expected handoff failures:
the run umbrella rejects the two new filenames at its parity check, and the
link umbrella observes precisely the three changed exits above. No compiler
error remains in those linked entries. A private-copy replay, with no stdlib
path or inherited compiler settings, matches **39 entries × four cells =
156/156 exits** (cold/warm cache × run/link), all with empty stderr. 24a also
matches its closed-stdin transcript and exit in both modes. 38 under `--test`
reports four passes and exits 0. The commented REPL exercise was executed:
both commands list Bool/Int bodies, the Int qualifier selects one, and both
refuse the macro. These replays check teaching-material consistency; independent
language acceptance evidence remains `test`'s. The repository document checker
reports zero findings; `git diff --check -- examples` is clean.

**QA handoff.** An exploratory unannotated `describe-any` used at both Int and
Float in one batch file is rejected with `expected primitives/Int, got
primitives/Float`. A one-type batch control exits 8; separate REPL turns show
the Show-constrained signature and accept both calls (results 5 and 3). Opened
`tests/constrained_file_cluster_narrowing.rs`: its T-NARROW repro is a possible
existing match, not an attribution made here. `sprint` should ask `qa` to compare
the reduced source and controls with that carry and have `test` preserve any
uncovered case. 29 corrects the prose claim and retains its original executable
checks and exit; it does not teach the batch refusal as language semantics.
